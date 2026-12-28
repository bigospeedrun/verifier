module

public import Submission.M13
public meta import Submission.M3
public import Submission.M51
public import Submission.M65
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# IP-N: plan normalization and top procedure (`ipTopBody`)

1. `ipnNormPlan pl`: normalizes every entry's matrices `U, V, W` via `ppMatOf R X get`, so
   `IpnEntNorm` holds for every entry while preserving `Valid` and `ipTime`.
2. `ipn_top`: composes `set 14 P6`, `ipn_zeroBranch`, `ipn_normBranch`, `ipn_t0Branch`, and
   `set 0 (k 0)` into `Meets lim (ipProg pl ++ R) 0 d (ipnT0 x fr) μ T ...`.
-/

namespace APSPResearch
namespace Modular

open Light

/-! ## Plan normalization -/

/-- Normalize a matrix so `M.length = R * X` without changing `get`. -/
def ipnNormMat (A : PpMat) : PpMat := ppMatOf A.R A.X A.get

theorem ipnNormMat_len (A : PpMat) : (ipnNormMat A).M.length = A.R * A.X := by
  simp [ipnNormMat, ppMatOf]

theorem ipnNormMat_get (A : PpMat) (r x : ℕ) : (ipnNormMat A).get r x = A.get r x := by
  unfold ipnNormMat ppMatOf PpMat.get
  by_cases h : r < A.R ∧ x < A.X
  · have hX : 0 < A.X := Nat.pos_of_ne_zero (by omega)
    have hlt : r * A.X + x < A.R * A.X := by
      calc r * A.X + x < r * A.X + A.X := by omega
        _ = (r + 1) * A.X := by ring
        _ ≤ A.R * A.X := Nat.mul_le_mul_right _ h.1
    rw [if_pos h, if_pos h, List.getD_eq_getElem _ _ (by simp [hlt])]
    simp only [List.getElem_map, List.getElem_range]
    have hd : (r * A.X + x) / A.X = r := by
      rw [mul_comm, Nat.mul_add_div hX, Nat.div_eq_of_lt h.2, add_zero]
    have hm : (r * A.X + x) % A.X = x := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h.2]
    rw [hd, hm, if_pos h]
  · rw [if_neg h, if_neg h]

/-- Normalize all three matrices of a `PpFormula`. -/
def ipnNormForm (F : PpFormula) : PpFormula :=
  ⟨ipnNormMat F.U, ipnNormMat F.V, ipnNormMat F.W, F.s, F.T⟩

theorem ipnNormForm_ok {F : PpFormula} (h : F.Ok) : (ipnNormForm F).Ok := by
  refine ⟨h.1, h.2.1, fun x hx y hy z hz => ?_⟩
  simp only [ipnNormForm, ipnNormMat_get]
  exact h.2.2 x hx y hy z hz

/-- Normalize an `IpEnt`. -/
def ipnNormEnt (e : IpEnt) : IpEnt :=
  ⟨e.d, e.Φ, e.s, ipnNormForm e.F⟩

theorem ipnNormEnt_ok {e : IpEnt} (h : e.Ok) : (ipnNormEnt e).Ok := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h1, ipnNormForm_ok h2, h3, h4, h5, h6, h7, h8⟩

theorem ipnNormEnt_norm (e : IpEnt) : IpnEntNorm (ipnNormEnt e) :=
  ⟨ipnNormMat_len e.F.U, ipnNormMat_len e.F.V, ipnNormMat_len e.F.W⟩



/-- Normalize every entry of an `IpPlan`. -/
def ipnNormPlan (pl : IpPlan) : IpPlan :=
  ⟨pl.ents.map ipnNormEnt, pl.conv⟩

theorem ipnNormPlan_valid {pl : IpPlan} (h : pl.Valid) : (ipnNormPlan pl).Valid := by
  intro e he
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  exact ipnNormEnt_ok (h e0 he0)

theorem ipnNormPlan_norm (pl : IpPlan) : ∀ e ∈ (ipnNormPlan pl).ents, IpnEntNorm e := by
  intro e he
  obtain ⟨e0, _, rfl⟩ := List.mem_map.1 he
  exact ipnNormEnt_norm e0

theorem ipnNormPlan_cost (pl : IpPlan) (d : ShareDims) (us : List (ℕ × ℕ × ℕ)) (t : ℕ) :
    ipCost (ipnNormPlan pl) d us t = ipCost pl d us t := by
  open Classical in
  unfold ipCost ipnNormPlan
  simp only [List.mem_map]
  have h1 : (∀ Φ, ipAdm us d Φ → ∃ e, (∃ a ∈ pl.ents, ipnNormEnt a = e) ∧ e.d = d ∧ e.Φ = Φ) ↔
      (∀ Φ, ipAdm us d Φ → ∃ e ∈ pl.ents, e.d = d ∧ e.Φ = Φ) := by
    constructor <;> intro h Φ hΦ
    · obtain ⟨_, ⟨a, ha, rfl⟩, hd, hΦ'⟩ := h Φ hΦ
      exact ⟨a, ha, hd, hΦ'⟩
    · obtain ⟨a, ha, hd, hΦ'⟩ := h Φ hΦ
      exact ⟨ipnNormEnt a, ⟨a, ha, rfl⟩, hd, hΦ'⟩
  have h2 : (((pl.ents.map ipnNormEnt).filter fun e => decide (e.d = d ∧ ipAdm us d e.Φ)).map
      fun e => e.cost t) =
      ((pl.ents.filter fun e => decide (e.d = d ∧ ipAdm us d e.Φ)).map fun e => e.cost t) := by
    rw [List.filter_map, List.map_map]
    rfl
  rw [h2]
  simp only [h1]

theorem ipnNormPlan_time (pl : IpPlan) (K : ℕ) (ps : List ℕ) :
    ipTime (ipnNormPlan pl) K ps = ipTime pl K ps := by
  unfold ipTime
  rw [ipnNormPlan_cost]
  rfl

/-! ## Top procedure `ipTopBody` -/

theorem ipn_top {lim : Limits} {R : Program} {d : ℕ} {μ : ℕ → ℤ} (pl : IpPlan)
    (x : IncProdInst) (fr T : ℕ) (hpre : x.Pre μ fr)
    (hval : pl.Valid) (hnorm : ∀ e ∈ pl.ents, IpnEntNorm e)
    (hWdd : ((ipnDD x : ℕ) : ℤ) ≤ lim.word)
    (hWzero : ((ipnZW x : ℕ) : ℤ) ≤ lim.word)
    (hWt0 : (((ipnAOff ipnOnes 0 x fr).Wc pl.conv ipnF0
      (fun i => (ipnX0 x μ).Φ.getD i 0) : ℕ) : ℤ) ≤ lim.word)
    (hWsel : ((ipnSelW pl.ents x : ℕ) : ℤ) ≤ lim.word)
    (hWent : 1 ≤ x.t → x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU ≠ 0 →
      ∀ e ∈ pl.ents, ((ipnEntW e pl.conv (ipTeff x.d x.t) x fr : ℕ) : ℤ) ≤ lim.word)
    (hWoff : 1 ≤ x.t → x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU ≠ 0 →
      (((ipnAOff x.d (ipTeff x.d x.t) x fr).Wc pl.conv ipnF0
        (fun i => x.Φ.getD i 0) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp_fr : fr ≤ lim.space)
    (hsp_t0 : (ipnAOff ipnOnes 0 x fr).feT pl.conv +
      (ipnAOff ipnOnes 0 x fr).C4 pl.conv ipnF0 (fun i => (ipnX0 x μ).Φ.getD i 0) ≤ lim.space)
    (hsp_ent : 1 ≤ x.t → x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU ≠ 0 →
      ∀ e ∈ pl.ents,
      (ipnAEnt e (ipTeff x.d x.t) x fr).feT pl.conv +
      (ipnAEnt e (ipTeff x.d x.t) x fr).C4 pl.conv e.F (fun i => x.Φ.getD i 0) ≤ lim.space)
    (hsp_off : 1 ≤ x.t → x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU ≠ 0 →
      (ipnAOff x.d (ipTeff x.d x.t) x fr).feT pl.conv +
      (ipnAOff x.d (ipTeff x.d x.t) x fr).C4 pl.conv ipnF0 (fun i => x.Φ.getD i 0) ≤ lim.space)
    (hd : d + 4 ≤ lim.depth)
    (hTzero : 1 ≤ x.t → x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU = 0 →
      ipnZT x + 100 ≤ T)
    (hTt0 : x.t = 0 → ipnT0T pl.conv x μ fr + 100 ≤ T)
    (hTent : 1 ≤ x.t → x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU ≠ 0 →
      ∀ j (hj : j < pl.ents.length), pl.ents[j].d = x.d → pl.ents[j].Φ = x.Φ →
      ipnSelT pl.ents + 10 * pl.ents.length + 200 +
        ipnEntT pl.ents[j] pl.conv (ipTeff x.d x.t) x fr ≤ T)
    (hToff : 1 ≤ x.t → x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU ≠ 0 →
      (∀ e ∈ pl.ents, ¬ (e.d = x.d ∧ e.Φ = x.Φ)) →
      ipnSelT pl.ents + 10 * pl.ents.length + 200 +
        ipnOffT pl.conv (ipTeff x.d x.t) x fr ≤ T) :
    Meets lim (ipProg pl ++ R) 0 d (ipnT0 x fr) μ T
      (fun _ μ' => Seg μ' x.c (incProdList x) ∧ KeptBut μ μ' fr x.c x.lenZ) := by
  have hP := ipnProcs_prog pl R
  have hP0 : (ipProg pl ++ R)[0]? = some (ipTopBody pl.ents) := by simp [ipProg]
  have hP9 : (ipProg pl ++ R)[9]? = some ppPowBody := by simp [ipProg]
  have hP11 : (ipProg pl ++ R)[11]? = some ipZeroBody := by simp [ipProg]
  obtain ⟨-, -, -, h2, h3, h4, h5, h6⟩ := ipnDD_ge x
  have hleD : ∀ n : ℕ, n ≤ ipnDD x → (n : ℤ) ≤ lim.word :=
    fun n hn => le_trans (Nat.cast_le.2 hn) hWdd
  have h0W : (0 : ℤ) ≤ lim.word := hleD 0 (Nat.zero_le _)
  have hT50 : 50 ≤ T := by
    rcases Nat.eq_zero_or_pos x.t with ht0 | ht1
    · have := hTt0 ht0; omega
    · by_cases hp : x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU = 0
      · have := hTzero ht1 hp; omega
      · by_cases hex : ∃ j, ∃ hj : j < pl.ents.length, pl.ents[j].d = x.d ∧ pl.ents[j].Φ = x.Φ
        · obtain ⟨j, hj, hd', hΦ'⟩ := hex
          have := hTent ht1 hp j hj hd' hΦ'; omega
        · have hno : ∀ e ∈ pl.ents, ¬ (e.d = x.d ∧ e.Φ = x.Φ) := fun e he ⟨hd', hΦ'⟩ => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
            exact hex ⟨j, hj, hd', hΦ'⟩
          have := hToff ht1 hp hno; omega
  refine Meets.of_body hP0 ?_
  unfold ipTopBody
  have hfr0 : frame (ipnT0 x fr) = frame (ipnT0 x fr ++ List.replicate 13 0) :=
    (frame_append_zeros (ipnT0 x fr) 13).symm
  rw [hfr0]
  -- set 14 (v 0 *' v 1 *' v 2 *' v 3 *' v 4 *' v 5)
  set p14 : ℕ := x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU with hp14
  refine Ends.setToThen (p14 : ℤ) ?_ ?_ (by simp [Expr.cost]; omega)
  · rw [show (14 : ℕ) = 14 + 0 from rfl, ipn_T0_set]
    dsimp only [List.replicate, setLocal]
    have hite : Ends lim (ipProg pl ++ R) d
        (.ite (k 0 <' v 6) (.ite (v 14 =' k 0) ipZeroBranch (ipNormBranch pl.ents)) ipT0Branch)
        ⟨frame (ipnT0 x fr ++ [(p14 : ℤ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), μ⟩
        (T - 25) (IpnTopQ x μ fr) := by
      refine Ends.ite (T - 35) (by simp [Cond.Safe, Expr.Safe, abs_zero]; exact h0W)
        (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost]; omega)
      · have ht1 : 1 ≤ x.t := by
          simp [Cond.Holds, Expr.val, frame, ipnT0] at hc; omega
        refine Ends.ite (T - 45) (by simp [Cond.Safe, Expr.Safe, abs_zero]; exact h0W)
          (fun hc0 => ?_) (fun hc0 => ?_) (by simp [Cond.cost, Expr.cost]; omega)
        · have hp0 : p14 = 0 := by
            simp [Cond.Holds, Expr.val, frame, ipnT0] at hc0; exact_mod_cast hc0
          rw [show (p14 : ℤ) = 0 by rw [hp0]; rfl]
          exact (ipn_zeroBranch x fr hpre ht1 hp0 hP9 hP11 hWzero hsw hsp_fr (by omega)).mono
            (by have := hTzero ht1 hp0; omega) (fun _ h => h)
        · have hpne : p14 ≠ 0 := fun h => hc0 (by simp [Cond.Holds, Expr.val, frame, ipnT0, h])
          exact ipn_normBranch pl x fr _ hpre ht1 hpne hval hnorm hWsel
            (hWent ht1 hpne) (hWoff ht1 hpne) hsw
            hsp_fr (hsp_ent ht1 hpne) (hsp_off ht1 hpne) hd
            (fun j hj hd' hΦ' => by have := hTent ht1 hpne j hj hd' hΦ'; omega)
            (fun h => by have := hToff ht1 hpne h; omega)
      · have ht0 : x.t = 0 := by
          simp [Cond.Holds, Expr.val, frame, ipnT0] at hc; omega
        exact (ipn_t0Branch pl.conv x fr (p14 : ℤ) hpre ht0 hP hWt0 hsw hsp_t0 hd).mono
          (by have := hTt0 ht0; omega) (fun _ h => h)
    refine Ends.seq (T - 25) 10 (hite.mono le_rfl ?_) (by simp [Expr.cost]; omega)
    rintro σ ⟨l, μ', rfl, hseg, hkept⟩
    refine Ends.set (by simp [Expr.Safe, h0W])
      (by simp [Expr.cost]) ⟨hseg, hkept⟩
  · refine ⟨?_, ?_⟩
    · simp [Expr.Safe, Expr.val, Op.eval, frame, ipnT0]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact_mod_cast hleD _ h2
      · exact_mod_cast hleD _ h3
      · exact_mod_cast hleD _ h4
      · exact_mod_cast hleD _ h5
      · exact_mod_cast hleD _ h6
    · simp [Expr.val, Op.eval, frame, ipnT0, hp14]

end Modular
end APSPResearch

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# IP-N: time bounds for all four branches of `ipTopBody`

Every branch of `ipTopBody` runs within `ipTime pl (ipnK pl) (incProdTask.pars x)`.
-/

namespace APSPResearch
namespace Modular

open Light Finset

/-! ## Parameter extraction and `ipCost` lower bounds -/

theorem ipn_ipUsOf_incUsPars : ∀ us : List (ℕ × ℕ × ℕ), ipUsOf (incUsPars us) = us
  | [] => rfl
  | (a, b, c) :: us => by
    simp only [incUsPars, List.flatMap_cons, List.cons_append, List.nil_append, ipUsOf]
    exact congrArg ((a, b, c) :: ·) (ipn_ipUsOf_incUsPars us)

theorem ipn_pars_eq (x : IncProdInst) :
    ipDimsOf (incProdTask.pars x) = x.d ∧
    ipUsOf ((incProdTask.pars x).drop 10) = x.us ∧
    (incProdTask.pars x).getD 6 0 = x.t ∧
    (incProdTask.pars x).getD 7 0 = x.L ∧
    (incProdTask.pars x).getD 8 0 = x.Bd ∧
    (incProdTask.pars x).getD 9 0 = incSize x.d x.t x.L := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
  exact ipn_ipUsOf_incUsPars x.us

theorem ipn_incSize_eq (d : ShareDims) (t L : ℕ) :
    incSize d t L =
      d.ACU * d.ABU * d.CU + ipXs d ^ t * L + ipYs d ^ t * L + ipZs d ^ t * (2 * L - 1) := by
  simp only [incSize, ipXs, ipYs, ipZs, mul_pow]

theorem ipn_pre_ipAdm {x : IncProdInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr) :
    ipAdm x.us x.d x.Φ :=
  ⟨hpre.lenΦ, hpre.binΦ, hpre.split⟩

theorem ipn_foldr_max_ge {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

theorem ipn_ipCost_ge_ent {pl : IpPlan} {x : IncProdInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) {e : IpEnt} (he : e ∈ pl.ents) (hd : e.d = x.d) (hΦ : e.Φ = x.Φ) (t : ℕ) :
    e.cost t ≤ ipCost pl x.d x.us t := by
  open Classical in
  unfold ipCost
  refine le_trans ?_ (le_max_right _ _)
  apply ipn_foldr_max_ge
  rw [List.mem_map]
  refine ⟨e, List.mem_filter.2 ⟨he, ?_⟩, rfl⟩
  simp [hd, hΦ, ipn_pre_ipAdm hpre]

theorem ipn_ipCost_ge_triv {pl : IpPlan} {x : IncProdInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hno : ∀ e ∈ pl.ents, ¬ (e.d = x.d ∧ e.Φ = x.Φ)) (t : ℕ) :
    ipTriv x.d ^ t ≤ ipCost pl x.d x.us t := by
  open Classical in
  unfold ipCost
  refine le_trans ?_ (le_max_left _ _)
  rw [if_neg]
  intro h
  obtain ⟨e, he, hd, hΦ⟩ := h x.Φ (ipn_pre_ipAdm hpre)
  exact hno e he ⟨hd, hΦ⟩

theorem ipn_ent_cost_ge_Z {e : IpEnt} (hok : e.Ok) (t : ℕ) : ipZs e.d ^ t ≤ e.cost t := by
  have hs : 1 ≤ e.s := hok.1
  have h1 : ipZs e.d ^ e.s ≤ e.size := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h2 : ipZs e.d ≤ ipTriv e.d := by
    unfold ipTriv
    have hm : ipZs e.d ≤ max (ipXs e.d * ipYs e.d) (ipZs e.d) := le_max_right _ _
    exact le_trans hm (Nat.le_self_pow (by decide) _)
  unfold IpEnt.cost
  calc ipZs e.d ^ t = ipZs e.d ^ (e.s * (t / e.s) + t % e.s) := by rw [Nat.div_add_mod]
    _ = (ipZs e.d ^ e.s) ^ (t / e.s) * ipZs e.d ^ (t % e.s) := by rw [pow_add, pow_mul]
    _ ≤ e.size ^ (t / e.s) * ipTriv e.d ^ (t % e.s) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)

private theorem ipn_mul_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := Nat.mul_pos ha hb

theorem ipn_ent_cost_ge_X {e : IpEnt} (hok : e.Ok) (hpos : IpnPos e.d) (t : ℕ) :
    ipXs e.d ^ t ≤ e.cost t ∧ ipYs e.d ^ t ≤ e.cost t ∧ ipZs e.d ^ t ≤ e.cost t := by
  have hY1 : 1 ≤ ipYs e.d := by rcases hpos with ⟨h1, h2, _, _, h5, _⟩; exact ipn_mul_pos (ipn_mul_pos h1 h2) h5
  have hX1 : 1 ≤ ipXs e.d := by rcases hpos with ⟨_, h2, h3, h4, h5, _⟩; exact ipn_mul_pos (ipn_mul_pos (ipn_mul_pos h2 h3) h4) h5
  have hXsz : ipXs e.d ^ e.s ≤ e.size := le_trans (le_max_left _ _) (le_max_right _ _)
  have hYsz : ipYs e.d ^ e.s ≤ e.size :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hXtr : ipXs e.d ≤ ipTriv e.d := by
    unfold ipTriv
    have : ipXs e.d ≤ ipXs e.d * ipYs e.d := Nat.le_mul_of_pos_right _ hY1
    exact le_trans (le_trans this (le_max_left _ _)) (Nat.le_self_pow (by decide) _)
  have hYtr : ipYs e.d ≤ ipTriv e.d := by
    unfold ipTriv
    have : ipYs e.d ≤ ipXs e.d * ipYs e.d := Nat.le_mul_of_pos_left _ hX1
    exact le_trans (le_trans this (le_max_left _ _)) (Nat.le_self_pow (by decide) _)
  refine ⟨?_, ?_, ipn_ent_cost_ge_Z hok t⟩
  · unfold IpEnt.cost
    calc ipXs e.d ^ t = ipXs e.d ^ (e.s * (t / e.s) + t % e.s) := by rw [Nat.div_add_mod]
      _ = (ipXs e.d ^ e.s) ^ (t / e.s) * ipXs e.d ^ (t % e.s) := by rw [pow_add, pow_mul]
      _ ≤ e.size ^ (t / e.s) * ipTriv e.d ^ (t % e.s) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hXsz _) (Nat.pow_le_pow_left hXtr _)
  · unfold IpEnt.cost
    calc ipYs e.d ^ t = ipYs e.d ^ (e.s * (t / e.s) + t % e.s) := by rw [Nat.div_add_mod]
      _ = (ipYs e.d ^ e.s) ^ (t / e.s) * ipYs e.d ^ (t % e.s) := by rw [pow_add, pow_mul]
      _ ≤ e.size ^ (t / e.s) * ipTriv e.d ^ (t % e.s) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hYsz _) (Nat.pow_le_pow_left hYtr _)

theorem ipn_ipCost_ge_Z {pl : IpPlan} {x : IncProdInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hval : pl.Valid) (t : ℕ) :
    ipZs x.d ^ t ≤ ipCost pl x.d x.us t := by
  by_cases hex : ∃ e ∈ pl.ents, e.d = x.d ∧ e.Φ = x.Φ
  · obtain ⟨e, he, hd, hΦ⟩ := hex
    calc ipZs x.d ^ t = ipZs e.d ^ t := by rw [hd]
      _ ≤ e.cost t := ipn_ent_cost_ge_Z (hval e he) t
      _ ≤ ipCost pl x.d x.us t := ipn_ipCost_ge_ent hpre he hd hΦ t
  · push_neg at hex
    have hZ : ipZs x.d ≤ ipTriv x.d := by
      unfold ipTriv
      exact le_trans (le_max_right _ _) (Nat.le_self_pow (by decide) _)
    exact le_trans (Nat.pow_le_pow_left hZ t) (ipn_ipCost_ge_triv hpre (fun e he ⟨hd, hΦ⟩ => hex e he hd hΦ) t)

theorem ipn_ipCost_pos_t0 {pl : IpPlan} {x : IncProdInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) : 1 ≤ ipCost pl x.d x.us 0 := by
  by_cases hex : ∃ e ∈ pl.ents, e.d = x.d ∧ e.Φ = x.Φ
  · obtain ⟨e, he, hd, hΦ⟩ := hex
    have := ipn_ipCost_ge_ent hpre he hd hΦ 0
    simpa [IpEnt.cost] using this
  · push_neg at hex
    have := ipn_ipCost_ge_triv hpre (fun e he ⟨hd, hΦ⟩ => hex e he hd hΦ) 0
    simpa using this

theorem ipn_pos_legs {d : ShareDims} (h : IpnPos d) :
    1 ≤ ipXs d ∧ 1 ≤ ipYs d ∧ 1 ≤ ipZs d ∧ 1 ≤ ipTriv d := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  have hX : 1 ≤ ipXs d := ipn_mul_pos (ipn_mul_pos (ipn_mul_pos h2 h3) h4) h5
  have hY : 1 ≤ ipYs d := ipn_mul_pos (ipn_mul_pos h1 h2) h5
  have hZ : 1 ≤ ipZs d := ipn_mul_pos (ipn_mul_pos (ipn_mul_pos h1 h3) h4) h6
  have hT : 1 ≤ ipTriv d := by unfold ipTriv; exact Nat.one_le_pow _ _ (le_trans hZ (le_max_right _ _))
  exact ⟨hX, hY, hZ, hT⟩

theorem ipn_ipCost_pos {pl : IpPlan} {x : IncProdInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hval : pl.Valid) (hpos : IpnPos x.d) (t : ℕ) :
    1 ≤ ipCost pl x.d x.us t := by
  have hZ := (ipn_pos_legs hpos).2.2.1
  exact le_trans (Nat.one_le_pow _ _ hZ) (ipn_ipCost_ge_Z hpre hval t)

/-! ## Logarithmic bounds -/

theorem ipn_log_pos (x : IncProdInst) : 1 ≤ ipLog (incProdTask.pars x) := by
  unfold ipLog; omega

theorem ipn_teff_le_log {x : IncProdInst} (hpos : IpnPos x.d) (hL : 1 ≤ x.L) :
    ipTeff x.d x.t ≤ ipLog (incProdTask.pars x) := by
  unfold ipTeff
  split_ifs with h1
  · have := ipn_log_pos x; omega
  · have h2 : 2 ≤ ipXs x.d ∨ 2 ≤ ipYs x.d ∨ 2 ≤ ipZs x.d := by
      rcases hpos with ⟨a, b, c, d1, e, f⟩
      by_contra hlt
      push_neg at hlt
      rcases hlt with ⟨hX, hY, hZ⟩
      unfold ipXs at hX; unfold ipYs at hY; unfold ipZs at hZ
      have ha : x.d.BC ≤ 1 := by
        have := ipn_mul_pos b e
        have : x.d.BC * (x.d.AB * x.d.ABU) = x.d.BC * x.d.AB * x.d.ABU := by ring
        nlinarith
      have hb : x.d.AB ≤ 1 := by
        have := ipn_mul_pos a e
        have : x.d.AB * (x.d.BC * x.d.ABU) = x.d.BC * x.d.AB * x.d.ABU := by ring
        nlinarith
      have hc : x.d.AC ≤ 1 := by
        have := ipn_mul_pos (ipn_mul_pos b d1) e
        have : x.d.AC * (x.d.AB * x.d.ACU * x.d.ABU) = x.d.AB * x.d.AC * x.d.ACU * x.d.ABU := by ring
        nlinarith
      have hd1 : x.d.ACU ≤ 1 := by
        have := ipn_mul_pos (ipn_mul_pos b c) e
        have : x.d.ACU * (x.d.AB * x.d.AC * x.d.ABU) = x.d.AB * x.d.AC * x.d.ACU * x.d.ABU := by ring
        nlinarith
      have he : x.d.ABU ≤ 1 := by
        have := ipn_mul_pos a b
        nlinarith
      have hf : x.d.CU ≤ 1 := by
        have := ipn_mul_pos (ipn_mul_pos a c) d1
        nlinarith
      exact h1 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hpow : 2 ^ x.t ≤ incSize x.d x.t x.L := by
      rw [ipn_incSize_eq]
      rcases h2 with h2 | h2 | h2
      · have : 2 ^ x.t ≤ ipXs x.d ^ x.t := Nat.pow_le_pow_left h2 _
        have : ipXs x.d ^ x.t ≤ ipXs x.d ^ x.t * x.L := Nat.le_mul_of_pos_right _ hL
        omega
      · have : 2 ^ x.t ≤ ipYs x.d ^ x.t := Nat.pow_le_pow_left h2 _
        have : ipYs x.d ^ x.t ≤ ipYs x.d ^ x.t * x.L := Nat.le_mul_of_pos_right _ hL
        omega
      · have : 2 ^ x.t ≤ ipZs x.d ^ x.t := Nat.pow_le_pow_left h2 _
        have : ipZs x.d ^ x.t ≤ ipZs x.d ^ x.t * (2 * x.L - 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
    have hlog : x.t ≤ Nat.log 2 (incSize x.d x.t x.L + x.Bd + 2) :=
      Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hp9 : (incProdTask.pars x).getD 9 0 = incSize x.d x.t x.L := rfl
    have hp8 : (incProdTask.pars x).getD 8 0 = x.Bd := rfl
    unfold ipLog; rw [hp9, hp8]; omega

theorem ipn_clog_le_log {x : IncProdInst} {c : PpConv} (hpos : IpnPos x.d) (hL : 1 ≤ x.L) :
    Nat.clog c.b x.L ≤ ipLog (incProdTask.pars x) := by
  have hX := (ipn_pos_legs hpos).1
  have hLsz : x.L ≤ incSize x.d x.t x.L := by
    rw [ipn_incSize_eq]
    have : 1 ≤ ipXs x.d ^ x.t := Nat.one_le_pow _ _ hX
    have : x.L ≤ ipXs x.d ^ x.t * x.L := Nat.le_mul_of_pos_left _ this
    omega
  have hp9 : (incProdTask.pars x).getD 9 0 = incSize x.d x.t x.L := rfl
  have hp8 : (incProdTask.pars x).getD 8 0 = x.Bd := rfl
  unfold ipLog; rw [hp9, hp8]
  have hlt : x.L < 2 ^ (Nat.log 2 (incSize x.d x.t x.L + x.Bd + 2) + 1) :=
    lt_of_le_of_lt (by omega) (Nat.lt_pow_succ_log_self (by norm_num) _)
  exact pqt_clog_lam c.two_le hlt

theorem ipn_clog_le_log_t0 {x : IncProdInst} {c : PpConv} (ht : x.t = 0) (hL : 1 ≤ x.L) :
    Nat.clog c.b x.L ≤ ipLog (incProdTask.pars x) := by
  have hLsz : x.L ≤ incSize x.d x.t x.L := by
    rw [ipn_incSize_eq, ht, pow_zero, one_mul]; omega
  have hp9 : (incProdTask.pars x).getD 9 0 = incSize x.d x.t x.L := rfl
  have hp8 : (incProdTask.pars x).getD 8 0 = x.Bd := rfl
  unfold ipLog; rw [hp9, hp8]
  have hlt : x.L < 2 ^ (Nat.log 2 (incSize x.d x.t x.L + x.Bd + 2) + 1) :=
    lt_of_le_of_lt (by omega) (Nat.lt_pow_succ_log_self (by norm_num) _)
  exact pqt_clog_lam c.two_le hlt

theorem ipn_L_le_Fm (c : PpConv) (L : ℕ) : L ≤ (2 * c.b - 1) ^ Nat.clog c.b L := by
  have hb := c.two_le
  have h1 : L ≤ c.b ^ Nat.clog c.b L := Nat.le_pow_clog (by omega) L
  exact h1.trans (Nat.pow_le_pow_left (by omega) _)

theorem ipn_bm_le_Fm (c : PpConv) (L : ℕ) : c.b ^ Nat.clog c.b L ≤ (2 * c.b - 1) ^ Nat.clog c.b L := by
  have hb := c.two_le
  exact Nat.pow_le_pow_left (by omega) _

theorem ipn_Fm_pos (c : PpConv) (L : ℕ) : 1 ≤ (2 * c.b - 1) ^ Nat.clog c.b L := by
  have hb := c.two_le
  exact Nat.one_le_pow _ _ (by omega)

/-! ## Generic Kronecker and table bounds -/

theorem ipn_kronTime_le (As : List PpMat) (K S : ℕ)
    (hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X)
    (hS : ∀ j ≤ As.length, ppStageSize As j ≤ S)
    (hSX : ∀ j (hj : j < As.length), ppStageSize As (j + 1) * (As.getD j ⟨0, 0, []⟩).X ≤ K * S) :
    ppKronTime As ≤ As.length * (40 * (K * S) + 100 * S + 160) + 20 * S + 100 := by
  unfold ppKronTime
  have hsum : (∑ j ∈ Finset.range As.length,
      (ppModeTime (ppRs (As.take j)) (As.getD j ⟨0, 0, []⟩).X (ppXs (As.drop (j + 1)))
        (As.getD j ⟨0, 0, []⟩).R + 100)) ≤ As.length * (40 * (K * S) + 100 * S + 120) := by
    have := Finset.sum_le_card_nsmul (Finset.range As.length) (fun j =>
      ppModeTime (ppRs (As.take j)) (As.getD j ⟨0, 0, []⟩).X (ppXs (As.drop (j + 1)))
        (As.getD j ⟨0, 0, []⟩).R + 100) (40 * (K * S) + 100 * S + 120) (fun j hj => by
      have hj := Finset.mem_range.1 hj
      obtain ⟨-, h2⟩ := pqt_stage_split As j hj
      have hm : As.getD j ⟨0, 0, []⟩ ∈ As := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      obtain ⟨hR, -⟩ := hpos _ hm
      have hQ : 1 ≤ ppXs (As.drop (j + 1)) := by
        unfold ppXs
        exact Nat.one_le_iff_ne_zero.2 (List.prod_ne_zero (by
          intro h0
          obtain ⟨A, hA, hA0⟩ := List.mem_map.1 h0
          have := (hpos A (List.mem_of_mem_drop hA)).2
          omega))
      set P := ppRs (As.take j)
      set X := (As.getD j ⟨0, 0, []⟩).X
      set Q := ppXs (As.drop (j + 1))
      set R := (As.getD j ⟨0, 0, []⟩).R
      have h1 : P * R * Q ≤ S := h2.le.trans (hS _ (by omega))
      have h1X : P * R * Q * X ≤ K * S := by rw [h2]; exact hSX j hj
      unfold ppModeTime
      have e : P * (R * (Q * (40 * X + 60) + 20) + 20) + 20 =
          40 * (P * R * Q * X) + 60 * (P * R * Q) + 20 * (P * R) + 20 * P + 20 := by ring
      have a2 : P * R ≤ P * R * Q := Nat.le_mul_of_pos_right _ hQ
      have a3 : P ≤ P * R := Nat.le_mul_of_pos_right _ hR
      omega)
    simpa [smul_eq_mul] using this
  have hRs : ppRs As ≤ S := by
    have := hS As.length le_rfl
    simpa [ppStageSize, ppXs] using this
  have : As.length * (40 * (K * S) + 100 * S + 120) + 40 * As.length =
      As.length * (40 * (K * S) + 100 * S + 160) := by ring
  omega

/-! ## Core stage, beta, and `T3`/`T3b`/`T4` bounds -/

theorem ipn_N6_mul_le_triv {d : ShareDims} (h : IpnPos d) :
    ipXs d * (ipXs d * ipYs d) ≤ ipTriv d ∧
    ipYs d * ipYs d ≤ ipTriv d ∧
    ipZs d * (ipXs d * ipYs d) ≤ ipTriv d ∧
    d.CU * d.CU ≤ ipTriv d ∧
    d.ABU * ipN6 d ≤ ipTriv d ∧
    d.ACU * ipN6 d ≤ ipTriv d ∧
    d.AC * ipN6 d ≤ ipTriv d ∧
    d.AB * ipN6 d ≤ ipTriv d ∧
    d.BC * ipN6 d ≤ ipTriv d ∧
    ipN6 d ≤ ipTriv d := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  set RG := ipXs d * ipYs d
  set Mx := max RG (ipZs d)
  have hT : ipTriv d = Mx ^ 2 := rfl
  have hRG : RG ≤ Mx := le_max_left _ _
  have hZ : ipZs d ≤ Mx := le_max_right _ _
  have hRGZ : RG * ipZs d ≤ ipTriv d := by
    rw [hT, sq]; exact Nat.mul_le_mul hRG hZ
  have hRG2 : RG * RG ≤ ipTriv d := by
    rw [hT, sq]; exact Nat.mul_le_mul hRG hRG
  have hZ2 : ipZs d * ipZs d ≤ ipTriv d := by
    rw [hT, sq]; exact Nat.mul_le_mul hZ hZ
  have hX1 : 1 ≤ ipXs d := (ipn_pos_legs ⟨h1, h2, h3, h4, h5, h6⟩).1
  have hY1 : 1 ≤ ipYs d := (ipn_pos_legs ⟨h1, h2, h3, h4, h5, h6⟩).2.1
  have hZ1 : 1 ≤ ipZs d := (ipn_pos_legs ⟨h1, h2, h3, h4, h5, h6⟩).2.2.1
  have hRGZ_eq : RG * ipZs d =
      (d.BC * d.BC) * (d.AB * d.AB) * (d.AC * d.AC) * (d.ACU * d.ACU) * (d.ABU * d.ABU) * d.CU := by
    change (ipXs d * ipYs d) * ipZs d = _
    unfold ipXs ipYs ipZs; ring
  have hle_RGZ : ∀ a b c e f g : ℕ,
      a ≤ d.BC * d.BC → b ≤ d.AB * d.AB → c ≤ d.AC * d.AC →
      e ≤ d.ACU * d.ACU → f ≤ d.ABU * d.ABU → g ≤ d.CU →
      a * b * c * e * f * g ≤ RG * ipZs d := fun a b c e f g ha hb hc he hf hg => by
    rw [hRGZ_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) he) hf) hg
  refine ⟨?_, ?_, by rw [mul_comm]; exact hRGZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc ipXs d * (ipXs d * ipYs d)
        ≤ (ipXs d * ipYs d) * (ipXs d * ipYs d) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hY1)
      _ ≤ ipTriv d := hRG2
  · exact le_trans (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hX1) (Nat.le_mul_of_pos_left _ hX1)) hRG2
  · have hcu : d.CU ≤ ipZs d := by
      unfold ipZs; calc d.CU = 1 * d.CU := by ring
        _ ≤ d.BC * d.AC * d.ACU * d.CU := Nat.mul_le_mul_right _ (ipn_mul_pos (ipn_mul_pos h1 h3) h4)
    exact le_trans (Nat.mul_le_mul hcu hcu) hZ2
  · calc d.ABU * ipN6 d = d.BC * d.AB * d.AC * d.ACU * (d.ABU * d.ABU) * d.CU := by unfold ipN6; ring
      _ ≤ RG * ipZs d := hle_RGZ _ _ _ _ _ _ (Nat.le_mul_of_pos_right _ h1)
          (Nat.le_mul_of_pos_right _ h2) (Nat.le_mul_of_pos_right _ h3)
          (Nat.le_mul_of_pos_right _ h4) le_rfl le_rfl
      _ ≤ ipTriv d := hRGZ
  · calc d.ACU * ipN6 d = d.BC * d.AB * d.AC * (d.ACU * d.ACU) * d.ABU * d.CU := by unfold ipN6; ring
      _ ≤ RG * ipZs d := hle_RGZ _ _ _ _ _ _ (Nat.le_mul_of_pos_right _ h1)
          (Nat.le_mul_of_pos_right _ h2) (Nat.le_mul_of_pos_right _ h3)
          le_rfl (Nat.le_mul_of_pos_right _ h5) le_rfl
      _ ≤ ipTriv d := hRGZ
  · calc d.AC * ipN6 d = d.BC * d.AB * (d.AC * d.AC) * d.ACU * d.ABU * d.CU := by unfold ipN6; ring
      _ ≤ RG * ipZs d := hle_RGZ _ _ _ _ _ _ (Nat.le_mul_of_pos_right _ h1)
          (Nat.le_mul_of_pos_right _ h2) le_rfl
          (Nat.le_mul_of_pos_right _ h4) (Nat.le_mul_of_pos_right _ h5) le_rfl
      _ ≤ ipTriv d := hRGZ
  · calc d.AB * ipN6 d = d.BC * (d.AB * d.AB) * d.AC * d.ACU * d.ABU * d.CU := by unfold ipN6; ring
      _ ≤ RG * ipZs d := hle_RGZ _ _ _ _ _ _ (Nat.le_mul_of_pos_right _ h1)
          le_rfl (Nat.le_mul_of_pos_right _ h3)
          (Nat.le_mul_of_pos_right _ h4) (Nat.le_mul_of_pos_right _ h5) le_rfl
      _ ≤ ipTriv d := hRGZ
  · calc d.BC * ipN6 d = (d.BC * d.BC) * d.AB * d.AC * d.ACU * d.ABU * d.CU := by unfold ipN6; ring
      _ ≤ RG * ipZs d := hle_RGZ _ _ _ _ _ _ le_rfl
          (Nat.le_mul_of_pos_right _ h2) (Nat.le_mul_of_pos_right _ h3)
          (Nat.le_mul_of_pos_right _ h4) (Nat.le_mul_of_pos_right _ h5) le_rfl
      _ ≤ ipTriv d := hRGZ
  · calc ipN6 d = d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU := rfl
      _ ≤ RG * ipZs d := hle_RGZ _ _ _ _ _ _ (Nat.le_mul_of_pos_right _ h1)
          (Nat.le_mul_of_pos_right _ h2) (Nat.le_mul_of_pos_right _ h3)
          (Nat.le_mul_of_pos_right _ h4) (Nat.le_mul_of_pos_right _ h5) le_rfl
      _ ≤ ipTriv d := hRGZ

/-- Bound `ipTabTime` of the four block-1 address tables `AU, AV, AW, PW` by `3000 * ipTriv d + 3200`. -/
theorem ipn_tabTime_block1 {d : ShareDims} (h : IpnPos d) :
    ipTabTime (ipVsAU d) + ipTabTime (ipVsAV d) + ipTabTime (ipVsAW d) + ipTabTime (ipVsPW d) ≤
      4000 * ipTriv d + 3200 := by
  obtain ⟨hXRG, hY2, hZRG, hCU2, hABU, hACU, hAC, hAB, hBC, hN6⟩ := ipn_N6_mul_le_triv h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hRG : ipXs d * ipYs d ≤ ipTriv d :=
    le_trans (le_max_left _ _) (Nat.le_self_pow (by decide) _)
  have hY : ipYs d ≤ ipTriv d := le_trans (Nat.le_mul_of_pos_left _ (ipn_pos_legs ⟨h1, h2, h3, h4, h5, h6⟩).1) hRG
  have hCU : d.CU ≤ ipTriv d := le_trans (Nat.le_mul_of_pos_right _ h6) hCU2
  have hprod : ∀ a b : ℕ, a * b ≤ ipN6 d → ∀ c : ℕ, c * ipN6 d ≤ ipTriv d →
      (c + 1) * (a * b) ≤ 2 * ipTriv d := fun a b hab c hc => by
    have h1' : c * (a * b) ≤ ipTriv d := le_trans (Nat.mul_le_mul_left c hab) hc
    have h2' : a * b ≤ ipTriv d := le_trans hab hN6
    calc (c + 1) * (a * b) = c * (a * b) + a * b := by ring
      _ ≤ ipTriv d + ipTriv d := Nat.add_le_add h1' h2'
      _ = 2 * ipTriv d := by ring
  have p1 : d.CU * d.ABU ≤ ipN6 d := by
    unfold ipN6
    calc d.CU * d.ABU = 1 * d.ABU * d.CU := by ring
      _ ≤ (d.BC * d.AB * d.AC * d.ACU) * d.ABU * d.CU :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ipn_mul_pos (ipn_mul_pos (ipn_mul_pos h1 h2) h3) h4))
  have p2 : d.CU * d.ABU * d.ACU ≤ ipN6 d := by
    unfold ipN6
    calc d.CU * d.ABU * d.ACU = 1 * d.ACU * d.ABU * d.CU := by ring
      _ ≤ (d.BC * d.AB * d.AC) * d.ACU * d.ABU * d.CU :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ipn_mul_pos (ipn_mul_pos h1 h2) h3)))
  have p3 : d.CU * d.ABU * d.ACU * d.AC ≤ ipN6 d := by
    unfold ipN6
    calc d.CU * d.ABU * d.ACU * d.AC = 1 * d.AC * d.ACU * d.ABU * d.CU := by ring
      _ ≤ (d.BC * d.AB) * d.AC * d.ACU * d.ABU * d.CU :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (ipn_mul_pos h1 h2))))
  have p4 : d.CU * d.ABU * d.ACU * d.AC * d.AB ≤ ipN6 d := by
    unfold ipN6
    calc d.CU * d.ABU * d.ACU * d.AC * d.AB = 1 * d.AB * d.AC * d.ACU * d.ABU * d.CU := by ring
      _ ≤ d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1))))
  have p5 : d.CU * d.ABU * d.ACU * d.AC * d.AB * d.BC ≤ ipN6 d := by
    unfold ipN6; exact le_of_eq (by ring)
  have h120 : ∀ u v : ℕ, 60 * (1 + 1) * (u + 1) * v = 120 * ((u + 1) * v) := fun u v => by ring
  have eAU : ipTabTime (ipVsAU d) ≤ 480 * ipTriv d + 500 := by
    simp only [ipTabTime, ipVsAU, ipExtCallsTime, ipExtTime, pow_one, one_mul, h120]
    have a1 : (ipYs d + 1) * ipYs d ≤ 2 * ipTriv d := by nlinarith
    have a2 : (ipXs d + 1) * (ipYs d * ipXs d) ≤ 2 * ipTriv d := by
      have : ipXs d * (ipYs d * ipXs d) = ipXs d * (ipXs d * ipYs d) := by ring
      have : ipYs d * ipXs d = ipXs d * ipYs d := by ring
      nlinarith
    omega
  have eAV : ipTabTime (ipVsAV d) ≤ 480 * ipTriv d + 500 := by
    simp only [ipTabTime, ipVsAV, ipExtCallsTime, ipExtTime, pow_one, one_mul, h120]
    have a1 : (ipYs d + 1) * ipYs d ≤ 2 * ipTriv d := by nlinarith
    have a2 : (ipXs d + 1) * (ipYs d * ipXs d) ≤ 2 * ipTriv d := by
      have : ipXs d * (ipYs d * ipXs d) = ipXs d * (ipXs d * ipYs d) := by ring
      have : ipYs d * ipXs d = ipXs d * ipYs d := by ring
      nlinarith
    omega
  have a0 : (d.CU + 1) * d.CU ≤ 2 * ipTriv d := by nlinarith
  have a1 := hprod d.CU d.ABU p1 d.ABU hABU
  have a2 := hprod (d.CU * d.ABU) d.ACU p2 d.ACU hACU
  have a3 := hprod (d.CU * d.ABU * d.ACU) d.AC p3 d.AC hAC
  have a4 := hprod (d.CU * d.ABU * d.ACU * d.AC) d.AB p4 d.AB hAB
  have a5 := hprod (d.CU * d.ABU * d.ACU * d.AC * d.AB) d.BC p5 d.BC hBC
  have eAW : ipTabTime (ipVsAW d) ≤ 1440 * ipTriv d + 1100 := by
    simp only [ipTabTime, ipVsAW, ipExtCallsTime, ipExtTime, pow_one, one_mul, h120]
    clear * - a0 a1 a2 a3 a4 a5; linarith
  have ePW : ipTabTime (ipVsPW d) ≤ 1440 * ipTriv d + 1100 := by
    simp only [ipTabTime, ipVsPW, ipExtCallsTime, ipExtTime, pow_one, one_mul, h120]
    clear * - a0 a1 a2 a3 a4 a5; linarith
  omega

/-- Bound `ipTabTime` of `TX, TY, TZ` in terms of `t` and `S`. -/
theorem ipn_tabTime_pos {d : ShareDims} (h : IpnPos d) (t S : ℕ)
    (hX : (ipXs d + 1) * ipXs d ^ t ≤ S)
    (hY : (ipYs d + 1) * ipYs d ^ t ≤ S)
    (hZ : (ipZs d + 1) * ipZs d ^ t ≤ S) :
    ipTabTime (ipVsTX d t) + ipTabTime (ipVsTY d t) + ipTabTime (ipVsTZ d t) ≤
      660 * ((t + 1) * S) + 2000 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  have hst : ∀ a b D : ℕ, a ≤ D → b ≤ D ^ t → (a + 1) * b ≤ (D + 1) * D ^ t := fun a b D ha hb =>
    Nat.mul_le_mul (by omega) hb
  have hx1 : d.ABU ≤ ipXs d := by
    unfold ipXs; calc d.ABU = 1 * d.ABU := by ring
      _ ≤ (d.AB * d.AC * d.ACU) * d.ABU := Nat.mul_le_mul_right _ (ipn_mul_pos (ipn_mul_pos h2 h3) h4)
  have hx2 : d.ACU ≤ ipXs d := by
    unfold ipXs; calc d.ACU = 1 * d.ACU * 1 := by ring
      _ ≤ (d.AB * d.AC) * d.ACU * d.ABU :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (ipn_mul_pos h2 h3)) h5
  have hx3 : d.AC ≤ ipXs d := by
    unfold ipXs; calc d.AC = 1 * d.AC * 1 := by ring
      _ ≤ d.AB * d.AC * (d.ACU * d.ABU) := Nat.mul_le_mul (Nat.mul_le_mul_right d.AC h2) (ipn_mul_pos h4 h5)
      _ = d.AB * d.AC * d.ACU * d.ABU := by ring
  have hx4 : d.AB ≤ ipXs d := by
    unfold ipXs; calc d.AB = d.AB * 1 := by ring
      _ ≤ d.AB * (d.AC * d.ACU * d.ABU) := Nat.mul_le_mul_left d.AB (ipn_mul_pos (ipn_mul_pos h3 h4) h5)
      _ = d.AB * d.AC * d.ACU * d.ABU := by ring
  have hy1 : d.ABU ≤ ipYs d := by
    unfold ipYs; calc d.ABU = 1 * d.ABU := by ring
      _ ≤ (d.BC * d.AB) * d.ABU := Nat.mul_le_mul_right _ (ipn_mul_pos h1 h2)
  have hy2 : d.AB ≤ ipYs d := by
    unfold ipYs; calc d.AB = 1 * d.AB * 1 := by ring
      _ ≤ d.BC * d.AB * d.ABU := Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h5
  have hy3 : d.BC ≤ ipYs d := by
    unfold ipYs; calc d.BC = d.BC * 1 := by ring
      _ ≤ d.BC * (d.AB * d.ABU) := Nat.mul_le_mul_left d.BC (ipn_mul_pos h2 h5)
      _ = d.BC * d.AB * d.ABU := by ring
  have hz1 : d.CU ≤ ipZs d := by
    unfold ipZs; calc d.CU = 1 * d.CU := by ring
      _ ≤ (d.BC * d.AC * d.ACU) * d.CU := Nat.mul_le_mul_right _ (ipn_mul_pos (ipn_mul_pos h1 h3) h4)
  have hz2 : d.ACU ≤ ipZs d := by
    unfold ipZs; calc d.ACU = 1 * d.ACU * 1 := by ring
      _ ≤ (d.BC * d.AC) * d.ACU * d.CU :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (ipn_mul_pos h1 h3)) h6
  have hz3 : d.AC ≤ ipZs d := by
    unfold ipZs; calc d.AC = 1 * d.AC * 1 := by ring
      _ ≤ d.BC * d.AC * (d.ACU * d.CU) := Nat.mul_le_mul (Nat.mul_le_mul_right d.AC h1) (ipn_mul_pos h4 h6)
      _ = d.BC * d.AC * d.ACU * d.CU := by ring
  have hz4 : d.BC ≤ ipZs d := by
    unfold ipZs; calc d.BC = d.BC * 1 := by ring
      _ ≤ d.BC * (d.AC * d.ACU * d.CU) := Nat.mul_le_mul_left d.BC (ipn_mul_pos (ipn_mul_pos h3 h4) h6)
      _ = d.BC * d.AC * d.ACU * d.CU := by ring
  have hTX : ipTabTime (ipVsTX d t) ≤ 240 * ((t + 1) * S) + 720 := by
    simp only [ipTabTime, ipVsTX, ipExtCallsTime, ipExtTime, one_mul]
    have b1 : (d.ABU + 1) * d.ABU ^ t ≤ S :=
      le_trans (hst _ _ (ipXs d) hx1 (Nat.pow_le_pow_left hx1 t)) hX
    have b2 : (d.ACU + 1) * (d.ABU ^ t * d.ACU ^ t) ≤ S := by
      rw [← mul_pow]
      have hle : d.ABU * d.ACU ≤ ipXs d := by
        unfold ipXs; calc d.ABU * d.ACU = 1 * d.ACU * d.ABU := by ring
          _ ≤ (d.AB * d.AC) * d.ACU * d.ABU := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ipn_mul_pos h2 h3))
      exact le_trans (hst _ _ (ipXs d) hx2 (Nat.pow_le_pow_left hle t)) hX
    have b3 : (d.AC + 1) * (d.ABU ^ t * d.ACU ^ t * d.AC ^ t) ≤ S := by
      rw [← mul_pow, ← mul_pow]
      have hle : d.ABU * d.ACU * d.AC ≤ ipXs d := by
        unfold ipXs; calc d.ABU * d.ACU * d.AC = 1 * d.AC * d.ACU * d.ABU := by ring
          _ ≤ d.AB * d.AC * d.ACU * d.ABU :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))
      exact le_trans (hst _ _ (ipXs d) hx3 (Nat.pow_le_pow_left hle t)) hX
    have b4 : (d.AB + 1) * (d.ABU ^ t * d.ACU ^ t * d.AC ^ t * d.AB ^ t) ≤ S := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      have hle : d.ABU * d.ACU * d.AC * d.AB = ipXs d := by unfold ipXs; ring
      rw [hle]; exact le_trans (hst _ _ (ipXs d) hx4 le_rfl) hX
    have m1 := Nat.mul_le_mul_left (60 * (t + 1)) b1
    have m2 := Nat.mul_le_mul_left (60 * (t + 1)) b2
    have m3 := Nat.mul_le_mul_left (60 * (t + 1)) b3
    have m4 := Nat.mul_le_mul_left (60 * (t + 1)) b4
    have hmul : ∀ u v : ℕ, 60 * (t + 1) * (u + 1) * v = 60 * (t + 1) * ((u + 1) * v) := fun u v => by ring
    rw [hmul, hmul, hmul, hmul]
    nlinarith
  have hTY : ipTabTime (ipVsTY d t) ≤ 180 * ((t + 1) * S) + 560 := by
    simp only [ipTabTime, ipVsTY, ipExtCallsTime, ipExtTime, one_mul]
    have b1 : (d.ABU + 1) * d.ABU ^ t ≤ S :=
      le_trans (hst _ _ (ipYs d) hy1 (Nat.pow_le_pow_left hy1 t)) hY
    have b2 : (d.AB + 1) * (d.ABU ^ t * d.AB ^ t) ≤ S := by
      rw [← mul_pow]
      have hle : d.ABU * d.AB ≤ ipYs d := by
        unfold ipYs; calc d.ABU * d.AB = 1 * d.AB * d.ABU := by ring
          _ ≤ d.BC * d.AB * d.ABU := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      exact le_trans (hst _ _ (ipYs d) hy2 (Nat.pow_le_pow_left hle t)) hY
    have b3 : (d.BC + 1) * (d.ABU ^ t * d.AB ^ t * d.BC ^ t) ≤ S := by
      rw [← mul_pow, ← mul_pow]
      have hle : d.ABU * d.AB * d.BC = ipYs d := by unfold ipYs; ring
      rw [hle]; exact le_trans (hst _ _ (ipYs d) hy3 le_rfl) hY
    have m1 := Nat.mul_le_mul_left (60 * (t + 1)) b1
    have m2 := Nat.mul_le_mul_left (60 * (t + 1)) b2
    have m3 := Nat.mul_le_mul_left (60 * (t + 1)) b3
    have hmul : ∀ u v : ℕ, 60 * (t + 1) * (u + 1) * v = 60 * (t + 1) * ((u + 1) * v) := fun u v => by ring
    rw [hmul, hmul, hmul]
    nlinarith
  have hTZ : ipTabTime (ipVsTZ d t) ≤ 240 * ((t + 1) * S) + 720 := by
    simp only [ipTabTime, ipVsTZ, ipExtCallsTime, ipExtTime, one_mul]
    have b1 : (d.CU + 1) * d.CU ^ t ≤ S :=
      le_trans (hst _ _ (ipZs d) hz1 (Nat.pow_le_pow_left hz1 t)) hZ
    have b2 : (d.ACU + 1) * (d.CU ^ t * d.ACU ^ t) ≤ S := by
      rw [← mul_pow]
      have hle : d.CU * d.ACU ≤ ipZs d := by
        unfold ipZs; calc d.CU * d.ACU = 1 * d.ACU * d.CU := by ring
          _ ≤ (d.BC * d.AC) * d.ACU * d.CU := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (ipn_mul_pos h1 h3))
      exact le_trans (hst _ _ (ipZs d) hz2 (Nat.pow_le_pow_left hle t)) hZ
    have b3 : (d.AC + 1) * (d.CU ^ t * d.ACU ^ t * d.AC ^ t) ≤ S := by
      rw [← mul_pow, ← mul_pow]
      have hle : d.CU * d.ACU * d.AC ≤ ipZs d := by
        unfold ipZs; calc d.CU * d.ACU * d.AC = 1 * d.AC * d.ACU * d.CU := by ring
          _ ≤ d.BC * d.AC * d.ACU * d.CU :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1))
      exact le_trans (hst _ _ (ipZs d) hz3 (Nat.pow_le_pow_left hle t)) hZ
    have b4 : (d.BC + 1) * (d.CU ^ t * d.ACU ^ t * d.AC ^ t * d.BC ^ t) ≤ S := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      have hle : d.CU * d.ACU * d.AC * d.BC = ipZs d := by unfold ipZs; ring
      rw [hle]; exact le_trans (hst _ _ (ipZs d) hz4 le_rfl) hZ
    have m1 := Nat.mul_le_mul_left (60 * (t + 1)) b1
    have m2 := Nat.mul_le_mul_left (60 * (t + 1)) b2
    have m3 := Nat.mul_le_mul_left (60 * (t + 1)) b3
    have m4 := Nat.mul_le_mul_left (60 * (t + 1)) b4
    have hmul : ∀ u v : ℕ, 60 * (t + 1) * (u + 1) * v = 60 * (t + 1) * ((u + 1) * v) := fun u v => by ring
    rw [hmul, hmul, hmul, hmul]
    nlinarith
  omega

/-- Bound `ipnMB` of `ipGU`, `ipGV`, `ipGW` when `φ` is 0/1. -/
theorem ipn_MB_G_le {d : ShareDims} (h : IpnPos d) {φ : ℕ → ℤ} (hφ : ∀ i, φ i = 0 ∨ φ i = 1) :
    ipnMB (ipGU d) ≤ ipXs d * ipYs d * ipXs d + 1 ∧
    ipnMB (ipGV d) ≤ ipXs d * ipYs d * ipYs d + 1 ∧
    ipnMB (ipGW d φ) ≤ ipZs d * (ipXs d * ipYs d) + 1 := by
  have hsum : ∀ (l : List ℤ), (∀ v ∈ l, v = 0 ∨ v = 1) → (l.map Int.natAbs).sum ≤ l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha : a.natAbs ≤ 1 := by
        rcases hl a (List.mem_cons_self ..) with rfl | rfl <;> decide
      have := ih fun v hv => hl v (List.mem_cons_of_mem _ hv)
      omega
  refine ⟨?_, ?_, ?_⟩
  · unfold ipnMB
    have h1 := hsum (ipGU d).M fun v hv => by
      simp only [ipGU, ppMatOf, List.mem_map] at hv
      obtain ⟨i, -, rfl⟩ := hv
      split_ifs <;> simp
    have hlen : (ipGU d).M.length = ipXs d * ipYs d * ipXs d := by simp [ipGU, ppMatOf]
    omega
  · unfold ipnMB
    have h1 := hsum (ipGV d).M fun v hv => by
      simp only [ipGV, ppMatOf, List.mem_map] at hv
      obtain ⟨i, -, rfl⟩ := hv
      split_ifs <;> simp
    have hlen : (ipGV d).M.length = ipXs d * ipYs d * ipYs d := by simp [ipGV, ppMatOf]
    omega
  · unfold ipnMB
    have h1 := hsum (ipGW d φ).M fun v hv => by
      simp only [ipGW, ppMatOf, List.mem_map] at hv
      obtain ⟨i, -, rfl⟩ := hv
      unfold ipnBlk
      split_ifs
      · exact hφ _
      · exact Or.inl rfl
    have hlen : (ipGW d φ).M.length = ipZs d * (ipXs d * ipYs d) := by simp [ipGW, ppMatOf]
    omega

/-- Stage-size and `stageSize * X` bounds for `As = (ipFs d φ F q r c m).map proj`. -/
theorem ipn_Fs_kron_le {d : ShareDims} (hpos : IpnPos d) (φ : ℕ → ℤ) (F : PpFormula)
    (q r m szF : ℕ) (c : PpConv) (proj : PpFormula → PpMat)
    (hproj : proj = PpFormula.U ∨ proj = PpFormula.V ∨ proj = PpFormula.W)
    (hF : 1 ≤ (proj F).R ∧ 1 ≤ (proj F).X ∧ (proj F).R ≤ szF ∧ (proj F).X ≤ szF)
    (hsz1 : 1 ≤ szF) :
    let As := (ipFs d φ F q r c m).map proj
    let S := szF ^ q * ipTriv d ^ r * (2 * c.b - 1) ^ m
    let K := max szF (2 * c.b)
    ppKronTime As ≤ (q + r + m) * (40 * (K * S) + 100 * S + 160) + 20 * S + 100 := by
  intro As S K
  have hlegs := ipn_pos_legs hpos
  have hb := c.two_le
  set Mx := max (ipXs d * ipYs d) (ipZs d)
  have hMx1 : 1 ≤ Mx := le_trans hlegs.2.2.1 (le_max_right _ _)
  have hG : 1 ≤ (proj (ipGF d φ)).R ∧ 1 ≤ (proj (ipGF d φ)).X ∧
      (proj (ipGF d φ)).R ≤ Mx ∧ (proj (ipGF d φ)).X ≤ Mx := by
    rcases hproj with rfl | rfl | rfl
    · refine ⟨by simp [ipGF, ipGU, ppMatOf]; exact Nat.mul_pos hlegs.1 hlegs.2.1,
        by simp [ipGF, ipGU, ppMatOf]; exact hlegs.1,
        by simp [ipGF, ipGU, ppMatOf]; exact le_max_left _ _,
        by simp [ipGF, ipGU, ppMatOf]; exact le_trans (Nat.le_mul_of_pos_right _ hlegs.2.1) (le_max_left _ _)⟩
    · refine ⟨by simp [ipGF, ipGV, ppMatOf]; exact Nat.mul_pos hlegs.1 hlegs.2.1,
        by simp [ipGF, ipGV, ppMatOf]; exact hlegs.2.1,
        by simp [ipGF, ipGV, ppMatOf]; exact le_max_left _ _,
        by simp [ipGF, ipGV, ppMatOf]; exact le_trans (Nat.le_mul_of_pos_left _ hlegs.1) (le_max_left _ _)⟩
    · refine ⟨by simp [ipGF, ipGW, ppMatOf]; exact hlegs.2.2.1,
        by simp [ipGF, ipGW, ppMatOf]; exact Nat.mul_pos hlegs.1 hlegs.2.1,
        by simp [ipGF, ipGW, ppMatOf]; exact le_max_right _ _,
        by simp [ipGF, ipGW, ppMatOf]; exact le_max_left _ _⟩
  have hC : 1 ≤ (proj (ppToomF c)).R ∧ 1 ≤ (proj (ppToomF c)).X ∧
      (proj (ppToomF c)).R ≤ 2 * c.b - 1 ∧ (proj (ppToomF c)).X ≤ 2 * c.b - 1 := by
    rcases hproj with rfl | rfl | rfl
    · simp only [ppToomF, PpConv.Um, ppMatOf]; omega
    · simp only [ppToomF, PpConv.Vm, ppMatOf]; omega
    · simp only [ppToomF, PpConv.Wm, ppMatOf]; omega
  have hAs_eq : As = List.replicate q (proj F) ++ List.replicate r (proj (ipGF d φ)) ++
      List.replicate m (proj (ppToomF c)) := by
    change (List.replicate q F ++ List.replicate r (ipGF d φ) ++ List.replicate m (ppToomF c)).map proj = _
    simp only [List.map_append, List.map_replicate]
  have hlen : As.length = q + r + m := by rw [hAs_eq]; simp; omega
  have hposA : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X := by
    intro A hA; rw [hAs_eq] at hA
    simp only [List.mem_append, List.mem_replicate] at hA
    rcases hA with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
    · exact ⟨hF.1, hF.2.1⟩
    · exact ⟨hG.1, hG.2.1⟩
    · exact ⟨hC.1, hC.2.1⟩
  have hstage_base : ∀ j ≤ As.length,
      ppStageSize As j ≤ szF ^ q * Mx ^ r * (2 * c.b - 1) ^ m := by
    intro j _
    have hprod_le : ∀ (l : List PpMat) (f : PpMat → ℕ),
        (∀ A ∈ l, f A ≤ max A.R A.X) →
        (l.map f).prod ≤ (l.map fun A => max A.R A.X).prod := fun l f hf => by
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.prod_cons]
        exact Nat.mul_le_mul (hf a (List.mem_cons_self ..))
          (ih fun b hb => hf b (List.mem_cons_of_mem _ hb))
    have h1 : ppStageSize As j ≤ (As.map fun A => max A.R A.X).prod := by
      unfold ppStageSize ppRs ppXs
      have htake := hprod_le (As.take j) PpMat.R fun A _ => le_max_left _ _
      have hdrop := hprod_le (As.drop j) PpMat.X fun A _ => le_max_right _ _
      calc (List.map PpMat.R (As.take j)).prod * (List.map PpMat.X (As.drop j)).prod
          ≤ ((As.take j).map fun A => max A.R A.X).prod *
              ((As.drop j).map fun A => max A.R A.X).prod := Nat.mul_le_mul htake hdrop
        _ = (As.map fun A => max A.R A.X).prod := by
            rw [← List.prod_append, ← List.map_append, List.take_append_drop]
    refine h1.trans ?_
    rw [hAs_eq]
    simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (max_le hF.2.2.1 hF.2.2.2) _)
      (Nat.pow_le_pow_left (max_le hG.2.2.1 hG.2.2.2) _))
      (Nat.pow_le_pow_left (max_le hC.2.2.1 hC.2.2.2) _)
  have hMx_le_T : Mx ^ r ≤ ipTriv d ^ r :=
    Nat.pow_le_pow_left (Nat.le_self_pow (by decide) _) r
  have hS : ∀ j ≤ As.length, ppStageSize As j ≤ S := fun j hj =>
    (hstage_base j hj).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMx_le_T))
  have hSX : ∀ j (hj : j < As.length), ppStageSize As (j + 1) * (As.getD j ⟨0, 0, []⟩).X ≤ K * S := by
    intro j hj
    have hst := hstage_base (j + 1) (by omega)
    have hK1 : 1 ≤ K := le_trans hsz1 (le_max_left _ _)
    by_cases h1 : j < q
    · have hget : As.getD j ⟨0, 0, []⟩ = proj F := by
        rw [hAs_eq, List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp
      rw [hget]
      calc ppStageSize As (j + 1) * (proj F).X ≤ S * szF :=
            Nat.mul_le_mul (hS (j + 1) (by omega)) hF.2.2.2
        _ = szF * S := mul_comm _ _
        _ ≤ K * S := Nat.mul_le_mul_right _ (le_max_left _ _)
    · by_cases h2 : j < q + r
      · have hr1 : 1 ≤ r := by omega
        have hget : As.getD j ⟨0, 0, []⟩ = proj (ipGF d φ) := by
          rw [hAs_eq, List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
          simp
        rw [hget]
        have hMx_sq : Mx ^ r * Mx ≤ ipTriv d ^ r := by
          have : ipTriv d ^ r = Mx ^ (2 * r) := by unfold ipTriv; rw [← pow_mul]
          rw [this, ← pow_succ]
          exact Nat.pow_le_pow_right hMx1 (by omega)
        calc ppStageSize As (j + 1) * (proj (ipGF d φ)).X
            ≤ (szF ^ q * Mx ^ r * (2 * c.b - 1) ^ m) * Mx := Nat.mul_le_mul hst hG.2.2.2
          _ = szF ^ q * (Mx ^ r * Mx) * (2 * c.b - 1) ^ m := by ring
          _ ≤ szF ^ q * ipTriv d ^ r * (2 * c.b - 1) ^ m :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMx_sq)
          _ = 1 * S := by ring
          _ ≤ K * S := Nat.mul_le_mul_right _ hK1
      · have hget : As.getD j ⟨0, 0, []⟩ = proj (ppToomF c) := by
          rw [hAs_eq, List.getD_eq_getElem _ _ (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp
        rw [hget]
        calc ppStageSize As (j + 1) * (proj (ppToomF c)).X ≤ S * (2 * c.b - 1) :=
              Nat.mul_le_mul (hS (j + 1) (by omega)) hC.2.2.2
          _ = (2 * c.b - 1) * S := mul_comm _ _
          _ ≤ K * S := Nat.mul_le_mul_right _ (le_trans (by omega) (le_max_right _ _))
  simpa [hlen] using ipn_kronTime_le As K S hposA hS hSX

/-! ## Plan constant and unified core time bound -/

/-- Upper bound on a single entry's constant parameters. -/
def ipnEntConst (e : IpEnt) : ℕ :=
  e.size + ipTriv e.d + ipnMB e.F.U + ipnMB e.F.V + ipnMB e.F.W +
    (ipEntWords e).length + e.Φ.length + 10

/-- Plan-level constant (depends only on `pl`). -/
def ipnM (pl : IpPlan) : ℕ :=
  (pl.ents.map ipnEntConst).sum + pl.ents.length +
    (ipToomWords pl.conv).length + 2 * pl.conv.b +
    ipnMB pl.conv.Um + ipnMB pl.conv.Vm + ipnMB pl.conv.Wm + 100

theorem ipn_M_ge_ent {pl : IpPlan} {e : IpEnt} (he : e ∈ pl.ents) :
    ipnEntConst e ≤ ipnM pl := by
  have h1 : ipnEntConst e ≤ (pl.ents.map ipnEntConst).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨e, he, rfl⟩)
  unfold ipnM; omega

theorem ipn_size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  rw [Nat.size_le]
  calc a * b < 2 ^ Nat.size a * 2 ^ Nat.size b :=
        Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
    _ = 2 ^ (Nat.size a + Nat.size b) := (pow_add 2 _ _).symm

theorem ipn_size_pow_le (a k : ℕ) : Nat.size (a ^ k) ≤ k * Nat.size a + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have := ipn_size_mul_le (a ^ k) a
    have hmul : (k + 1) * Nat.size a = k * Nat.size a + Nat.size a := by ring
    omega

/-- Bound `Nat.size (A.Fm c * A.Bv c F φ)` by `K_dt * Lg`. -/
theorem ipn_Dt_le {A : IpCA} {c : PpConv} {F : PpFormula} {φ : ℕ → ℤ}
    {M Lg : ℕ} (hpos : IpnPos A.d) (hφ : 1 ≤ A.r → ∀ i, φ i = 0 ∨ φ i = 1)
    (hLg : 1 ≤ Lg) (hM : 1 ≤ M)
    (hF : F.U.X * ipnMB F.U ≤ M ^ 2 ∧ F.V.X * ipnMB F.V ≤ M ^ 2 ∧ F.W.X * ipnMB F.W ≤ M ^ 2)
    (hC : c.Um.X * ipnMB c.Um ≤ M ^ 2 ∧ c.Vm.X * ipnMB c.Vm ≤ M ^ 2 ∧ c.Wm.X * ipnMB c.Wm ≤ M ^ 2 ∧
      2 * c.b - 1 ≤ M)
    (hnl : A.nq ≤ Lg ∧ A.r ≤ Lg ∧ A.m c ≤ Lg)
    (hV0 : Nat.size (A.V0 + 1) ≤ 3 * Lg)
    (hMx : Nat.size (max (ipXs A.d * ipYs A.d) (ipZs A.d) ^ A.r) ≤ 4 * Lg) :
    A.Dt c F φ ≤ (1040 * Nat.size M + 7500) * Lg := by
  have hszM : 1 ≤ Nat.size M := by rw [Nat.one_le_iff_ne_zero]; intro h; simp [Nat.size_eq_zero] at h; omega
  set Mx := max (ipXs A.d * ipYs A.d) (ipZs A.d)
  have hlegs := ipn_pos_legs hpos
  have hMx1 : 1 ≤ Mx := le_trans hlegs.2.2.1 (le_max_right _ _)
  have hRG : ipXs A.d * ipYs A.d ≤ Mx := le_max_left _ _
  have hX : ipXs A.d ≤ Mx := le_trans (Nat.le_mul_of_pos_right _ hlegs.2.1) hRG
  have hY : ipYs A.d ≤ Mx := le_trans (Nat.le_mul_of_pos_left _ hlegs.1) hRG
  have hZ : ipZs A.d ≤ Mx := le_max_right _ _
  have hG_bound : ∀ (hr1 : 1 ≤ A.r),
      (ipGU A.d).X * ipnMB (ipGU A.d) ≤ 2 * Mx ^ 3 ∧
      (ipGV A.d).X * ipnMB (ipGV A.d) ≤ 2 * Mx ^ 3 ∧
      (ipGW A.d φ).X * ipnMB (ipGW A.d φ) ≤ 2 * Mx ^ 3 := fun hr1 => by
    have hMB := ipn_MB_G_le hpos (hφ hr1)
    refine ⟨?_, ?_, ?_⟩
    · have h1 : ipnMB (ipGU A.d) ≤ 2 * Mx ^ 2 := by
        have : ipXs A.d * ipYs A.d * ipXs A.d ≤ Mx * Mx := Nat.mul_le_mul hRG hX
        have : 1 ≤ Mx * Mx := Nat.mul_pos hMx1 hMx1
        rw [sq]; omega
      have h2 : (ipGU A.d).X ≤ Mx := by simpa [ipGU, ppMatOf] using hX
      calc (ipGU A.d).X * ipnMB (ipGU A.d) ≤ Mx * (2 * Mx ^ 2) := Nat.mul_le_mul h2 h1
        _ = 2 * Mx ^ 3 := by ring
    · have h1 : ipnMB (ipGV A.d) ≤ 2 * Mx ^ 2 := by
        have : ipXs A.d * ipYs A.d * ipYs A.d ≤ Mx * Mx := Nat.mul_le_mul hRG hY
        have : 1 ≤ Mx * Mx := Nat.mul_pos hMx1 hMx1
        rw [sq]; omega
      have h2 : (ipGV A.d).X ≤ Mx := by simpa [ipGV, ppMatOf] using hY
      calc (ipGV A.d).X * ipnMB (ipGV A.d) ≤ Mx * (2 * Mx ^ 2) := Nat.mul_le_mul h2 h1
        _ = 2 * Mx ^ 3 := by ring
    · have h1 : ipnMB (ipGW A.d φ) ≤ 2 * Mx ^ 2 := by
        have : ipZs A.d * (ipXs A.d * ipYs A.d) ≤ Mx * Mx := Nat.mul_le_mul hZ hRG
        have : 1 ≤ Mx * Mx := Nat.mul_pos hMx1 hMx1
        rw [sq]; omega
      have h2 : (ipGW A.d φ).X ≤ Mx := by simpa [ipGW, ppMatOf] using hRG
      calc (ipGW A.d φ).X * ipnMB (ipGW A.d φ) ≤ Mx * (2 * Mx ^ 2) := Nat.mul_le_mul h2 h1
        _ = 2 * Mx ^ 3 := by ring
  have hbeta_sz : ∀ (proj : PpFormula → PpMat),
      (proj F).X * ipnMB (proj F) ≤ M ^ 2 →
      (1 ≤ A.r → (proj (ipGF A.d φ)).X * ipnMB (proj (ipGF A.d φ)) ≤ 2 * Mx ^ 3) →
      (proj (ppToomF c)).X * ipnMB (proj (ppToomF c)) ≤ M ^ 2 →
      Nat.size (ipnBeta ipnMB ((A.Fs c F φ).map proj)) ≤ (4 * Nat.size M + 15) * Lg + 10 := by
    intro proj hpF hpG hpC
    have heq : ipnBeta ipnMB ((A.Fs c F φ).map proj) =
        ((proj F).X * ipnMB (proj F)) ^ A.nq *
        ((proj (ipGF A.d φ)).X * ipnMB (proj (ipGF A.d φ))) ^ A.r *
        ((proj (ppToomF c)).X * ipnMB (proj (ppToomF c))) ^ A.m c := by
      simp [IpCA.Fs, ipFs, ipnBeta, List.map_append, List.map_replicate, List.prod_append,
        List.prod_replicate, List.map_map, mul_assoc]
    rw [heq]
    have s1 : Nat.size (((proj F).X * ipnMB (proj F)) ^ A.nq) ≤ 2 * A.nq * Nat.size M + 2 := by
      have h1 := Nat.size_le_size (Nat.pow_le_pow_left hpF A.nq)
      rw [← pow_mul] at h1
      exact h1.trans ((ipn_size_pow_le M (2 * A.nq)).trans (by omega))
    have s2 : Nat.size (((proj (ipGF A.d φ)).X * ipnMB (proj (ipGF A.d φ))) ^ A.r) ≤
        2 * A.r + 12 * Lg + 5 := by
      rcases Nat.eq_zero_or_pos A.r with hr0 | hr1
      · rw [hr0, pow_zero]; simp
      · have hpow_eq : (2 * Mx ^ 3) ^ A.r = 2 ^ A.r * (Mx ^ A.r) ^ 3 := by
          rw [mul_pow, ← pow_mul, mul_comm 3 A.r, pow_mul]
        have h1 : Nat.size (((proj (ipGF A.d φ)).X * ipnMB (proj (ipGF A.d φ))) ^ A.r) ≤
            Nat.size (2 ^ A.r * (Mx ^ A.r) ^ 3) := by
          rw [← hpow_eq]; exact Nat.size_le_size (Nat.pow_le_pow_left (hpG hr1) A.r)
        have h2 := ipn_size_mul_le (2 ^ A.r) ((Mx ^ A.r) ^ 3)
        have h3 : Nat.size (2 ^ A.r) ≤ A.r + 1 := by
          rw [Nat.size_le]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
        have h4 : Nat.size ((Mx ^ A.r) ^ 3) ≤ 3 * Nat.size (Mx ^ A.r) + 1 := ipn_size_pow_le _ 3
        omega
    have s3 : Nat.size (((proj (ppToomF c)).X * ipnMB (proj (ppToomF c))) ^ A.m c) ≤
        2 * A.m c * Nat.size M + 2 := by
      have h1 := Nat.size_le_size (Nat.pow_le_pow_left hpC (A.m c))
      rw [← pow_mul] at h1
      exact h1.trans ((ipn_size_pow_le M (2 * A.m c)).trans (by omega))
    have sm1 := ipn_size_mul_le
      (((proj F).X * ipnMB (proj F)) ^ A.nq * ((proj (ipGF A.d φ)).X * ipnMB (proj (ipGF A.d φ))) ^ A.r)
      (((proj (ppToomF c)).X * ipnMB (proj (ppToomF c))) ^ A.m c)
    have sm2 := ipn_size_mul_le
      (((proj F).X * ipnMB (proj F)) ^ A.nq)
      (((proj (ipGF A.d φ)).X * ipnMB (proj (ipGF A.d φ))) ^ A.r)
    have hqM : A.nq * Nat.size M ≤ Lg * Nat.size M := Nat.mul_le_mul_right _ hnl.1
    have hmM : A.m c * Nat.size M ≤ Lg * Nat.size M := Nat.mul_le_mul_right _ hnl.2.2
    have hcomm : Lg * Nat.size M = Nat.size M * Lg := mul_comm _ _
    have hq2 : 2 * A.nq * Nat.size M ≤ 2 * (Nat.size M * Lg) := by
      have : 2 * A.nq * Nat.size M = 2 * (A.nq * Nat.size M) := by ring
      omega
    have hm2 : 2 * A.m c * Nat.size M ≤ 2 * (Nat.size M * Lg) := by
      have : 2 * A.m c * Nat.size M = 2 * (A.m c * Nat.size M) := by ring
      omega
    have h4M : (4 * Nat.size M + 15) * Lg = 4 * (Nat.size M * Lg) + 15 * Lg := by ring
    have hrLg : A.r ≤ Lg := hnl.2.1
    clear * - s1 s2 s3 sm1 sm2 hq2 hm2 h4M hrLg hLg
    omega
  have sbU := hbeta_sz PpFormula.U hF.1 (fun hr1 => (hG_bound hr1).1) hC.1
  have sbV := hbeta_sz PpFormula.V hF.2.1 (fun hr1 => (hG_bound hr1).2.1) hC.2.1
  have sbW := hbeta_sz PpFormula.W hF.2.2 (fun hr1 => (hG_bound hr1).2.2) hC.2.2.1
  have sFm : Nat.size (A.Fm c) ≤ Nat.size M * Lg + 1 := by
    unfold IpCA.Fm
    have h1 := Nat.size_le_size (Nat.pow_le_pow_left hC.2.2.2 (A.m c))
    have h2 := ipn_size_pow_le M (A.m c)
    have h3 : A.m c * Nat.size M ≤ Lg * Nat.size M := Nat.mul_le_mul_right _ hnl.2.2
    have h4 : Lg * Nat.size M = Nat.size M * Lg := mul_comm _ _
    omega
  have sV02 : Nat.size ((A.V0 + 1) ^ 2) ≤ 6 * Lg + 1 := by
    have := ipn_size_pow_le (A.V0 + 1) 2; omega
  have sAll : Nat.size (A.Fm c * A.Bv c F φ) ≤ (13 * Nat.size M + 52) * Lg + 40 := by
    unfold IpCA.Bv
    have m1 := ipn_size_mul_le (A.Fm c)
      (ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.U) * ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.V) *
        ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.W) * (A.V0 + 1) ^ 2)
    have m2 := ipn_size_mul_le
      (ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.U) * ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.V) *
        ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.W)) ((A.V0 + 1) ^ 2)
    have m3 := ipn_size_mul_le
      (ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.U) * ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.V))
      (ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.W))
    have m4 := ipn_size_mul_le
      (ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.U))
      (ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.V))
    have h13 : (13 * Nat.size M + 52) * Lg = 3 * ((4 * Nat.size M + 15) * Lg) + Nat.size M * Lg + 7 * Lg := by ring
    clear * - m1 m2 m3 m4 sbU sbV sbW sFm sV02 h13 hLg
    omega
  unfold IpCA.Dt
  have hdt : 80 * ((13 * Nat.size M + 52) * Lg + 40) + 80 ≤ (1040 * Nat.size M + 7500) * Lg := by
    have : (1040 * Nat.size M + 7500) * Lg = 80 * ((13 * Nat.size M + 52) * Lg) + 3340 * Lg := by ring
    clear * - this hLg; omega
  clear * - sAll hdt; omega

/-- Unified bound on `A.Tc c F φ` given a parameter constant `M` and target `W = Lg^3 * (C * Fm)`. -/
theorem ipn_core_time_le {A : IpCA} {c : PpConv} {F : PpFormula} {φ : ℕ → ℤ}
    {M C Lg : ℕ} (hpos : IpnPos A.d) (hφ : 1 ≤ A.r → ∀ i, φ i = 0 ∨ φ i = 1)
    (hLg : 1 ≤ Lg) (hC1 : 1 ≤ C) (hM : 10 ≤ M)
    (hToom : (ipToomWords c).length ≤ M)
    (hF : 1 ≤ F.U.R ∧ 1 ≤ F.U.X ∧ F.U.R ≤ A.szF ∧ F.U.X ≤ A.szF ∧
      1 ≤ F.V.R ∧ 1 ≤ F.V.X ∧ F.V.R ≤ A.szF ∧ F.V.X ≤ A.szF ∧
      1 ≤ F.W.R ∧ 1 ≤ F.W.X ∧ F.W.R ≤ A.szF ∧ F.W.X ≤ A.szF ∧
      1 ≤ A.szF ∧ A.szF ≤ M ∧
      F.U.X * ipnMB F.U ≤ M ^ 2 ∧ F.V.X * ipnMB F.V ≤ M ^ 2 ∧ F.W.X * ipnMB F.W ≤ M ^ 2)
    (hConv : c.Um.X * ipnMB c.Um ≤ M ^ 2 ∧ c.Vm.X * ipnMB c.Vm ≤ M ^ 2 ∧
      c.Wm.X * ipnMB c.Wm ≤ M ^ 2 ∧ 2 * c.b ≤ M)
    (hcost : A.szF ^ A.nq * ipTriv A.d ^ A.r ≤ C)
    (htriv : ipTriv A.d ≤ M * C)
    (hlegs_t : ipXs A.d ^ A.t ≤ C ∧ ipYs A.d ^ A.t ≤ C ∧ ipZs A.d ^ A.t ≤ C)
    (hpos_tab : (ipXs A.d + 1) * ipXs A.d ^ A.t ≤ M * C ∧
      (ipYs A.d + 1) * ipYs A.d ^ A.t ≤ M * C ∧
      (ipZs A.d + 1) * ipZs A.d ^ A.t ≤ M * C)
    (ht : A.t ≤ Lg) (hm : A.m c ≤ Lg)
    (hV0 : Nat.size (A.V0 + 1) ≤ 3 * Lg)
    (hMx : Nat.size (max (ipXs A.d * ipYs A.d) (ipZs A.d) ^ A.r) ≤ 4 * Lg) :
    A.Tc c F φ ≤ (1000000 * M + 2000000) * (Lg ^ 3 * (C * (2 * c.b - 1) ^ A.m c) + 1) := by
  set Fm := (2 * c.b - 1) ^ A.m c
  set W := Lg ^ 3 * (C * Fm)
  have hFm1 : 1 ≤ Fm := ipn_Fm_pos c A.L
  have hW1 : 1 ≤ W := by
    have : 1 ≤ Lg ^ 3 := Nat.one_le_pow _ _ hLg
    have : 1 ≤ C * Fm := Nat.mul_pos hC1 hFm1
    exact Nat.mul_pos (by assumption) (by assumption)
  have hCFm_W : C * Fm ≤ W := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hLg)
  have hLg_CFm : Lg * (C * Fm) ≤ W := by
    have : Lg ≤ Lg ^ 3 := Nat.le_self_pow (by decide) Lg
    exact Nat.mul_le_mul_right _ this
  have hLg2_CFm : Lg ^ 2 * (C * Fm) ≤ W := by
    have : Lg ^ 2 ≤ Lg ^ 3 := Nat.pow_le_pow_right hLg (by decide)
    exact Nat.mul_le_mul_right _ this
  have hC_CFm : C ≤ C * Fm := Nat.le_mul_of_pos_right _ hFm1
  have hFm_CFm : Fm ≤ C * Fm := Nat.le_mul_of_pos_left _ hC1
  have hLg_W : Lg ≤ W := le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hC1 hFm1)) hLg_CFm
  have hnq : A.nq ≤ Lg := le_trans (Nat.div_le_self _ _) ht
  have hr : A.r ≤ Lg := le_trans (Nat.mod_le _ _) ht
  have hL_Fm : A.L ≤ Fm := ipn_L_le_Fm c A.L
  have hbm_Fm : c.b ^ A.m c ≤ Fm := ipn_bm_le_Fm c A.L
  -- T1
  set MW := M * W
  have hT1 : A.T1 c ≤ 500 * MW + 1000 * W := by
    unfold IpCA.T1 ipQRTime ppClogTime ppPowTime
    have h1 : (ipToomWords c).length ≤ MW := le_trans hToom (Nat.le_mul_of_pos_right _ hW1)
    have h2 : A.nq ≤ W := le_trans hnq hLg_W
    have h3 : A.r ≤ W := le_trans hr hLg_W
    have h4 : A.m c ≤ W := le_trans hm hLg_W
    have h5 : A.t ≤ W := le_trans ht hLg_W
    change 9 * (ipToomWords c).length + (20 * A.nq + 20) + (20 * A.m c + 20) +
      3 * (20 * A.t + 20) + 3 * (20 * A.m c + 20) + 3 * (20 * A.nq + 20) +
      2 * (20 * A.r + 20) + 400 ≤ _
    clear * - h1 h2 h3 h4 h5 hW1; omega
  -- T3
  have hT3 : A.T3 c ≤ 6000 * MW + 7000 * W := by
    unfold IpCA.T3
    have hb1 := ipn_tabTime_block1 hpos
    have hpos_t := ipn_tabTime_pos hpos A.t (M * C) hpos_tab.1 hpos_tab.2.1 hpos_tab.2.2
    have hcol : ipTabTime (A.vsCol c) ≤ 120 * MW + 300 * W := by
      simp only [ipTabTime, IpCA.vsCol, ipExtCallsTime, ipExtTime, one_mul]
      have h1 : (A.m c + 1) ≤ 2 * Lg := by omega
      have h2 : (2 * c.b - 1 + 1) ≤ M := by have := c.two_le; omega
      have h3 : 60 * (A.m c + 1) * (2 * c.b - 1 + 1) * Fm ≤ 120 * MW := by
        calc 60 * (A.m c + 1) * (2 * c.b - 1 + 1) * Fm
            ≤ 60 * (2 * Lg) * M * (C * Fm) := by gcongr
          _ = 120 * (M * (Lg * (C * Fm))) := by ring
          _ ≤ 120 * MW := Nat.mul_le_mul_left 120 (Nat.mul_le_mul_left M hLg_CFm)
      change 30 + (110 + (60 * (A.m c + 1) * (2 * c.b - 1 + 1) * Fm + 60) + 0) ≤ _
      clear * - h3 hW1; omega
    have htriv_W : ipTriv A.d ≤ MW := le_trans htriv (Nat.mul_le_mul_left M (le_trans hC_CFm hCFm_W))
    have hpos_W : (A.t + 1) * (M * C) ≤ 2 * MW := by
      calc (A.t + 1) * (M * C) ≤ (2 * Lg) * (M * (C * Fm)) := by gcongr; omega
        _ = 2 * (M * (Lg * (C * Fm))) := by ring
        _ ≤ 2 * MW := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left M hLg_CFm)
    clear * - hb1 hpos_t hcol htriv_W hpos_W hW1
    omega
  -- T3b
  have hT3b : A.T3b ≤ 200 * MW + 400 * W := by
    obtain ⟨hXRG, -, hZRG, -, -, -, -, -, -, hN6⟩ := ipn_N6_mul_le_triv hpos
    have hYRG : ipXs A.d * ipYs A.d * ipYs A.d ≤ ipTriv A.d := by
      have hRG : ipXs A.d * ipYs A.d ≤ max (ipXs A.d * ipYs A.d) (ipZs A.d) := le_max_left _ _
      have hY : ipYs A.d ≤ ipXs A.d * ipYs A.d := Nat.le_mul_of_pos_left _ (ipn_pos_legs hpos).1
      calc ipXs A.d * ipYs A.d * ipYs A.d ≤ (ipXs A.d * ipYs A.d) * (ipXs A.d * ipYs A.d) :=
            Nat.mul_le_mul_left _ hY
        _ ≤ max (ipXs A.d * ipYs A.d) (ipZs A.d) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hRG hRG
    have hRG : ipXs A.d * ipYs A.d ≤ ipTriv A.d :=
      le_trans (le_max_left _ _) (Nat.le_self_pow (by decide) _)
    have htriv_W : ipTriv A.d ≤ MW := le_trans htriv (Nat.mul_le_mul_left M (le_trans hC_CFm hCFm_W))
    unfold IpCA.T3b ipZeroTime ipPokeTime IpCA.RG
    have e1 : ipXs A.d * ipYs A.d * ipXs A.d = ipXs A.d * (ipXs A.d * ipYs A.d) := by ring
    have e2 : ipXs A.d * ipYs A.d ≤ MW := hRG.trans htriv_W
    have e3 : ipXs A.d * (ipXs A.d * ipYs A.d) ≤ MW := hXRG.trans htriv_W
    have e4 : ipXs A.d * ipYs A.d * ipYs A.d ≤ MW := hYRG.trans htriv_W
    have e5 : ipZs A.d * (ipXs A.d * ipYs A.d) ≤ MW := hZRG.trans htriv_W
    have e6 : ipN6 A.d ≤ MW := hN6.trans htriv_W
    rw [e1]
    clear * - e2 e3 e4 e5 e6 hW1; omega
  -- T3c
  have hT3c : A.T3c c ≤ 1200 * W := by
    unfold IpCA.T3c ppDescTime
    have : A.nq + A.r + A.m c ≤ 3 * Lg := by omega
    clear * - this hLg_W hW1; omega
  -- T4
  have hT4 : A.T4 c F φ ≤ 900000 * MW + 1800000 * W := by
    unfold IpCA.T4
    have hsc1 : ppScatterTime (ipXs A.d ^ A.t) 1 A.L (ipXs A.d ^ A.t * c.b ^ A.m c) ≤ 140 * W := by
      have h1 : ipXs A.d ^ A.t * c.b ^ A.m c ≤ C * Fm := Nat.mul_le_mul hlegs_t.1 hbm_Fm
      have h2 : ipXs A.d ^ A.t * 1 * A.L ≤ C * Fm := by rw [mul_one]; exact Nat.mul_le_mul hlegs_t.1 hL_Fm
      have h3 : ipXs A.d ^ A.t * 1 ≤ C * Fm := by rw [mul_one]; exact le_trans hlegs_t.1 hC_CFm
      have h4 : ipXs A.d ^ A.t ≤ C * Fm := le_trans hlegs_t.1 hC_CFm
      simpa using pqt_scatter_bnd h1 h2 h3 h4 hCFm_W (M := 1) le_rfl hW1
    have hsc2 : ppScatterTime (ipYs A.d ^ A.t) 1 A.L (ipYs A.d ^ A.t * c.b ^ A.m c) ≤ 140 * W := by
      have h1 : ipYs A.d ^ A.t * c.b ^ A.m c ≤ C * Fm := Nat.mul_le_mul hlegs_t.2.1 hbm_Fm
      have h2 : ipYs A.d ^ A.t * 1 * A.L ≤ C * Fm := by rw [mul_one]; exact Nat.mul_le_mul hlegs_t.2.1 hL_Fm
      have h3 : ipYs A.d ^ A.t * 1 ≤ C * Fm := by rw [mul_one]; exact le_trans hlegs_t.2.1 hC_CFm
      have h4 : ipYs A.d ^ A.t ≤ C * Fm := le_trans hlegs_t.2.1 hC_CFm
      simpa using pqt_scatter_bnd h1 h2 h3 h4 hCFm_W (M := 1) le_rfl hW1
    have hS_le : A.szF ^ A.nq * ipTriv A.d ^ A.r * Fm ≤ C * Fm := Nat.mul_le_mul_right Fm hcost
    have hK_le : max A.szF (2 * c.b) ≤ M := max_le hF.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hConv.2.2.2
    have hkr : ∀ (proj : PpFormula → PpMat),
        (proj = PpFormula.U ∨ proj = PpFormula.V ∨ proj = PpFormula.W) →
        (1 ≤ (proj F).R ∧ 1 ≤ (proj F).X ∧ (proj F).R ≤ A.szF ∧ (proj F).X ≤ A.szF) →
        ppKronTime ((A.Fs c F φ).map proj) ≤ 200 * MW + 1000 * W := by
      intro proj hp hFp
      have hk := ipn_Fs_kron_le hpos φ F A.nq A.r (A.m c) A.szF c proj hp hFp hF.2.2.2.2.2.2.2.2.2.2.2.2.1
      dsimp only at hk
      refine hk.trans ?_
      have hlen3 : A.nq + A.r + A.m c ≤ 3 * Lg := by omega
      have hKS : max A.szF (2 * c.b) * (A.szF ^ A.nq * ipTriv A.d ^ A.r * Fm) ≤ M * (C * Fm) :=
        Nat.mul_le_mul hK_le hS_le
      calc (A.nq + A.r + A.m c) * (40 * (max A.szF (2 * c.b) * (A.szF ^ A.nq * ipTriv A.d ^ A.r * Fm)) +
              100 * (A.szF ^ A.nq * ipTriv A.d ^ A.r * Fm) + 160) +
            20 * (A.szF ^ A.nq * ipTriv A.d ^ A.r * Fm) + 100
          ≤ (3 * Lg) * (40 * (M * (C * Fm)) + 100 * (C * Fm) + 160) + 20 * (C * Fm) + 100 := by gcongr
        _ = 120 * (M * (Lg * (C * Fm))) + 300 * (Lg * (C * Fm)) + 480 * Lg + 20 * (C * Fm) + 100 := by ring
        _ ≤ 120 * MW + 300 * W + 480 * W + 20 * W + 100 * W := by
            have a1 : 120 * (M * (Lg * (C * Fm))) ≤ 120 * MW := Nat.mul_le_mul_left 120 (Nat.mul_le_mul_left M hLg_CFm)
            have a2 : 300 * (Lg * (C * Fm)) ≤ 300 * W := Nat.mul_le_mul_left 300 hLg_CFm
            have a3 : 480 * Lg ≤ 480 * W := Nat.mul_le_mul_left 480 hLg_W
            have a4 : 20 * (C * Fm) ≤ 20 * W := Nat.mul_le_mul_left 20 hCFm_W
            clear * - a1 a2 a3 a4 hW1; omega
        _ ≤ 200 * MW + 1000 * W := by omega
    have hev : ppEvalTime ((A.Fs c F φ).map PpFormula.U) ((A.Fs c F φ).map PpFormula.V)
        ((A.Fs c F φ).map PpFormula.W) ≤ 600 * MW + 3200 * W := by
      unfold ppEvalTime
      have hU := hkr PpFormula.U (Or.inl rfl) ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1⟩
      have hV := hkr PpFormula.V (Or.inr (Or.inl rfl)) ⟨hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1⟩
      have hW' := hkr PpFormula.W (Or.inr (Or.inr rfl)) ⟨hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.1,
        hF.2.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.2.1⟩
      have hRs : ppRs ((A.Fs c F φ).map PpFormula.U) ≤ C * Fm := by
        simp only [IpCA.Fs, ipFs, ppRs, List.map_append, List.map_replicate, List.prod_append,
          List.prod_replicate, ipGF, ipGU, ppToomF, ppMatOf, PpConv.Um]
        have hRG_triv : ipXs A.d * ipYs A.d ≤ ipTriv A.d :=
          le_trans (le_max_left _ _) (Nat.le_self_pow (by decide) _)
        calc F.U.R ^ A.nq * (ipXs A.d * ipYs A.d) ^ A.r * (2 * c.b - 1) ^ A.m c
            ≤ A.szF ^ A.nq * ipTriv A.d ^ A.r * Fm := by gcongr; exact hF.2.2.1
          _ ≤ C * Fm := hS_le
      clear * - hU hV hW' hRs hCFm_W hW1; omega
    have hDt : A.Dt c F φ ≤ (1040 * M + 7500) * Lg := by
      have hdt := ipn_Dt_le (M := M) (Lg := Lg) hpos hφ hLg (by omega)
        ⟨hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        ⟨hConv.1, hConv.2.1, hConv.2.2.1, by omega⟩ ⟨hnq, hr, hm⟩ hV0 hMx
      have hszM : Nat.size M ≤ M := Nat.size_le.2 Nat.lt_two_pow_self
      exact hdt.trans (Nat.mul_le_mul_right Lg (by omega))
    have hga : ppGatherTime (ipZs A.d ^ A.t) 1 A.L Fm (A.Dt c F φ) ≤
        500000 * MW + 1500000 * W := by
      unfold ppGatherTime
      have hZ_C : ipZs A.d ^ A.t ≤ C := hlegs_t.2.2
      have h1 : ipZs A.d ^ A.t * (1 * (60 * (2 * A.L) + 60 * Fm + 2 * A.L * (A.Dt c F φ + 40) + 100) + 20) + 20 =
          120 * (ipZs A.d ^ A.t * A.L) + 60 * (ipZs A.d ^ A.t * Fm) +
            2 * ((ipZs A.d ^ A.t * A.L) * A.Dt c F φ) + 80 * (ipZs A.d ^ A.t * A.L) +
            120 * ipZs A.d ^ A.t + 20 := by ring
      rw [h1]
      have hZL : ipZs A.d ^ A.t * A.L ≤ C * Fm := Nat.mul_le_mul hZ_C hL_Fm
      have hZF : ipZs A.d ^ A.t * Fm ≤ C * Fm := Nat.mul_le_mul_right Fm hZ_C
      have hZLDt : (ipZs A.d ^ A.t * A.L) * A.Dt c F φ ≤ 1040 * MW + 7500 * W := by
        calc (ipZs A.d ^ A.t * A.L) * A.Dt c F φ
            ≤ (C * Fm) * ((1040 * M + 7500) * Lg) := Nat.mul_le_mul hZL hDt
          _ = 1040 * (M * (Lg * (C * Fm))) + 7500 * (Lg * (C * Fm)) := by ring
          _ ≤ 1040 * MW + 7500 * W :=
            Nat.add_le_add (Nat.mul_le_mul_left 1040 (Nat.mul_le_mul_left M hLg_CFm))
              (Nat.mul_le_mul_left 7500 hLg_CFm)
      have hZ_W : ipZs A.d ^ A.t ≤ W := le_trans hZ_C (le_trans hC_CFm hCFm_W)
      have hCFm_W' : C * Fm ≤ W := hCFm_W
      clear * - hZL hZF hZLDt hZ_W hCFm_W' hW1
      omega
    have hFm_eq : A.Fm c = Fm := rfl
    rw [hFm_eq]
    clear * - hsc1 hsc2 hev hga hW1; omega
  unfold IpCA.Tc
  have hfin : (1000000 * M + 2000000) * (W + 1) = 1000000 * MW + 2000000 * W + 1000000 * M + 2000000 := by
    dsimp only [MW]; ring
  rw [hfin]
  clear * - hT1 hT3 hT3b hT3c hT4 hW1
  omega

/-! ## The four branch time theorems -/

/-- The plan constant `K` for `ipTime pl K`. -/
def ipnK (pl : IpPlan) : ℕ := 2000000 * ipnM pl + 5000000

theorem ipn_V0_size_le {x : IncProdInst} {t' : ℕ} (ht' : t' ≤ x.t) (hpos : IpnPos x.d) :
    Nat.size ((ipXs x.d ^ t' * x.L + ipYs x.d ^ t' * x.L) * x.Bd + 1) ≤
      3 * ipLog (incProdTask.pars x) := by
  have hlegs := ipn_pos_legs hpos
  have h1 : ipXs x.d ^ t' * x.L + ipYs x.d ^ t' * x.L ≤ incSize x.d x.t x.L := by
    rw [ipn_incSize_eq]
    have hX : ipXs x.d ^ t' ≤ ipXs x.d ^ x.t := Nat.pow_le_pow_right hlegs.1 ht'
    have hY : ipYs x.d ^ t' ≤ ipYs x.d ^ x.t := Nat.pow_le_pow_right hlegs.2.1 ht'
    have := Nat.mul_le_mul_right x.L hX
    have := Nat.mul_le_mul_right x.L hY
    omega
  set N := incSize x.d x.t x.L + x.Bd + 2
  have hbound : (ipXs x.d ^ t' * x.L + ipYs x.d ^ t' * x.L) * x.Bd + 1 < 2 ^ (3 * (Nat.log 2 N + 1)) := by
    have hN : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hN1 : 1 ≤ 2 ^ (Nat.log 2 N + 1) := Nat.one_le_two_pow
    have hmul : (ipXs x.d ^ t' * x.L + ipYs x.d ^ t' * x.L) * x.Bd ≤ N * N :=
      Nat.mul_le_mul (by omega) (by omega)
    calc (ipXs x.d ^ t' * x.L + ipYs x.d ^ t' * x.L) * x.Bd + 1
        ≤ N * N + 1 := by omega
      _ < (N + 1) * (N + 1) := by
          have : 1 ≤ N := by omega
          nlinarith
      _ ≤ 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) := Nat.mul_le_mul hN hN
      _ ≤ 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) :=
        Nat.le_mul_of_pos_right _ hN1
      _ = 2 ^ (3 * (Nat.log 2 N + 1)) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hp9 : (incProdTask.pars x).getD 9 0 = incSize x.d x.t x.L := rfl
  have hp8 : (incProdTask.pars x).getD 8 0 = x.Bd := rfl
  unfold ipLog; rw [hp9, hp8]
  exact Nat.size_le.2 hbound

theorem ipn_Mx_size_le {x : IncProdInst} {r : ℕ} (hr : r ≤ x.t) (hpos : IpnPos x.d) (hL : 1 ≤ x.L) :
    Nat.size (max (ipXs x.d * ipYs x.d) (ipZs x.d) ^ r) ≤ 4 * ipLog (incProdTask.pars x) := by
  have hlegs := ipn_pos_legs hpos
  set N := incSize x.d x.t x.L + x.Bd + 2
  have hXt : ipXs x.d ^ r ≤ incSize x.d x.t x.L := by
    rw [ipn_incSize_eq]
    have h1 : ipXs x.d ^ r ≤ ipXs x.d ^ x.t := Nat.pow_le_pow_right hlegs.1 hr
    have h2 : ipXs x.d ^ x.t ≤ ipXs x.d ^ x.t * x.L := Nat.le_mul_of_pos_right _ hL
    omega
  have hYt : ipYs x.d ^ r ≤ incSize x.d x.t x.L := by
    rw [ipn_incSize_eq]
    have h1 : ipYs x.d ^ r ≤ ipYs x.d ^ x.t := Nat.pow_le_pow_right hlegs.2.1 hr
    have h2 : ipYs x.d ^ x.t ≤ ipYs x.d ^ x.t * x.L := Nat.le_mul_of_pos_right _ hL
    omega
  have hZt : ipZs x.d ^ r ≤ incSize x.d x.t x.L := by
    rw [ipn_incSize_eq]
    have h1 : ipZs x.d ^ r ≤ ipZs x.d ^ x.t := Nat.pow_le_pow_right hlegs.2.2.1 hr
    have h2 : ipZs x.d ^ x.t ≤ ipZs x.d ^ x.t * (2 * x.L - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hMxr : max (ipXs x.d * ipYs x.d) (ipZs x.d) ^ r ≤ N ^ 2 := by
    rcases le_total (ipXs x.d * ipYs x.d) (ipZs x.d) with hle | hle
    · rw [max_eq_right hle]
      calc ipZs x.d ^ r ≤ N := by omega
        _ ≤ N ^ 2 := Nat.le_self_pow (by decide) N
    · rw [max_eq_left hle, mul_pow]
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hN : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hlt : max (ipXs x.d * ipYs x.d) (ipZs x.d) ^ r < 2 ^ (4 * (Nat.log 2 N + 1)) := by
    calc max (ipXs x.d * ipYs x.d) (ipZs x.d) ^ r ≤ N ^ 2 := hMxr
      _ < (2 ^ (Nat.log 2 N + 1)) ^ 2 := Nat.pow_lt_pow_left hN (by decide)
      _ = 2 ^ (2 * (Nat.log 2 N + 1)) := by rw [← pow_mul]; congr 1; ring
      _ ≤ 2 ^ (4 * (Nat.log 2 N + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp9 : (incProdTask.pars x).getD 9 0 = incSize x.d x.t x.L := rfl
  have hp8 : (incProdTask.pars x).getD 8 0 = x.Bd := rfl
  unfold ipLog; rw [hp9, hp8]
  exact Nat.size_le.2 hlt

/-- **Branch 1 (zero dimension, `1 ≤ x.t`).** -/
theorem ipn_time_zero (pl : IpPlan) (x : IncProdInst) (μ : ℕ → ℤ) (fr : ℕ)
    (hpre : x.Pre μ fr) (hval : pl.Valid) (ht : 1 ≤ x.t)
    (h0 : x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU = 0) :
    ipnZT x + 100 ≤ ipTime pl (ipnK pl) (incProdTask.pars x) := by
  have hpars := ipn_pars_eq x
  have hteff : ipTeff x.d x.t = x.t := by
    unfold ipTeff
    rw [if_neg]
    rintro ⟨a, b, c, d1, e, f⟩
    simp [a, b, c, d1, e, f] at h0
  have hC : ipZs x.d ^ x.t ≤ ipCost pl x.d x.us x.t := ipn_ipCost_ge_Z hpre hval x.t
  have hL : x.L ≤ (2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b x.L := ipn_L_le_Fm pl.conv x.L
  have hLg1 : 1 ≤ ipLog (incProdTask.pars x) := ipn_log_pos x
  have hlenZ : x.lenZ ≤ 2 * (ipCost pl x.d x.us x.t * (2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b x.L) := by
    rw [ipn_lenZ]
    have hZ : ipnZ1 x = ipZs x.d := rfl
    rw [hZ]
    calc ipZs x.d ^ x.t * (2 * x.L - 1) ≤ ipZs x.d ^ x.t * (2 * x.L) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (ipZs x.d ^ x.t * x.L) := by ring
      _ ≤ 2 * (ipCost pl x.d x.us x.t * (2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b x.L) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hC hL)
  have hpow : (if 2 ≤ ipnZ1 x then ppPowTime x.t else 0) ≤
      20 * (ipCost pl x.d x.us x.t * (2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b x.L) + 20 := by
    split_ifs with h2
    · unfold ppPowTime
      have hZ : ipnZ1 x = ipZs x.d := rfl
      have h1 : x.t ≤ ipZs x.d ^ x.t := le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by omega) x.t)
      have h2' : ipZs x.d ^ x.t ≤ ipCost pl x.d x.us x.t * (2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b x.L :=
        le_trans hC (Nat.le_mul_of_pos_right _ (ipn_Fm_pos pl.conv x.L))
      omega
    · omega
  unfold ipTime
  rw [hpars.1, hpars.2.1, hpars.2.2.1, hpars.2.2.2.1, hteff]
  have hLg3 : 1 ≤ ipLog (incProdTask.pars x) ^ 3 := Nat.one_le_pow _ _ hLg1
  set CF := ipCost pl x.d x.us x.t * (2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b x.L
  have hCF_le : CF ≤ ipLog (incProdTask.pars x) ^ 3 * CF := Nat.le_mul_of_pos_left _ hLg3
  have hK : 5000000 ≤ ipnK pl := by unfold ipnK; omega
  unfold ipnZT ipZeroTime
  nlinarith

theorem ipn_conv_hyps (pl : IpPlan) :
    pl.conv.Um.X * ipnMB pl.conv.Um ≤ ipnM pl ^ 2 ∧
    pl.conv.Vm.X * ipnMB pl.conv.Vm ≤ ipnM pl ^ 2 ∧
    pl.conv.Wm.X * ipnMB pl.conv.Wm ≤ ipnM pl ^ 2 ∧
    2 * pl.conv.b ≤ ipnM pl := by
  have h1 : 2 * pl.conv.b ≤ ipnM pl := by unfold ipnM; omega
  have hU : pl.conv.Um.X ≤ ipnM pl := by simp only [PpConv.Um, ppMatOf]; omega
  have hV : pl.conv.Vm.X ≤ ipnM pl := by simp only [PpConv.Vm, ppMatOf]; omega
  have hW : pl.conv.Wm.X ≤ ipnM pl := by simp only [PpConv.Wm, ppMatOf]; have := pl.conv.two_le; omega
  have hmU : ipnMB pl.conv.Um ≤ ipnM pl := by unfold ipnM; omega
  have hmV : ipnMB pl.conv.Vm ≤ ipnM pl := by unfold ipnM; omega
  have hmW : ipnMB pl.conv.Wm ≤ ipnM pl := by unfold ipnM; omega
  rw [sq]
  exact ⟨Nat.mul_le_mul hU hmU, Nat.mul_le_mul hV hmV, Nat.mul_le_mul hW hmW, h1⟩

theorem ipn_F0_hyps {M : ℕ} (hM : 10 ≤ M) :
    1 ≤ ipnF0.U.R ∧ 1 ≤ ipnF0.U.X ∧ ipnF0.U.R ≤ 1 ∧ ipnF0.U.X ≤ 1 ∧
    1 ≤ ipnF0.V.R ∧ 1 ≤ ipnF0.V.X ∧ ipnF0.V.R ≤ 1 ∧ ipnF0.V.X ≤ 1 ∧
    1 ≤ ipnF0.W.R ∧ 1 ≤ ipnF0.W.X ∧ ipnF0.W.R ≤ 1 ∧ ipnF0.W.X ≤ 1 ∧
    1 ≤ 1 ∧ 1 ≤ M ∧
    ipnF0.U.X * ipnMB ipnF0.U ≤ M ^ 2 ∧ ipnF0.V.X * ipnMB ipnF0.V ≤ M ^ 2 ∧
    ipnF0.W.X * ipnMB ipnF0.W ≤ M ^ 2 := by
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  simp [ipnF0, ipnMB]; omega

/-- **Branch 2 (`x.t = 0`).** -/
theorem ipn_time_t0 (pl : IpPlan) (x : IncProdInst) (μ : ℕ → ℤ) (fr : ℕ)
    (hpre : x.Pre μ fr) (ht : x.t = 0) :
    ipnT0T pl.conv x μ fr + 100 ≤ ipTime pl (ipnK pl) (incProdTask.pars x) := by
  have hpars := ipn_pars_eq x
  have hteff : ipTeff x.d x.t = 0 := by unfold ipTeff; rw [ht]; split_ifs <;> simp
  have hC1 : 1 ≤ ipCost pl x.d x.us 0 := ipn_ipCost_pos_t0 hpre
  have hLg1 : 1 ≤ ipLog (incProdTask.pars x) := ipn_log_pos x
  have hpos1 : IpnPos ipnOnes := ipnOnes_pos
  have hM10 : 10 ≤ ipnM pl := by unfold ipnM; omega
  have hToom : (ipToomWords pl.conv).length ≤ ipnM pl := by unfold ipnM; omega
  set A := ipnAOff ipnOnes 0 x fr
  have hnq0 : A.nq = 0 := by simp [A, ipnAOff, IpCA.nq]
  have hr0 : A.r = 0 := by simp [A, ipnAOff, IpCA.r]
  have hV0 : Nat.size (A.V0 + 1) ≤ 3 * ipLog (incProdTask.pars x) := by
    have h1 : A.V0 = (x.L + x.L) * x.Bd := by simp [A, ipnAOff, IpCA.V0, ipnOnes, ipXs, ipYs]
    rw [h1]
    set N := incSize x.d x.t x.L + x.Bd + 2
    have hLsz : x.L + x.L ≤ incSize x.d x.t x.L + 1 := by
      rw [ipn_incSize_eq, ht]; simp only [pow_zero, one_mul]; omega
    have hN : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hN1 : 1 ≤ 2 ^ (Nat.log 2 N + 1) := Nat.one_le_two_pow
    have hmul : (x.L + x.L) * x.Bd ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
    have hlt : (x.L + x.L) * x.Bd + 1 < 2 ^ (3 * (Nat.log 2 N + 1)) := by
      calc (x.L + x.L) * x.Bd + 1 ≤ N * N + 1 := by omega
        _ < (N + 1) * (N + 1) := by
          have : 1 ≤ N := by omega
          nlinarith
        _ ≤ 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) := Nat.mul_le_mul hN hN
        _ ≤ 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) * 2 ^ (Nat.log 2 N + 1) :=
          Nat.le_mul_of_pos_right _ hN1
        _ = 2 ^ (3 * (Nat.log 2 N + 1)) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have hp9 : (incProdTask.pars x).getD 9 0 = incSize x.d x.t x.L := rfl
    have hp8 : (incProdTask.pars x).getD 8 0 = x.Bd := rfl
    unfold ipLog; rw [hp9, hp8]; exact Nat.size_le.2 hlt
  have hMx : Nat.size (max (ipXs A.d * ipYs A.d) (ipZs A.d) ^ A.r) ≤ 4 * ipLog (incProdTask.pars x) := by
    rw [hr0, pow_zero]; simp; omega
  have hcore := ipn_core_time_le (A := A) (c := pl.conv) (F := ipnF0)
    (φ := fun i => (ipnX0 x μ).Φ.getD i 0) (M := ipnM pl) (C := ipCost pl x.d x.us 0)
    (Lg := ipLog (incProdTask.pars x)) hpos1 (fun hr1 => by omega) hLg1 hC1 hM10 hToom
    (ipn_F0_hyps hM10) (ipn_conv_hyps pl)
    (by rw [hnq0, hr0]; simpa using hC1)
    (by change ipTriv ipnOnes ≤ ipnM pl * ipCost pl x.d x.us 0; simp [ipTriv, ipnOnes, ipXs, ipYs, ipZs]; nlinarith)
    (by change 1 ≤ _ ∧ 1 ≤ _ ∧ 1 ≤ _; exact ⟨hC1, hC1, hC1⟩)
    (by change 2 ≤ _ ∧ 2 ≤ _ ∧ 2 ≤ _; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩)
    (by simp [A, ipnAOff])
    (ipn_clog_le_log_t0 ht hpre.L_pos) hV0 hMx
  unfold ipTime ipnT0T ipnK
  rw [hpars.1, hpars.2.1, hpars.2.2.1, hpars.2.2.2.1, hteff]
  dsimp only [A, ipnAOff, IpCA.m] at hcore
  set T_rhs := ipLog (incProdTask.pars x) ^ 3 * (ipCost pl x.d x.us 0 * (2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b x.L) + 1
  have hT1 : 1 ≤ T_rhs := by omega
  have hcore' : A.Tc pl.conv ipnF0 (fun i => (ipnX0 x μ).Φ.getD i 0) ≤ (1000000 * ipnM pl + 2000000) * T_rhs := hcore
  clear * - hcore' hT1
  nlinarith

theorem ipn_selT_le (pl : IpPlan) : ipnSelT pl.ents + 10 * pl.ents.length + 200 ≤ 200 * ipnM pl := by
  have hsum : ipnSelT pl.ents ≤ 120 * (pl.ents.map ipnEntConst).sum := by
    unfold ipnSelT
    induction pl.ents with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons]
      have : 20 * e.Φ.length + 120 ≤ 120 * ipnEntConst e := by unfold ipnEntConst; omega
      omega
  unfold ipnM; omega

theorem ipn_binPhi_getD {x : IncProdInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr) (i : ℕ) :
    x.Φ.getD i 0 = 0 ∨ x.Φ.getD i 0 = 1 := by
  by_cases hi : i < x.Φ.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hpre.binΦ _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl rfl

/-- **Branch 3 (normal branch, on-menu entry `j`).** -/
theorem ipn_time_ent (pl : IpPlan) (x : IncProdInst) (μ : ℕ → ℤ) (fr : ℕ)
    (hpre : x.Pre μ fr) (hval : pl.Valid) (ht : 1 ≤ x.t)
    (hpos_prod : x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU ≠ 0)
    (j : ℕ) (hj : j < pl.ents.length) (hdEq : pl.ents[j].d = x.d) (hΦEq : pl.ents[j].Φ = x.Φ) :
    ipnSelT pl.ents + 10 * pl.ents.length + 200 +
      ipnEntT pl.ents[j] pl.conv (ipTeff x.d x.t) x fr ≤
      ipTime pl (ipnK pl) (incProdTask.pars x) := by
  set e := pl.ents[j]
  have he : e ∈ pl.ents := List.getElem_mem hj
  have hok : e.Ok := hval e he
  have hpos : IpnPos x.d := ipn_pos_of_prod_ne_zero hpos_prod
  have hpos_e : IpnPos e.d := hdEq ▸ hpos
  have hpars := ipn_pars_eq x
  set t' := ipTeff x.d x.t
  have ht'_le : t' ≤ x.t := by dsimp only [t']; unfold ipTeff; split_ifs <;> omega
  have hC : e.cost t' ≤ ipCost pl x.d x.us t' := ipn_ipCost_ge_ent hpre he hdEq hΦEq t'
  have hC1 : 1 ≤ ipCost pl x.d x.us t' := ipn_ipCost_pos hpre hval hpos t'
  have hLg1 : 1 ≤ ipLog (incProdTask.pars x) := ipn_log_pos x
  have hM10 : 10 ≤ ipnM pl := by unfold ipnM; omega
  have hMe : ipnEntConst e ≤ ipnM pl := ipn_M_ge_ent he
  have hToom : (ipToomWords pl.conv).length ≤ ipnM pl := by unfold ipnM; omega
  set A := ipnAEnt e t' x fr
  have hlegs_e := ipn_ent_cost_ge_X hok hpos_e t'
  rw [hdEq] at hlegs_e
  have hlegs_t : ipXs x.d ^ t' ≤ ipCost pl x.d x.us t' ∧
      ipYs x.d ^ t' ≤ ipCost pl x.d x.us t' ∧ ipZs x.d ^ t' ≤ ipCost pl x.d x.us t' :=
    ⟨hlegs_e.1.trans hC, hlegs_e.2.1.trans hC, hlegs_e.2.2.trans hC⟩
  have htriv_e : ipTriv x.d ≤ ipnM pl := by
    have h1 : ipTriv e.d ≤ ipnEntConst e := by unfold ipnEntConst; omega
    rw [hdEq] at h1; omega
  have hX_M : ipXs x.d + 1 ≤ ipnM pl := by
    have h1 : ipXs x.d ≤ ipTriv x.d := by
      unfold ipTriv
      exact le_trans (le_trans (Nat.le_mul_of_pos_right _ (ipn_pos_legs hpos).2.1) (le_max_left _ _))
        (Nat.le_self_pow (by decide) _)
    have h2 : ipTriv e.d + 1 ≤ ipnEntConst e := by unfold ipnEntConst; omega
    rw [hdEq] at h2; omega
  have hY_M : ipYs x.d + 1 ≤ ipnM pl := by
    have h1 : ipYs x.d ≤ ipTriv x.d := by
      unfold ipTriv
      exact le_trans (le_trans (Nat.le_mul_of_pos_left _ (ipn_pos_legs hpos).1) (le_max_left _ _))
        (Nat.le_self_pow (by decide) _)
    have h2 : ipTriv e.d + 1 ≤ ipnEntConst e := by unfold ipnEntConst; omega
    rw [hdEq] at h2; omega
  have hZ_M : ipZs x.d + 1 ≤ ipnM pl := by
    have h1 : ipZs x.d ≤ ipTriv x.d := by
      unfold ipTriv
      exact le_trans (le_max_right _ _) (Nat.le_self_pow (by decide) _)
    have h2 : ipTriv e.d + 1 ≤ ipnEntConst e := by unfold ipnEntConst; omega
    rw [hdEq] at h2; omega
  have hF_hyps : 1 ≤ e.F.U.R ∧ 1 ≤ e.F.U.X ∧ e.F.U.R ≤ A.szF ∧ e.F.U.X ≤ A.szF ∧
      1 ≤ e.F.V.R ∧ 1 ≤ e.F.V.X ∧ e.F.V.R ≤ A.szF ∧ e.F.V.X ≤ A.szF ∧
      1 ≤ e.F.W.R ∧ 1 ≤ e.F.W.X ∧ e.F.W.R ≤ A.szF ∧ e.F.W.X ≤ A.szF ∧
      1 ≤ A.szF ∧ A.szF ≤ ipnM pl ∧
      e.F.U.X * ipnMB e.F.U ≤ ipnM pl ^ 2 ∧ e.F.V.X * ipnMB e.F.V ≤ ipnM pl ^ 2 ∧
      e.F.W.X * ipnMB e.F.W ≤ ipnM pl ^ 2 := by
    rcases hok with ⟨hs1, hFok, -, hUR1, hUX, hVX, hWR, -⟩
    have hVR : e.F.V.R = e.F.U.R := hFok.1
    have hWX : e.F.W.X = e.F.U.R := hFok.2.1
    have hsz_UR : e.F.U.R ≤ e.size := le_max_left _ _
    have hsz_UX : e.F.U.X ≤ e.size := by
      rw [hUX]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hsz_VX : e.F.V.X ≤ e.size := by
      rw [hVX]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hsz_WR : e.F.W.R ≤ e.size := by
      rw [hWR]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hUX1 : 1 ≤ e.F.U.X := by rw [hUX]; exact Nat.one_le_pow _ _ (ipn_pos_legs hpos_e).1
    have hVX1 : 1 ≤ e.F.V.X := by rw [hVX]; exact Nat.one_le_pow _ _ (ipn_pos_legs hpos_e).2.1
    have hWR1 : 1 ≤ e.F.W.R := by rw [hWR]; exact Nat.one_le_pow _ _ (ipn_pos_legs hpos_e).2.2.1
    have hszM : e.size ≤ ipnM pl := by
      have h1 : e.size ≤ ipnEntConst e := by unfold ipnEntConst; omega
      omega
    have hmU : ipnMB e.F.U ≤ ipnM pl := by
      have h1 : ipnMB e.F.U ≤ ipnEntConst e := by unfold ipnEntConst; omega
      omega
    have hmV : ipnMB e.F.V ≤ ipnM pl := by
      have h1 : ipnMB e.F.V ≤ ipnEntConst e := by unfold ipnEntConst; omega
      omega
    have hmW : ipnMB e.F.W ≤ ipnM pl := by
      have h1 : ipnMB e.F.W ≤ ipnEntConst e := by unfold ipnEntConst; omega
      omega
    have hszA : A.szF = e.size := rfl
    refine ⟨hUR1, hUX1, by omega, by omega, by omega, hVX1, by omega, by omega, hWR1, by omega,
      by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [sq]; exact Nat.mul_le_mul (hsz_UX.trans hszM) hmU
    · rw [sq]; exact Nat.mul_le_mul (hsz_VX.trans hszM) hmV
    · rw [sq]; exact Nat.mul_le_mul (by omega : e.F.W.X ≤ ipnM pl) hmW
  have hcostA : A.szF ^ A.nq * ipTriv A.d ^ A.r ≤ ipCost pl x.d x.us t' := by
    have : A.szF ^ A.nq * ipTriv A.d ^ A.r = e.cost t' := by
      simp [A, ipnAEnt, IpCA.nq, IpCA.r, IpEnt.cost, hdEq]
    rw [this]; exact hC
  have hcore := ipn_core_time_le (A := A) (c := pl.conv) (F := e.F)
    (φ := fun i => x.Φ.getD i 0) (M := ipnM pl) (C := ipCost pl x.d x.us t')
    (Lg := ipLog (incProdTask.pars x)) hpos (fun _ => ipn_binPhi_getD hpre) hLg1 hC1 hM10 hToom
    hF_hyps (ipn_conv_hyps pl) hcostA
    (le_trans htriv_e (Nat.le_mul_of_pos_right _ hC1))
    hlegs_t
    ⟨Nat.mul_le_mul hX_M hlegs_t.1, Nat.mul_le_mul hY_M hlegs_t.2.1, Nat.mul_le_mul hZ_M hlegs_t.2.2⟩
    (ipn_teff_le_log hpos hpre.L_pos) (ipn_clog_le_log hpos hpre.L_pos)
    (ipn_V0_size_le ht'_le hpos)
    (ipn_Mx_size_le (le_trans (Nat.mod_le _ _) ht'_le) hpos hpre.L_pos)
  have hsel := ipn_selT_le pl
  have hwords : (ipEntWords e).length ≤ ipnM pl := by
    have h1 : (ipEntWords e).length ≤ ipnEntConst e := by unfold ipnEntConst; omega
    omega
  unfold ipTime ipnEntT ipnK
  rw [hpars.1, hpars.2.1, hpars.2.2.1, hpars.2.2.2.1]
  dsimp only [A, ipnAEnt, IpCA.m] at hcore
  set T_rhs := ipLog (incProdTask.pars x) ^ 3 * (ipCost pl x.d x.us t' * (2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b x.L) + 1
  have hT1 : 1 ≤ T_rhs := by omega
  have hcore' : (ipnAEnt e t' x fr).Tc pl.conv e.F (fun i => x.Φ.getD i 0) ≤ (1000000 * ipnM pl + 2000000) * T_rhs := hcore
  clear * - hcore' hsel hwords hT1
  nlinarith

/-- **Branch 4 (normal branch, off-menu).** -/
theorem ipn_time_off (pl : IpPlan) (x : IncProdInst) (μ : ℕ → ℤ) (fr : ℕ)
    (hpre : x.Pre μ fr) (hval : pl.Valid) (ht : 1 ≤ x.t)
    (hpos_prod : x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU ≠ 0)
    (hno : ∀ e ∈ pl.ents, ¬ (e.d = x.d ∧ e.Φ = x.Φ)) :
    ipnSelT pl.ents + 10 * pl.ents.length + 200 +
      ipnOffT pl.conv (ipTeff x.d x.t) x fr ≤
      ipTime pl (ipnK pl) (incProdTask.pars x) := by
  have hpos : IpnPos x.d := ipn_pos_of_prod_ne_zero hpos_prod
  have hpars := ipn_pars_eq x
  set t' := ipTeff x.d x.t
  have ht'_pos : 1 ≤ t' := by dsimp only [t']; unfold ipTeff; split_ifs <;> omega
  have ht'_le : t' ≤ x.t := by dsimp only [t']; unfold ipTeff; split_ifs <;> omega
  have hC : ipTriv x.d ^ t' ≤ ipCost pl x.d x.us t' := ipn_ipCost_ge_triv hpre hno t'
  have hC1 : 1 ≤ ipCost pl x.d x.us t' := ipn_ipCost_pos hpre hval hpos t'
  have hLg1 : 1 ≤ ipLog (incProdTask.pars x) := ipn_log_pos x
  have hM10 : 10 ≤ ipnM pl := by unfold ipnM; omega
  have hToom : (ipToomWords pl.conv).length ≤ ipnM pl := by unfold ipnM; omega
  set A := ipnAOff x.d t' x fr
  have hnq0 : A.nq = 0 := Nat.div_eq_of_lt (by simp [A, ipnAOff])
  have hr_eq : A.r = t' := Nat.mod_eq_of_lt (by simp [A, ipnAOff])
  have hlegs := ipn_pos_legs hpos
  set Mx := max (ipXs x.d * ipYs x.d) (ipZs x.d)
  have hMx1 : 1 ≤ Mx := le_trans hlegs.2.2.1 (le_max_right _ _)
  have hX_Mx : ipXs x.d ≤ Mx := le_trans (Nat.le_mul_of_pos_right _ hlegs.2.1) (le_max_left _ _)
  have hY_Mx : ipYs x.d ≤ Mx := le_trans (Nat.le_mul_of_pos_left _ hlegs.1) (le_max_left _ _)
  have hZ_Mx : ipZs x.d ≤ Mx := le_max_right _ _
  have hMx_pow : Mx ^ (t' + 1) ≤ ipTriv x.d ^ t' := by
    have : ipTriv x.d ^ t' = Mx ^ (2 * t') := by unfold ipTriv; rw [← pow_mul]
    rw [this]; exact Nat.pow_le_pow_right hMx1 (by omega)
  have hpow_le : ∀ D : ℕ, 1 ≤ D → D ≤ Mx → (D + 1) * D ^ t' ≤ ipnM pl * ipCost pl x.d x.us t' := by
    intro D hD1 hDMx
    have h1 : (D + 1) * D ^ t' ≤ 2 * (Mx * Mx ^ t') := by
      have h2 : D + 1 ≤ 2 * Mx := by omega
      have h3 : D ^ t' ≤ Mx ^ t' := Nat.pow_le_pow_left hDMx t'
      calc (D + 1) * D ^ t' ≤ (2 * Mx) * Mx ^ t' := Nat.mul_le_mul h2 h3
        _ = 2 * (Mx * Mx ^ t') := by ring
    have h2 : Mx * Mx ^ t' ≤ ipTriv x.d ^ t' := by rw [← pow_succ']; exact hMx_pow
    nlinarith
  have hlegs_t : ipXs x.d ^ t' ≤ ipCost pl x.d x.us t' ∧
      ipYs x.d ^ t' ≤ ipCost pl x.d x.us t' ∧ ipZs x.d ^ t' ≤ ipCost pl x.d x.us t' := by
    have hMx_t : Mx ^ t' ≤ ipTriv x.d ^ t' := Nat.pow_le_pow_left (Nat.le_self_pow (by decide) _) t'
    exact ⟨(Nat.pow_le_pow_left hX_Mx t').trans (hMx_t.trans hC),
      (Nat.pow_le_pow_left hY_Mx t').trans (hMx_t.trans hC),
      (Nat.pow_le_pow_left hZ_Mx t').trans (hMx_t.trans hC)⟩
  have htriv_le : ipTriv x.d ≤ ipnM pl * ipCost pl x.d x.us t' := by
    have h1 : ipTriv x.d ≤ ipTriv x.d ^ t' := by
      calc ipTriv x.d = ipTriv x.d ^ 1 := (pow_one _).symm
        _ ≤ ipTriv x.d ^ t' := Nat.pow_le_pow_right hlegs.2.2.2 ht'_pos
    nlinarith
  have hcore := ipn_core_time_le (A := A) (c := pl.conv) (F := ipnF0)
    (φ := fun i => x.Φ.getD i 0) (M := ipnM pl) (C := ipCost pl x.d x.us t')
    (Lg := ipLog (incProdTask.pars x)) hpos (fun _ => ipn_binPhi_getD hpre) hLg1 hC1 hM10 hToom
    (ipn_F0_hyps hM10) (ipn_conv_hyps pl)
    (by rw [hnq0, hr_eq, pow_zero, one_mul]; exact hC)
    htriv_le hlegs_t
    ⟨hpow_le _ hlegs.1 hX_Mx, hpow_le _ hlegs.2.1 hY_Mx, hpow_le _ hlegs.2.2.1 hZ_Mx⟩
    (ipn_teff_le_log hpos hpre.L_pos) (ipn_clog_le_log hpos hpre.L_pos)
    (ipn_V0_size_le ht'_le hpos)
    (ipn_Mx_size_le (hr_eq ▸ ht'_le) hpos hpre.L_pos)
  have hsel := ipn_selT_le pl
  unfold ipTime ipnOffT ipnK
  rw [hpars.1, hpars.2.1, hpars.2.2.1, hpars.2.2.2.1]
  dsimp only [A, ipnAOff, IpCA.m] at hcore
  set T_rhs := ipLog (incProdTask.pars x) ^ 3 * (ipCost pl x.d x.us t' * (2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b x.L) + 1
  have hT1 : 1 ≤ T_rhs := by omega
  have hcore' : (ipnAOff x.d t' x fr).Tc pl.conv ipnF0 (fun i => x.Φ.getD i 0) ≤ (1000000 * ipnM pl + 2000000) * T_rhs := hcore
  clear * - hcore' hsel hT1
  nlinarith

end Modular
end APSPResearch

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# IP-N: polynomial need and `ipNative_exists_done`

Defines `ipnNeed pl ps : Need` as an explicit polynomial in `pqtG ps`, proves `PolyNeedN`,
bounds the word and space needs of every branch of `ipTopBody`, and closes `ipNative_exists`.
-/

namespace APSPResearch
namespace Modular

open Light

/-! ## Polynomial-in-`G` helper lemmas -/

/-- Extended plan constant (depends only on `pl`). -/
def ipnMP (pl : IpPlan) : ℕ :=
  ipnM pl + pl.conv.scale.toNat + ipOffEnd pl.conv +
    (pl.ents.map fun e => e.s + e.F.s.toNat + ipnPhiW e.Φ +
      e.d.BC + e.d.AB + e.d.AC + e.d.ACU + e.d.ABU + e.d.CU).sum + 10

theorem ipn_MP_ge_M (pl : IpPlan) : ipnM pl ≤ ipnMP pl := by unfold ipnMP; omega

theorem ipn_MP_ge_ent {pl : IpPlan} {e : IpEnt} (he : e ∈ pl.ents) :
    e.s + e.F.s.toNat + ipnPhiW e.Φ +
      e.d.BC + e.d.AB + e.d.AC + e.d.ACU + e.d.ABU + e.d.CU ≤ ipnMP pl := by
  have h1 := List.le_sum_of_mem (List.mem_map.2 ⟨e, he, rfl⟩ :
    (e.s + e.F.s.toNat + ipnPhiW e.Φ +
      e.d.BC + e.d.AB + e.d.AC + e.d.ACU + e.d.ABU + e.d.CU) ∈
      pl.ents.map fun e => e.s + e.F.s.toNat + ipnPhiW e.Φ +
        e.d.BC + e.d.AB + e.d.AC + e.d.ACU + e.d.ABU + e.d.CU)
  unfold ipnMP; omega

theorem ipn_pow_G {B M e j : ℕ} {ps : List ℕ} (hB : B ≤ M)
    (he : e ≤ j * (Nat.log 2 (pqtG ps) + 1)) :
    B ^ e ≤ 2 ^ (j * M) * pqtG ps ^ (j * M) := by
  have h2 : 2 ^ (Nat.log 2 (pqtG ps) + 1) ≤ 2 * pqtG ps := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.1 (pqtG_pos ps))
    omega
  calc B ^ e ≤ M ^ e := Nat.pow_le_pow_left hB e
    _ ≤ (2 ^ M) ^ e := Nat.pow_le_pow_left Nat.lt_two_pow_self.le e
    _ ≤ (2 ^ M) ^ (j * (Nat.log 2 (pqtG ps) + 1)) := Nat.pow_le_pow_right Nat.one_le_two_pow he
    _ = (2 ^ (Nat.log 2 (pqtG ps) + 1)) ^ (j * M) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (2 * pqtG ps) ^ (j * M) := Nat.pow_le_pow_left h2 _
    _ = 2 ^ (j * M) * pqtG ps ^ (j * M) := mul_pow _ _ _

theorem ipn_log_le_G (x : IncProdInst) :
    ipLog (incProdTask.pars x) ≤ 2 * (Nat.log 2 (pqtG (incProdTask.pars x)) + 1) := by
  set ps := incProdTask.pars x
  have h9 : incSize x.d x.t x.L + 1 ≤ pqtG ps := pqtG_getD ps 9
  have h8 : x.Bd + 1 ≤ pqtG ps := pqtG_getD ps 8
  have hG1 : 1 ≤ pqtG ps := pqtG_pos ps
  have hG : pqtG ps < 2 ^ (Nat.log 2 (pqtG ps) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hsum : incSize x.d x.t x.L + x.Bd + 2 < 2 ^ (2 * (Nat.log 2 (pqtG ps) + 1)) := by
    have h2 : 2 ≤ 2 ^ (Nat.log 2 (pqtG ps) + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (Nat.log 2 (pqtG ps) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc incSize x.d x.t x.L + x.Bd + 2 ≤ 2 * pqtG ps := by omega
      _ < 2 * 2 ^ (Nat.log 2 (pqtG ps) + 1) := Nat.mul_lt_mul_of_pos_left hG (by norm_num)
      _ ≤ 2 ^ (Nat.log 2 (pqtG ps) + 1) * 2 ^ (Nat.log 2 (pqtG ps) + 1) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (2 * (Nat.log 2 (pqtG ps) + 1)) := by rw [← pow_add, ← two_mul]
  have hlog : Nat.log 2 (incSize x.d x.t x.L + x.Bd + 2) < 2 * (Nat.log 2 (pqtG ps) + 1) :=
    Nat.log_lt_of_lt_pow (by omega) hsum
  have hp9 : ps.getD 9 0 = incSize x.d x.t x.L := rfl
  have hp8 : ps.getD 8 0 = x.Bd := rfl
  unfold ipLog; rw [hp9, hp8]; omega

theorem ipn_G_pars (x : IncProdInst) :
    let G := pqtG (incProdTask.pars x)
    1 ≤ G ∧ x.d.BC + 1 ≤ G ∧ x.d.AB + 1 ≤ G ∧ x.d.AC + 1 ≤ G ∧ x.d.ACU + 1 ≤ G ∧
    x.d.ABU + 1 ≤ G ∧ x.d.CU + 1 ≤ G ∧ x.t + 1 ≤ G ∧ x.L + 1 ≤ G ∧ x.Bd + 1 ≤ G ∧
    incSize x.d x.t x.L + 1 ≤ G :=
  ⟨pqtG_pos _, pqtG_getD (incProdTask.pars x) 0, pqtG_getD (incProdTask.pars x) 1,
   pqtG_getD (incProdTask.pars x) 2, pqtG_getD (incProdTask.pars x) 3,
   pqtG_getD (incProdTask.pars x) 4, pqtG_getD (incProdTask.pars x) 5,
   pqtG_getD (incProdTask.pars x) 6, pqtG_getD (incProdTask.pars x) 7,
   pqtG_getD (incProdTask.pars x) 8, pqtG_getD (incProdTask.pars x) 9⟩

/-- Helper: `C * G ^ a ≤ 2 ^ s * G ^ k` when `C ≤ 2 ^ s` and `a ≤ k`. -/
theorem ipn_poly_mono {C a s k G : ℕ} (hG : 1 ≤ G) (hC : C ≤ 2 ^ s) (ha : a ≤ k) :
    C * G ^ a ≤ 2 ^ s * G ^ k :=
  Nat.mul_le_mul hC (Nat.pow_le_pow_right hG ha)

theorem ipn_DD_le_G (x : IncProdInst) : ipnDD x ≤ pqtG (incProdTask.pars x) ^ 6 := by
  obtain ⟨-, h0, h1, h2, h3, h4, h5, -, -, -, -⟩ := ipn_G_pars x
  unfold ipnDD
  have h6 : (x.d.BC + 1) * (x.d.AB + 1) * (x.d.AC + 1) * (x.d.ACU + 1) * (x.d.ABU + 1) * (x.d.CU + 1) ≤
      pqtG (incProdTask.pars x) * pqtG (incProdTask.pars x) * pqtG (incProdTask.pars x) *
      pqtG (incProdTask.pars x) * pqtG (incProdTask.pars x) * pqtG (incProdTask.pars x) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3) h4) h5
  exact h6.trans (le_of_eq (by ring))

theorem ipn_ZW_le_G {x : IncProdInst} (hL : 1 ≤ x.L) :
    ipnZW x ≤ 10 * pqtG (incProdTask.pars x) ^ 6 := by
  set G := pqtG (incProdTask.pars x)
  obtain ⟨hG1, h0, -, h2, h3, -, h5, h6, h7, -, h9⟩ := ipn_G_pars x
  have hDD : ipnDD x ≤ G ^ 6 := ipn_DD_le_G x
  have hZ1 : ipnZ1 x ≤ G ^ 4 := by
    unfold ipnZ1
    have h4 : x.d.BC * x.d.AC * x.d.ACU * x.d.CU ≤ G * G * G * G :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
    exact h4.trans (le_of_eq (by ring))
  have hZt : ipnZ1 x ^ x.t ≤ G := by
    have h1 : ipnZ1 x ^ x.t ≤ incSize x.d x.t x.L := by
      rw [ipn_incSize_eq]
      have hZeq : ipnZ1 x = ipZs x.d := rfl
      rw [hZeq]
      have : ipZs x.d ^ x.t ≤ ipZs x.d ^ x.t * (2 * x.L - 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  have hZL : ipnZ1 x ^ x.t * (2 * x.L) ≤ 2 * G ^ 2 := by
    calc ipnZ1 x ^ x.t * (2 * x.L) = 2 * (ipnZ1 x ^ x.t * x.L) := by ring
      _ ≤ 2 * (G * G) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hZt (by omega))
      _ = 2 * G ^ 2 := by ring
  have hG_6 : G ≤ G ^ 6 := Nat.le_self_pow (by decide) G
  have hG2_6 : G ^ 2 ≤ G ^ 6 := Nat.pow_le_pow_right hG1 (by decide)
  have hG4_6 : G ^ 4 ≤ G ^ 6 := Nat.pow_le_pow_right hG1 (by decide)
  unfold ipnZW
  omega

theorem ipn_selW_le_G (pl : IpPlan) (x : IncProdInst) :
    ipnSelW pl.ents x ≤ 30 * ipnMP pl ^ 3 * pqtG (incProdTask.pars x) ^ 2 := by
  set G := pqtG (incProdTask.pars x)
  set M := ipnMP pl
  obtain ⟨hG1, h0, h1, h2, h3, h4, h5, h6, -, -, -⟩ := ipn_G_pars x
  have hM1 : 1 ≤ M := by unfold M ipnMP ipnM; omega
  have hlenM : pl.ents.length ≤ M := by
    have : pl.ents.length ≤ ipnM pl := by unfold ipnM; omega
    exact this.trans (ipn_MP_ge_M pl)
  have hitem : ∀ e ∈ pl.ents, ipnDimDiffW x.d e.d + ipnPhiW e.Φ ≤ 25 * M ^ 2 * G ^ 2 := by
    intro e he
    have hMe := ipn_MP_ge_ent he
    have hsq : ∀ a b : ℕ, a + 1 ≤ G → b ≤ M → (a + b + 1) ^ 2 ≤ 4 * M ^ 2 * G ^ 2 := fun a b ha hb => by
      have h1' : a + b + 1 ≤ 2 * M * G := by nlinarith
      calc (a + b + 1) ^ 2 ≤ (2 * M * G) ^ 2 := Nat.pow_le_pow_left h1' 2
        _ = 4 * M ^ 2 * G ^ 2 := by ring
    unfold ipnDimDiffW
    have b0 := hsq x.d.BC e.d.BC h0 (by omega)
    have b1 := hsq x.d.AB e.d.AB h1 (by omega)
    have b2 := hsq x.d.AC e.d.AC h2 (by omega)
    have b3 := hsq x.d.ACU e.d.ACU h3 (by omega)
    have b4 := hsq x.d.ABU e.d.ABU h4 (by omega)
    have b5 := hsq x.d.CU e.d.CU h5 (by omega)
    have bΦ : ipnPhiW e.Φ ≤ M ^ 2 * G ^ 2 := by
      have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
      have hG2 : 1 ≤ G ^ 2 := Nat.one_le_pow _ _ hG1
      have : M ≤ M ^ 2 * G ^ 2 := le_trans hM2 (Nat.le_mul_of_pos_right _ hG2)
      omega
    linarith
  have hsum : (pl.ents.map fun e => ipnDimDiffW x.d e.d + ipnPhiW e.Φ).sum ≤
      pl.ents.length * (25 * M ^ 2 * G ^ 2) := by
    have := List.sum_le_card_nsmul (pl.ents.map fun e => ipnDimDiffW x.d e.d + ipnPhiW e.Φ)
      (25 * M ^ 2 * G ^ 2) (fun y hy => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
        exact hitem e he)
    simpa [smul_eq_mul] using this
  have hsum2 : (pl.ents.map fun e => ipnDimDiffW x.d e.d + ipnPhiW e.Φ).sum ≤ 25 * M ^ 3 * G ^ 2 := by
    calc (pl.ents.map fun e => ipnDimDiffW x.d e.d + ipnPhiW e.Φ).sum
        ≤ pl.ents.length * (25 * M ^ 2 * G ^ 2) := hsum
      _ ≤ M * (25 * M ^ 2 * G ^ 2) := Nat.mul_le_mul_right _ hlenM
      _ = 25 * M ^ 3 * G ^ 2 := by ring
  have hM3G2 : M ≤ M ^ 3 * G ^ 2 := by
    have h1' : M ≤ M ^ 3 := Nat.le_self_pow (by decide) M
    exact le_trans h1' (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hG1))
  have hG_M3G2 : G ≤ M ^ 3 * G ^ 2 := by
    have h1' : G ≤ G ^ 2 := Nat.le_self_pow (by decide) G
    exact le_trans h1' (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hM1))
  unfold ipnSelW
  have h1' : 1 ≤ M ^ 3 * G ^ 2 := Nat.mul_pos (Nat.one_le_pow _ _ hM1) (Nat.one_le_pow _ _ hG1)
  linarith

/-! ## Core word and space need bounds in terms of `G = pqtG ps` -/

theorem ipn_tabW_le {d : ShareDims} {t G M : ℕ}
    (hG1 : 1 ≤ G) (_hM1 : 1 ≤ M)
    (hd : d.BC ≤ G ∧ d.AB ≤ G ∧ d.AC ≤ G ∧ d.ACU ≤ G ∧ d.ABU ≤ G ∧ d.CU ≤ G)
    (hX : ipXs d ≤ G ^ 4) (hY : ipYs d ≤ G ^ 3) (_hZ : ipZs d ≤ G ^ 4)
    (ht : t ≤ 4 * G)
    (hXt : (ipXs d + 1) ^ t ≤ 2 ^ 4 * G ^ 4)
    (hYt : (ipYs d + 1) ^ t ≤ 2 ^ 4 * G ^ 4)
    (hZt : (ipZs d + 1) ^ t ≤ 2 ^ 4 * G ^ 4) :
    ipTabW (ipVsAU d) + ipTabW (ipVsAV d) + ipTabW (ipVsAW d) + ipTabW (ipVsPW d) +
      ipTabW (ipVsTX d t) + ipTabW (ipVsTY d t) + ipTabW (ipVsTZ d t) ≤
      2 ^ 16 * G ^ 20 := by
  have hG4 : G ≤ G ^ 4 := Nat.le_self_pow (by decide) G
  have hG20 : ∀ k ≤ 20, G ^ k ≤ G ^ 20 := fun k hk => Nat.pow_le_pow_right hG1 hk
  -- Each block-1 entry has n = 1, m = 1, (m+1)^1 = 2, b ≤ G^4, c ≤ 2 * G^12
  have h1 : ∀ b c : ℕ, b ≤ G ^ 4 → c ≤ 2 * G ^ 12 →
      1 + b + (1 + 1) * (b * c * (1 + 1) ^ 1) ≤ 10 * G ^ 16 := fun b c hb hc => by
    have hbc : b * c ≤ 2 * G ^ 16 := by
      calc b * c ≤ G ^ 4 * (2 * G ^ 12) := Nat.mul_le_mul hb hc
        _ = 2 * G ^ 16 := by rw [← mul_assoc, mul_comm (G ^ 4) 2, mul_assoc, ← pow_add]
    have hG4_16 : G ^ 4 ≤ G ^ 16 := Nat.pow_le_pow_right hG1 (by decide)
    have h1_16 : 1 ≤ G ^ 16 := Nat.one_le_pow _ _ hG1
    nlinarith
  have hRG : ipXs d * ipYs d ≤ G ^ 7 := by
    calc ipXs d * ipYs d ≤ G ^ 4 * G ^ 3 := Nat.mul_le_mul hX hY
      _ = G ^ 7 := (pow_add G 4 3).symm
  have hAU : ipTabW (ipVsAU d) ≤ 20 * G ^ 16 := by
    simp only [ipVsAU, ipTabW]
    have a1 := h1 (ipYs d) (ipXs d) (hY.trans (Nat.pow_le_pow_right hG1 (by decide)))
      (le_trans hX (le_trans (Nat.pow_le_pow_right hG1 (by decide)) (by omega : G ^ 12 ≤ 2 * G ^ 12)))
    have a2 := h1 (ipXs d) (ipYs d * ipXs d + 1) hX (by
      have : ipYs d * ipXs d ≤ G ^ 7 := by rw [mul_comm]; exact hRG
      have : G ^ 7 ≤ G ^ 12 := Nat.pow_le_pow_right hG1 (by decide)
      have : 1 ≤ G ^ 12 := Nat.one_le_pow _ _ hG1
      omega)
    omega
  have hAV : ipTabW (ipVsAV d) ≤ 20 * G ^ 16 := by
    simp only [ipVsAV, ipTabW]
    have a1 := h1 (ipYs d) (ipYs d + 1) (hY.trans (Nat.pow_le_pow_right hG1 (by decide))) (by
      have : G ^ 3 ≤ G ^ 12 := Nat.pow_le_pow_right hG1 (by decide)
      have : 1 ≤ G ^ 12 := Nat.one_le_pow _ _ hG1
      omega)
    have a2 := h1 (ipXs d) (ipYs d * ipYs d) hX (by
      have : ipYs d * ipYs d ≤ G ^ 6 := by
        calc ipYs d * ipYs d ≤ G ^ 3 * G ^ 3 := Nat.mul_le_mul hY hY
          _ = G ^ 6 := (pow_add G 3 3).symm
      have : G ^ 6 ≤ G ^ 12 := Nat.pow_le_pow_right hG1 (by decide)
      omega)
    omega
  have hAW : ipTabW (ipVsAW d) ≤ 60 * G ^ 16 := by
    simp only [ipVsAW, ipTabW]
    have hd4 : ∀ u : ℕ, u ≤ G → u ≤ G ^ 4 := fun u hu => hu.trans hG4
    have hG12 : ∀ k ≤ 12, G ^ k ≤ G ^ 12 := fun k hk => Nat.pow_le_pow_right hG1 hk
    have a0 := h1 d.CU (ipXs d * ipYs d) (hd4 _ hd.2.2.2.2.2) (by have := hG12 7 (by decide); omega)
    have a1 := h1 d.ABU (ipYs d + 1) (hd4 _ hd.2.2.2.2.1) (by
      have := hG12 3 (by decide); have : 1 ≤ G ^ 12 := Nat.one_le_pow _ _ hG1; omega)
    have a2 := h1 d.ACU (d.CU * (ipXs d * ipYs d) + d.ABU * ipYs d) (hd4 _ hd.2.2.2.1) (by
      have p1 : d.CU * (ipXs d * ipYs d) ≤ G ^ 8 := by
        calc d.CU * (ipXs d * ipYs d) ≤ G * G ^ 7 := Nat.mul_le_mul hd.2.2.2.2.2 hRG
          _ = G ^ 8 := by rw [← pow_succ']
      have p2 : d.ABU * ipYs d ≤ G ^ 4 := by
        calc d.ABU * ipYs d ≤ G * G ^ 3 := Nat.mul_le_mul hd.2.2.2.2.1 hY
          _ = G ^ 4 := by rw [← pow_succ']
      have := hG12 8 (by decide); have := hG12 4 (by decide); omega)
    have a3 := h1 d.AC (d.ACU * d.CU * (ipXs d * ipYs d) + d.ACU * d.ABU * ipYs d) (hd4 _ hd.2.2.1) (by
      have p1 : d.ACU * d.CU * (ipXs d * ipYs d) ≤ G ^ 9 := by
        calc d.ACU * d.CU * (ipXs d * ipYs d) ≤ G * G * G ^ 7 :=
              Nat.mul_le_mul (Nat.mul_le_mul hd.2.2.2.1 hd.2.2.2.2.2) hRG
          _ = G ^ 9 := by ring
      have p2 : d.ACU * d.ABU * ipYs d ≤ G ^ 5 := by
        calc d.ACU * d.ABU * ipYs d ≤ G * G * G ^ 3 :=
              Nat.mul_le_mul (Nat.mul_le_mul hd.2.2.2.1 hd.2.2.2.2.1) hY
          _ = G ^ 5 := by ring
      have := hG12 9 (by decide); have := hG12 5 (by decide); omega)
    have a4 := h1 d.AB (d.AC * d.ACU * d.ABU * ipYs d + d.ABU) (hd4 _ hd.2.1) (by
      have p1 : d.AC * d.ACU * d.ABU * ipYs d ≤ G ^ 6 := by
        calc d.AC * d.ACU * d.ABU * ipYs d ≤ G * G * G * G ^ 3 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd.2.2.1 hd.2.2.2.1) hd.2.2.2.2.1) hY
          _ = G ^ 6 := by ring
      have := hG12 6 (by decide); have : G ≤ G ^ 12 := Nat.le_self_pow (by decide) G; omega)
    have a5 := h1 d.BC (d.AC * d.ACU * d.CU * (ipXs d * ipYs d) + d.AB * d.ABU) (hd4 _ hd.1) (by
      have p1 : d.AC * d.ACU * d.CU * (ipXs d * ipYs d) ≤ G ^ 10 := by
        calc d.AC * d.ACU * d.CU * (ipXs d * ipYs d) ≤ G * G * G * G ^ 7 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd.2.2.1 hd.2.2.2.1) hd.2.2.2.2.2) hRG
          _ = G ^ 10 := by ring
      have p2 : d.AB * d.ABU ≤ G ^ 2 := by
        calc d.AB * d.ABU ≤ G * G := Nat.mul_le_mul hd.2.1 hd.2.2.2.2.1
          _ = G ^ 2 := by ring
      have := hG12 10 (by decide); have := hG12 2 (by decide); omega)
    omega
  have hPW : ipTabW (ipVsPW d) ≤ 60 * G ^ 16 := by
    simp only [ipVsPW, ipTabW]
    have hd4 : ∀ u : ℕ, u ≤ G → u ≤ G ^ 4 := fun u hu => hu.trans hG4
    have hG12 : ∀ k ≤ 12, G ^ k ≤ G ^ 12 := fun k hk => Nat.pow_le_pow_right hG1 hk
    have a0 := h1 d.CU 1 (hd4 _ hd.2.2.2.2.2) (by have : 1 ≤ G ^ 12 := Nat.one_le_pow _ _ hG1; omega)
    have a1 := h1 d.ABU d.CU (hd4 _ hd.2.2.2.2.1) (by have : G ≤ G ^ 12 := Nat.le_self_pow (by decide) G; omega)
    have a2 := h1 d.ACU (d.ABU * d.CU) (hd4 _ hd.2.2.2.1) (by
      have : d.ABU * d.CU ≤ G ^ 2 := by
        calc d.ABU * d.CU ≤ G * G := Nat.mul_le_mul hd.2.2.2.2.1 hd.2.2.2.2.2
          _ = G ^ 2 := by ring
      have := hG12 2 (by decide); omega)
    have a3 := h1 d.AC 0 (hd4 _ hd.2.2.1) (Nat.zero_le _)
    have a4 := h1 d.AB 0 (hd4 _ hd.2.1) (Nat.zero_le _)
    have a5 := h1 d.BC 0 (hd4 _ hd.1) (Nat.zero_le _)
    omega
  -- Position tables: each entry has n = t ≤ 4 * G, b ≤ G, c ≤ G^3, (m+1)^t ≤ 16 * G^4
  have hp : ∀ b c m : ℕ, b ≤ G → c ≤ G ^ 3 → (m + 1) ^ t ≤ 2 ^ 4 * G ^ 4 →
      t + b + (t + 1) * (b * c * (m + 1) ^ t) ≤ 128 * G ^ 10 := fun b c m hb hc hm => by
    have ht1 : t + 1 ≤ 5 * G := by omega
    have hbc : b * c ≤ G ^ 4 := by
      calc b * c ≤ G * G ^ 3 := Nat.mul_le_mul hb hc
        _ = G ^ 4 := by rw [← pow_succ']
    have hprod : (t + 1) * (b * c * (m + 1) ^ t) ≤ 80 * G ^ 9 := by
      calc (t + 1) * (b * c * (m + 1) ^ t)
          ≤ (5 * G) * (G ^ 4 * (2 ^ 4 * G ^ 4)) := Nat.mul_le_mul ht1 (Nat.mul_le_mul hbc hm)
        _ = 80 * G ^ 9 := by ring
    have h1' : G ≤ G ^ 10 := Nat.le_self_pow (by decide) G
    have h9' : G ^ 9 ≤ G ^ 10 := Nat.pow_le_pow_right hG1 (by decide)
    omega
  have hTX : ipTabW (ipVsTX d t) ≤ 512 * G ^ 10 := by
    simp only [ipVsTX, ipTabW]
    have a1 := hp d.ABU 1 (ipXs d) hd.2.2.2.2.1 (Nat.one_le_pow _ _ hG1) hXt
    have a2 := hp d.ACU d.ABU (ipXs d) hd.2.2.2.1 (hd.2.2.2.2.1.trans (Nat.le_self_pow (by decide) G)) hXt
    have a3 := hp d.AC (d.ACU * d.ABU) (ipXs d) hd.2.2.1 (by
      calc d.ACU * d.ABU ≤ G * G := Nat.mul_le_mul hd.2.2.2.1 hd.2.2.2.2.1
        _ ≤ G * G * G := Nat.le_mul_of_pos_right _ hG1
        _ = G ^ 3 := by ring) hXt
    have a4 := hp d.AB (d.AC * d.ACU * d.ABU) (ipXs d) hd.2.1 (by
      calc d.AC * d.ACU * d.ABU ≤ G * G * G :=
            Nat.mul_le_mul (Nat.mul_le_mul hd.2.2.1 hd.2.2.2.1) hd.2.2.2.2.1
        _ = G ^ 3 := by ring) hXt
    omega
  have hTY : ipTabW (ipVsTY d t) ≤ 384 * G ^ 10 := by
    simp only [ipVsTY, ipTabW]
    have a1 := hp d.ABU 1 (ipYs d) hd.2.2.2.2.1 (Nat.one_le_pow _ _ hG1) hYt
    have a2 := hp d.AB d.ABU (ipYs d) hd.2.1 (hd.2.2.2.2.1.trans (Nat.le_self_pow (by decide) G)) hYt
    have a3 := hp d.BC (d.AB * d.ABU) (ipYs d) hd.1 (by
      calc d.AB * d.ABU ≤ G * G := Nat.mul_le_mul hd.2.1 hd.2.2.2.2.1
        _ ≤ G * G * G := Nat.le_mul_of_pos_right _ hG1
        _ = G ^ 3 := by ring) hYt
    omega
  have hTZ : ipTabW (ipVsTZ d t) ≤ 512 * G ^ 10 := by
    simp only [ipVsTZ, ipTabW]
    have a1 := hp d.CU 1 (ipZs d) hd.2.2.2.2.2 (Nat.one_le_pow _ _ hG1) hZt
    have a2 := hp d.ACU d.CU (ipZs d) hd.2.2.2.1 (hd.2.2.2.2.2.trans (Nat.le_self_pow (by decide) G)) hZt
    have a3 := hp d.AC (d.ACU * d.CU) (ipZs d) hd.2.2.1 (by
      calc d.ACU * d.CU ≤ G * G := Nat.mul_le_mul hd.2.2.2.1 hd.2.2.2.2.2
        _ ≤ G * G * G := Nat.le_mul_of_pos_right _ hG1
        _ = G ^ 3 := by ring) hZt
    have a4 := hp d.BC (d.AC * d.ACU * d.CU) (ipZs d) hd.1 (by
      calc d.AC * d.ACU * d.CU ≤ G * G * G :=
            Nat.mul_le_mul (Nat.mul_le_mul hd.2.2.1 hd.2.2.2.1) hd.2.2.2.2.2
        _ = G ^ 3 := by ring) hZt
    omega
  have h16_20 := hG20 16 (by decide)
  have h10_20 := hG20 10 (by decide)
  omega

/-- Unified polynomial bound on `A.Wc c F φ` and `(A.feT c - fr) + A.C4 c F φ`. -/
theorem ipn_core_need_le {A : IpCA} {c : PpConv} {F : PpFormula} {φ : ℕ → ℤ}
    {M : ℕ} {ps : List ℕ} {fr : ℕ}
    (hpos : IpnPos A.d) (hφ : 1 ≤ A.r → ∀ i, φ i = 0 ∨ φ i = 1)
    (hM : 10 ≤ M)
    (hdG : A.d.BC ≤ pqtG ps ∧ A.d.AB ≤ pqtG ps ∧ A.d.AC ≤ pqtG ps ∧
      A.d.ACU ≤ pqtG ps ∧ A.d.ABU ≤ pqtG ps ∧ A.d.CU ≤ pqtG ps)
    (hLG : A.L ≤ pqtG ps) (hBdG : A.Bd ≤ pqtG ps)
    (hfr : A.fr ≤ fr + M)
    (hoff : ipOffEnd c ≤ M) (hscale : c.scale.toNat ≤ M) (hbM : 2 * c.b ≤ M)
    (hcm : ipnMB c.Um ≤ M ∧ ipnMB c.Vm ≤ M ∧ ipnMB c.Wm ≤ M)
    (hFA : A.s ≤ pqtG ps + M ∧ A.RF ≤ M ∧ A.XF ≤ M ∧ A.YF ≤ M ∧ A.ZF ≤ M ∧
      A.scF ≤ M ∧ A.szF ≤ M ∧
      F.U.X * ipnMB F.U ≤ M ^ 2 ∧ F.V.X * ipnMB F.V ≤ M ^ 2 ∧ F.W.X * ipnMB F.W ≤ M ^ 2 ∧
      ipnMB F.U ≤ M ∧ ipnMB F.V ≤ M ∧ ipnMB F.W ≤ M)
    (htLg : A.t ≤ 2 * (Nat.log 2 (pqtG ps) + 1))
    (hmLg : A.m c ≤ 2 * (Nat.log 2 (pqtG ps) + 1))
    (hlegs_t : ipXs A.d ^ A.t ≤ pqtG ps ∧ ipYs A.d ^ A.t ≤ pqtG ps ∧ ipZs A.d ^ A.t ≤ pqtG ps)
    (hMxr : max (ipXs A.d * ipYs A.d) (ipZs A.d) ^ A.r ≤ 4 * pqtG ps ^ 2) :
    A.Wc c F φ ≤ 2 ^ (28 * M + 70) * pqtG ps ^ (28 * M + 70) ∧
    A.feT c + A.C4 c F φ ≤ fr + 2 ^ (28 * M + 70) * pqtG ps ^ (28 * M + 70) := by
  set G := pqtG ps
  have hG1 : 1 ≤ G := pqtG_pos ps
  have hM1 : 1 ≤ M := by omega
  have hlogG : Nat.log 2 G + 1 ≤ 2 * G := by
    have := Nat.log_le_self 2 G; omega
  have htG : A.t ≤ 4 * G := by omega
  have hmG : A.m c ≤ 4 * G := by omega
  have hnqLg : A.nq ≤ 2 * (Nat.log 2 G + 1) := le_trans (Nat.div_le_self _ _) htLg
  have hrLg : A.r ≤ 2 * (Nat.log 2 G + 1) := le_trans (Nat.mod_le _ _) htLg
  have hX4 : ipXs A.d ≤ G ^ 4 := by
    unfold ipXs
    calc A.d.AB * A.d.AC * A.d.ACU * A.d.ABU ≤ G * G * G * G :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hdG.2.1 hdG.2.2.1) hdG.2.2.2.1) hdG.2.2.2.2.1
      _ = G ^ 4 := by ring
  have hY3 : ipYs A.d ≤ G ^ 3 := by
    unfold ipYs
    calc A.d.BC * A.d.AB * A.d.ABU ≤ G * G * G :=
          Nat.mul_le_mul (Nat.mul_le_mul hdG.1 hdG.2.1) hdG.2.2.2.2.1
      _ = G ^ 3 := by ring
  have hZ4 : ipZs A.d ≤ G ^ 4 := by
    unfold ipZs
    calc A.d.BC * A.d.AC * A.d.ACU * A.d.CU ≤ G * G * G * G :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hdG.1 hdG.2.2.1) hdG.2.2.2.1) hdG.2.2.2.2.2
      _ = G ^ 4 := by ring
  have hRG7 : A.RG ≤ G ^ 7 := by
    unfold IpCA.RG
    calc ipXs A.d * ipYs A.d ≤ G ^ 4 * G ^ 3 := Nat.mul_le_mul hX4 hY3
      _ = G ^ 7 := (pow_add G 4 3).symm
  have hMx7 : A.Mx ≤ G ^ 7 := by
    unfold IpCA.Mx; exact max_le hRG7 (hZ4.trans (Nat.pow_le_pow_right hG1 (by decide)))
  have hN6 : ipN6 A.d ≤ G ^ 6 := by
    unfold ipN6
    calc A.d.BC * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU * A.d.CU ≤ G * G * G * G * G * G :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hdG.1 hdG.2.1)
            hdG.2.2.1) hdG.2.2.2.1) hdG.2.2.2.2.1) hdG.2.2.2.2.2
      _ = G ^ 6 := by ring
  have h2t : 2 ^ A.t ≤ 2 ^ 2 * G ^ 2 := by
    have := ipn_pow_G (B := 2) (M := 2) (e := A.t) (j := 2) (ps := ps) le_rfl htLg
    have h2' : 2 ^ (2 * (Nat.log 2 G + 1)) ≤ 4 * G ^ 2 := by
      have h2G : 2 ^ (Nat.log 2 G + 1) ≤ 2 * G := by
        rw [pow_succ]; have := Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.1 hG1); omega
      calc 2 ^ (2 * (Nat.log 2 G + 1)) = (2 ^ (Nat.log 2 G + 1)) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ (2 * G) ^ 2 := Nat.pow_le_pow_left h2G 2
        _ = 4 * G ^ 2 := by ring
    exact (Nat.pow_le_pow_right (by norm_num) htLg).trans h2'
  have h2r : 2 ^ A.r ≤ 2 ^ 2 * G ^ 2 := (Nat.pow_le_pow_right (by norm_num) (Nat.mod_le _ _)).trans h2t
  have hpow1 : ∀ D : ℕ, 1 ≤ D → D ^ A.t ≤ G → (D + 1) ^ A.t ≤ 2 ^ 4 * G ^ 4 := fun D hD1 hDt => by
    calc (D + 1) ^ A.t ≤ (2 * D) ^ A.t := Nat.pow_le_pow_left (by omega) A.t
      _ = 2 ^ A.t * D ^ A.t := mul_pow 2 D A.t
      _ ≤ (2 ^ 2 * G ^ 2) * G := Nat.mul_le_mul h2t hDt
      _ = 2 ^ 2 * (G ^ 2 * G) := by ring
      _ ≤ 2 ^ 4 * G ^ 4 := by
          have h1 : G ^ 2 * G ≤ G ^ 4 := by
            calc G ^ 2 * G = G ^ 3 := by ring
              _ ≤ G ^ 4 := Nat.pow_le_pow_right hG1 (by decide)
          exact Nat.mul_le_mul (by norm_num) h1
  have hlegs1 := ipn_pos_legs hpos
  have hMq : ∀ B : ℕ, B ≤ M → B ^ A.nq ≤ 2 ^ (2 * M) * G ^ (2 * M) := fun B hB =>
    ipn_pow_G hB hnqLg
  have hMm : ∀ B : ℕ, B ≤ M → B ^ A.m c ≤ 2 ^ (2 * M) * G ^ (2 * M) := fun B hB =>
    ipn_pow_G hB hmLg
  have hFm : A.Fm c ≤ 2 ^ (2 * M) * G ^ (2 * M) := hMm (2 * c.b - 1) (by omega)
  have hbm : c.b ^ A.m c ≤ 2 ^ (2 * M) * G ^ (2 * M) := hMm c.b (by omega)
  have hscm : c.scale.toNat ^ A.m c ≤ 2 ^ (2 * M) * G ^ (2 * M) := hMm c.scale.toNat hscale
  have hRG_r : A.RG ^ A.r ≤ 4 * G ^ 2 :=
    (Nat.pow_le_pow_left (le_max_left _ _) A.r).trans hMxr
  have hMx_r : A.Mx ^ A.r ≤ 4 * G ^ 2 := hMxr
  -- Tsz, Sz, Dv
  have hTsz : A.Tsz c ≤ 2 ^ (4 * M + 2) * G ^ (4 * M + 2) := by
    unfold IpCA.Tsz
    calc A.RF ^ A.nq * A.RG ^ A.r * (2 * c.b - 1) ^ A.m c
        ≤ (2 ^ (2 * M) * G ^ (2 * M)) * (4 * G ^ 2) * (2 ^ (2 * M) * G ^ (2 * M)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (hMq A.RF hFA.2.1) hRG_r) hFm
      _ = 2 ^ (4 * M + 2) * G ^ (4 * M + 2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; ring_nf
  have hSz : A.Sz c ≤ 2 ^ (4 * M + 2) * G ^ (4 * M + 2) := by
    unfold IpCA.Sz
    calc A.szF ^ A.nq * A.Mx ^ A.r * (2 * c.b - 1) ^ A.m c
        ≤ (2 ^ (2 * M) * G ^ (2 * M)) * (4 * G ^ 2) * (2 ^ (2 * M) * G ^ (2 * M)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (hMq A.szF hFA.2.2.2.2.2.2.1) hMx_r) hFm
      _ = 2 ^ (4 * M + 2) * G ^ (4 * M + 2) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; ring_nf
  have hDv : A.Dv c ≤ 2 ^ (4 * M) * G ^ (4 * M) := by
    unfold IpCA.Dv
    calc A.scF ^ A.nq * c.scale.toNat ^ A.m c
        ≤ (2 ^ (2 * M) * G ^ (2 * M)) * (2 ^ (2 * M) * G ^ (2 * M)) :=
          Nat.mul_le_mul (hMq A.scF hFA.2.2.2.2.2.1) hscm
      _ = 2 ^ (4 * M) * G ^ (4 * M) := by ring_nf
  -- Bv
  have hV0 : A.V0 + 1 ≤ 3 * G ^ 3 := by
    unfold IpCA.V0
    have h1 : (ipXs A.d ^ A.t * A.L + ipYs A.d ^ A.t * A.L) * A.Bd ≤ 2 * G ^ 3 := by
      have a1 : ipXs A.d ^ A.t * A.L ≤ G ^ 2 := by
        calc ipXs A.d ^ A.t * A.L ≤ G * G := Nat.mul_le_mul hlegs_t.1 hLG
          _ = G ^ 2 := by ring
      have a2 : ipYs A.d ^ A.t * A.L ≤ G ^ 2 := by
        calc ipYs A.d ^ A.t * A.L ≤ G * G := Nat.mul_le_mul hlegs_t.2.1 hLG
          _ = G ^ 2 := by ring
      calc (ipXs A.d ^ A.t * A.L + ipYs A.d ^ A.t * A.L) * A.Bd
          ≤ (G ^ 2 + G ^ 2) * G := Nat.mul_le_mul (by omega) hBdG
        _ = 2 * G ^ 3 := by ring
    have : 1 ≤ G ^ 3 := Nat.one_le_pow _ _ hG1
    omega
  have hBeta : ∀ (proj : PpFormula → PpMat),
      (proj F).X * ipnMB (proj F) ≤ M ^ 2 →
      (1 ≤ A.r → (proj (ipGF A.d φ)).X * ipnMB (proj (ipGF A.d φ)) ≤ 2 * A.Mx ^ 3) →
      (proj (ppToomF c)).X * ipnMB (proj (ppToomF c)) ≤ M ^ 2 →
      ipnBeta ipnMB ((A.Fs c F φ).map proj) ≤ 2 ^ (8 * M + 8) * G ^ (8 * M + 8) := by
    intro proj hpF hpG hpC
    have heq : ipnBeta ipnMB ((A.Fs c F φ).map proj) =
        ((proj F).X * ipnMB (proj F)) ^ A.nq *
        ((proj (ipGF A.d φ)).X * ipnMB (proj (ipGF A.d φ))) ^ A.r *
        ((proj (ppToomF c)).X * ipnMB (proj (ppToomF c))) ^ A.m c := by
      simp [IpCA.Fs, ipFs, ipnBeta, List.map_append, List.map_replicate, List.prod_append,
        List.prod_replicate, mul_assoc]
    rw [heq]
    have p1 : ((proj F).X * ipnMB (proj F)) ^ A.nq ≤ 2 ^ (4 * M) * G ^ (4 * M) := by
      calc ((proj F).X * ipnMB (proj F)) ^ A.nq ≤ (M ^ 2) ^ A.nq := Nat.pow_le_pow_left hpF _
        _ = (M ^ A.nq) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (2 ^ (2 * M) * G ^ (2 * M)) ^ 2 := Nat.pow_le_pow_left (hMq M le_rfl) 2
        _ = 2 ^ (4 * M) * G ^ (4 * M) := by ring_nf
    have p2 : ((proj (ipGF A.d φ)).X * ipnMB (proj (ipGF A.d φ))) ^ A.r ≤ 2 ^ 8 * G ^ 8 := by
      rcases Nat.eq_zero_or_pos A.r with hr0 | hr1
      · rw [hr0, pow_zero]; exact Nat.mul_pos (by norm_num) (Nat.one_le_pow _ _ hG1)
      · calc ((proj (ipGF A.d φ)).X * ipnMB (proj (ipGF A.d φ))) ^ A.r
            ≤ (2 * A.Mx ^ 3) ^ A.r := Nat.pow_le_pow_left (hpG hr1) _
          _ = 2 ^ A.r * (A.Mx ^ A.r) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm 3 A.r, pow_mul]
          _ ≤ (2 ^ 2 * G ^ 2) * (4 * G ^ 2) ^ 3 := Nat.mul_le_mul h2r (Nat.pow_le_pow_left hMx_r 3)
          _ = 2 ^ 8 * G ^ 8 := by ring_nf
    have p3 : ((proj (ppToomF c)).X * ipnMB (proj (ppToomF c))) ^ A.m c ≤ 2 ^ (4 * M) * G ^ (4 * M) := by
      calc ((proj (ppToomF c)).X * ipnMB (proj (ppToomF c))) ^ A.m c
          ≤ (M ^ 2) ^ A.m c := Nat.pow_le_pow_left hpC _
        _ = (M ^ A.m c) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (2 ^ (2 * M) * G ^ (2 * M)) ^ 2 := Nat.pow_le_pow_left (hMm M le_rfl) 2
        _ = 2 ^ (4 * M) * G ^ (4 * M) := by ring_nf
    calc ((proj F).X * ipnMB (proj F)) ^ A.nq *
          ((proj (ipGF A.d φ)).X * ipnMB (proj (ipGF A.d φ))) ^ A.r *
          ((proj (ppToomF c)).X * ipnMB (proj (ppToomF c))) ^ A.m c
        ≤ (2 ^ (4 * M) * G ^ (4 * M)) * (2 ^ 8 * G ^ 8) * (2 ^ (4 * M) * G ^ (4 * M)) :=
          Nat.mul_le_mul (Nat.mul_le_mul p1 p2) p3
      _ = 2 ^ (8 * M + 8) * G ^ (8 * M + 8) := by ring_nf
  have hG_bound : 1 ≤ A.r →
      (ipGU A.d).X * ipnMB (ipGU A.d) ≤ 2 * A.Mx ^ 3 ∧
      (ipGV A.d).X * ipnMB (ipGV A.d) ≤ 2 * A.Mx ^ 3 ∧
      (ipGW A.d φ).X * ipnMB (ipGW A.d φ) ≤ 2 * A.Mx ^ 3 := fun hr1 => by
    have hMB := ipn_MB_G_le hpos (hφ hr1)
    have hMx1 : 1 ≤ A.Mx := le_trans hlegs1.2.2.1 (le_max_right _ _)
    have hRG' : ipXs A.d * ipYs A.d ≤ A.Mx := le_max_left _ _
    have hX' : ipXs A.d ≤ A.Mx := le_trans (Nat.le_mul_of_pos_right _ hlegs1.2.1) hRG'
    have hY' : ipYs A.d ≤ A.Mx := le_trans (Nat.le_mul_of_pos_left _ hlegs1.1) hRG'
    have hZ' : ipZs A.d ≤ A.Mx := le_max_right _ _
    refine ⟨?_, ?_, ?_⟩
    · have h1 : ipnMB (ipGU A.d) ≤ 2 * A.Mx ^ 2 := by
        have : ipXs A.d * ipYs A.d * ipXs A.d ≤ A.Mx * A.Mx := Nat.mul_le_mul hRG' hX'
        have : 1 ≤ A.Mx * A.Mx := Nat.mul_pos hMx1 hMx1
        rw [sq]; omega
      have h2 : (ipGU A.d).X ≤ A.Mx := by simpa [ipGU, ppMatOf] using hX'
      calc (ipGU A.d).X * ipnMB (ipGU A.d) ≤ A.Mx * (2 * A.Mx ^ 2) := Nat.mul_le_mul h2 h1
        _ = 2 * A.Mx ^ 3 := by ring
    · have h1 : ipnMB (ipGV A.d) ≤ 2 * A.Mx ^ 2 := by
        have : ipXs A.d * ipYs A.d * ipYs A.d ≤ A.Mx * A.Mx := Nat.mul_le_mul hRG' hY'
        have : 1 ≤ A.Mx * A.Mx := Nat.mul_pos hMx1 hMx1
        rw [sq]; omega
      have h2 : (ipGV A.d).X ≤ A.Mx := by simpa [ipGV, ppMatOf] using hY'
      calc (ipGV A.d).X * ipnMB (ipGV A.d) ≤ A.Mx * (2 * A.Mx ^ 2) := Nat.mul_le_mul h2 h1
        _ = 2 * A.Mx ^ 3 := by ring
    · have h1 : ipnMB (ipGW A.d φ) ≤ 2 * A.Mx ^ 2 := by
        have : ipZs A.d * (ipXs A.d * ipYs A.d) ≤ A.Mx * A.Mx := Nat.mul_le_mul hZ' hRG'
        have : 1 ≤ A.Mx * A.Mx := Nat.mul_pos hMx1 hMx1
        rw [sq]; omega
      have h2 : (ipGW A.d φ).X ≤ A.Mx := by simpa [ipGW, ppMatOf] using hRG'
      calc (ipGW A.d φ).X * ipnMB (ipGW A.d φ) ≤ A.Mx * (2 * A.Mx ^ 2) := Nat.mul_le_mul h2 h1
        _ = 2 * A.Mx ^ 3 := by ring
  have hC_b : c.Um.X * ipnMB c.Um ≤ M ^ 2 ∧ c.Vm.X * ipnMB c.Vm ≤ M ^ 2 ∧ c.Wm.X * ipnMB c.Wm ≤ M ^ 2 := by
    have hU : c.Um.X ≤ M := by simp only [PpConv.Um, ppMatOf]; omega
    have hV : c.Vm.X ≤ M := by simp only [PpConv.Vm, ppMatOf]; omega
    have hW : c.Wm.X ≤ M := by simp only [PpConv.Wm, ppMatOf]; have := c.two_le; omega
    rw [sq]; exact ⟨Nat.mul_le_mul hU hcm.1, Nat.mul_le_mul hV hcm.2.1, Nat.mul_le_mul hW hcm.2.2⟩
  have hBv : A.Bv c F φ ≤ 2 ^ (24 * M + 28) * G ^ (24 * M + 30) := by
    unfold IpCA.Bv
    have bU := hBeta PpFormula.U hFA.2.2.2.2.2.2.2.1 (fun hr => (hG_bound hr).1) hC_b.1
    have bV := hBeta PpFormula.V hFA.2.2.2.2.2.2.2.2.1 (fun hr => (hG_bound hr).2.1) hC_b.2.1
    have bW := hBeta PpFormula.W hFA.2.2.2.2.2.2.2.2.2.1 (fun hr => (hG_bound hr).2.2) hC_b.2.2
    have bV0 : (A.V0 + 1) ^ 2 ≤ 2 ^ 4 * G ^ 6 := by
      calc (A.V0 + 1) ^ 2 ≤ (3 * G ^ 3) ^ 2 := Nat.pow_le_pow_left hV0 2
        _ = 9 * G ^ 6 := by ring
        _ ≤ 2 ^ 4 * G ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
    calc ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.U) *
          ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.V) *
          ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.W) * (A.V0 + 1) ^ 2
        ≤ (2 ^ (8 * M + 8) * G ^ (8 * M + 8)) * (2 ^ (8 * M + 8) * G ^ (8 * M + 8)) *
          (2 ^ (8 * M + 8) * G ^ (8 * M + 8)) * (2 ^ 4 * G ^ 6) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul bU bV) bW) bV0
      _ = 2 ^ (24 * M + 28) * G ^ (24 * M + 30) := by ring_nf
  -- Bt
  have hBt : A.Bt c F φ ≤ 2 ^ (M + 4) * G ^ 11 := by
    unfold IpCA.Bt
    have hGU_mb : ipnMB (ipGU A.d) ≤ G ^ 11 + 1 := by
      have h1 := (ipn_MB_G_le hpos (fun _ => Or.inl rfl)).1
      have : ipXs A.d * ipYs A.d * ipXs A.d ≤ G ^ 11 := by
        calc ipXs A.d * ipYs A.d * ipXs A.d ≤ G ^ 7 * G ^ 4 := Nat.mul_le_mul hRG7 hX4
          _ = G ^ 11 := (pow_add G 7 4).symm
      omega
    have hGV_mb : ipnMB (ipGV A.d) ≤ G ^ 11 + 1 := by
      have h1 := (ipn_MB_G_le hpos (fun _ => Or.inl rfl)).2.1
      have : ipXs A.d * ipYs A.d * ipYs A.d ≤ G ^ 11 := by
        calc ipXs A.d * ipYs A.d * ipYs A.d ≤ G ^ 7 * G ^ 3 := Nat.mul_le_mul hRG7 hY3
          _ = G ^ 10 := (pow_add G 7 3).symm
          _ ≤ G ^ 11 := Nat.pow_le_pow_right hG1 (by decide)
      omega
    have hGW_mb : (if 1 ≤ A.r then ipnMB (ipGW A.d φ) else 0) ≤ G ^ 11 + 1 := by
      split_ifs with hr1
      · have h1 := (ipn_MB_G_le hpos (hφ hr1)).2.2
        have : ipZs A.d * (ipXs A.d * ipYs A.d) ≤ G ^ 11 := by
          calc ipZs A.d * (ipXs A.d * ipYs A.d) ≤ G ^ 4 * G ^ 7 := Nat.mul_le_mul hZ4 hRG7
            _ = G ^ 11 := (pow_add G 4 7).symm
        omega
      · omega
    have hM2M : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
    have h6M : 6 * M + 3 * (G ^ 11 + 1) ≤ 2 ^ (M + 4) * G ^ 11 := by
      have h1 : 1 ≤ G ^ 11 := Nat.one_le_pow _ _ hG1
      have h2 : 2 ^ (M + 4) * G ^ 11 = 16 * (2 ^ M * G ^ 11) := by rw [pow_add]; ring
      have h3 : M ≤ 2 ^ M * G ^ 11 := le_trans hM2M (Nat.le_mul_of_pos_right _ h1)
      have h4 : G ^ 11 ≤ 2 ^ M * G ^ 11 := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
      rw [h2]; clear * - h1 h3 h4; omega
    have := hFA.2.2.2.2.2.2.2.2.2.2.1
    have := hFA.2.2.2.2.2.2.2.2.2.2.2.1
    have := hFA.2.2.2.2.2.2.2.2.2.2.2.2
    omega
  -- Xmax
  have hXmax : A.Xmax c + 1 ≤ 2 ^ (M + 2) * G ^ 7 := by
    unfold IpCA.Xmax
    have hM2M : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
    have h1 : 1 ≤ G ^ 7 := Nat.one_le_pow _ _ hG1
    have h2 : 2 ^ (M + 2) * G ^ 7 = 4 * (2 ^ M * G ^ 7) := by rw [pow_add]; ring
    have h3 : M ≤ 2 ^ M * G ^ 7 := le_trans hM2M (Nat.le_mul_of_pos_right _ h1)
    have h4 : G ^ 7 ≤ 2 ^ M * G ^ 7 := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
    have hsz := hFA.2.2.2.2.2.2.1
    rw [h2]; clear * - h1 h3 h4 hsz hMx7 hbM; omega
  -- Big target `B = 2 ^ (28 * M + 70) * G ^ (28 * M + 70)`
  set E := 28 * M + 70
  set B := 2 ^ E * G ^ E
  have hB_le : ∀ s k : ℕ, s ≤ E - 4 → k ≤ E → 2 ^ s * G ^ k ≤ B / 16 := fun s k hs hk => by
    have h1 : 2 ^ s * G ^ k * 16 ≤ 2 ^ E * G ^ E := by
      calc 2 ^ s * G ^ k * 16 = 2 ^ (s + 4) * G ^ k := by rw [pow_add]; ring
        _ ≤ 2 ^ E * G ^ E := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.pow_le_pow_right hG1 hk)
    exact (Nat.le_div_iff_mul_le (by norm_num)).2 h1
  have hE1 : 1 ≤ B := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ _ hG1)
  have hB1024 : 1024 ≤ B := by
    have h1 : 1024 ≤ 2 ^ E := by
      calc 1024 = 2 ^ 10 := by norm_num
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hG1))
  constructor
  · -- Part 1: `A.Wc c F φ ≤ B`
    have hW1 : A.W1 c ≤ B / 16 := by
      unfold IpCA.W1
      have hsub : A.W1 c ≤ 2 ^ (2 * M + 10) * G ^ (2 * M + 10) := by
        unfold IpCA.W1
        have p1 : A.t + A.s + 1 ≤ 7 * (M * G) := by
          have hMG : G ≤ M * G := Nat.le_mul_of_pos_left _ hM1
          have hM_MG : M ≤ M * G := Nat.le_mul_of_pos_right _ hG1
          have hAs : A.s ≤ G + M := hFA.1
          clear * - htG hAs hMG hM_MG hG1; omega
        have p2 : c.b * (A.L + 1) ≤ 2 * (M * G) := by
          have h1 : c.b * (A.L + 1) ≤ M * (2 * G) := Nat.mul_le_mul (by omega) (by omega)
          have h2 : M * (2 * G) = 2 * (M * G) := by ring
          omega
        have p3 : ipXs A.d ^ A.t + ipXs A.d + A.t + 1 ≤ 8 * G ^ 4 := by
          have : G ≤ G ^ 4 := Nat.le_self_pow (by decide) G; omega
        have p4 : ipYs A.d ^ A.t + ipYs A.d + A.t + 1 ≤ 8 * G ^ 4 := by
          have : G ≤ G ^ 4 := Nat.le_self_pow (by decide) G
          have : G ^ 3 ≤ G ^ 4 := Nat.pow_le_pow_right hG1 (by decide); omega
        have p5 : ipZs A.d ^ A.t + ipZs A.d + A.t + 1 ≤ 8 * G ^ 4 := by
          have : G ≤ G ^ 4 := Nat.le_self_pow (by decide) G; omega
        have p6 : c.b ^ A.m c + c.b + A.m c + 1 ≤ 4 * (2 ^ (2 * M) * G ^ (2 * M)) := by
          have hM1' : M ≤ 2 ^ (2 * M) * G ^ (2 * M) :=
            le_trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
              (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hG1))
          have hG1' : G ≤ 2 ^ (2 * M) * G ^ (2 * M) :=
            le_trans (Nat.le_self_pow (by omega) G) (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
          have h4G : A.m c ≤ 2 * (2 ^ (2 * M) * G ^ (2 * M)) := by
            have : 4 ≤ 2 ^ (2 * M) := by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have : 4 * G ≤ 2 ^ (2 * M) * G ^ (2 * M) := Nat.mul_le_mul this (Nat.le_self_pow (by omega) G)
            omega
          omega
        have p7 : (2 * c.b - 1) ^ A.m c + (2 * c.b - 1) + A.m c + 1 ≤ 4 * (2 ^ (2 * M) * G ^ (2 * M)) := by
          have hFm' : (2 * c.b - 1) ^ A.m c ≤ 2 ^ (2 * M) * G ^ (2 * M) := hFm
          have : M ≤ 2 ^ (2 * M) * G ^ (2 * M) :=
            le_trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
              (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hG1))
          have : 4 * G ≤ 2 ^ (2 * M) * G ^ (2 * M) :=
            Nat.mul_le_mul (by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.le_self_pow (by omega) G)
          omega
        have p8 : c.scale.toNat ^ A.m c + c.scale.toNat + A.m c + 1 ≤ 4 * (2 ^ (2 * M) * G ^ (2 * M)) := by
          have : M ≤ 2 ^ (2 * M) * G ^ (2 * M) :=
            le_trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
              (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hG1))
          have : 4 * G ≤ 2 ^ (2 * M) * G ^ (2 * M) :=
            Nat.mul_le_mul (by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.le_self_pow (by omega) G)
          omega
        have hMq_term : ∀ B : ℕ, B ≤ M → B ^ A.nq + B + A.nq + 1 ≤ 4 * (2 ^ (2 * M) * G ^ (2 * M)) := fun B hB => by
          have h1 := hMq B hB
          have : M ≤ 2 ^ (2 * M) * G ^ (2 * M) :=
            le_trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
              (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hG1))
          have : 4 * G ≤ 2 ^ (2 * M) * G ^ (2 * M) :=
            Nat.mul_le_mul (by
              calc 4 = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.le_self_pow (by omega) G)
          have hnq4 : A.nq ≤ 4 * G := le_trans (Nat.div_le_self _ _) htG
          omega
        have p9 := hMq_term A.RF hFA.2.1
        have p11 := hMq_term A.scF hFA.2.2.2.2.2.1
        have p12 := hMq_term A.szF hFA.2.2.2.2.2.2.1
        have p10 : A.RG ^ A.r + A.RG + A.r + 1 ≤ 12 * G ^ 7 := by
          have : G ^ 2 ≤ G ^ 7 := Nat.pow_le_pow_right hG1 (by decide)
          have : G ≤ G ^ 7 := Nat.le_self_pow (by decide) G
          have hr4 : A.r ≤ 4 * G := le_trans (Nat.mod_le _ _) htG
          omega
        have p13 : A.Mx ^ A.r + A.Mx + A.r + 1 ≤ 12 * G ^ 7 := by
          have : G ^ 2 ≤ G ^ 7 := Nat.pow_le_pow_right hG1 (by decide)
          have : G ≤ G ^ 7 := Nat.le_self_pow (by decide) G
          have hr4 : A.r ≤ 4 * G := le_trans (Nat.mod_le _ _) htG
          omega
        have hdom1 : 2 ^ (2 * M) * G ^ (2 * M) ≤ 2 ^ (2 * M) * G ^ (2 * M + 10) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hG1 (by omega))
        have hdom2 : G ^ 7 ≤ 2 ^ (2 * M) * G ^ (2 * M + 10) :=
          le_trans (Nat.pow_le_pow_right hG1 (by omega)) (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
        have hdom3 : M * G ≤ 2 ^ (2 * M) * G ^ (2 * M + 10) :=
          Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.le_self_pow (by omega) G)
        have hdom4 : G ^ 4 ≤ G ^ 7 := Nat.pow_le_pow_right hG1 (by decide)
        have hpow10 : 2 ^ (2 * M + 10) * G ^ (2 * M + 10) = 1024 * (2 ^ (2 * M) * G ^ (2 * M + 10)) := by
          rw [pow_add]; ring
        rw [hpow10]
        clear * - p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 hdom1 hdom2 hdom3 hdom4
        omega
      exact hsub.trans (hB_le (2 * M + 10) (2 * M + 10) (by omega) (by omega))
    have hW3 : A.W3 c ≤ B / 8 := by
      unfold IpCA.W3
      have h7 := ipn_tabW_le hG1 hM1 hdG hX4 hY3 hZ4 htG
        (hpow1 _ hlegs1.1 hlegs_t.1) (hpow1 _ hlegs1.2.1 hlegs_t.2.1) (hpow1 _ hlegs1.2.2.1 hlegs_t.2.2)
      have hcol : ipTabW (A.vsCol c) ≤ 2 ^ (3 * M + 4) * G ^ (2 * M + 2) := by
        simp only [IpCA.vsCol, ipTabW, add_zero, mul_one]
        have hb1 : c.b + 1 ≤ M := by have := c.two_le; omega
        have hbp : (c.b + 1) ^ A.m c ≤ 2 ^ (2 * M) * G ^ (2 * M) := hMm (c.b + 1) hb1
        have hm5 : A.m c + 1 ≤ 5 * G := by omega
        have h2bM : 2 * c.b - 1 ≤ M := by omega
        have hM2M : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
        have hprod : (A.m c + 1) * ((2 * c.b - 1) * (c.b + 1) ^ A.m c) ≤
            8 * (2 ^ (3 * M) * G ^ (2 * M + 1)) := by
          calc (A.m c + 1) * ((2 * c.b - 1) * (c.b + 1) ^ A.m c)
              ≤ (5 * G) * (2 ^ M * (2 ^ (2 * M) * G ^ (2 * M))) :=
                Nat.mul_le_mul hm5 (Nat.mul_le_mul (h2bM.trans hM2M) hbp)
            _ = 5 * ((2 ^ M * 2 ^ (2 * M)) * (G * G ^ (2 * M))) := by ring
            _ = 5 * (2 ^ (3 * M) * G ^ (2 * M + 1)) := by
                rw [← pow_add, ← pow_succ']
                congr 1; congr 1; congr 1; ring
            _ ≤ 8 * (2 ^ (3 * M) * G ^ (2 * M + 1)) := Nat.mul_le_mul_right _ (by norm_num)
        have h1' : 4 * G ≤ 2 ^ (3 * M) * G ^ (2 * M + 1) :=
          Nat.mul_le_mul (by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (3 * M) := Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.le_self_pow (by omega) G)
        have h2' : M ≤ 2 ^ (3 * M) * G ^ (2 * M + 1) :=
          le_trans (hM2M.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hG1))
        have h3' : 2 ^ (3 * M + 4) * G ^ (2 * M + 2) = 16 * (2 ^ (3 * M) * G ^ (2 * M + 2)) := by
          rw [pow_add]; ring
        have h4' : G ^ (2 * M + 1) ≤ G ^ (2 * M + 2) := Nat.pow_le_pow_right hG1 (by omega)
        have h5' : 2 ^ (3 * M) * G ^ (2 * M + 1) ≤ 2 ^ (3 * M) * G ^ (2 * M + 2) :=
          Nat.mul_le_mul_left _ h4'
        omega
      have h7' := h7.trans (hB_le 16 20 (by omega) (by omega))
      have hcol' := hcol.trans (hB_le (3 * M + 4) (2 * M + 2) (by omega) (by omega))
      omega
    have hW3c : A.W3c c ≤ B / 16 := by
      unfold IpCA.W3c
      have hsub : A.W3c c ≤ 2 ^ (M + 5) * G ^ 7 := by
        unfold IpCA.W3c
        have hM2M : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
        have h1' : 1 ≤ G ^ 7 := Nat.one_le_pow _ _ hG1
        have h4' : G ^ 4 ≤ G ^ 7 := Nat.pow_le_pow_right hG1 (by decide)
        have h3' : G ^ 3 ≤ G ^ 7 := Nat.pow_le_pow_right hG1 (by decide)
        have h2' : 2 ^ (M + 5) * G ^ 7 = 32 * (2 ^ M * G ^ 7) := by rw [pow_add]; ring
        have hM_7 : M ≤ 2 ^ M * G ^ 7 := le_trans hM2M (Nat.le_mul_of_pos_right _ h1')
        have hG_7 : G ^ 7 ≤ 2 ^ M * G ^ 7 := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
        have hRF := hFA.2.1; have hXF := hFA.2.2.1; have hYF := hFA.2.2.2.1; have hZF := hFA.2.2.2.2.1
        rw [h2']; clear * - h1' h3' h4' hM_7 hG_7 hRF hXF hYF hZF hRG7 hX4 hY3 hZ4 hbM; omega
      exact hsub.trans (hB_le (M + 5) 7 (by omega) (by omega))
    have hW4 : A.W4 c F φ ≤ B / 4 := by
      unfold IpCA.W4
      have t1 : (A.Xmax c + 1) * A.Bt c F φ * A.Bv c F φ ≤ 2 ^ (26 * M + 34) * G ^ (24 * M + 48) := by
        calc (A.Xmax c + 1) * A.Bt c F φ * A.Bv c F φ
            ≤ (2 ^ (M + 2) * G ^ 7) * (2 ^ (M + 4) * G ^ 11) * (2 ^ (24 * M + 28) * G ^ (24 * M + 30)) :=
              Nat.mul_le_mul (Nat.mul_le_mul hXmax hBt) hBv
          _ = (2 ^ (M + 2) * 2 ^ (M + 4) * 2 ^ (24 * M + 28)) * (G ^ 7 * G ^ 11 * G ^ (24 * M + 30)) := by ring
          _ = 2 ^ (26 * M + 34) * G ^ (24 * M + 48) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add,
                show (M + 2) + (M + 4) + (24 * M + 28) = 26 * M + 34 by omega,
                show 7 + 11 + (24 * M + 30) = 24 * M + 48 by omega]
      have t2 : (2 * A.Fm c + 2) * A.Bv c F φ ≤ 2 ^ (26 * M + 31) * G ^ (26 * M + 30) := by
        have hFm2 : 2 * A.Fm c + 2 ≤ 2 ^ (2 * M + 2) * G ^ (2 * M) := by
          have h1 : 1 ≤ 2 ^ (2 * M) * G ^ (2 * M) := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ _ hG1)
          have h2 : 2 ^ (2 * M + 2) * G ^ (2 * M) = 4 * (2 ^ (2 * M) * G ^ (2 * M)) := by rw [pow_add]; ring
          rw [h2]; clear * - h1 hFm; omega
        calc (2 * A.Fm c + 2) * A.Bv c F φ
            ≤ (2 ^ (2 * M + 2) * G ^ (2 * M)) * (2 ^ (24 * M + 28) * G ^ (24 * M + 30)) :=
              Nat.mul_le_mul hFm2 hBv
          _ = 2 ^ (26 * M + 30) * G ^ (26 * M + 30) := by ring_nf
          _ ≤ 2 ^ (26 * M + 31) * G ^ (26 * M + 30) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      have t1' := t1.trans (hB_le (26 * M + 34) (24 * M + 48) (by omega) (by omega))
      have t2' := t2.trans (hB_le (26 * M + 31) (26 * M + 30) (by omega) (by omega))
      have t3' := hDv.trans (hB_le (4 * M) (4 * M) (by omega) (by omega))
      omega
    have hTsz' := hTsz.trans (hB_le (4 * M + 2) (4 * M + 2) (by omega) (by omega))
    have hSz' := hSz.trans (hB_le (4 * M + 2) (4 * M + 2) (by omega) (by omega))
    have hDv' := hDv.trans (hB_le (4 * M) (4 * M) (by omega) (by omega))
    have hrest : ipOffEnd c + 3 + ipnMB c.Um + ipnMB c.Vm + ipnMB c.Wm ≤ B / 16 := by
      have h1 : ipOffEnd c + 3 + ipnMB c.Um + ipnMB c.Vm + ipnMB c.Wm ≤ 2 ^ (M + 3) * G ^ 0 := by
        have hM2M : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
        have : 2 ^ (M + 3) = 8 * 2 ^ M := by rw [pow_add]; ring
        rw [pow_zero, mul_one, this]; omega
      exact h1.trans (hB_le (M + 3) 0 (by omega) (by omega))
    unfold IpCA.Wc
    omega
  · -- Part 2: `A.feT c + A.C4 c F φ ≤ fr + B`
    have hfe : A.feT c ≤ fr + B / 4 := by
      have p_RGX : A.RG * ipXs A.d ≤ G ^ 11 := by
        calc A.RG * ipXs A.d ≤ G ^ 7 * G ^ 4 := Nat.mul_le_mul hRG7 hX4
          _ = G ^ 11 := (pow_add G 7 4).symm
      have p_RGY : A.RG * ipYs A.d ≤ G ^ 11 := by
        calc A.RG * ipYs A.d ≤ G ^ 7 * G ^ 3 := Nat.mul_le_mul hRG7 hY3
          _ = G ^ 10 := (pow_add G 7 3).symm
          _ ≤ G ^ 11 := Nat.pow_le_pow_right hG1 (by decide)
      have p_ZRG : ipZs A.d * A.RG ≤ G ^ 11 := by
        calc ipZs A.d * A.RG ≤ G ^ 4 * G ^ 7 := Nat.mul_le_mul hZ4 hRG7
          _ = G ^ 11 := (pow_add G 4 7).symm
      have p_Xbm : ipXs A.d ^ A.t * c.b ^ A.m c ≤ 2 ^ (2 * M) * G ^ (2 * M + 1) := by
        calc ipXs A.d ^ A.t * c.b ^ A.m c ≤ G * (2 ^ (2 * M) * G ^ (2 * M)) := Nat.mul_le_mul hlegs_t.1 hbm
          _ = 2 ^ (2 * M) * G ^ (2 * M + 1) := by rw [← mul_assoc, mul_comm G, mul_assoc, ← pow_succ']
      have p_Ybm : ipYs A.d ^ A.t * c.b ^ A.m c ≤ 2 ^ (2 * M) * G ^ (2 * M + 1) := by
        calc ipYs A.d ^ A.t * c.b ^ A.m c ≤ G * (2 ^ (2 * M) * G ^ (2 * M)) := Nat.mul_le_mul hlegs_t.2.1 hbm
          _ = 2 ^ (2 * M) * G ^ (2 * M + 1) := by rw [← mul_assoc, mul_comm G, mul_assoc, ← pow_succ']
      have p_ZFm : ipZs A.d ^ A.t * (2 * c.b - 1) ^ A.m c ≤ 2 ^ (2 * M) * G ^ (2 * M + 1) := by
        calc ipZs A.d ^ A.t * (2 * c.b - 1) ^ A.m c ≤ G * (2 ^ (2 * M) * G ^ (2 * M)) := Nat.mul_le_mul hlegs_t.2.2 hFm
          _ = 2 ^ (2 * M) * G ^ (2 * M + 1) := by rw [← mul_assoc, mul_comm G, mul_assoc, ← pow_succ']
      have hnl : A.nq + A.r + A.m c ≤ 12 * G := by
        have : A.nq ≤ 4 * G := le_trans (Nat.div_le_self _ _) htG
        have : A.r ≤ 4 * G := le_trans (Nat.mod_le _ _) htG
        omega
      have hsub : A.feT c ≤ fr + 2 ^ (2 * M + 10) * G ^ (2 * M + 11) := by
        unfold IpCA.feT IpCA.res IpCA.pb IpCA.pa IpCA.colT IpCA.TZ IpCA.TY IpCA.TX
          IpCA.PW IpCA.AW IpCA.AV IpCA.AU IpCA.GW IpCA.GV IpCA.GU IpCA.dO IpCA.dR IpCA.dL IpCA.nl
        have hdom1 : 2 ^ (2 * M) * G ^ (2 * M + 1) ≤ 2 ^ (2 * M) * G ^ (2 * M + 11) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hG1 (by omega))
        have hdom2 : G ^ 11 ≤ 2 ^ (2 * M) * G ^ (2 * M + 11) :=
          le_trans (Nat.pow_le_pow_right hG1 (by omega)) (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
        have hdom3 : M ≤ 2 ^ (2 * M) * G ^ (2 * M + 11) :=
          le_trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
            (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hG1))
        have hdom4 : G ≤ G ^ 11 := Nat.le_self_pow (by decide) G
        have hdom5 : G ^ 7 ≤ G ^ 11 := Nat.pow_le_pow_right hG1 (by decide)
        have hdom6 : G ^ 6 ≤ G ^ 11 := Nat.pow_le_pow_right hG1 (by decide)
        have hFm' : (2 * c.b - 1) ^ A.m c ≤ 2 ^ (2 * M) * G ^ (2 * M + 1) :=
          hFm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hG1 (by omega)))
        have hpow10 : 2 ^ (2 * M + 10) * G ^ (2 * M + 11) = 1024 * (2 ^ (2 * M) * G ^ (2 * M + 11)) := by
          rw [pow_add]; ring
        rw [hpow10]
        clear * - hfr hoff hnl p_RGX p_RGY p_ZRG hRG7 hN6 hlegs_t hFm' p_Xbm p_Ybm p_ZFm
          hdom1 hdom2 hdom3 hdom4 hdom5 hdom6
        omega
      have := hB_le (2 * M + 10) (2 * M + 11) (by omega) (by omega)
      omega
    have hC4 : A.C4 c F φ ≤ B / 2 := by
      unfold IpCA.C4
      have hTsz' := hTsz.trans (hB_le (4 * M + 2) (4 * M + 2) (by omega) (by omega))
      have hSz' := hSz.trans (hB_le (4 * M + 2) (4 * M + 2) (by omega) (by omega))
      have hnl : A.nl c ≤ B / 16 := by
        unfold IpCA.nl
        have h1 : A.nq + A.r + A.m c ≤ 16 * G ^ 1 := by
          have : A.nq ≤ 4 * G := le_trans (Nat.div_le_self _ _) htG
          have : A.r ≤ 4 * G := le_trans (Nat.mod_le _ _) htG
          rw [pow_one]; omega
        exact h1.trans (hB_le 4 1 (by omega) (by omega))
      have hsz : Nat.size ((2 * A.Fm c + 2) * A.Bv c F φ) ≤ B / 16 := by
        have h1 : Nat.size ((2 * A.Fm c + 2) * A.Bv c F φ) ≤ (2 * A.Fm c + 2) * A.Bv c F φ :=
          Nat.size_le.2 Nat.lt_two_pow_self
        have hFm2 : 2 * A.Fm c + 2 ≤ 2 ^ (2 * M + 2) * G ^ (2 * M) := by
          have h1 : 1 ≤ 2 ^ (2 * M) * G ^ (2 * M) := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ _ hG1)
          have h2 : 2 ^ (2 * M + 2) * G ^ (2 * M) = 4 * (2 ^ (2 * M) * G ^ (2 * M)) := by rw [pow_add]; ring
          rw [h2]; clear * - h1 hFm; omega
        have h2 : (2 * A.Fm c + 2) * A.Bv c F φ ≤ 2 ^ (26 * M + 30) * G ^ (26 * M + 30) := by
          calc (2 * A.Fm c + 2) * A.Bv c F φ
              ≤ (2 ^ (2 * M + 2) * G ^ (2 * M)) * (2 ^ (24 * M + 28) * G ^ (24 * M + 30)) :=
                Nat.mul_le_mul hFm2 hBv
            _ = 2 ^ (26 * M + 30) * G ^ (26 * M + 30) := by ring_nf
        exact (h1.trans h2).trans (hB_le (26 * M + 30) (26 * M + 30) (by omega) (by omega))
      omega
    omega

/-! ## The need, `PolyNeedN`, and `ipNative_exists_done` -/

/-- The polynomial need of `ipProg (ipnNormPlan pl)`. -/
def ipnNeed (pl : IpPlan) (ps : List ℕ) : Need :=
  ⟨2 ^ (30 * ipnMP pl + 80) * pqtG ps ^ (30 * ipnMP pl + 80),
   2 ^ (30 * ipnMP pl + 80) * pqtG ps ^ (30 * ipnMP pl + 80), 4⟩

theorem ipn_needPoly (pl : IpPlan) : PolyNeedN (ipnNeed pl) := by
  refine ⟨30 * ipnMP pl + 80, 30 * ipnMP pl + 80, fun ps => ⟨le_rfl, le_rfl, ?_⟩⟩
  show 4 ≤ 2 ^ (30 * ipnMP pl + 80) * pqtG ps ^ (30 * ipnMP pl + 80)
  have h1 : 4 ≤ 2 ^ (30 * ipnMP pl + 80) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (30 * ipnMP pl + 80) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (pqtG_pos ps)))

theorem ipNative_exists_done : stub_pi% @ipNative_exists.stmt := by
  intro pl hval0
  set pl' := ipnNormPlan pl
  have hval : pl'.Valid := ipnNormPlan_valid hval0
  have hnorm : ∀ e ∈ pl'.ents, IpnEntNorm e := ipnNormPlan_norm pl
  refine ⟨ipnK pl', ipProg pl', 0, ipnNeed pl', ⟨ipTopBody pl'.ents, rfl, ?_⟩, ipn_needPoly pl'⟩
  intro R lim d x μ fr hpre hok
  rw [← ipnNormPlan_time pl (ipnK pl') (incProdTask.pars x)]
  set ps := incProdTask.pars x
  set G := pqtG ps
  set M := ipnMP pl'
  have hG1 : 1 ≤ G := pqtG_pos ps
  have hM10 : 10 ≤ M := by unfold M ipnMP ipnM; omega
  have hW : ((2 ^ (30 * M + 80) * G ^ (30 * M + 80) : ℕ) : ℤ) ≤ lim.word := hok.word
  have hC : fr + 2 ^ (30 * M + 80) * G ^ (30 * M + 80) ≤ lim.space := hok.cells
  have hD : d + 4 ≤ lim.depth := hok.depth
  have hsw : (lim.space : ℤ) ≤ lim.word := hok.space
  have hleW : ∀ n : ℕ, n ≤ 2 ^ (30 * M + 80) * G ^ (30 * M + 80) → (n : ℤ) ≤ lim.word :=
    fun n hn => le_trans (Nat.cast_le.2 hn) hW
  have hleBig : 2 ^ (28 * M + 70) * G ^ (28 * M + 70) ≤ 2 ^ (30 * M + 80) * G ^ (30 * M + 80) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_le_pow_right hG1 (by omega))
  obtain ⟨-, hgp0, hgp1, hgp2, hgp3, hgp4, hgp5, hgp6, hgp7, hgp8, hgp9⟩ := ipn_G_pars x
  change x.d.BC + 1 ≤ G at hgp0; change x.d.AB + 1 ≤ G at hgp1; change x.d.AC + 1 ≤ G at hgp2
  change x.d.ACU + 1 ≤ G at hgp3; change x.d.ABU + 1 ≤ G at hgp4; change x.d.CU + 1 ≤ G at hgp5
  change x.t + 1 ≤ G at hgp6; change x.L + 1 ≤ G at hgp7; change x.Bd + 1 ≤ G at hgp8
  change incSize x.d x.t x.L + 1 ≤ G at hgp9
  have hdG : x.d.BC ≤ G ∧ x.d.AB ≤ G ∧ x.d.AC ≤ G ∧ x.d.ACU ≤ G ∧ x.d.ABU ≤ G ∧ x.d.CU ≤ G :=
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hLG : x.L ≤ G := by omega
  have hBdG : x.Bd ≤ G := by omega
  have hoff : ipOffEnd pl'.conv ≤ M := by unfold M ipnMP; omega
  have hscale : pl'.conv.scale.toNat ≤ M := by unfold M ipnMP; omega
  have hbM : 2 * pl'.conv.b ≤ M := by have := ipn_MP_ge_M pl'; unfold ipnM at this; omega
  have hcm : ipnMB pl'.conv.Um ≤ M ∧ ipnMB pl'.conv.Vm ≤ M ∧ ipnMB pl'.conv.Wm ≤ M := by
    have := ipn_MP_ge_M pl'; unfold ipnM at this; omega
  have hF0_M : ipnF0.U.X * ipnMB ipnF0.U ≤ M ^ 2 ∧ ipnF0.V.X * ipnMB ipnF0.V ≤ M ^ 2 ∧
      ipnF0.W.X * ipnMB ipnF0.W ≤ M ^ 2 ∧ ipnMB ipnF0.U ≤ M ∧ ipnMB ipnF0.V ≤ M ∧ ipnMB ipnF0.W ≤ M := by
    have : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
    simp [ipnF0, ipnMB]; omega
  -- Helper for `t0` core need
  have ht0_need : (ipnAOff ipnOnes 0 x fr).Wc pl'.conv ipnF0 (fun i => (ipnX0 x μ).Φ.getD i 0) ≤
      2 ^ (28 * M + 70) * G ^ (28 * M + 70) ∧
      (ipnAOff ipnOnes 0 x fr).feT pl'.conv +
        (ipnAOff ipnOnes 0 x fr).C4 pl'.conv ipnF0 (fun i => (ipnX0 x μ).Φ.getD i 0) ≤
      fr + 2 ^ (28 * M + 70) * G ^ (28 * M + 70) := by
    refine ipn_core_need_le (A := ipnAOff ipnOnes 0 x fr) (c := pl'.conv) (F := ipnF0)
      (φ := fun i => (ipnX0 x μ).Φ.getD i 0) (M := M) (ps := ps) (fr := fr)
      ipnOnes_pos (fun hr1 => by simp [ipnAOff, IpCA.r] at hr1) hM10
      ⟨hG1, hG1, hG1, hG1, hG1, hG1⟩ hLG hBdG (by simp [ipnAOff]) hoff hscale hbM hcm
      ⟨by simp [ipnAOff]; omega, by simp [ipnAOff]; omega, by simp [ipnAOff]; omega,
       by simp [ipnAOff]; omega, by simp [ipnAOff]; omega, by simp [ipnAOff]; omega,
       by simp [ipnAOff]; omega, hF0_M.1, hF0_M.2.1, hF0_M.2.2.1,
       hF0_M.2.2.2.1, hF0_M.2.2.2.2.1, hF0_M.2.2.2.2.2⟩
      (by simp [ipnAOff])
      (by
        change Nat.clog pl'.conv.b x.L ≤ 2 * (Nat.log 2 G + 1)
        have hlt : x.L < 2 ^ (Nat.log 2 G + 1) := lt_of_le_of_lt (by omega) (Nat.lt_pow_succ_log_self (by norm_num) G)
        exact (pqt_clog_lam pl'.conv.two_le hlt).trans (by omega))
      (by simp [ipnAOff, ipnOnes, ipXs, ipYs, ipZs]; exact hG1)
      (by simp [ipnAOff, IpCA.r]; exact Nat.mul_pos (by norm_num) (Nat.one_le_pow _ _ hG1))
  have hclog_lg : Nat.clog pl'.conv.b x.L ≤ 2 * (Nat.log 2 G + 1) := by
    have hlt : x.L < 2 ^ (Nat.log 2 G + 1) :=
      lt_of_le_of_lt (by omega) (Nat.lt_pow_succ_log_self (by norm_num) G)
    exact (pqt_clog_lam pl'.conv.two_le hlt).trans (by omega)
  have hnorm_common : 1 ≤ x.t → x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU ≠ 0 →
      let t' := ipTeff x.d x.t
      IpnPos x.d ∧ t' ≤ 2 * (Nat.log 2 G + 1) ∧
      (ipXs x.d ^ t' ≤ G ∧ ipYs x.d ^ t' ≤ G ∧ ipZs x.d ^ t' ≤ G) ∧
      (∀ r ≤ t', max (ipXs x.d * ipYs x.d) (ipZs x.d) ^ r ≤ 4 * G ^ 2) := fun _ hpne => by
    have hpos : IpnPos x.d := ipn_pos_of_prod_ne_zero hpne
    have hlegs := ipn_pos_legs hpos
    set t' := ipTeff x.d x.t
    have ht'_le : t' ≤ x.t := by dsimp only [t']; unfold ipTeff; split_ifs <;> omega
    have ht'_lg : t' ≤ 2 * (Nat.log 2 G + 1) :=
      (ipn_teff_le_log hpos hpre.L_pos).trans (ipn_log_le_G x)
    have hXt : ipXs x.d ^ t' ≤ G := by
      have h1 : ipXs x.d ^ t' ≤ ipXs x.d ^ x.t := Nat.pow_le_pow_right hlegs.1 ht'_le
      have h2 : ipXs x.d ^ x.t ≤ ipXs x.d ^ x.t * x.L := Nat.le_mul_of_pos_right _ hpre.L_pos
      have h3 : ipXs x.d ^ x.t * x.L ≤ incSize x.d x.t x.L := by rw [ipn_incSize_eq]; omega
      omega
    have hYt : ipYs x.d ^ t' ≤ G := by
      have h1 : ipYs x.d ^ t' ≤ ipYs x.d ^ x.t := Nat.pow_le_pow_right hlegs.2.1 ht'_le
      have h2 : ipYs x.d ^ x.t ≤ ipYs x.d ^ x.t * x.L := Nat.le_mul_of_pos_right _ hpre.L_pos
      have h3 : ipYs x.d ^ x.t * x.L ≤ incSize x.d x.t x.L := by rw [ipn_incSize_eq]; omega
      omega
    have hZt : ipZs x.d ^ t' ≤ G := by
      have h1 : ipZs x.d ^ t' ≤ ipZs x.d ^ x.t := Nat.pow_le_pow_right hlegs.2.2.1 ht'_le
      have h2 : ipZs x.d ^ x.t ≤ ipZs x.d ^ x.t * (2 * x.L - 1) :=
        Nat.le_mul_of_pos_right _ (by have := hpre.L_pos; omega)
      have h3 : ipZs x.d ^ x.t * (2 * x.L - 1) ≤ incSize x.d x.t x.L := by rw [ipn_incSize_eq]; omega
      omega
    refine ⟨hpos, ht'_lg, ⟨hXt, hYt, hZt⟩, fun r hr => ?_⟩
    rcases le_total (ipXs x.d * ipYs x.d) (ipZs x.d) with hle | hle
    · rw [max_eq_right hle]
      have h1 : ipZs x.d ^ r ≤ ipZs x.d ^ t' := Nat.pow_le_pow_right hlegs.2.2.1 hr
      have h2 : G ≤ G ^ 2 := Nat.le_self_pow (by decide) G
      omega
    · rw [max_eq_left hle, mul_pow]
      have h1 : ipXs x.d ^ r ≤ G := (Nat.pow_le_pow_right hlegs.1 hr).trans hXt
      have h2 : ipYs x.d ^ r ≤ G := (Nat.pow_le_pow_right hlegs.2.1 hr).trans hYt
      have h3 : ipXs x.d ^ r * ipYs x.d ^ r ≤ G ^ 2 := by rw [sq]; exact Nat.mul_le_mul h1 h2
      omega
  have h2Big : 2 * (2 ^ (28 * M + 70) * G ^ (28 * M + 70)) ≤ 2 ^ (30 * M + 80) * G ^ (30 * M + 80) := by
    calc 2 * (2 ^ (28 * M + 70) * G ^ (28 * M + 70))
        = 2 ^ (28 * M + 71) * G ^ (28 * M + 70) := by rw [pow_succ']; ring
      _ ≤ 2 ^ (30 * M + 80) * G ^ (30 * M + 80) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.pow_le_pow_right hG1 (by omega))
  have hWdd : ((ipnDD x : ℕ) : ℤ) ≤ lim.word := hleW _ ((ipn_DD_le_G x).trans
    (le_trans (Nat.pow_le_pow_right hG1 (by omega)) (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)))
  have hWzero : ((ipnZW x : ℕ) : ℤ) ≤ lim.word := hleW _ ((ipn_ZW_le_G hpre.L_pos).trans
    (ipn_poly_mono hG1 (by
      calc 10 ≤ 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (30 * M + 80) := Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega)))
  have hWsel : ((ipnSelW pl'.ents x : ℕ) : ℤ) ≤ lim.word := hleW _ ((ipn_selW_le_G pl' x).trans
    (by
      have hM3 : 30 * M ^ 3 ≤ 2 ^ (30 * M + 80) := by
        have h1 : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
        calc 30 * M ^ 3 ≤ 32 * (2 ^ M) ^ 3 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left h1 3)
          _ = 2 ^ (3 * M + 5) := by rw [← pow_mul, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (30 * M + 80) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.mul_le_mul hM3 (Nat.pow_le_pow_right hG1 (by omega))))
  have hWent_sp : 1 ≤ x.t → x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU ≠ 0 →
      ∀ e ∈ pl'.ents,
        ((ipnEntW e pl'.conv (ipTeff x.d x.t) x fr : ℕ) : ℤ) ≤ lim.word ∧
        (ipnAEnt e (ipTeff x.d x.t) x fr).feT pl'.conv +
          (ipnAEnt e (ipTeff x.d x.t) x fr).C4 pl'.conv e.F (fun i => x.Φ.getD i 0) ≤ lim.space := by
    intro ht1 hpne e he
    obtain ⟨hpos, ht'_lg, hlegs_t', hMxr⟩ := hnorm_common ht1 hpne
    have hok : e.Ok := hval e he
    have hMe : ipnEntConst e ≤ ipnM pl' := ipn_M_ge_ent he
    have hMP_M : ipnM pl' ≤ M := ipn_MP_ge_M pl'
    have hMPe := ipn_MP_ge_ent he
    have hwords : (ipEntWords e).length + 2 ≤ M := by
      have : (ipEntWords e).length ≤ ipnEntConst e := by unfold ipnEntConst; omega
      unfold M ipnMP; omega
    have hszM : e.size ≤ M := by
      have : e.size ≤ ipnEntConst e := by unfold ipnEntConst; omega
      omega
    have hmU : ipnMB e.F.U ≤ M := by
      have : ipnMB e.F.U ≤ ipnEntConst e := by unfold ipnEntConst; omega
      omega
    have hmV : ipnMB e.F.V ≤ M := by
      have : ipnMB e.F.V ≤ ipnEntConst e := by unfold ipnEntConst; omega
      omega
    have hmW : ipnMB e.F.W ≤ M := by
      have : ipnMB e.F.W ≤ ipnEntConst e := by unfold ipnEntConst; omega
      omega
    rcases hok with ⟨-, hFok, -, -, hUX, hVX, hWR, -⟩
    have hUR_sz : e.F.U.R ≤ e.size := le_max_left _ _
    have hUX_sz : e.F.U.X ≤ e.size := by rw [hUX]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hVX_sz : e.F.V.X ≤ e.size := by
      rw [hVX]; exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hWR_sz : e.F.W.R ≤ e.size := by
      rw [hWR]; exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hWX_sz : e.F.W.X ≤ e.size := by rw [hFok.2.1]; exact hUR_sz
    have hfr_ent : (ipnAEnt e (ipTeff x.d x.t) x fr).fr ≤ fr + M := by
      simp only [ipnAEnt]; omega
    have hcore := ipn_core_need_le (A := ipnAEnt e (ipTeff x.d x.t) x fr) (c := pl'.conv) (F := e.F)
      (φ := fun i => x.Φ.getD i 0) (M := M) (ps := ps) (fr := fr)
      hpos (fun _ => ipn_binPhi_getD hpre) hM10 hdG hLG hBdG hfr_ent hoff hscale hbM hcm
      ⟨by simp only [ipnAEnt]; omega, by simp only [ipnAEnt]; omega, by simp only [ipnAEnt]; omega,
       by simp only [ipnAEnt]; omega, by simp only [ipnAEnt]; omega, by simp only [ipnAEnt]; omega,
       by simp only [ipnAEnt]; omega,
       by rw [sq]; exact Nat.mul_le_mul (hUX_sz.trans hszM) hmU,
       by rw [sq]; exact Nat.mul_le_mul (hVX_sz.trans hszM) hmV,
       by rw [sq]; exact Nat.mul_le_mul (hWX_sz.trans hszM) hmW,
       hmU, hmV, hmW⟩
      ht'_lg hclog_lg hlegs_t' (hMxr _ (Nat.mod_le _ _))
    have hcore1 : (ipnAEnt e (ipTeff x.d x.t) x fr).Wc pl'.conv e.F (fun i => x.Φ.getD i 0) ≤
        2 ^ (28 * M + 70) * G ^ (28 * M + 70) := hcore.1
    have hcore2 : (ipnAEnt e (ipTeff x.d x.t) x fr).feT pl'.conv +
        (ipnAEnt e (ipTeff x.d x.t) x fr).C4 pl'.conv e.F (fun i => x.Φ.getD i 0) ≤
        fr + 2 ^ (28 * M + 70) * G ^ (28 * M + 70) := hcore.2
    refine ⟨hleW _ ?_, le_trans hcore2 (by omega)⟩
    have hrest : ipnMB e.F.U + ipnMB e.F.V + ipnMB e.F.W + (ipEntWords e).length +
        e.s + e.F.U.R + e.F.U.X + e.F.V.X + e.F.W.R + e.F.s.toNat + e.size + 4 ≤
        2 ^ (28 * M + 70) * G ^ (28 * M + 70) := by
      have h1 : 12 * M + 4 ≤ 2 ^ (28 * M + 70) := by
        have hM2 : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
        have h2 : 16 * 2 ^ M ≤ 2 ^ (28 * M + 70) := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have h2 : 12 * M + 4 ≤ 2 ^ (28 * M + 70) * G ^ (28 * M + 70) :=
        le_trans h1 (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hG1))
      omega
    unfold ipnEntW
    omega
  have hWoff_sp : 1 ≤ x.t → x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU ≠ 0 →
      (((ipnAOff x.d (ipTeff x.d x.t) x fr).Wc pl'.conv ipnF0 (fun i => x.Φ.getD i 0) : ℕ) : ℤ) ≤ lim.word ∧
      (ipnAOff x.d (ipTeff x.d x.t) x fr).feT pl'.conv +
        (ipnAOff x.d (ipTeff x.d x.t) x fr).C4 pl'.conv ipnF0 (fun i => x.Φ.getD i 0) ≤ lim.space := by
    intro ht1 hpne
    obtain ⟨hpos, ht'_lg, hlegs_t', hMxr⟩ := hnorm_common ht1 hpne
    have ht'_le : ipTeff x.d x.t ≤ x.t := by unfold ipTeff; split_ifs <;> omega
    have hcore := ipn_core_need_le (A := ipnAOff x.d (ipTeff x.d x.t) x fr) (c := pl'.conv) (F := ipnF0)
      (φ := fun i => x.Φ.getD i 0) (M := M) (ps := ps) (fr := fr)
      hpos (fun _ => ipn_binPhi_getD hpre) hM10 hdG hLG hBdG (by simp [ipnAOff]) hoff hscale hbM hcm
      ⟨by simp only [ipnAOff]; change ipTeff x.d x.t + 1 ≤ G + M; omega,
       by simp [ipnAOff]; omega, by simp [ipnAOff]; omega,
       by simp [ipnAOff]; omega, by simp [ipnAOff]; omega, by simp [ipnAOff]; omega,
       by simp [ipnAOff]; omega, hF0_M.1, hF0_M.2.1, hF0_M.2.2.1,
       hF0_M.2.2.2.1, hF0_M.2.2.2.2.1, hF0_M.2.2.2.2.2⟩
      ht'_lg hclog_lg hlegs_t' (hMxr _ (Nat.mod_le _ _))
    have hcore1 : (ipnAOff x.d (ipTeff x.d x.t) x fr).Wc pl'.conv ipnF0 (fun i => x.Φ.getD i 0) ≤
        2 ^ (28 * M + 70) * G ^ (28 * M + 70) := hcore.1
    have hcore2 : (ipnAOff x.d (ipTeff x.d x.t) x fr).feT pl'.conv +
        (ipnAOff x.d (ipTeff x.d x.t) x fr).C4 pl'.conv ipnF0 (fun i => x.Φ.getD i 0) ≤
        fr + 2 ^ (28 * M + 70) * G ^ (28 * M + 70) := hcore.2
    exact ⟨hleW _ (hcore1.trans hleBig), le_trans hcore2 (by omega)⟩
  have hm := ipn_top (R := R) pl' x fr (ipTime pl' (ipnK pl') (incProdTask.pars x)) hpre hval hnorm
    hWdd hWzero (hleW _ (ht0_need.1.trans hleBig)) hWsel
    (fun ht1 hpne e he => (hWent_sp ht1 hpne e he).1)
    (fun ht1 hpne => (hWoff_sp ht1 hpne).1)
    hsw (by omega) (le_trans ht0_need.2 (by omega))
    (fun ht1 hpne e he => (hWent_sp ht1 hpne e he).2)
    (fun ht1 hpne => (hWoff_sp ht1 hpne).2)
    hD
    (fun ht1 h0 => ipn_time_zero pl' x μ fr hpre hval ht1 h0)
    (fun ht0 => ipn_time_t0 pl' x μ fr hpre ht0)
    (fun ht1 hpne j hj hdEq hΦEq => ipn_time_ent pl' x μ fr hpre hval ht1 hpne j hj hdEq hΦEq)
    (fun ht1 hpne hno => ipn_time_off pl' x μ fr hpre hval ht1 hpne hno)
  obtain ⟨b, hb, hend⟩ := hm
  have hb0 : (ipProg pl' ++ R)[0]? = some (ipTopBody pl'.ents) := by simp [ipProg]
  rw [hb0] at hb; cases hb
  exact hend

end Modular
end APSPResearch

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Merge: the runs of a sorted list (`ModSr2StepCorrMergeGrp`)

`grp(ORD, n, KAP, R, X, OKY, GS, GN, GV, GK)`: the list `ord` of `n` ids at `ORD` is sorted by
`rk a = KAP[a]·B + R[a]` (`R[a] < B`). For every run start `s` (`s = 0` or the pair
`(KAP, R)` changes), in order, it writes `GS[g] = s`, `GN[g] = X[ord s]`, `GV[g] = R[ord s]`,
`GK[g] = OKY[ord s]`; then `GS[nG] = n`; it returns `nG`. Layout: `GN = GS + n + 1`,
`GV = GN + n`, `GK = GV + n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The flag of a run start (local `14`, preset to `1`): cleared when `s > 0` and the pair
`(KAP, R)` of `ORD[s]` (local `12`) equals that of `ORD[s − 1]` (local `13`). -/
def sr2mgGrpFlagStmt : Stmt :=
  .ite (k 0 <' v 10)
    (.set 13 (M (v 0 +' v 10 -' k 1)) ;;
     .ite (M (v 2 +' v 12) =' M (v 2 +' v 13))
       (.ite (M (v 3 +' v 12) =' M (v 3 +' v 13)) (.set 14 (k 0)) .skip)
       .skip)
    .skip

/-- The group procedure. Locals `0..9` args, `10 s, 11 g, 12 a, 13 p, 14 flag`. -/
def sr2mgGrpBody : Stmt :=
  .set 10 (k 0) ;; .set 11 (k 0) ;; .set 12 (k 0) ;; .set 13 (k 0) ;; .set 14 (k 0) ;;
  .while (v 10 <' v 1)
    (.set 12 (M (v 0 +' v 10)) ;;
     .set 14 (k 1) ;;
     sr2mgGrpFlagStmt ;;
     .ite (v 14 =' k 1)
       (.store (v 6 +' v 11) (v 10) ;;
        .store (v 7 +' v 11) (M (v 4 +' v 12)) ;;
        .store (v 8 +' v 11) (M (v 3 +' v 12)) ;;
        .store (v 9 +' v 11) (M (v 5 +' v 12)) ;;
        .set 11 (v 11 +' k 1))
       .skip ;;
     .set 10 (v 10 +' k 1)) ;;
  .store (v 6 +' v 11) (v 1) ;;
  .set 0 (v 11)

/-- Equal ranks are equal pairs. -/
lemma sr2mg_rk_eq_iff {κ1 κ2 r1 r2 B : ℕ} (h1 : r1 < B) (h2 : r2 < B) :
    κ1 * B + r1 = κ2 * B + r2 ↔ κ1 = κ2 ∧ r1 = r2 := by
  constructor
  · intro h
    have e1 : (κ1 * B + r1) / B = κ1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h1, zero_add]
    have e2 : (κ2 * B + r2) / B = κ2 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h2, zero_add]
    have : κ1 = κ2 := by rw [← e1, ← e2, h]
    subst this; exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- The locals of the group loop. -/
def sr2mgGrpL (ORD n KAP R X OKY GS GN GV GK s g a : ℕ) (p f : ℤ) : List ℤ :=
  [(ORD : ℤ), (n : ℤ), (KAP : ℤ), (R : ℤ), (X : ℤ), (OKY : ℤ), (GS : ℤ), (GN : ℤ), (GV : ℤ),
    (GK : ℤ), (s : ℤ), (g : ℤ), (a : ℤ), p, f]

theorem sr2mgGrpFlag_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {ORD n KAP R X OKY GS GN GV GK s g a : ℕ} {p0 : ℤ} {p κa κp ra rp : ℕ}
    (hp : 0 < s → μ (ORD + (s - 1)) = (p : ℤ) ∧ ORD + (s - 1) < lim.space ∧
      μ (KAP + a) = κa ∧ μ (KAP + p) = κp ∧ μ (R + a) = ra ∧ μ (R + p) = rp ∧
      KAP + a < lim.space ∧ KAP + p < lim.space ∧ R + a < lim.space ∧ R + p < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim P d sr2mgGrpFlagStmt ⟨frame (sr2mgGrpL ORD n KAP R X OKY GS GN GV GK s g a p0 1), μ⟩
      40 fun σ => ∃ p' : ℤ, σ = ⟨frame (sr2mgGrpL ORD n KAP R X OKY GS GN GV GK s g a p'
        (if s = 0 ∨ ¬ (κa = κp ∧ ra = rp) then 1 else 0)), μ⟩ := by
  unfold sr2mgGrpFlagStmt
  light_if g1 g2 : (0 < s) using sr2mgGrpL
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hp g1
    have ea : ((ORD : ℤ) + s - 1).toNat = ORD + (s - 1) := by omega
    light_set (p : ℤ) using sr2mgGrpL, e1, ea
    light_if g3 g4 : (κa = κp) using sr2mgGrpL, e3, e4
    · light_if g5 g6 : (ra = rp) using sr2mgGrpL, e5, e6
      · light_set 0
        refine ⟨p, ?_⟩
        rw [if_neg (by omega)]
        simp only [setLocal, sr2mgGrpL]
      · light_skip
        refine ⟨p, ?_⟩
        rw [if_pos (by omega)]
        simp only [setLocal, sr2mgGrpL]
    · light_skip
      refine ⟨p, ?_⟩
      rw [if_pos (by omega)]
      simp only [setLocal, sr2mgGrpL]
  · light_skip
    refine ⟨p0, ?_⟩
    rw [if_pos (by omega)]

/-- The rank of the sort: `κ·B + r`. -/
def sr2mgRk (κ r : ℕ → ℕ) (B : ℕ) : ℕ → ℕ := fun a => κ a * B + r a

/-- The memory facts of the group loop after `s` positions. -/
def sr2mgGrpOK (μ μr : ℕ → ℤ) (ord : List ℕ) (rk x r o : ℕ → ℕ) (n GS s : ℕ) : Prop :=
  (∀ y, (y < GS ∨ GS + n + 1 + n + n + n ≤ y) → μr y = μ y) ∧
  ∀ q < (sr2mgSt rk ord s).length,
    μr (GS + q) = ((sr2mgSt rk ord s).getD q 0 : ℤ) ∧
    μr (GS + n + 1 + q) = (x (ord.getD ((sr2mgSt rk ord s).getD q 0) 0) : ℤ) ∧
    μr (GS + n + 1 + n + q) = (r (ord.getD ((sr2mgSt rk ord s).getD q 0) 0) : ℤ) ∧
    μr (GS + n + 1 + n + n + q) = (o (ord.getD ((sr2mgSt rk ord s).getD q 0) 0) : ℤ)

lemma sr2mgSt_length_le (rk : ℕ → ℕ) (ord : List ℕ) (s : ℕ) : (sr2mgSt rk ord s).length ≤ s := by
  unfold sr2mgSt
  exact (List.length_filter_le _ _).trans (by simp)

lemma sr2mg_getD_snoc (l : List ℕ) (s q : ℕ) (hq : q < l.length + 1) :
    (l ++ [s]).getD q 0 = if q < l.length then l.getD q 0 else s := by
  split_ifs with h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega), show q - l.length = 0 by omega]; rfl

set_option maxHeartbeats 1600000 in
theorem sr2mgGrp_meets {lim : Limits} {P : Program} {p d : ℕ} (hP : P[p]? = some sr2mgGrpBody)
    {μ : ℕ → ℤ} {ORD n KAP R X OKY GS B : ℕ} (ord : List ℕ) (κ r x o : ℕ → ℕ)
    (hlen : ord.length = n) (hord : ∀ s < n, μ (ORD + s) = (ord.getD s 0 : ℤ))
    (hval : ∀ a ∈ ord, μ (KAP + a) = κ a ∧ μ (R + a) = r a ∧ μ (X + a) = x a ∧
      μ (OKY + a) = o a ∧ r a < B ∧ KAP + a < GS ∧ R + a < GS ∧ X + a < GS ∧ OKY + a < GS)
    (hORD : ORD + n ≤ GS) (hsp : GS + n + 1 + n + n + n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Meets lim P p d [(ORD : ℤ), (n : ℤ), (KAP : ℤ), (R : ℤ), (X : ℤ), (OKY : ℤ), (GS : ℤ),
      ((GS + n + 1 : ℕ) : ℤ), ((GS + n + 1 + n : ℕ) : ℤ), ((GS + n + 1 + n + n : ℕ) : ℤ)] μ
      (120 * n + 60)
      (fun res μ' => res = ((sr2mgSt (sr2mgRk κ r B) ord n).length : ℤ) ∧
        μ' (GS + (sr2mgSt (sr2mgRk κ r B) ord n).length) = (n : ℤ) ∧
        sr2mgGrpOK μ μ' ord (sr2mgRk κ r B) x r o n GS n) := by
  refine Meets.of_body hP ?_
  unfold sr2mgGrpBody
  set rk := sr2mgRk κ r B with hrk
  have hmem : ∀ s < n, ord.getD s 0 ∈ ord := fun s hs => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  light_set 0
  light_set 0
  light_set 0
  light_set 0
  light_set 0
  let I : ℕ → State → Prop := fun s σ => ∃ (a : ℕ) (pp f : ℤ) (μr : ℕ → ℤ),
    σ = ⟨frame (sr2mgGrpL ORD n KAP R X OKY GS (GS + n + 1) (GS + n + 1 + n) (GS + n + 1 + n + n)
      s (sr2mgSt rk ord s).length a pp f), μr⟩ ∧ sr2mgGrpOK μ μr ord rk x r o n GS s
  refine Ends.next (n * 110 + 4) (Ends.whileConst (Q := I n) I n 100 ?_ ?_ ?_ (by light_time)
    |>.mono le_rfl fun σ h => ?_) (by light_time)
  · refine ⟨0, 0, 0, μ, ?_, fun y _ => rfl, fun q hq => ?_⟩
    · simp [setLocal, sr2mgGrpL, sr2mgSt]
    · simp [sr2mgSt] at hq
  · rintro s σ hs ⟨a, pp, f, μr, rfl, hok⟩
    refine ⟨by simp [sr2mgGrpL], by simp [sr2mgGrpL]; omega, ?_⟩
    have hgs : (sr2mgSt rk ord s).length ≤ s := sr2mgSt_length_le rk ord s
    have hma := hmem s hs
    obtain ⟨va1, va2, va3, va4, va5, va6, va7, va8, va9⟩ := hval _ hma
    have hμr : ∀ y < GS, μr y = μ y := fun y hy => hok.1 y (Or.inl hy)
    have eo : ((ORD : ℤ) + s).toNat = ORD + s := by omega
    have hO : μr (ORD + s) = (ord.getD s 0 : ℤ) := by rw [hμr _ (by omega), hord s hs]
    light_set ((ord.getD s 0 : ℕ) : ℤ) using sr2mgGrpL, eo, hO
    light_set 1 using sr2mgGrpL
    set a0 := ord.getD s 0 with ha0
    set g := (sr2mgSt rk ord s).length with hg
    set p0 := ord.getD (s - 1) 0 with hp0
    rw [show setLocal (setLocal (sr2mgGrpL ORD n KAP R X OKY GS (GS + n + 1) (GS + n + 1 + n)
        (GS + n + 1 + n + n) s g a pp f) 12 (a0 : ℤ)) 14 1 =
        sr2mgGrpL ORD n KAP R X OKY GS (GS + n + 1) (GS + n + 1 + n) (GS + n + 1 + n + n) s g a0 pp 1
        from by simp [setLocal, sr2mgGrpL]]
    have hfl := sr2mgGrpFlag_ends (lim := lim) (P := P) (d := d)
      (ORD := ORD) (n := n) (KAP := KAP) (R := R) (X := X) (OKY := OKY) (GS := GS)
      (GN := GS + n + 1) (GV := GS + n + 1 + n) (GK := GS + n + 1 + n + n) (s := s) (g := g)
      (a := a0) (p0 := pp) (p := p0) (κa := κ a0) (κp := κ p0) (ra := r a0) (rp := r p0) (μ := μr)
      (fun hs0 => by
        have hpm := hmem (s - 1) (by omega)
        obtain ⟨vp1, vp2, -, -, -, vp6, vp7, -, -⟩ := hval _ hpm
        refine ⟨by rw [hμr _ (by omega), hord _ (by omega)], by omega, by rw [hμr _ (by omega), va1],
          by rw [hμr _ (by omega), vp1], by rw [hμr _ (by omega), va2], by rw [hμr _ (by omega), vp2],
          by omega, by omega, by omega, by omega⟩) hsw hw1
    light_piece hfl with _ ⟨p', rfl⟩
    have hF : (if s = 0 ∨ ¬(κ a0 = κ p0 ∧ r a0 = r p0) then (1 : ℤ) else 0) =
        if sr2mgIsStart rk ord s = true then 1 else 0 := by
      have hra : r a0 < B := va5
      have hrp : s ≠ 0 → r p0 < B := fun h => (hval _ (hmem (s - 1) (by omega))).2.2.2.2.1
      unfold sr2mgIsStart
      by_cases h0 : s = 0
      · simp [h0]
      · rw [hrk]; unfold sr2mgRk
        rw [← ha0, ← hp0]
        by_cases he : κ a0 = κ p0 ∧ r a0 = r p0
        · have : κ a0 * B + r a0 = κ p0 * B + r p0 := (sr2mg_rk_eq_iff hra (hrp h0)).2 he
          simp [h0, he, this]
        · have : κ a0 * B + r a0 ≠ κ p0 * B + r p0 := fun h => he ((sr2mg_rk_eq_iff hra (hrp h0)).1 h)
          simp [h0, he, this]
    rw [hF]
    have hsucc := sr2mgSt_succ rk ord s
    by_cases hst : sr2mgIsStart rk ord s = true
    · rw [if_pos hst]
      rw [if_pos hst] at hsucc
      light_if h1 h2 : ((1 : ℤ) = 1) using sr2mgGrpL
      · have hX : μr (X + a0) = (x a0 : ℤ) := by rw [hμr _ (by omega), va3]
        have hR : μr (R + a0) = (r a0 : ℤ) := by rw [hμr _ (by omega), va2]
        have hK : μr (OKY + a0) = (o a0 : ℤ) := by rw [hμr _ (by omega), va4]
        have n1 : X + a0 ≠ GS + g := by omega
        have n2 : R + a0 ≠ GS + g := by omega
        have n3 : R + a0 ≠ GS + n + 1 + g := by omega
        have n4 : OKY + a0 ≠ GS + g := by omega
        have n5 : OKY + a0 ≠ GS + n + 1 + g := by omega
        have n6 : OKY + a0 ≠ GS + n + 1 + n + g := by omega
        light_store (GS + g) (s : ℤ) using sr2mgGrpL
        light_store (GS + n + 1 + g) (x a0 : ℤ) using sr2mgGrpL, Function.update_apply, n1, hX
        light_store (GS + n + 1 + n + g) (r a0 : ℤ) using sr2mgGrpL, Function.update_apply, n2, n3, hR
        light_store (GS + n + 1 + n + n + g) (o a0 : ℤ) using sr2mgGrpL, Function.update_apply, n4,
          n5, n6, hK
        light_set ((g + 1 : ℕ) : ℤ) using sr2mgGrpL
        light_set ((s + 1 : ℕ) : ℤ) using sr2mgGrpL, setLocal
        unfold sr2mgGrpOK at hok
        refine ⟨a0, p', 1, Function.update (Function.update (Function.update (Function.update μr
          (GS + g) ↑s) (GS + n + 1 + g) ↑(x a0)) (GS + n + 1 + n + g) ↑(r a0))
          (GS + n + 1 + n + n + g) ↑(o a0), ?_, fun y hy => ?_, fun q hq => ?_⟩
        · rw [hsucc, List.length_append]; simp [setLocal, sr2mgGrpL, hg]
        · simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact hok.1 y hy
        · rw [hsucc] at hq ⊢
          simp only [List.length_append, List.length_singleton] at hq
          rw [sr2mg_getD_snoc _ _ _ hq]
          simp only [Function.update_apply]
          by_cases hqg : q < g
          · rw [if_pos hqg]; obtain ⟨e1, e2, e3, e4⟩ := hok.2 q hqg
            refine ⟨?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> first | (exfalso; omega) | assumption)
          · have : q = g := by omega
            subst this; rw [if_neg (lt_irrefl _)]
            refine ⟨?_, ?_, ?_, ?_⟩ <;> (split_ifs <;> first | (exfalso; omega) | rfl)
      · exact absurd rfl h2
    · rw [if_neg hst]; rw [if_neg hst, List.append_nil] at hsucc
      light_if h1 h2 : ((0 : ℤ) = 1) using sr2mgGrpL
      · exact absurd h1 (by norm_num)
      · light_set ((s + 1 : ℕ) : ℤ) using sr2mgGrpL, setLocal
        refine ⟨a0, p', 0, μr, ?_, ?_⟩
        · rw [hsucc]; simp [setLocal, sr2mgGrpL, hg]
        · unfold sr2mgGrpOK at hok ⊢; rw [hsucc]; exact hok
  · rintro σ ⟨a, pp, f, μr, rfl, hok⟩
    exact ⟨by simp [sr2mgGrpL], by simp [sr2mgGrpL], a, pp, f, μr, rfl, hok⟩
  · obtain ⟨a, pp, f, μr, rfl, hok⟩ := h
    have hle := sr2mgSt_length_le rk ord n
    light_store (GS + (sr2mgSt rk ord n).length) (n : ℤ) using sr2mgGrpL
    light_set ((sr2mgSt rk ord n).length : ℤ) using sr2mgGrpL, setLocal
    refine ⟨by simp [setLocal, sr2mgGrpL], by simp, fun y hy => ?_, fun q hq => ?_⟩
    · simp only
      rw [Function.update_of_ne (by omega)]; exact hok.1 y hy
    · simp only
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hok.2 q hq

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# Merge: one side (`ModSr2StepCorrMergeSide`)

`side(OFF, q, g, NA, VA, w, w', POW, nX, mO, fO, nCell, nO, nK, BASE)`: with `n = M[OFF + nCell]`,
extract the records (`ModSr2StepCorrMergeExt`), sort them by `val mod 2^{w'}` (`w'` stable bit
passes, low bit first), then by `κ = row·nX + name < nK` (one stable pass), take the run starts
of the rank `κ·2^{w'} + val mod 2^{w'}` (`ModSr2StepCorrMergeGrp`), and count the groups per
output key `okey = row·mO + fO·name < nO` (`akkBuildCsr`). Layout from `BASE`: header
`BASE … BASE + 4` = `GS, GN, GV, OFFO, ORD`; `R = BASE + 5`, `X = R + n`, `KAP = R + 2n`,
`OKY = R + 3n`, `BITS = R + 4n`, `ORD = BITS + n·w'`, scratch `ORD + n … ORD + 4n`,
`POFF = ORD + 4n` (`2 nK + 5`), `GS = POFF + 2 nK + 5`, `GN = GS + n + 1`, `GV = GN + n`,
`GK = GV + n`, `OFFO = GK + n` (`nO + 1`), `CURO`, `VALO`; it returns `END = VALO + n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The order after the first `b` bit passes. -/
def sr2mgBitsOrd (x : ℕ → ℕ) (n : ℕ) : ℕ → List ℕ
  | 0 => List.range n
  | b + 1 => sr2mgPass (fun a => sr2mgBit (x a) b) 2 (sr2mgBitsOrd x n b)

lemma sr2mgBitsOrd_perm (x : ℕ → ℕ) (n b : ℕ) : (sr2mgBitsOrd x n b).Perm (List.range n) := by
  induction b with
  | zero => exact List.Perm.refl _
  | succ b ih =>
    exact (sr2mgPass_perm fun a _ => by have := sr2mgBit_le_one (x a) b; omega).trans ih

lemma sr2mgBitsOrd_sorted (x : ℕ → ℕ) (n b : ℕ) :
    (sr2mgBitsOrd x n b).Pairwise fun a c => x a % 2 ^ b ≤ x c % 2 ^ b := by
  induction b with
  | zero =>
    simp only [pow_zero, Nat.mod_one, le_refl]
    exact List.pairwise_of_forall fun _ _ => trivial
  | succ b ih =>
    have := sr2mgPass_sorted (key := fun a => sr2mgBit (x a) b) (nB := 2) (K := 2 ^ b)
      (fun a _ => Nat.mod_lt _ (by positivity)) ih
    refine this.imp fun {a c} h => ?_
    rw [sr2mg_mod_succ, sr2mg_mod_succ]
    have e1 := Nat.mul_comm (2 ^ b) (sr2mgBit (x a) b)
    have e2 := Nat.mul_comm (2 ^ b) (sr2mgBit (x c) b)
    omega

lemma sr2mgBitsOrd_length (x : ℕ → ℕ) (n b : ℕ) : (sr2mgBitsOrd x n b).length = n := by
  rw [(sr2mgBitsOrd_perm x n b).length_eq, List.length_range]

/-! ## The record functions of a side -/

/-- The full value of record `a`. -/
def sr2mgXv (μ : ℕ → ℤ) (VA a : ℕ) : ℕ := (μ (VA + a)).toNat

/-- `κ = row·nX + name`. -/
def sr2mgKap (μ : ℕ → ℤ) (off : ℕ → ℕ) (N q g NA nX a : ℕ) : ℕ :=
  sr2mgCellOf off N a / q * nX + sr2mgNameOf μ off N q g NA a

/-- The output key `row·mO + fO·name`. -/
def sr2mgOk (μ : ℕ → ℤ) (off : ℕ → ℕ) (N q g NA mO fO a : ℕ) : ℕ :=
  sr2mgCellOf off N a / q * mO + fO * sr2mgNameOf μ off N q g NA a

/-- The reduced value. -/
def sr2mgRv (μ : ℕ → ℤ) (VA w' a : ℕ) : ℕ := sr2mgXv μ VA a % 2 ^ w'

/-- The sorted order of a side. -/
def sr2mgOrd (μ : ℕ → ℤ) (off : ℕ → ℕ) (N q g NA VA w' nX nK n : ℕ) : List ℕ :=
  sr2mgPass (sr2mgKap μ off N q g NA nX) nK (sr2mgBitsOrd (sr2mgXv μ VA) n w')

/-- Cells of a side. -/
def sr2mgSideCells (n w' nK nO : ℕ) : ℕ := 14 * n + n * w' + 2 * nK + 2 * nO + 12

/-- Steps of a side. -/
def sr2mgSideSteps (n nCell w w' nK nO : ℕ) : ℕ :=
  (n + nCell) * (40 * w + 200) + w' * (300 * n + 600) + 600 * n + 100 * nK + 65 * nO + 1500

/-- The side procedure. Args `0 OFF, 1 q, 2 g, 3 NA, 4 VA, 5 w, 6 w', 7 POW, 8 nX, 9 mO, 10 fO,
11 nCell, 12 nO, 13 nK, 14 BASE`; locals `15 n, 16 R, 17 BITS, 18 ORD, 19 POFF, 20 GS, 21 OFFO,
22 b, 23 nG, 24 junk`. -/
def sr2mgSideBody (iExt iPass iGrp iCsr : ℕ) : Stmt :=
  .set 15 (M (v 0 +' v 11)) ;;
  .set 16 (v 14 +' k 5) ;;
  .set 17 (v 16 +' k 4 *' v 15) ;;
  .set 18 (v 17 +' v 15 *' v 6) ;;
  .set 19 (v 18 +' k 4 *' v 15) ;;
  .set 20 (v 19 +' k 2 *' v 13 +' k 5) ;;
  .set 21 (v 20 +' k 4 *' v 15 +' k 1) ;;
  .set 22 (k 0) ;; .set 23 (k 0) ;; .set 24 (k 0) ;;
  .call iExt [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 16, v 15, v 11] 24 ;;
  .while (v 22 <' v 6)
    (.call iPass [v 18, v 18 +' v 15, v 18 +' k 2 *' v 15, v 19, v 19 +' k 3, v 18 +' k 3 *' v 15,
        v 15, k 2, v 17, v 6, v 22] 24 ;;
     .set 22 (v 22 +' k 1)) ;;
  .call iPass [v 18, v 18 +' v 15, v 18 +' k 2 *' v 15, v 19, v 19 +' v 13 +' k 1,
      v 18 +' k 3 *' v 15, v 15, v 13, v 16 +' k 2 *' v 15, k 1, k 0] 24 ;;
  .call iGrp [v 18, v 15, v 16 +' k 2 *' v 15, v 16, v 16 +' v 15, v 16 +' k 3 *' v 15,
      v 20, v 20 +' v 15 +' k 1, v 20 +' k 2 *' v 15 +' k 1, v 20 +' k 3 *' v 15 +' k 1] 23 ;;
  .call iCsr [v 20 +' k 3 *' v 15 +' k 1, v 23, v 12, v 21, v 21 +' v 12 +' k 1,
      v 21 +' k 2 *' v 12 +' k 1] 24 ;;
  .store (v 14) (v 20) ;; .store (v 14 +' k 1) (v 20 +' v 15 +' k 1) ;;
  .store (v 14 +' k 2) (v 20 +' k 2 *' v 15 +' k 1) ;; .store (v 14 +' k 3) (v 21) ;;
  .store (v 14 +' k 4) (v 18) ;;
  .set 0 (v 21 +' k 2 *' v 12 +' k 1 +' v 15)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3200000 in
theorem sr2mgSide_meets {lim : Limits} {P : Program} {p iExt iPass iGrp iCsr iDesc d : ℕ}
    (hP : P[p]? = some (sr2mgSideBody iExt iPass iGrp iCsr))
    (hE : P[iExt]? = some (sr2mgExtBody iDesc)) (hD : P[iDesc]? = some sr2mgDescBody)
    (hPa : P[iPass]? = some (sr2mgPassBody iCsr)) (hG : P[iGrp]? = some sr2mgGrpBody)
    (hC : P[iCsr]? = some akkBuildCsrBody)
    {μ : ℕ → ℤ} {OFF q g NA VA w w' POW nX mO fO nCell nO nK BASE n : ℕ} (off : ℕ → ℕ)
    (hq : 0 < q) (hg : g ≤ 1) (hww : w' ≤ w)
    (hoff : ∀ i ≤ nCell, μ (OFF + i) = (off i : ℤ)) (hm : ∀ i < nCell, off i ≤ off (i + 1))
    (h0 : off 0 = 0) (hn : off nCell = n)
    (hNA : ∀ a < n, g = 1 → 0 ≤ μ (NA + a))
    (hVA : ∀ a < n, 0 ≤ μ (VA + a) ∧ (μ (VA + a)).toNat < 2 ^ w)
    (hpow : ∀ b < w, μ (POW + b) = ((2 ^ b : ℕ) : ℤ))
    (hK : ∀ a < n, sr2mgKap μ off nCell q g NA nX a < nK)
    (hO : ∀ a < n, sr2mgOk μ off nCell q g NA mO fO a < nO)
    (hrd : OFF + nCell < BASE ∧ NA + n ≤ BASE ∧ VA + n ≤ BASE ∧ POW + w ≤ BASE)
    (hsp : BASE + sr2mgSideCells n w' nK nO ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h2w : ((2 ^ w : ℕ) : ℤ) ≤ lim.word) (hqw : (q : ℤ) ≤ lim.word) (hdp : d + 3 < lim.depth) :
    Meets lim P p d [(OFF : ℤ), (q : ℤ), (g : ℤ), (NA : ℤ), (VA : ℤ), (w : ℤ), (w' : ℤ), (POW : ℤ),
      (nX : ℤ), (mO : ℤ), (fO : ℤ), (nCell : ℤ), (nO : ℤ), (nK : ℤ), (BASE : ℤ)] μ
      (sr2mgSideSteps n nCell w w' nK nO)
      (fun res μ' =>
        let ord := sr2mgOrd μ off nCell q g NA VA w' nX nK n
        let G := sr2mgSt (sr2mgRk (sr2mgKap μ off nCell q g NA nX) (sr2mgRv μ VA w') (2 ^ w')) ord n
        ∃ END GS ORD OFFO : ℕ, res = (END : ℤ) ∧ END ≤ BASE + sr2mgSideCells n w' nK nO ∧
          BASE + 5 ≤ ORD ∧ ORD + n ≤ GS ∧ GS + 4 * n + 1 ≤ OFFO ∧ OFFO + nO + 1 ≤ END ∧
          μ' BASE = (GS : ℤ) ∧ μ' (BASE + 1) = ((GS + n + 1 : ℕ) : ℤ) ∧
          μ' (BASE + 2) = ((GS + n + 1 + n : ℕ) : ℤ) ∧ μ' (BASE + 3) = (OFFO : ℤ) ∧
          μ' (BASE + 4) = (ORD : ℤ) ∧
          (∀ s < n, μ' (ORD + s) = (ord.getD s 0 : ℤ)) ∧
          (∀ t < G.length, μ' (GS + t) = (G.getD t 0 : ℤ) ∧
            μ' (GS + n + 1 + t) = (sr2mgNameOf μ off nCell q g NA (ord.getD (G.getD t 0) 0) : ℤ) ∧
            μ' (GS + n + 1 + n + t) = (sr2mgRv μ VA w' (ord.getD (G.getD t 0) 0) : ℤ)) ∧
          μ' (GS + G.length) = (n : ℤ) ∧
          (∀ b ≤ nO, μ' (OFFO + b) = (akkCsr_off
            (fun t => sr2mgOk μ off nCell q g NA mO fO (ord.getD (G.getD t 0) 0)) G.length b : ℤ)) ∧
          ∀ x, (x < BASE ∨ BASE + sr2mgSideCells n w' nK nO ≤ x) → μ' x = μ x) := by
  refine Meets.of_body hP ?_
  unfold sr2mgSideBody sr2mgSideSteps
  rw [show (n + nCell) * (40 * w + 200) = sr2mgExtSteps n nCell w - 100 by unfold sr2mgExtSteps; omega]
  have hES : 100 ≤ sr2mgExtSteps n nCell w := by unfold sr2mgExtSteps; omega
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hrd
  unfold sr2mgSideCells at hsp
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    omega
  have hnwc : ((n * w' : ℕ) : ℤ) = (n : ℤ) * (w' : ℤ) := by push_cast; ring
  set R := BASE + 5 with hR
  set BITS := R + 4 * n with hBITS
  set ORD := BITS + n * w' with hORD
  set POFF := ORD + 4 * n with hPOFF
  set GS := POFF + 2 * nK + 5 with hGS
  set OFFO := GS + 4 * n + 1 with hOFFO
  have hOn : μ (OFF + nCell) = (n : ℤ) := by rw [hoff nCell le_rfl, hn]
  have eo : ((OFF : ℤ) + nCell).toNat = OFF + nCell := by omega
  light_set (n : ℤ) using eo, hOn
  light_set (R : ℤ)
  light_set (BITS : ℤ)
  light_set (ORD : ℤ) using hnwc
  light_set (POFF : ℤ)
  light_set (GS : ℤ)
  light_set (OFFO : ℤ)
  light_set 0
  light_set 0
  light_set 0
  have hspc : (lim.space : ℤ) ≤ lim.word := hsw
  have hext := sr2mgExt_meets (lim := lim) (P := P) (d := d + 1) hE hD (μ := μ) (OFF := OFF) (q := q)
    (g := g) (NA := NA) (VA := VA) (w := w) (w' := w') (POW := POW) (nX := nX) (mO := mO) (fO := fO)
    (R := R) (n := n) (nCell := nCell) off hq hg hww hoff hm h0 hn hNA hVA hpow
    (fun a ha => by
      have h1 := hK a ha; have h2 := hO a ha
      unfold sr2mgKap at h1; unfold sr2mgOk at h2
      constructor
      · have : (sr2mgCellOf off nCell a / q * nX + sr2mgNameOf μ off nCell q g NA a : ℕ) < lim.space := by
          omega
        have : ((sr2mgCellOf off nCell a / q * nX + sr2mgNameOf μ off nCell q g NA a : ℕ) : ℤ) <
            lim.space := by exact_mod_cast this
        omega
      · have : (sr2mgCellOf off nCell a / q * mO + fO * sr2mgNameOf μ off nCell q g NA a : ℕ) <
            lim.space := by omega
        have : ((sr2mgCellOf off nCell a / q * mO + fO * sr2mgNameOf μ off nCell q g NA a : ℕ) : ℤ) <
            lim.space := by exact_mod_cast this
        omega)
    ⟨by omega, by omega, by omega, by omega⟩ (by omega) hsw h2w hqw (by omega)
  light_call hext with r1 μ1 ⟨hrec, hout1⟩
  set xv := sr2mgXv μ VA with hxv
  let L : ℕ → ℤ → List ℤ := fun b jk => [(OFF : ℤ), (q : ℤ), (g : ℤ), (NA : ℤ), (VA : ℤ), (w : ℤ), (w' : ℤ),
    (POW : ℤ), (nX : ℤ), (mO : ℤ), (fO : ℤ), (nCell : ℤ), (nO : ℤ), (nK : ℤ), (BASE : ℤ), (n : ℤ),
    (R : ℤ), (BITS : ℤ), (ORD : ℤ), (POFF : ℤ), (GS : ℤ), (OFFO : ℤ), (b : ℤ), 0, jk]
  let I : ℕ → State → Prop := fun b σ => ∃ (μb : ℕ → ℤ) (jk : ℤ), σ = ⟨frame (L b jk), μb⟩ ∧
    (∀ t < n, μb (ORD + t) = ((sr2mgBitsOrd xv n b).getD t 0 : ℤ)) ∧
    ∀ x, (x < ORD ∨ POFF + 5 ≤ x) → μb x = μ1 x
  have hbitsmem : ∀ b, ∀ a ∈ sr2mgBitsOrd xv n b, a < n := fun b a ha =>
    List.mem_range.1 ((sr2mgBitsOrd_perm xv n b).subset ha)
  refine Ends.next (w' * (300 * n + 600) + 10) (Ends.whileConst (Q := I w') I w' (300 * n + 550)
    ?_ ?_ ?_ ?_ |>.mono le_rfl fun σ h => ?_) ?_
  · refine ⟨μ1, r1, ?_, fun t ht => ?_, fun x _ => rfl⟩
    · simp [setLocal, L]
    · have := (hrec t ht).2.2.2.2.1
      rw [show R + n + n + n + n + n * w' + t = ORD + t by omega] at this
      rw [this]; simp [sr2mgBitsOrd, List.getD_eq_getElem?_getD, ht]
  · rintro b σ hb ⟨μb, jk, rfl, h1, h2⟩
    refine ⟨by simp [L], by simp [L]; omega, ?_⟩
    have hpass := sr2mgPass_meets (lim := lim) (P := P) (d := d + 1) hPa hC (μ := μb) (ORD := ORD)
      (ORD2 := ORD + n) (KEY := ORD + n + n) (OFF := POFF) (CUR := POFF + (2 + 1))
      (VAL := ORD + n + n + n) (n := n) (nB := 2) (KS := BITS) (st := w') (of := b) (LO := ORD)
      (sr2mgBitsOrd xv n b) (fun a => sr2mgBit (xv a) b) (sr2mgBitsOrd_length xv n b) h1
      (fun a ha => by
        have han := hbitsmem b a ha
        have haw : a * w' + w' ≤ n * w' := by
          have : (a + 1) * w' ≤ n * w' := Nat.mul_le_mul_right _ han
          rw [Nat.succ_mul] at this; exact this
        refine ⟨?_, by have := sr2mgBit_le_one (xv a) b; omega, by omega⟩
        rw [h2 _ (by omega)]
        have := (hrec a han).2.2.2.2.2 b hb
        rw [show R + n + n + n + n + a * w' + b = BITS + a * w' + b by omega] at this
        exact this)
      le_rfl rfl rfl rfl (by omega) rfl (by omega) hsw hw1 (by omega)
    unfold sr2mgPassSteps at hpass
    light_call hpass using L with r μ' ⟨q1, q2⟩
    light_set ((b + 1 : ℕ) : ℤ) using L
    refine ⟨μ', r, by simp [setLocal, L], q1, fun x hx => ?_⟩
    rw [q2 x (by omega)]; exact h2 x hx
  · rintro σ ⟨μb, jk, rfl, h1, h2⟩
    exact ⟨by simp [L], by simp [L], μb, jk, rfl, h1, h2⟩
  · simp only [Cond.cost, Expr.cost]
    have : w' * (1 + 1 + 1 + 1 + (300 * n + 550)) + 10 ≤ w' * (300 * n + 600) + 10 := by
      have := Nat.mul_le_mul_left w' (show 1 + 1 + 1 + 1 + (300 * n + 550) ≤ 300 * n + 600 by omega)
      omega
    omega
  · obtain ⟨μb, jk, rfl, hb1, hb2⟩ := h
    set κf := sr2mgKap μ off nCell q g NA nX with hκf
    set lb := sr2mgBitsOrd xv n w' with hlb
    have hlbn : lb.length = n := sr2mgBitsOrd_length xv n w'
    have hpass := sr2mgPass_meets (lim := lim) (P := P) (d := d + 1) hPa hC (μ := μb) (ORD := ORD)
      (ORD2 := ORD + n) (KEY := ORD + n + n) (OFF := POFF) (CUR := POFF + (nK + 1))
      (VAL := ORD + n + n + n) (n := n) (nB := nK) (KS := R + 2 * n) (st := 1) (of := 0) (LO := ORD)
      lb κf hlbn hb1 (fun a ha => by
        have han := hbitsmem w' a ha
        refine ⟨?_, hK a han, by omega⟩
        rw [hb2 _ (by omega), show R + 2 * n + a * 1 + 0 = R + n + n + a by ring]
        exact (hrec a han).2.2.1)
      le_rfl rfl rfl rfl (by omega) rfl (by omega) hsw hw1 (by omega)
    unfold sr2mgPassSteps at hpass
    light_call hpass using L with r2 μ2 ⟨hp1, hp2⟩
    set ord := sr2mgOrd μ off nCell q g NA VA w' nX nK n with hord
    have hordP : ord.Perm (List.range n) :=
      (sr2mgPass_perm fun a ha => hK a (hbitsmem w' a ha)).trans (sr2mgBitsOrd_perm xv n w')
    have hordm : ∀ a ∈ ord, a < n := fun a ha => List.mem_range.1 (hordP.subset ha)
    have hordl : ord.length = n := by rw [hordP.length_eq, List.length_range]
    have hp1' : ∀ t < n, μ2 (ORD + t) = (ord.getD t 0 : ℤ) := hp1
    set rv := sr2mgRv μ VA w' with hrv
    set nm := sr2mgNameOf μ off nCell q g NA with hnm
    set okf := sr2mgOk μ off nCell q g NA mO fO with hokf
    have hgrp := sr2mgGrp_meets (lim := lim) (P := P) (d := d + 1) hG (μ := μ2) (ORD := ORD) (n := n)
      (KAP := R + 2 * n) (R := R) (X := R + n) (OKY := R + 3 * n) (GS := GS) (B := 2 ^ w')
      ord κf rv nm okf hordl hp1' (fun a ha => by
        have han := hordm a ha
        obtain ⟨e1, e2, e3, e4, -, -⟩ := hrec a han
        have q1 : μ2 (R + 2 * n + a) = μ1 (R + 2 * n + a) := by rw [hp2 _ (by omega), hb2 _ (by omega)]
        have q2 : μ2 (R + a) = μ1 (R + a) := by rw [hp2 _ (by omega), hb2 _ (by omega)]
        have q3 : μ2 (R + n + a) = μ1 (R + n + a) := by rw [hp2 _ (by omega), hb2 _ (by omega)]
        have q4 : μ2 (R + 3 * n + a) = μ1 (R + 3 * n + a) := by rw [hp2 _ (by omega), hb2 _ (by omega)]
        refine ⟨?_, ?_, ?_, ?_, Nat.mod_lt _ (by positivity), by omega, by omega, by omega, by omega⟩
        · rw [q1, show R + 2 * n + a = R + n + n + a by ring, e3]; rfl
        · rw [q2, e1]; rfl
        · rw [q3, e2]
        · rw [q4, show R + 3 * n + a = R + n + n + n + a by ring, e4]; rfl)
      (by omega) (by omega) hsw hw1
    light_call hgrp using L with r3 μ3 ⟨hg1, hg2, hg3⟩
    subst hg1
    set G := sr2mgSt (sr2mgRk κf rv (2 ^ w')) ord n with hGdef
    have hGn : G.length ≤ n := sr2mgSt_length_le _ ord n
    set keyT : ℕ → ℕ := fun t => okf (ord.getD (G.getD t 0) 0) with hkeyT
    have hkey : ∀ t < G.length, μ3 (GS + 3 * n + 1 + t) = (keyT t : ℤ) ∧ keyT t < nO := by
      intro t ht
      refine ⟨?_, ?_⟩
      · rw [show GS + 3 * n + 1 + t = GS + n + 1 + n + n + t by ring]; exact ((hg3.2 t ht).2.2.2)
      · have hlt : G.getD t 0 < n := by
          rw [List.getD_eq_getElem _ _ ht]; exact sr2mgSt_lt _ ord ht
        have : ord.getD (G.getD t 0) 0 ∈ ord := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        exact hO _ (hordm _ this)
    have hcsr := Meets.of_body (d := d + 1) (Q := fun _ σm =>
        (∀ a, (a < OFFO ∨ OFFO + (nO + 1) ≤ a) → (a < OFFO + (nO + 1) ∨ OFFO + (nO + 1) + nO ≤ a) →
          (a < OFFO + (nO + 1) + nO ∨ OFFO + (nO + 1) + nO + G.length ≤ a) → σm a = μ3 a) ∧
        (∀ b ≤ nO, σm (OFFO + b) = (akkCsr_off keyT G.length b : ℤ)) ∧
        (∀ b < nO, ∀ k < (akkCsr_bucket keyT G.length b).length,
          σm (OFFO + (nO + 1) + nO + (akkCsr_off keyT G.length b + k)) =
            ((akkCsr_bucket keyT G.length b).getD k 0 : ℤ)))
      hC (akkBuildCsr_ends (P := P) (lim := lim) (key := keyT) (KEY := GS + 3 * n + 1)
        (len := G.length) (nBkt := nO) (OFF := OFFO) (CUR := OFFO + (nO + 1))
        (VAL := OFFO + (nO + 1) + nO) hkey (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) hsw hw1)
    light_call hcsr using L with r4 μ4 ⟨hc1, hc2, -⟩
    light_store BASE (GS : ℤ) using L
    light_store (BASE + 1) ((GS + n + 1 : ℕ) : ℤ) using L
    light_store (BASE + 2) ((GS + n + 1 + n : ℕ) : ℤ) using L
    light_store (BASE + 3) (OFFO : ℤ) using L
    light_store (BASE + 4) (ORD : ℤ) using L
    light_set ((OFFO + 2 * nO + 1 + n : ℕ) : ℤ) using L
    have h43 : ∀ x, (x < OFFO ∨ OFFO + 2 * nO + 1 + n ≤ x) → μ4 x = μ3 x := fun x hx =>
      hc1 x (by omega) (by omega) (by omega)
    have h32 : ∀ x, (x < GS ∨ GS + n + 1 + n + n + n ≤ x) → μ3 x = μ2 x := hg3.1
    have hup : ∀ x, (x < BASE ∨ BASE + 5 ≤ x) →
        Function.update (Function.update (Function.update (Function.update (Function.update μ4
          BASE (GS : ℤ)) (BASE + 1) ((GS + n + 1 : ℕ) : ℤ)) (BASE + 2) ((GS + n + 1 + n : ℕ) : ℤ))
          (BASE + 3) (OFFO : ℤ)) (BASE + 4) (ORD : ℤ) x = μ4 x := by
      intro x hx
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    have hGl : (sr2mgSt (sr2mgRk κf rv (2 ^ w')) ord n).length ≤ n := hGn
    refine ⟨OFFO + 2 * nO + 1 + n, GS, ORD, OFFO, by simp [setLocal, L], by unfold sr2mgSideCells; omega,
      by omega, by omega, by omega,
      by omega, by simp, by simp, by simp, by simp, by simp, fun t ht => ?_, fun t ht => ?_, ?_,
      fun b hb => ?_, fun x hx => ?_⟩
    · dsimp only; rw [hup _ (by omega), h43 _ (by omega), h32 _ (by omega)]; exact hp1' t ht
    · have ht' : t < G.length := ht
      obtain ⟨e1, e2, e3, -⟩ := hg3.2 t ht
      refine ⟨?_, ?_, ?_⟩
      · dsimp only; rw [hup _ (by omega), h43 _ (by omega)]; exact e1
      · dsimp only; rw [hup _ (by omega), h43 _ (by omega)]; exact e2
      · dsimp only; rw [hup _ (by omega), h43 _ (by omega)]; exact e3
    · dsimp only; rw [hup _ (by omega), h43 _ (by omega)]; exact hg2
    · dsimp only; rw [hup _ (by omega)]; exact hc2 b hb
    · unfold sr2mgSideCells at hx
      dsimp only; rw [hup _ (by omega), h43 _ (by omega), h32 _ (by omega), hp2 _ (by omega), hb2 _ (by omega)]
      exact hout1 x (by omega)
  · simp only [Expr.cost, Cond.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Merge: the groups of a sorted side as a reduced CSR (`ModSr2StepCorrMergeKid`)

Abstract facts about one side after the sort: records `a < n` with row `row a`, name
`nm a < nX` and value `x a`, sorted (`ord`, a permutation of `range n`) by the rank
`(row·nX + nm)·2^{w'} + x mod 2^{w'}`. The groups (run starts `G`, representative `rep t`)
are the distinct reduced records, in rank order; any key that is a monotone function of
`κ = row·nX + nm` is monotone along the groups, so the `akkCsr_off` counts are the group ranges.
-/

namespace APSPResearch.Modular.SharedRows

/-! ## 1. Counting offsets of a monotone key -/

lemma sr2mg_akkOff_succ_len (key : ℕ → ℕ) (i b : ℕ) :
    akkCsr_off key (i + 1) b = akkCsr_off key i b + (if key i < b then 1 else 0) := by
  induction b with
  | zero => simp [akkCsr_off_zero]
  | succ b ih =>
    rw [akkCsr_off_succ, akkCsr_off_succ, ih, akkCsr_cnt_succ]
    split_ifs <;> omega

lemma sr2mg_akkOff_iff (key : ℕ → ℕ) (len b : ℕ)
    (hmono : ∀ t1 t2, t1 ≤ t2 → t2 < len → key t1 ≤ key t2) :
    akkCsr_off key len b ≤ len ∧ ∀ t < len, (t < akkCsr_off key len b ↔ key t < b) := by
  induction len with
  | zero =>
    have : akkCsr_off key 0 b = 0 := by
      induction b with
      | zero => rfl
      | succ b ihb => rw [akkCsr_off_succ, ihb, akkCsr_cnt_zero]
    simp [this]
  | succ len ih =>
    obtain ⟨ih1, ih2⟩ := ih fun t1 t2 h1 h2 => hmono t1 t2 h1 (by omega)
    rw [sr2mg_akkOff_succ_len]
    by_cases hk : key len < b
    · have hall : ∀ t < len, key t < b := fun t ht => by
        have := hmono t len (by omega) (by omega); omega
      have : akkCsr_off key len b = len := by
        by_contra hne
        have := (ih2 (akkCsr_off key len b) (by omega)).2 (hall _ (by omega))
        omega
      rw [if_pos hk]
      refine ⟨by omega, fun t ht => ?_⟩
      constructor
      · intro _
        rcases Nat.lt_or_ge t len with h | h
        · exact hall t h
        · have : t = len := by omega
          subst this; exact hk
      · intro _; omega
    · rw [if_neg hk]
      refine ⟨by omega, fun t ht => ?_⟩
      rcases Nat.lt_or_ge t len with h | h
      · exact ih2 t h
      · have : t = len := by omega
        subst this
        constructor
        · intro h'; omega
        · intro h'; exact absurd h' hk

/-- The range `[off b, off (b+1))` of a monotone key is the set of indices with key `b`. -/
lemma sr2mg_akkOff_range (key : ℕ → ℕ) (len b t : ℕ)
    (hmono : ∀ t1 t2, t1 ≤ t2 → t2 < len → key t1 ≤ key t2) (ht : t < len) :
    (akkCsr_off key len b ≤ t ∧ t < akkCsr_off key len (b + 1)) ↔ key t = b := by
  have h1 := (sr2mg_akkOff_iff key len b hmono).2 t ht
  have h2 := (sr2mg_akkOff_iff key len (b + 1) hmono).2 t ht
  constructor
  · rintro ⟨a1, a2⟩
    have := h2.1 a2
    have : ¬ key t < b := fun h => absurd (h1.2 h) (by omega)
    omega
  · intro h
    refine ⟨?_, h2.2 (by omega)⟩
    by_contra hc
    exact absurd (h1.1 (by omega)) (by omega)


/-! ## 2. A sorted side -/

section Side

variable (row nm x : ℕ → ℕ) (nX w' : ℕ) (ord : List ℕ)

/-- `κ = row·nX + nm`. -/
def sr2mgKk : ℕ → ℕ := fun a => row a * nX + nm a

/-- Reduced value. -/
def sr2mgRr : ℕ → ℕ := fun a => x a % 2 ^ w'

/-- The rank. -/
def sr2mgRank : ℕ → ℕ := sr2mgRk (sr2mgKk row nm nX) (sr2mgRr x w') (2 ^ w')

/-- The groups. -/
def sr2mgGr : List ℕ := sr2mgSt (sr2mgRank row nm x nX w') ord ord.length

/-- Representative record of group `t`. -/
def sr2mgRep (t : ℕ) : ℕ := ord.getD ((sr2mgGr row nm x nX w' ord).getD t 0) 0

variable {row nm x nX w' ord}

lemma sr2mg_rank_eq_iff {a b : ℕ} (ha : nm a < nX) (hb : nm b < nX) :
    sr2mgRank row nm x nX w' a = sr2mgRank row nm x nX w' b ↔
      row a = row b ∧ nm a = nm b ∧ x a % 2 ^ w' = x b % 2 ^ w' := by
  unfold sr2mgRank sr2mgRk sr2mgKk sr2mgRr
  rw [sr2mg_rk_eq_iff (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)),
    sr2mg_rk_eq_iff ha hb]
  tauto

lemma sr2mg_rank_lt_kk {a b : ℕ}
    (h : sr2mgRank row nm x nX w' a < sr2mgRank row nm x nX w' b) :
    sr2mgKk row nm nX a ≤ sr2mgKk row nm nX b := by
  unfold sr2mgRank sr2mgRk sr2mgRr at h
  by_contra hc
  have h1 : x a % 2 ^ w' < 2 ^ w' := Nat.mod_lt _ (by positivity)
  have h2 : (sr2mgKk row nm nX b + 1) * 2 ^ w' ≤ sr2mgKk row nm nX a * 2 ^ w' :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at h2
  omega

/-- The hypotheses of a sorted side. -/
structure Sr2mgSorted (row nm x : ℕ → ℕ) (nX w' n : ℕ) (ord : List ℕ) : Prop where
  perm : ord.Perm (List.range n)
  nm_lt : ∀ a < n, nm a < nX
  sorted : ord.Pairwise fun a b => sr2mgRank row nm x nX w' a ≤ sr2mgRank row nm x nX w' b

variable {n : ℕ} (hS : Sr2mgSorted row nm x nX w' n ord)
include hS

lemma Sr2mgSorted.len : ord.length = n := by rw [hS.perm.length_eq, List.length_range]

lemma Sr2mgSorted.mem {a : ℕ} : a ∈ ord ↔ a < n := by
  rw [hS.perm.mem_iff, List.mem_range]

lemma Sr2mgSorted.get_mem {s : ℕ} (hs : s < n) : ord.getD s 0 ∈ ord := by
  rw [List.getD_eq_getElem _ _ (by rw [hS.len]; exact hs)]; exact List.getElem_mem _

lemma Sr2mgSorted.gr_len_le : (sr2mgGr row nm x nX w' ord).length ≤ n := by
  unfold sr2mgGr
  rw [← hS.len]
  exact (List.length_filter_le _ _).trans (by simp)

lemma Sr2mgSorted.gr_lt {t : ℕ} (ht : t < (sr2mgGr row nm x nX w' ord).length) :
    (sr2mgGr row nm x nX w' ord).getD t 0 < n := by
  rw [List.getD_eq_getElem _ _ ht, ← hS.len]; exact sr2mgSt_lt _ ord ht

lemma Sr2mgSorted.rep_lt {t : ℕ} (ht : t < (sr2mgGr row nm x nX w' ord).length) :
    sr2mgRep row nm x nX w' ord t < n :=
  hS.mem.1 (hS.get_mem (hS.gr_lt ht))

/-- Ranks of the groups strictly increase. -/
lemma Sr2mgSorted.rep_strict {t1 t2 : ℕ} (h12 : t1 < t2)
    (ht2 : t2 < (sr2mgGr row nm x nX w' ord).length) :
    sr2mgRank row nm x nX w' (sr2mgRep row nm x nX w' ord t1) <
      sr2mgRank row nm x nX w' (sr2mgRep row nm x nX w' ord t2) := by
  unfold sr2mgRep
  rw [List.getD_eq_getElem (sr2mgGr row nm x nX w' ord) 0 (show t1 < _ by omega),
    List.getD_eq_getElem (sr2mgGr row nm x nX w' ord) 0 ht2]
  exact sr2mg_rank_strict le_rfl hS.sorted h12 ht2

/-- A key that is a monotone function of `κ` is monotone along the groups. -/
lemma Sr2mgSorted.key_mono (F : ℕ → ℕ) (hF : ∀ a b, a ≤ b → F a ≤ F b) :
    ∀ t1 t2, t1 ≤ t2 → t2 < (sr2mgGr row nm x nX w' ord).length →
      F (sr2mgKk row nm nX (sr2mgRep row nm x nX w' ord t1)) ≤
        F (sr2mgKk row nm nX (sr2mgRep row nm x nX w' ord t2)) := by
  intro t1 t2 h12 ht2
  rcases Nat.eq_or_lt_of_le h12 with h | h
  · rw [h]
  · exact hF _ _ (sr2mg_rank_lt_kk (hS.rep_strict h ht2))

/-- The members of group `t`: the records of the same row, name and reduced value. -/
lemma Sr2mgSorted.run_mem {t : ℕ} (ht : t < (sr2mgGr row nm x nX w' ord).length) (a : ℕ) :
    (∃ s, (sr2mgGr row nm x nX w' ord).getD t 0 ≤ s ∧
        s < sr2mgEnd (sr2mgRank row nm x nX w') ord ord.length t ∧ ord.getD s 0 = a) ↔
      a < n ∧ row a = row (sr2mgRep row nm x nX w' ord t) ∧
        nm a = nm (sr2mgRep row nm x nX w' ord t) ∧
        x a % 2 ^ w' = x (sr2mgRep row nm x nX w' ord t) % 2 ^ w' := by
  have h := sr2mg_run_mem rfl hS.sorted ht a
  have e : (sr2mgGr row nm x nX w' ord).getD t 0 = (sr2mgGr row nm x nX w' ord)[t] :=
    List.getD_eq_getElem _ _ ht
  unfold sr2mgRep
  rw [e]
  unfold sr2mgGr
  rw [h, hS.mem]
  set rp := ord.getD (sr2mgSt (sr2mgRank row nm x nX w') ord ord.length)[t] 0 with hrp
  have hrpm : rp < n := hS.mem.1 (by
    rw [hrp, List.getD_eq_getElem _ _ (by have := sr2mgSt_lt _ ord ht; omega)]
    exact List.getElem_mem _)
  constructor
  · rintro ⟨ha, hr⟩; exact ⟨ha, (sr2mg_rank_eq_iff (hS.nm_lt a ha) (hS.nm_lt rp hrpm)).1 hr⟩
  · rintro ⟨ha, hr⟩; exact ⟨ha, (sr2mg_rank_eq_iff (hS.nm_lt a ha) (hS.nm_lt rp hrpm)).2 hr⟩

/-- Every record lies in a group. -/
lemma Sr2mgSorted.cover {a : ℕ} (ha : a < n) :
    ∃ t < (sr2mgGr row nm x nX w' ord).length,
      row (sr2mgRep row nm x nX w' ord t) = row a ∧ nm (sr2mgRep row nm x nX w' ord t) = nm a ∧
        x (sr2mgRep row nm x nX w' ord t) % 2 ^ w' = x a % 2 ^ w' := by
  obtain ⟨s, hs, hsa⟩ := List.getElem_of_mem (hS.mem.2 ha)
  obtain ⟨t, ht, h1, h2⟩ := sr2mg_run_cover (rk := sr2mgRank row nm x nX w') (ord := ord) hs
  have := (hS.run_mem ht a).1 ⟨s, by
    unfold sr2mgGr; rw [List.getD_eq_getElem _ _ ht]; exact h1, h2, by
    rw [List.getD_eq_getElem _ _ hs, hsa]⟩
  exact ⟨t, ht, this.2.1.symm, this.2.2.1.symm, this.2.2.2.symm⟩

/-- Distinct groups are distinct reduced records. -/
lemma Sr2mgSorted.rep_inj {t1 t2 : ℕ} (h1 : t1 < (sr2mgGr row nm x nX w' ord).length)
    (h2 : t2 < (sr2mgGr row nm x nX w' ord).length)
    (hr : row (sr2mgRep row nm x nX w' ord t1) = row (sr2mgRep row nm x nX w' ord t2))
    (hn : nm (sr2mgRep row nm x nX w' ord t1) = nm (sr2mgRep row nm x nX w' ord t2))
    (hx : x (sr2mgRep row nm x nX w' ord t1) % 2 ^ w' = x (sr2mgRep row nm x nX w' ord t2) % 2 ^ w') :
    t1 = t2 := by
  have he := (sr2mg_rank_eq_iff (x := x) (w' := w') (row := row)
    (hS.nm_lt _ (hS.rep_lt h1)) (hS.nm_lt _ (hS.rep_lt h2))).2 ⟨hr, hn, hx⟩
  rcases Nat.lt_trichotomy t1 t2 with h | h | h
  · exact absurd he (ne_of_lt (hS.rep_strict h h2))
  · exact h
  · exact absurd he.symm (ne_of_lt (hS.rep_strict h h1))

/-- Within one `κ`, the reduced values of the groups strictly increase. -/
lemma Sr2mgSorted.rr_strict {t1 t2 : ℕ} (h12 : t1 < t2)
    (h2 : t2 < (sr2mgGr row nm x nX w' ord).length)
    (hk : sr2mgKk row nm nX (sr2mgRep row nm x nX w' ord t1) =
      sr2mgKk row nm nX (sr2mgRep row nm x nX w' ord t2)) :
    x (sr2mgRep row nm x nX w' ord t1) % 2 ^ w' < x (sr2mgRep row nm x nX w' ord t2) % 2 ^ w' := by
  have := hS.rep_strict h12 h2
  unfold sr2mgRank sr2mgRk sr2mgRr at this
  rw [hk] at this
  omega

end Side

/-- A strictly increasing run of values below `K` has length at most `K`. -/
lemma sr2mg_strict_len_le (f : ℕ → ℕ) (A B K : ℕ) (hf : ∀ t1 t2, A ≤ t1 → t1 < t2 → t2 < B → f t1 < f t2)
    (hK : ∀ t, A ≤ t → t < B → f t < K) : B - A ≤ K := by
  have key : ∀ i, A + i < B → i ≤ f (A + i) := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := hf (A + i) (A + (i + 1)) (by omega) (by omega) hi
      omega
  by_cases h : A < B
  · have := key (B - A - 1) (by omega)
    have := hK (A + (B - A - 1)) (by omega) (by omega)
    omega
  · omega

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true

@[expose] public section


/-!
# Merge: the main procedure (`ModSr2StepCorrMergeMain`)

See the plan in `ModSr2StepCorrMerge`. Args `0 H, 1 w, 2 w', 3 swf, 4 POW, 5 KB`; locals
`6 cR, 7 cI, 8 cJ, 9 TT`, side A config `10 OFF, 11 q, 12 NA, 13 VA, 14 nX, 15 nCell`, side B
config `16 … 21`, `22 ENDA, 23 ENDB, 24 junk`, temporaries `25 EO, 26 EI, 27 ED, 28 LO, 29 LV,
30 nE, 31 nL`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Inputs of one side; the memory is read below `LIM` only. -/
def Sr2mgSideIn (μ : ℕ → ℤ) (off : ℕ → ℕ) (OFF q g NA VA w nX mO fO nCell nO nK n LIM : ℕ) :
    Prop :=
  0 < q ∧ g ≤ 1 ∧ (∀ i ≤ nCell, μ (OFF + i) = (off i : ℤ)) ∧ (∀ i < nCell, off i ≤ off (i + 1)) ∧
  off 0 = 0 ∧ off nCell = n ∧ (∀ a < n, g = 1 → 0 ≤ μ (NA + a)) ∧
  (∀ a < n, 0 ≤ μ (VA + a) ∧ (μ (VA + a)).toNat < 2 ^ w) ∧
  (∀ a < n, sr2mgKap μ off nCell q g NA nX a < nK) ∧
  (∀ a < n, sr2mgOk μ off nCell q g NA mO fO a < nO) ∧
  OFF + nCell < LIM ∧ NA + n ≤ LIM ∧ VA + n ≤ LIM ∧ q ≤ LIM

lemma sr2mgNameOf_congr {μ μ' : ℕ → ℤ} {off : ℕ → ℕ} {N q g NA a LIM : ℕ} (ha : NA + a < LIM)
    (hag : ∀ x < LIM, μ' x = μ x) : sr2mgNameOf μ' off N q g NA a = sr2mgNameOf μ off N q g NA a := by
  unfold sr2mgNameOf; rw [hag _ ha]

lemma Sr2mgSideIn.congr {μ μ' : ℕ → ℤ} {off : ℕ → ℕ} {OFF q g NA VA w nX mO fO nCell nO nK n LIM : ℕ}
    (h : Sr2mgSideIn μ off OFF q g NA VA w nX mO fO nCell nO nK n LIM)
    (hag : ∀ x < LIM, μ' x = μ x) : Sr2mgSideIn μ' off OFF q g NA VA w nX mO fO nCell nO nK n LIM := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  refine ⟨h1, h2, fun i hi => (hag _ (by omega)).trans (h3 i hi), h4, h5, h6,
    fun a ha hg => by rw [hag _ (by omega)]; exact h7 a ha hg,
    fun a ha => by rw [hag _ (by omega)]; exact h8 a ha, fun a ha => ?_, fun a ha => ?_,
    h11, h12, h13, h14⟩
  · unfold sr2mgKap; rw [sr2mgNameOf_congr (by omega) hag]; exact h9 a ha
  · unfold sr2mgOk; rw [sr2mgNameOf_congr (by omega) hag]; exact h10 a ha

/-- Outputs of one side (`μs` the memory at the call, `μ'` a later memory). -/
def Sr2mgSideOut (μs μ' : ℕ → ℤ) (off : ℕ → ℕ) (nCell q g NA VA w' nX mO fO nK nO n BASE END : ℕ) :
    Prop :=
  ∃ GS ORD OFFO : ℕ, BASE + 5 ≤ ORD ∧ ORD + n ≤ GS ∧ GS + 4 * n + 1 ≤ OFFO ∧ OFFO + nO + 1 ≤ END ∧
    μ' BASE = (GS : ℤ) ∧ μ' (BASE + 1) = ((GS + n + 1 : ℕ) : ℤ) ∧
    μ' (BASE + 2) = ((GS + n + 1 + n : ℕ) : ℤ) ∧ μ' (BASE + 3) = (OFFO : ℤ) ∧
    μ' (BASE + 4) = (ORD : ℤ) ∧
    (∀ s < n, μ' (ORD + s) = ((sr2mgOrd μs off nCell q g NA VA w' nX nK n).getD s 0 : ℤ)) ∧
    (∀ t < (sr2mgSt (sr2mgRk (sr2mgKap μs off nCell q g NA nX) (sr2mgRv μs VA w') (2 ^ w'))
        (sr2mgOrd μs off nCell q g NA VA w' nX nK n) n).length,
      μ' (GS + t) = ((sr2mgSt (sr2mgRk (sr2mgKap μs off nCell q g NA nX) (sr2mgRv μs VA w') (2 ^ w'))
        (sr2mgOrd μs off nCell q g NA VA w' nX nK n) n).getD t 0 : ℤ) ∧
      μ' (GS + n + 1 + t) = (sr2mgNameOf μs off nCell q g NA
        ((sr2mgOrd μs off nCell q g NA VA w' nX nK n).getD
          ((sr2mgSt (sr2mgRk (sr2mgKap μs off nCell q g NA nX) (sr2mgRv μs VA w') (2 ^ w'))
            (sr2mgOrd μs off nCell q g NA VA w' nX nK n) n).getD t 0) 0) : ℤ) ∧
      μ' (GS + n + 1 + n + t) = (sr2mgRv μs VA w'
        ((sr2mgOrd μs off nCell q g NA VA w' nX nK n).getD
          ((sr2mgSt (sr2mgRk (sr2mgKap μs off nCell q g NA nX) (sr2mgRv μs VA w') (2 ^ w'))
            (sr2mgOrd μs off nCell q g NA VA w' nX nK n) n).getD t 0) 0) : ℤ)) ∧
    μ' (GS + (sr2mgSt (sr2mgRk (sr2mgKap μs off nCell q g NA nX) (sr2mgRv μs VA w') (2 ^ w'))
        (sr2mgOrd μs off nCell q g NA VA w' nX nK n) n).length) = (n : ℤ) ∧
    (∀ b ≤ nO, μ' (OFFO + b) = (akkCsr_off
      (fun t => sr2mgOk μs off nCell q g NA mO fO ((sr2mgOrd μs off nCell q g NA VA w' nX nK n).getD
        ((sr2mgSt (sr2mgRk (sr2mgKap μs off nCell q g NA nX) (sr2mgRv μs VA w') (2 ^ w'))
          (sr2mgOrd μs off nCell q g NA VA w' nX nK n) n).getD t 0) 0))
      (sr2mgSt (sr2mgRk (sr2mgKap μs off nCell q g NA nX) (sr2mgRv μs VA w') (2 ^ w'))
        (sr2mgOrd μs off nCell q g NA VA w' nX nK n) n).length b : ℤ))

lemma Sr2mgSideOut.congr {μs μ1 μ2 : ℕ → ℤ} {off : ℕ → ℕ}
    {nCell q g NA VA w' nX mO fO nK nO n BASE END : ℕ}
    (h : Sr2mgSideOut μs μ1 off nCell q g NA VA w' nX mO fO nK nO n BASE END)
    (hag : ∀ x, BASE ≤ x → x < END → μ2 x = μ1 x) :
    Sr2mgSideOut μs μ2 off nCell q g NA VA w' nX mO fO nK nO n BASE END := by
  obtain ⟨GS, ORD, OFFO, b1, b2, b3, b4, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hGl := sr2mgSt_length_le (sr2mgRk (sr2mgKap μs off nCell q g NA nX) (sr2mgRv μs VA w') (2 ^ w'))
    (sr2mgOrd μs off nCell q g NA VA w' nX nK n) n
  refine ⟨GS, ORD, OFFO, b1, b2, b3, b4, (hag _ (by omega) (by omega)).trans h1,
    (hag _ (by omega) (by omega)).trans h2, (hag _ (by omega) (by omega)).trans h3,
    (hag _ (by omega) (by omega)).trans h4, (hag _ (by omega) (by omega)).trans h5,
    fun s hs => (hag _ (by omega) (by omega)).trans (h6 s hs), fun t ht => ?_,
    (hag _ (by omega) (by omega)).trans h8, fun b hb =>
      (hag _ (by omega) (by omega)).trans (h9 b hb)⟩
  obtain ⟨e1, e2, e3⟩ := h7 t ht
  exact ⟨(hag _ (by omega) (by omega)).trans e1, (hag _ (by omega) (by omega)).trans e2,
    (hag _ (by omega) (by omega)).trans e3⟩

/-- `gr(addr, f)`: `M[addr]` if `0 < f`, else `0`. -/
def sr2mgGrBody : Stmt := .ite (k 0 <' v 1) (.set 0 (M (v 0))) (.set 0 (k 0))

theorem sr2mgGr_meets {lim : Limits} {P : Program} {p d : ℕ} (hP : P[p]? = some sr2mgGrBody)
    {μ : ℕ → ℤ} {A f : ℕ} {val : ℕ} (hf : (f : ℤ) ≤ lim.word) (hval : 0 < f → μ A = val)
    (hA : 0 < f → A < lim.space) (hv : 0 < f → (val : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(A : ℤ), (f : ℤ)] μ 10
      (fun r μ' => r = ((if 0 < f then val else 0 : ℕ) : ℤ) ∧ μ' = μ) := by
  refine Meets.of_body hP ?_
  unfold sr2mgGrBody
  light_if h1 h2 : (0 < f)
  · have e1 := hval h1
    have e2 := hA h1
    have e3 := hv h1
    light_set (val : ℤ) using e1
    exact ⟨by simp [h1], rfl⟩
  · light_set 0
    exact ⟨by simp [h2], rfl⟩

/-- `sel(s, a, b)`: `a` if `s = 0`, else `b`. -/
def sr2mgSelBody : Stmt := .ite (v 0 =' k 0) (.set 0 (v 1)) (.set 0 (v 2))

theorem sr2mgSel_meets {lim : Limits} {P : Program} {p d : ℕ} (hP : P[p]? = some sr2mgSelBody)
    {μ : ℕ → ℤ} (sw : Bool) {a b : ℕ} (ha : (a : ℤ) ≤ lim.word) (hb : (b : ℤ) ≤ lim.word)
    (hw1 : (1 : ℤ) ≤ lim.word) :
    Meets lim P p d [(if sw then 1 else 0), (a : ℤ), (b : ℤ)] μ 10
      (fun r μ' => r = ((cond sw b a : ℕ) : ℤ) ∧ μ' = μ) := by
  refine Meets.of_body hP ?_
  unfold sr2mgSelBody
  cases sw
  · light_if h1 h2 : (True)
    · light_set (a : ℤ)
      exact ⟨by simp, rfl⟩
    · exact absurd trivial h2
  · light_if h1 h2 : (False)
    · exact absurd h1 id
    · light_set (b : ℤ)
      exact ⟨by simp, rfl⟩

/-- The main body. -/
def sr2mgMainBody (iSide iTtab iGr iSel : ℕ) : Stmt :=
  .set 6 (M (v 0 +' k 1)) ;; .set 7 (M (v 0 +' k 2)) ;; .set 8 (M (v 0 +' k 3)) ;;
  .set 9 (M (v 0 +' k 4)) ;; .set 25 (M (v 0 +' k 5)) ;; .set 28 (M (v 0 +' k 8)) ;;
  .set 30 (M (v 25 +' v 6)) ;; .set 31 (M (v 28 +' v 6 *' v 8)) ;;
  .call iGr [v 0 +' k 6, v 30] 26 ;; .call iGr [v 0 +' k 7, v 30] 27 ;;
  .call iGr [v 0 +' k 9, v 31] 29 ;;
  .call iSel [v 3, v 25, v 28] 10 ;; .call iSel [v 3, k 1, v 8] 11 ;;
  .call iSel [v 3, v 26, v 29] 12 ;; .call iSel [v 3, v 27, v 29] 13 ;;
  .call iSel [v 3, v 7, v 8] 14 ;; .call iSel [v 3, v 6, v 6 *' v 8] 15 ;;
  .call iSel [v 3, v 28, v 25] 16 ;; .call iSel [v 3, v 8, k 1] 17 ;;
  .call iSel [v 3, v 29, v 26] 18 ;; .call iSel [v 3, v 29, v 27] 19 ;;
  .call iSel [v 3, v 8, v 7] 20 ;; .call iSel [v 3, v 6 *' v 8, v 6] 21 ;;
  .call iSide [v 10, v 11, k 1 -' v 3, v 12, v 13, v 1, v 2, v 4, v 14, k 1, k 0, v 15, v 6,
    v 6 *' v 14, v 5 +' k 10] 22 ;;
  .call iSide [v 16, v 17, v 3, v 18, v 19, v 1, v 2, v 4, v 20, v 20, k 1, v 21, v 6 *' v 20,
    v 6 *' v 20, v 22] 23 ;;
  .call iTtab [v 9, v 17, v 11, v 14, v 20, v 1, v 2, v 4, v 23, v 23 +' v 14 *' v 20] 24 ;;
  .store (v 5) (v 23) ;; .store (v 5 +' k 1) (M (v 5 +' k 13)) ;;
  .store (v 5 +' k 2) (M (v 5 +' k 11)) ;; .store (v 5 +' k 3) (M (v 5 +' k 12)) ;;
  .store (v 5 +' k 4) (M (v 22 +' k 3)) ;; .store (v 5 +' k 5) (M (v 22 +' k 2)) ;;
  .store (v 5 +' k 6) (M (v 5 +' k 10)) ;; .store (v 5 +' k 7) (M (v 5 +' k 14)) ;;
  .store (v 5 +' k 8) (M (v 22)) ;; .store (v 5 +' k 9) (M (v 22 +' k 4)) ;;
  .set 0 (v 23 +' v 14 *' v 20 +' v 2)

/-- Ten header stores. -/
def sr2mgUpd10 (μ : ℕ → ℤ) (K : ℕ) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ℤ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update μ
    K v0) (K + 1) v1) (K + 2) v2) (K + 3) v3) (K + 4) v4) (K + 5) v5) (K + 6) v6) (K + 7) v7)
    (K + 8) v8) (K + 9) v9

lemma sr2mg_upd10 (μ : ℕ → ℤ) (K : ℕ) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ℤ) :
    (∀ x, (x < K ∨ K + 10 ≤ x) → sr2mgUpd10 μ K v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 x = μ x) ∧
    sr2mgUpd10 μ K v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 K = v0 ∧
    sr2mgUpd10 μ K v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (K + 1) = v1 ∧
    sr2mgUpd10 μ K v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (K + 2) = v2 ∧
    sr2mgUpd10 μ K v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (K + 3) = v3 ∧
    sr2mgUpd10 μ K v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (K + 4) = v4 ∧
    sr2mgUpd10 μ K v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (K + 5) = v5 ∧
    sr2mgUpd10 μ K v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (K + 6) = v6 ∧
    sr2mgUpd10 μ K v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (K + 7) = v7 ∧
    sr2mgUpd10 μ K v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (K + 8) = v8 ∧
    sr2mgUpd10 μ K v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (K + 9) = v9 := by
  unfold sr2mgUpd10
  refine ⟨fun x hx => ?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp⟩
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-- Steps of the main procedure. -/
def sr2mgMainSteps (nA nCA nB nCB nXA nXB cR w w' : ℕ) : ℕ :=
  sr2mgSideSteps nA nCA w w' (cR * nXA) cR + sr2mgSideSteps nB nCB w w' (cR * nXB) (cR * nXB) +
    sr2mgTtabSteps nXA nXB w + 1000

set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
theorem sr2mgMain_meets {lim : Limits} {P : Program} {p iSide iTtab iGr iSel iExt iPass iGrp iCsr iDesc d : ℕ}
    (hP : P[p]? = some (sr2mgMainBody iSide iTtab iGr iSel))
    (hGr : P[iGr]? = some sr2mgGrBody) (hSel : P[iSel]? = some sr2mgSelBody)
    (hS : P[iSide]? = some (sr2mgSideBody iExt iPass iGrp iCsr))
    (hTt : P[iTtab]? = some (sr2mgTtabBody iDesc))
    (hE : P[iExt]? = some (sr2mgExtBody iDesc)) (hD : P[iDesc]? = some sr2mgDescBody)
    (hPa : P[iPass]? = some (sr2mgPassBody iCsr)) (hG : P[iGrp]? = some sr2mgGrpBody)
    (hC : P[iCsr]? = some akkBuildCsrBody)
    {μ : ℕ → ℤ} {H w w' POW KB : ℕ} (sw : Bool)
    {cR cI cJ TT EO EI ED LO LV nE nL nA nB : ℕ} (offA offB : ℕ → ℕ) (tv : ℕ → ℕ → ℕ)
    (hH : μ (H + 1) = cR ∧ μ (H + 2) = cI ∧ μ (H + 3) = cJ ∧ μ (H + 4) = TT ∧ μ (H + 5) = EO ∧
      μ (H + 8) = LO ∧ μ (EO + cR) = nE ∧ μ (LO + cR * cJ) = nL ∧
      (0 < nE → μ (H + 6) = EI ∧ μ (H + 7) = ED) ∧ (0 < nL → μ (H + 9) = LV) ∧
      (nE = 0 → EI = 0 ∧ ED = 0) ∧ (nL = 0 → LV = 0))
    (hB : H + 10 ≤ KB ∧ cR ≤ KB ∧ cI ≤ KB ∧ cJ ≤ KB ∧ TT ≤ KB ∧ EI ≤ KB ∧ ED ≤ KB ∧ LV ≤ KB ∧
      nE ≤ KB ∧ nL ≤ KB ∧ EO + cR < KB ∧ LO + cR * cJ < KB)
    (hInA : Sr2mgSideIn μ offA (cond sw LO EO) (cond sw cJ 1) (cond sw 0 1) (cond sw LV EI)
      (cond sw LV ED) w (cond sw cJ cI) 1 0 (cond sw (cR * cJ) cR) cR (cR * cond sw cJ cI) nA KB)
    (hInB : Sr2mgSideIn μ offB (cond sw EO LO) (cond sw 1 cJ) (cond sw 1 0) (cond sw EI LV)
      (cond sw ED LV) w (cond sw cI cJ) (cond sw cI cJ) 1 (cond sw cR (cR * cJ))
      (cR * cond sw cI cJ) (cR * cond sw cI cJ) nB KB)
    (hT : ∀ i < cond sw cJ cI, ∀ j < cond sw cI cJ,
      μ (TT + i * cond sw 1 cJ + j * cond sw cJ 1) = (tv i j : ℤ) ∧ tv i j < 2 ^ w ∧
        TT + i * cond sw 1 cJ + j * cond sw cJ 1 < KB)
    (hnX : 0 < cI ∧ 0 < cJ) (hww : w' ≤ w)
    (hpow : ∀ b < w, μ (POW + b) = ((2 ^ b : ℕ) : ℤ)) (hPOW : POW + w ≤ KB)
    (hsp : KB + 10 + sr2mgSideCells nA w' (cR * cond sw cJ cI) cR +
      sr2mgSideCells nB w' (cR * cond sw cI cJ) (cR * cond sw cI cJ) + cI * cJ + w' ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h2w : ((2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hdp : d + 4 < lim.depth) :
    Meets lim P p d [(H : ℤ), (w : ℤ), (w' : ℤ), (if sw then 1 else 0), (POW : ℤ), (KB : ℤ)] μ
      (sr2mgMainSteps nA (cond sw (cR * cJ) cR) nB (cond sw cR (cR * cJ)) (cond sw cJ cI)
        (cond sw cI cJ) cR w w')
      (fun res μ' => ∃ (ENDA ENDB : ℕ) (μA : ℕ → ℤ),
        res = ((ENDB + cond sw cJ cI * cond sw cI cJ + w' : ℕ) : ℤ) ∧ KB + 10 ≤ ENDA ∧
        ENDA ≤ KB + 10 + sr2mgSideCells nA w' (cR * cond sw cJ cI) cR ∧ ENDA ≤ ENDB ∧
        ENDB ≤ ENDA + sr2mgSideCells nB w' (cR * cond sw cI cJ) (cR * cond sw cI cJ) ∧
        (∀ a < KB, μA a = μ a) ∧
        Sr2mgSideOut μ μ' offA (cond sw (cR * cJ) cR) (cond sw cJ 1) (cond sw 0 1) (cond sw LV EI)
          (cond sw LV ED) w' (cond sw cJ cI) 1 0 (cR * cond sw cJ cI) cR nA (KB + 10) ENDA ∧
        Sr2mgSideOut μA μ' offB (cond sw cR (cR * cJ)) (cond sw 1 cJ) (cond sw 1 0) (cond sw EI LV)
          (cond sw ED LV) w' (cond sw cI cJ) (cond sw cI cJ) 1 (cR * cond sw cI cJ)
          (cR * cond sw cI cJ) nB ENDA ENDB ∧
        (∀ i < cond sw cJ cI, ∀ j < cond sw cI cJ,
          μ' (ENDB + (i * cond sw cI cJ + j)) = ((tv i j % 2 ^ w' : ℕ) : ℤ)) ∧
        μ' KB = (ENDB : ℤ) ∧ μ' (KB + 1) = μ' (KB + 13) ∧ μ' (KB + 2) = μ' (KB + 11) ∧
        μ' (KB + 3) = μ' (KB + 12) ∧ μ' (KB + 4) = μ' (ENDA + 3) ∧ μ' (KB + 5) = μ' (ENDA + 2) ∧
        μ' (KB + 6) = μ' (KB + 10) ∧ μ' (KB + 7) = μ' (KB + 14) ∧ μ' (KB + 8) = μ' ENDA ∧
        μ' (KB + 9) = μ' (ENDA + 4) ∧ ∀ a < KB, μ' a = μ a) := by
  refine Meets.of_body hP ?_
  unfold sr2mgMainBody sr2mgMainSteps
  have h1 := hH.1
  have h2 := hH.2.1
  have h3 := hH.2.2.1
  have h4 := hH.2.2.2.1
  have h5 := hH.2.2.2.2.1
  have h8 := hH.2.2.2.2.2.1
  have hnE := hH.2.2.2.2.2.2.1
  have hnL := hH.2.2.2.2.2.2.2.1
  have h67 := hH.2.2.2.2.2.2.2.2.1
  have h9 := hH.2.2.2.2.2.2.2.2.2.1
  have hE0 := hH.2.2.2.2.2.2.2.2.2.2.1
  have hL0 := hH.2.2.2.2.2.2.2.2.2.2.2
  clear hH
  have b0 := hB.1
  have bR := hB.2.1
  have bI := hB.2.2.1
  have bJ := hB.2.2.2.1
  have bT := hB.2.2.2.2.1
  have bEI := hB.2.2.2.2.2.1
  have bED := hB.2.2.2.2.2.2.1
  have bLV := hB.2.2.2.2.2.2.2.1
  have bnE := hB.2.2.2.2.2.2.2.2.1
  have bnL := hB.2.2.2.2.2.2.2.2.2.1
  have bEO := hB.2.2.2.2.2.2.2.2.2.2.1
  have bLO := hB.2.2.2.2.2.2.2.2.2.2.2
  clear hB
  have hKs : KB ≤ lim.space := by unfold sr2mgSideCells at hsp; omega
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    omega
  have hRJ : ((cR * cJ : ℕ) : ℤ) = (cR : ℤ) * (cJ : ℤ) := by push_cast; ring
  have eH : ∀ c : ℕ, ((H : ℤ) + c).toNat = H + c := fun c => by omega
  have eH1 := eH 1; have eH2 := eH 2; have eH3 := eH 3; have eH4 := eH 4; have eH5 := eH 5
  have eH8 := eH 8
  push_cast at eH1 eH2 eH3 eH4 eH5 eH8
  have eE : ((EO : ℤ) + cR).toNat = EO + cR := by omega
  have eL : ((LO : ℤ) + cR * cJ).toNat = LO + cR * cJ := by rw [← hRJ]; omega
  light_set (cR : ℤ) using h1, eH1
  light_set (cI : ℤ) using h2, eH2
  light_set (cJ : ℤ) using h3, eH3
  light_set (TT : ℤ) using h4, eH4
  light_set (EO : ℤ) using h5, eH5
  light_set (LO : ℤ) using h8, eH8
  light_set (nE : ℤ) using hnE, eE
  light_set (nL : ℤ) using hnL, eL
  have hKw : (KB : ℤ) ≤ lim.word := by have : (KB : ℤ) ≤ lim.space := by exact_mod_cast hKs
                                       omega
  have g1 := sr2mgGr_meets (lim := lim) (P := P) (d := d + 1) hGr (μ := μ) (A := H + 6) (f := nE)
    (val := EI) (by omega) (fun h => (h67 h).1) (fun _ => by omega) (fun _ => by omega) hsw
  have g2 := sr2mgGr_meets (lim := lim) (P := P) (d := d + 1) hGr (μ := μ) (A := H + 7) (f := nE)
    (val := ED) (by omega) (fun h => (h67 h).2) (fun _ => by omega) (fun _ => by omega) hsw
  have g3 := sr2mgGr_meets (lim := lim) (P := P) (d := d + 1) hGr (μ := μ) (A := H + 9) (f := nL)
    (val := LV) (by omega) h9 (fun _ => by omega) (fun _ => by omega) hsw
  have q1 : (if 0 < nE then EI else 0) = EI := by
    split_ifs with h; rfl; exact ((hE0 (by omega)).1).symm
  have q2 : (if 0 < nE then ED else 0) = ED := by
    split_ifs with h; rfl; exact ((hE0 (by omega)).2).symm
  have q3 : (if 0 < nL then LV else 0) = LV := by
    split_ifs with h; rfl; exact (hL0 (by omega)).symm
  rw [q1] at g1; rw [q2] at g2; rw [q3] at g3
  light_call g1 with r1 μ1 hg_g1
  obtain rfl := hg_g1.1
  have hm1 := hg_g1.2
  clear hg_g1
  subst μ1
  light_call g2 with r2 μ2 hg_g2
  obtain rfl := hg_g2.1
  have hm2 := hg_g2.2
  clear hg_g2
  subst μ2
  light_call g3 with r3 μ3 hg_g3
  obtain rfl := hg_g3.1
  have hm3 := hg_g3.2
  clear hg_g3
  subst μ3
  have hRJK : cR * cJ ≤ KB := by omega
  have hRJw : ((cR * cJ : ℕ) : ℤ) ≤ lim.word := by
    have : ((cR * cJ : ℕ) : ℤ) ≤ KB := by exact_mod_cast hRJK
    omega
  have s0 := sr2mgSel_meets (lim := lim) (P := P) (d := d + 1) hSel (μ := μ) sw (a := EO) (b := LO)
    (by omega) (by omega) hw1
  light_call s0 using hRJ with t0 μs0 hg_s0
  obtain rfl := hg_s0.1
  have hmμs0 := hg_s0.2
  clear hg_s0
  subst μs0
  have s1 := sr2mgSel_meets (lim := lim) (P := P) (d := d + 1) hSel (μ := μ) sw (a := 1) (b := cJ)
    (by omega) (by omega) hw1
  light_call s1 using hRJ with t1 μs1 hg_s1
  obtain rfl := hg_s1.1
  have hmμs1 := hg_s1.2
  clear hg_s1
  subst μs1
  have s2 := sr2mgSel_meets (lim := lim) (P := P) (d := d + 1) hSel (μ := μ) sw (a := EI) (b := LV)
    (by omega) (by omega) hw1
  light_call s2 using hRJ with t2 μs2 hg_s2
  obtain rfl := hg_s2.1
  have hmμs2 := hg_s2.2
  clear hg_s2
  subst μs2
  have s3 := sr2mgSel_meets (lim := lim) (P := P) (d := d + 1) hSel (μ := μ) sw (a := ED) (b := LV)
    (by omega) (by omega) hw1
  light_call s3 using hRJ with t3 μs3 hg_s3
  obtain rfl := hg_s3.1
  have hmμs3 := hg_s3.2
  clear hg_s3
  subst μs3
  have s4 := sr2mgSel_meets (lim := lim) (P := P) (d := d + 1) hSel (μ := μ) sw (a := cI) (b := cJ)
    (by omega) (by omega) hw1
  light_call s4 using hRJ with t4 μs4 hg_s4
  obtain rfl := hg_s4.1
  have hmμs4 := hg_s4.2
  clear hg_s4
  subst μs4
  have s5 := sr2mgSel_meets (lim := lim) (P := P) (d := d + 1) hSel (μ := μ) sw (a := cR) (b := cR * cJ)
    (by omega) (by omega) hw1
  light_call s5 using hRJ with t5 μs5 hg_s5
  obtain rfl := hg_s5.1
  have hmμs5 := hg_s5.2
  clear hg_s5
  subst μs5
  have s6 := sr2mgSel_meets (lim := lim) (P := P) (d := d + 1) hSel (μ := μ) sw (a := LO) (b := EO)
    (by omega) (by omega) hw1
  light_call s6 using hRJ with t6 μs6 hg_s6
  obtain rfl := hg_s6.1
  have hmμs6 := hg_s6.2
  clear hg_s6
  subst μs6
  have s7 := sr2mgSel_meets (lim := lim) (P := P) (d := d + 1) hSel (μ := μ) sw (a := cJ) (b := 1)
    (by omega) (by omega) hw1
  light_call s7 using hRJ with t7 μs7 hg_s7
  obtain rfl := hg_s7.1
  have hmμs7 := hg_s7.2
  clear hg_s7
  subst μs7
  have s8 := sr2mgSel_meets (lim := lim) (P := P) (d := d + 1) hSel (μ := μ) sw (a := LV) (b := EI)
    (by omega) (by omega) hw1
  light_call s8 using hRJ with t8 μs8 hg_s8
  obtain rfl := hg_s8.1
  have hmμs8 := hg_s8.2
  clear hg_s8
  subst μs8
  have s9 := sr2mgSel_meets (lim := lim) (P := P) (d := d + 1) hSel (μ := μ) sw (a := LV) (b := ED)
    (by omega) (by omega) hw1
  light_call s9 using hRJ with t9 μs9 hg_s9
  obtain rfl := hg_s9.1
  have hmμs9 := hg_s9.2
  clear hg_s9
  subst μs9
  have s10 := sr2mgSel_meets (lim := lim) (P := P) (d := d + 1) hSel (μ := μ) sw (a := cJ) (b := cI)
    (by omega) (by omega) hw1
  light_call s10 using hRJ with t10 μs10 hg_s10
  obtain rfl := hg_s10.1
  have hmμs10 := hg_s10.2
  clear hg_s10
  subst μs10
  have s11 := sr2mgSel_meets (lim := lim) (P := P) (d := d + 1) hSel (μ := μ) sw (a := cR * cJ) (b := cR)
    (by omega) (by omega) hw1
  light_call s11 using hRJ with t11 μs11 hg_s11
  obtain rfl := hg_s11.1
  have hmμs11 := hg_s11.2
  clear hg_s11
  subst μs11
  simp only [setLocal]
  have qA := hInA.1
  have gA := hInA.2.1
  have hoffA := hInA.2.2.1
  have hmA := hInA.2.2.2.1
  have h0A := hInA.2.2.2.2.1
  have hnA := hInA.2.2.2.2.2.1
  have hNAA := hInA.2.2.2.2.2.2.1
  have hVAA := hInA.2.2.2.2.2.2.2.1
  have hKA := hInA.2.2.2.2.2.2.2.2.1
  have hOA := hInA.2.2.2.2.2.2.2.2.2.1
  have rA1 := hInA.2.2.2.2.2.2.2.2.2.2.1
  have rA2 := hInA.2.2.2.2.2.2.2.2.2.2.2.1
  have rA3 := hInA.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rA4 := hInA.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hInA
  have hsg : (1 : ℤ) - (if sw then 1 else 0) = ((cond sw 0 1 : ℕ) : ℤ) := by cases sw <;> simp
  have hs0 : (0 : ℤ) ≤ (if sw then 1 else 0) := by split_ifs <;> norm_num
  have hs1 : (if sw then 1 else 0 : ℤ) ≤ 1 := by split_ifs <;> norm_num
  have hRX : ((cR * cond sw cJ cI : ℕ) : ℤ) = (cR : ℤ) * ((cond sw cJ cI : ℕ) : ℤ) := by push_cast; ring
  unfold sr2mgSideCells at hsp
  have hRIs : cR * cI ≤ lim.space ∧ cR * cJ ≤ lim.space := by
    cases sw <;> simp only [cond_true, cond_false] at hsp <;> constructor <;> omega
  have hRI0 : (0 : ℤ) ≤ (cR : ℤ) * cI := by positivity
  have hRJ0 : (0 : ℤ) ≤ (cR : ℤ) * cJ := by positivity
  have hRIw : (cR : ℤ) * cI ≤ lim.word := by
    have : ((cR * cI : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRIs.1
    push_cast at this; omega
  have hRJw' : (cR : ℤ) * cJ ≤ lim.word := by
    have : ((cR * cJ : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRIs.2
    push_cast at this; omega
  have sA := sr2mgSide_meets (lim := lim) (P := P) (d := d + 1) hS hE hD hPa hG hC (μ := μ)
    (BASE := KB + 10) offA qA gA hww hoffA hmA h0A hnA hNAA hVAA hpow hKA hOA
    ⟨by omega, by omega, by omega, by omega⟩ (by unfold sr2mgSideCells; omega) hsw h2w
    (by omega) (by omega)
  light_call sA using hsg, hRX with eA μA ⟨ENDA, GSA, ORDA, OFFOA, rfl, hsAr⟩
  have hEA := hsAr.1
  have sA1 := hsAr.2.1
  have sA2 := hsAr.2.2.1
  have sA3 := hsAr.2.2.2.1
  have sA4 := hsAr.2.2.2.2.1
  have sA5 := hsAr.2.2.2.2.2.1
  have sA6 := hsAr.2.2.2.2.2.2.1
  have sA7 := hsAr.2.2.2.2.2.2.2.1
  have sA8 := hsAr.2.2.2.2.2.2.2.2.1
  have sA9 := hsAr.2.2.2.2.2.2.2.2.2.1
  have sA10 := hsAr.2.2.2.2.2.2.2.2.2.2.1
  have sA11 := hsAr.2.2.2.2.2.2.2.2.2.2.2.1
  have sA12 := hsAr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sA13 := hsAr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sAp := hsAr.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hsAr
  simp only [setLocal]
  have outA : Sr2mgSideOut μ μA offA (cond sw (cR * cJ) cR) (cond sw cJ 1) (cond sw 0 1)
      (cond sw LV EI) (cond sw LV ED) w' (cond sw cJ cI) 1 0 (cR * cond sw cJ cI) cR nA (KB + 10) ENDA :=
    ⟨GSA, ORDA, OFFOA, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13⟩
  have hEA2 : ENDA ≤ KB + 10 + sr2mgSideCells nA w' (cR * cond sw cJ cI) cR := hEA
  have hEA1 : KB + 10 ≤ ENDA := by omega
  have hEAp : ∀ x, (x < KB + 10 ∨ KB + 10 + sr2mgSideCells nA w' (cR * cond sw cJ cI) cR ≤ x) →
    μA x = μ x := sAp
  clear sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10 sA11 sA12 sA13 sA hoffA hmA h0A hnA hNAA hVAA hKA hOA
  have hagA : ∀ x < KB, μA x = μ x := fun x hx => sAp x (by omega)
  have hInB' := hInB.congr hagA
  have qB := hInB'.1
  have gB := hInB'.2.1
  have hoffB := hInB'.2.2.1
  have hmB := hInB'.2.2.2.1
  have h0B := hInB'.2.2.2.2.1
  have hnB := hInB'.2.2.2.2.2.1
  have hNAB := hInB'.2.2.2.2.2.2.1
  have hVAB := hInB'.2.2.2.2.2.2.2.1
  have hKB := hInB'.2.2.2.2.2.2.2.2.1
  have hOB := hInB'.2.2.2.2.2.2.2.2.2.1
  have rB1 := hInB'.2.2.2.2.2.2.2.2.2.2.1
  have rB2 := hInB'.2.2.2.2.2.2.2.2.2.2.2.1
  have rB3 := hInB'.2.2.2.2.2.2.2.2.2.2.2.2.1
  have rB4 := hInB'.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hInB'
  have hsg2 : ((cond sw 1 0 : ℕ) : ℤ) = (if sw then 1 else 0 : ℤ) := by cases sw <;> simp
  have hRX2 : ((cR * cond sw cI cJ : ℕ) : ℤ) = (cR : ℤ) * ((cond sw cI cJ : ℕ) : ℤ) := by
    push_cast; ring
  have sB := sr2mgSide_meets (lim := lim) (P := P) (d := d + 1) hS hE hD hPa hG hC (μ := μA)
    (BASE := ENDA) (POW := POW) (w := w) offB qB gB hww hoffB hmB h0B hnB hNAB hVAB
    (fun b hb => by rw [hagA _ (by omega)]; exact hpow b hb) hKB hOB
    ⟨by omega, by omega, by omega, by omega⟩ (by unfold sr2mgSideCells at hEA ⊢; omega) hsw h2w
    (by omega) (by omega)
  light_call sB using hsg2, hRX2 with eB μB ⟨ENDB, GSB, ORDB, OFFOB, rfl, hsBr⟩
  have hEB := hsBr.1
  have sB1 := hsBr.2.1
  have sB2 := hsBr.2.2.1
  have sB3 := hsBr.2.2.2.1
  have sB4 := hsBr.2.2.2.2.1
  have sB5 := hsBr.2.2.2.2.2.1
  have sB6 := hsBr.2.2.2.2.2.2.1
  have sB7 := hsBr.2.2.2.2.2.2.2.1
  have sB8 := hsBr.2.2.2.2.2.2.2.2.1
  have sB9 := hsBr.2.2.2.2.2.2.2.2.2.1
  have sB10 := hsBr.2.2.2.2.2.2.2.2.2.2.1
  have sB11 := hsBr.2.2.2.2.2.2.2.2.2.2.2.1
  have sB12 := hsBr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sB13 := hsBr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sBp := hsBr.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hsBr
  simp only [setLocal]
  have outB : Sr2mgSideOut μA μB offB (cond sw cR (cR * cJ)) (cond sw 1 cJ) (cond sw 1 0)
      (cond sw EI LV) (cond sw ED LV) w' (cond sw cI cJ) (cond sw cI cJ) 1 (cR * cond sw cI cJ)
      (cR * cond sw cI cJ) nB ENDA ENDB :=
    ⟨GSB, ORDB, OFFOB, sB1, sB2, sB3, sB4, sB5, sB6, sB7, sB8, sB9, sB10, sB11, sB12, sB13⟩
  have hEB2 : ENDB ≤ ENDA + sr2mgSideCells nB w' (cR * cond sw cI cJ) (cR * cond sw cI cJ) := hEB
  have hEB1 : ENDA ≤ ENDB := by omega
  have hEBp : ∀ x, (x < ENDA ∨ ENDA + sr2mgSideCells nB w' (cR * cond sw cI cJ) (cR * cond sw cI cJ)
    ≤ x) → μB x = μA x := sBp
  clear sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 sB11 sB12 sB13 sB hoffB hmB h0B hnB hNAB hVAB hKB hOB
  have hagB : ∀ x < KB, μB x = μ x := fun x hx => by rw [hEBp x (by omega), hagA x hx]
  have hXY : cond sw cJ cI * cond sw cI cJ = cI * cJ := by cases sw <;> simp [Nat.mul_comm]
  have hn2 : 0 < cond sw cI cJ := by cases sw <;> simp [hnX.1, hnX.2]
  have hXYc : ((cond sw cJ cI : ℕ) : ℤ) * ((cond sw cI cJ : ℕ) : ℤ) = ((cI * cJ : ℕ) : ℤ) := by
    rw [← hXY]; push_cast; ring
  have tT := sr2mgTtab_meets (lim := lim) (P := P) (d := d + 1) hTt hD (μ := μB) (TSRC := TT)
    (s1 := cond sw 1 cJ) (s2 := cond sw cJ 1) (n1 := cond sw cJ cI) (n2 := cond sw cI cJ) (w := w)
    (w' := w') (POW := POW) (TDST := ENDB) tv hn2 hww
    (fun i hi j hj => by
      obtain ⟨e1, e2, e3⟩ := hT i hi j hj
      exact ⟨by rw [hagB _ e3]; exact e1, e2, by omega⟩)
    (fun b hb => by rw [hagB _ (by omega)]; exact hpow b hb) (by omega)
    (by rw [hXY]; unfold sr2mgSideCells at hEA2 hEB2; omega) hsw h2w (by omega)
  rw [hXY] at tT
  have hJI0 : (0 : ℤ) ≤ (cJ : ℤ) * cI := by positivity
  have hIJ0 : (0 : ℤ) ≤ (cI : ℤ) * cJ := by positivity
  have hIJs : ((cI * cJ : ℕ) : ℤ) ≤ lim.space := by
    have : cI * cJ ≤ lim.space := by omega
    exact_mod_cast this
  have hIJw : (cI : ℤ) * cJ ≤ lim.word := by push_cast at hIJs; omega
  have hJIw : (cJ : ℤ) * cI ≤ lim.word := by rw [mul_comm]; exact hIJw
  clear hRX hRX2 hXY
  generalize cond sw cJ cI = XA at *
  generalize cond sw cI cJ = XB at *
  have hTw : (ENDB : ℤ) + (XA : ℤ) * XB ≤ lim.word := by
    have h1 : ENDB + cI * cJ ≤ lim.space := by unfold sr2mgSideCells at hEA2 hEB2; omega
    have h2 : ((ENDB + cI * cJ : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast h1
    rw [hXYc]; push_cast at h2 ⊢; omega
  have hTw0 : (0 : ℤ) ≤ (XA : ℤ) * XB := by positivity
  light_call tT using hXYc with eT μT htT
  have tT1 := htT.1
  have tT2 := htT.2
  clear htT
  simp only [setLocal]
  have hTA : ∀ x, KB + 10 ≤ x → x < ENDA → μT x = μA x := fun x h1 h2 => by
    rw [tT2 x (by omega), hEBp x (by omega)]
  have hTB : ∀ x, ENDA ≤ x → x < ENDB → μT x = μB x := fun x h1 h2 => tT2 x (by omega)
  obtain ⟨GSA, ORDA, OFFOA, houtA⟩ := id outA
  have a1 := houtA.1
  have a2 := houtA.2.1
  have a3 := houtA.2.2.1
  have a4 := houtA.2.2.2.1
  have a5 := houtA.2.2.2.2.1
  have a6 := houtA.2.2.2.2.2.1
  have a7 := houtA.2.2.2.2.2.2.1
  have a8 := houtA.2.2.2.2.2.2.2.1
  have a9 := houtA.2.2.2.2.2.2.2.2.1
  clear houtA
  obtain ⟨GSB, ORDB, OFFOB, houtB⟩ := id outB
  have b1 := houtB.1
  have b2 := houtB.2.1
  have b3 := houtB.2.2.1
  have b4 := houtB.2.2.2.1
  have b5 := houtB.2.2.2.2.1
  have b6 := houtB.2.2.2.2.2.1
  have b7 := houtB.2.2.2.2.2.2.1
  have b8 := houtB.2.2.2.2.2.2.2.1
  have b9 := houtB.2.2.2.2.2.2.2.2.1
  clear houtB
  have r10 : μT (KB + 10) = (GSA : ℤ) := (hTA _ (by omega) (by omega)).trans a5
  have r11 : μT (KB + 11) = ((GSA + nA + 1 : ℕ) : ℤ) := (hTA _ (by omega) (by omega)).trans a6
  have r12 : μT (KB + 12) = ((GSA + nA + 1 + nA : ℕ) : ℤ) := (hTA _ (by omega) (by omega)).trans a7
  have r13 : μT (KB + 13) = (OFFOA : ℤ) := (hTA _ (by omega) (by omega)).trans a8
  have r14 : μT (KB + 14) = (ORDA : ℤ) := (hTA _ (by omega) (by omega)).trans a9
  have s0 : μT ENDA = (GSB : ℤ) := (hTB _ (by omega) (by omega)).trans b5
  have s2 : μT (ENDA + 2) = ((GSB + nB + 1 + nB : ℕ) : ℤ) := (hTB _ (by omega) (by omega)).trans b7
  have s3 : μT (ENDA + 3) = (OFFOB : ℤ) := (hTB _ (by omega) (by omega)).trans b8
  have s4 : μT (ENDA + 4) = (ORDB : ℤ) := (hTB _ (by omega) (by omega)).trans b9
  have eK : ∀ c : ℕ, ((KB : ℤ) + c).toNat = KB + c := fun c => by omega
  have eK10 := eK 10; have eK11 := eK 11; have eK12 := eK 12; have eK13 := eK 13
  have eK14 := eK 14
  have eA : ∀ c : ℕ, ((ENDA : ℤ) + c).toNat = ENDA + c := fun c => by omega
  have eA2 := eA 2; have eA3 := eA 3; have eA4 := eA 4
  push_cast at eK10 eK11 eK12 eK13 eK14 eA2 eA3 eA4 r11 r12 s2
  have hsT : ENDB ≤ lim.space := by unfold sr2mgSideCells at hEA2 hEB2; omega
  have wv : (GSA : ℤ) + nA + 1 + nA ≤ lim.word ∧ (GSB : ℤ) + nB + 1 + nB ≤ lim.word ∧
      (OFFOA : ℤ) ≤ lim.word ∧ (OFFOB : ℤ) ≤ lim.word ∧ (ENDB : ℤ) ≤ lim.word := by
    have : ((ENDB : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsT
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have wv1 := wv.1
  have wv2 := wv.2.1
  have wv3 := wv.2.2.1
  have wv4 := wv.2.2.2.1
  have wv5 := wv.2.2.2.2
  clear wv
  have hn1 : ∀ c k : ℕ, k < 10 → (ENDA + c = KB + k) = False := fun c k hk => by
    simp only [eq_iff_iff, iff_false]; omega
  have hn2 : ∀ c : ℕ, (ENDA + c = KB) = False := fun c => by simp only [eq_iff_iff, iff_false]; omega
  have hn3 : ∀ k : ℕ, k < 10 → (ENDA = KB + k) = False := fun k hk => by
    simp only [eq_iff_iff, iff_false]; omega
  have hn4 : (ENDA = KB) = False := by simp only [eq_iff_iff, iff_false]; omega
  light_store KB (ENDB : ℤ)
  light_store (KB + 1) (OFFOA : ℤ) using eK13, r13
  light_store (KB + 2) ((GSA : ℤ) + nA + 1) using eK11, r11
  light_store (KB + 3) ((GSA : ℤ) + nA + 1 + nA) using eK12, r12
  light_store (KB + 4) (OFFOB : ℤ) using eA3, s3, Function.update_apply, hn1, hn2, hn3, hn4
  light_store (KB + 5) ((GSB : ℤ) + nB + 1 + nB) using eA2, s2, Function.update_apply, hn1, hn2, hn3, hn4
  light_store (KB + 6) (GSA : ℤ) using eK10, r10
  light_store (KB + 7) (ORDA : ℤ) using eK14, r14
  light_store (KB + 8) (GSB : ℤ) using s0, Function.update_apply, hn1, hn2, hn3, hn4
  light_store (KB + 9) (ORDB : ℤ) using eA4, s4, Function.update_apply, hn1, hn2, hn3, hn4
  have hTw2 : (ENDB : ℤ) + (XA : ℤ) * XB + w' ≤ lim.word := by
    have h1 : ENDB + cI * cJ + w' ≤ lim.space := by unfold sr2mgSideCells at hEA2 hEB2; omega
    have h2 : ((ENDB + cI * cJ + w' : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast h1
    rw [hXYc]; push_cast at h2 ⊢; omega
  have hfin : ((ENDB + XA * XB + w' : ℕ) : ℤ) = (ENDB : ℤ) + (XA : ℤ) * XB + w' := by push_cast; ring
  light_set ((ENDB + XA * XB + w' : ℕ) : ℤ) using hfin
  have hU := sr2mg_upd10 μT KB (ENDB : ℤ) (OFFOA : ℤ)
    ((GSA : ℤ) + nA + 1) ((GSA : ℤ) + nA + 1 + nA) (OFFOB : ℤ) ((GSB : ℤ) + nB + 1 + nB) (GSA : ℤ)
    (ORDA : ℤ) (GSB : ℤ) (ORDB : ℤ)
  have hU0 := hU.1
  have u0 := hU.2.1
  have u1 := hU.2.2.1
  have u2 := hU.2.2.2.1
  have u3 := hU.2.2.2.2.1
  have u4 := hU.2.2.2.2.2.1
  have u5 := hU.2.2.2.2.2.2.1
  have u6 := hU.2.2.2.2.2.2.2.1
  have u7 := hU.2.2.2.2.2.2.2.2.1
  have u8 := hU.2.2.2.2.2.2.2.2.2.1
  have u9 := hU.2.2.2.2.2.2.2.2.2.2
  clear hU
  have hKE : KB + 10 ≤ ENDA := hEA1
  refine ⟨ENDA, ENDB, μA, by simp [setLocal], hEA1, hEA2, hEB1, hEB2, hagA,
    outA.congr fun x h1 h2 => (hU0 x (Or.inr h1)).trans (hTA x h1 h2),
    outB.congr fun x h1 h2 => (hU0 x (Or.inr (le_trans hKE h1))).trans (hTB x h1 h2),
    fun i hi j hj => (hU0 _ (Or.inr (by omega))).trans (tT1 i hi j hj), u0,
    u1.trans (r13.symm.trans (hU0 _ (Or.inr (by omega))).symm),
    u2.trans (r11.symm.trans (hU0 _ (Or.inr (by omega))).symm),
    u3.trans (r12.symm.trans (hU0 _ (Or.inr (by omega))).symm),
    u4.trans (s3.symm.trans (hU0 _ (Or.inr (by omega))).symm),
    u5.trans (s2.symm.trans (hU0 _ (Or.inr (by omega))).symm),
    u6.trans (r10.symm.trans (hU0 _ (Or.inr (by omega))).symm),
    u7.trans (r14.symm.trans (hU0 _ (Or.inr (by omega))).symm),
    u8.trans (s0.symm.trans (hU0 _ (Or.inr (by omega))).symm),
    u9.trans (s4.symm.trans (hU0 _ (Or.inr (by omega))).symm),
    fun a ha => (hU0 a (Or.inl ha)).trans ((tT2 a (by omega)).trans (hagB a ha))⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Merge: `sr2sp_merge_rate` (`ModSr2StepCorrMerge`)

REMAINING (assembly, in this file), in order:
1. Program `P = [main, side, ttab, ext, desc, pass, grp, akkBuildCsrBody, gr, sel]`, `i = 0`.
2. From `Sr2spTupIn` get `Sr2TupAt μ H c` (the original `csr`) and `sr2scl_reg`; set
   `EI := if eOff cR = 0 then 0 else E_I` (same for `E_D`, `L_VAL` with `lOff (cR cJ)`), discharge
   `hH`, `hB`; `hInA/hInB` by `cases sw`: the `E` data is `off = eOff, q = 1, g = 1`, names
   `eI`, values `eD.val`; the `L` data is `off = lOff, q = cJ, g = 0`, names `cell % cJ`, values
   from `L_VAL` (`sr2mgCellOf_eq` gives the cell of a position; `nX = cI` resp. `cJ`, `κ < cR·nX`).
3. `Sr2spKidAt`: build `SrListCsr (sr2spInst c.ti hw sw)` with `T_TAB = ENDB` (hT from the table:
   `inst'.T i j = reduceMod (T i j)` or transposed, `sr2sp_reduce_val`), `E` fields from side A
   (`eOff = akkCsr_off (row ∘ rep) nG`, via `sr2mg_akkOff_range` + `Sr2mgSorted.key_mono` with
   `F = (· / nX)`), `L` fields from side B (`lOff = akkCsr_off (κ ∘ rep)`, `F = id`; `hl_sorted`
   by `Sr2mgSorted.rr_strict`, `hl_len` by `sr2mg_strict_len_le`); soundness / completeness /
   nodup via `Sr2mgSorted.run_mem`, `.cover`, `.rep_inj` and the original `csr` (`he_sound`,
   `he_complete`, `hl_mem_iff`). Inverse lists: `lst = (ord.drop (G p)).take (End p − G p)`
   (`ord` nodup as a permutation of `range n`), members by `run_mem`; `PreE/PreL` membership
   is exactly `a < n ∧ row a = v ∧ name a = i ∧ val a % 2^{w'} = d` (positions of row `v` are
   `[eOff v, eOff (v+1))`). New conjunct: `L_VAL` values `< 2^{w'}` (they are `rv`).
   `Sr2mgSorted` for each side: `perm` from `sr2mgPass_perm` / `sr2mgBitsOrd_perm`, `sorted`
   is the side's `κ` pass (`sr2mgPass_sorted` with `sr2mgBitsOrd_sorted`; `sr2mgOrd` unfolds).
   `sr2mg_ord_sorted` (below, built) gives `Sr2mgSorted` for `sr2mgOrd` (rows `cell / q`).
4. `need [N, D]` (`N = 2^w`, `D = TEND − TUP`): cells `≥ 10 + 2·(14 D + D·w + 4 D² + 12) + D² + w`
   (`w ≤ N`), word `≥ (KB-independent) space bound` per `Need.Ok`; depth 5. Cost: both sides
   `≤ 2000 (w+1)(E_tot + L_tot + cR(cI+cJ+1)) + …`, table `(w+1)·cI·cJ`.

MAIN plan (args `H, w, w', swf, POW, KB`): read `cR, cI, cJ, T_TAB, E_OFF, L_OFF` from the
tuple header, `nE = M[E_OFF + cR]`, `nL = M[L_OFF + cR·cJ]`; read `E_I, E_D` only if `nE > 0`
and `L_VAL` only if `nL > 0` (else `0`: unconstrained pointers may exceed the word). Choose the
side configs by `swf`: side A (the kid's first side) is the `E` data (`q = 1, g = 1, nX = cI`)
or, when `sw`, the `L` data (`q = cJ, g = 0, nX = cJ`); `mO = 1, fO = 0, nO = cR`. Side B is the
other data with `mO = nX, fO = 1, nO = nK = cR·nX` (output key = `κ` = cell). Side A at
`KB + 10`, side B at its end, then the `T` table (strides `(cJ, 1)` or `(1, cJ)` when `sw`,
`n1 = nX_A, n2 = nX_B`), then the header `KB..KB+9`: `T', OFFO_A, GN_A, GV_A, OFFO_B, GV_B,
GS_A, ORD_A, GS_B, ORD_B` (inverse lists: `OA = ORD_A`, `gA = GS_A`).
Kid fields: `eOff = akkCsr_off (row ∘ rep)`, `eI = name ∘ rep`, `eD = rv ∘ rep`; `lOff =
akkCsr_off (κ ∘ rep)`. Pitfalls: `light_*` tactics need `using <frame def>`; unfold step
constants (`sr2mgPassSteps`, `sr2mgExtSteps`) before `light_call`; big frames need
`maxRecDepth`; `set` abbreviations hide `G.length` from omega (restate with `have`).
-/

namespace APSPResearch.Modular.SharedRows

/-- The sorted order of a side satisfies `Sr2mgSorted` (rows `cell / q`, names, full values). -/
theorem sr2mg_ord_sorted {μ : ℕ → ℤ} {off : ℕ → ℕ} {N q g NA VA w' nX nK n : ℕ}
    (hK : ∀ a < n, sr2mgKap μ off N q g NA nX a < nK)
    (hnm : ∀ a < n, sr2mgNameOf μ off N q g NA a < nX) :
    Sr2mgSorted (fun a => sr2mgCellOf off N a / q) (sr2mgNameOf μ off N q g NA) (sr2mgXv μ VA)
      nX w' n (sr2mgOrd μ off N q g NA VA w' nX nK n) where
  perm := (sr2mgPass_perm fun a ha =>
    hK a (List.mem_range.1 ((sr2mgBitsOrd_perm (sr2mgXv μ VA) n w').subset ha))).trans
      (sr2mgBitsOrd_perm (sr2mgXv μ VA) n w')
  nm_lt := hnm
  sorted := sr2mgPass_sorted (fun a _ => Nat.mod_lt _ (by positivity))
    (sr2mgBitsOrd_sorted (sr2mgXv μ VA) n w')

end APSPResearch.Modular.SharedRows

end
end

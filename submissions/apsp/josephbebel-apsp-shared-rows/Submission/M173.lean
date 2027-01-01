module

public import Submission.M110
public import Submission.M126
public import Submission.M13
public import Submission.M139
public import Submission.M140
public import Submission.M151
public import Submission.M152
public import Submission.M154
public import Submission.M160
public import Submission.M162
public import Submission.M163
public import Submission.M164
public import Submission.M165
public import Submission.M166
public import Submission.M167
public import Submission.M169
public import Submission.M170
public import Submission.M186
public import Submission.M35
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Hub planner core, stage D1: sizes of the root layout as rates (`ModSr2Hub2PlanQCoreDEdZ`)

Prefix `sr2h2qdz`. At `lay = sr2hrdLay M n` (`B = nB`): small fields are `O(B)`; `2^{B a}` with
`100 a ≤ q M` has rate `q + 1` (`sr2h2qdz_pow2`); `NTb + 1` has rate `102` and `nd` rate `46` (both used at
the size rate `145`; `ND·(NTb+1)` itself has rate `147`), `2^{FT+OT}` rate
`101`, hence the class table bound `ClNB` rate `246`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Sizes

variable {M : ℕ}

theorem sr2h2qdz_small (hM : 0 < M) {g : ℕ → ℕ} (c : ℕ)
    (h : ∀ n, 0 < n → g n ≤ c * sr2hplNB M n) : Sr2h2qdxB 0 g := by
  refine ⟨c, 1, fun n hn => ?_⟩
  have := sr2hpl_nB_le_log hM n
  have h1 := h n hn
  have h2 := Nat.mul_le_mul_left c this
  simp only [pow_one, Nat.zero_mul, Nat.zero_div, pow_zero, mul_one]
  omega

/-- `2^{B a}` for a per-block exponent `a` with `100 a ≤ q M`. -/
theorem sr2h2qdz_pow2 (hM : 0 < M) {a q : ℕ} (h : 100 * a ≤ q * M) (hq : q ≤ 10 ^ 8) :
    Sr2h2qdxB (q + 1) fun n => 2 ^ (sr2hplNB M n * a) := by
  refine ⟨2 ^ (q * M + 1), 0, fun n hn => ?_⟩
  have hB := sr2hpl_nB_M_le hM n
  set B := sr2hplNB M n
  set L := Nat.log2 n
  have h1 : 100 * (B * a) ≤ q * (M * B) := by
    have := Nat.mul_le_mul_left B h; nlinarith
  have h2 : q * ((10 ^ 10 - 1) * (M * B)) ≤ q * (10 ^ 10 * (L + M)) := Nat.mul_le_mul_left q hB
  have h3 : q * L ≤ (10 ^ 10 - 1) * L := Nat.mul_le_mul_right _ (by omega)
  have h4 : B * a ≤ (q + 1) * L / 100 + q * M + 1 := by
    have e1 : q * ((10 ^ 10 - 1) * (M * B)) = (10 ^ 10 - 1) * (q * (M * B)) := by ring
    have e2 : q * (10 ^ 10 * (L + M)) = 10 ^ 10 * (q * L) + 10 ^ 10 * (q * M) := by ring
    have e3 : (q + 1) * L = q * L + L := by ring
    have hqM : 0 ≤ q * M := Nat.zero_le _
    omega
  calc 2 ^ (B * a) ≤ 2 ^ ((q + 1) * L / 100 + (q * M + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = _ := by rw [pow_add]; simp [mul_comm]

theorem sr2h2qdz_nTy (n : ℕ) : (sr2hrdLay M n).nTy = 1 := rfl

theorem sr2h2qdz_dX (n : ℕ) : (sr2hrdLay M n).dX = sr2hplNB M n * sr2hrtDXb M := rfl

theorem sr2h2qdz_dZ (n : ℕ) : (sr2hrdLay M n).dZ = sr2hplNB M n * sr2hrtDZb M := rfl

/-- `FT + OT ≤ nB · M`. -/
theorem sr2h2qdz_WT (n : ℕ) : sr2lake4WT (sr2hrdLay M n) ≤ sr2hplNB M n * M := by
  have h1 : (sr2hrtTy M).fT + (sr2hrtTy M).oT ≤ M := by
    have h := sr2hrl_T_le M
    have h2 : (((sr2hrtTy M).fT + (sr2hrtTy M).oT : ℕ) : ℚ) ≤ (sr2hrtBw M : ℚ) := by
      refine h.trans ?_
      have : (0 : ℚ) ≤ sr2hrtBw M := Nat.cast_nonneg _
      nlinarith
    have h3 : (sr2hrtTy M).fT + (sr2hrtTy M).oT ≤ sr2hrtBw M := by exact_mod_cast h2
    exact h3.trans (sr2hrt_bw_le M)
  unfold sr2lake4WT Sr2lakLay.FT Sr2lakLay.OT
  rw [sr2h2qcBf_tot, sr2h2qcBf_tot, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ h1

theorem sr2h2qdz_NTb_ge (lay : Sr2lakLay) :
    lay.labS ≤ sr2lagNTb lay ∧ lay.labT ≤ sr2lagNTb lay ∧ 17 ^ lay.dX ≤ sr2lagNTb lay ∧
      17 ^ lay.dZ ≤ sr2lagNTb lay := by
  have hS := sr2lalb_labS_pos lay
  have hT := sr2lalb_labT_pos lay
  have hX : 1 ≤ 17 ^ lay.dX := Nat.one_le_pow _ _ (by norm_num)
  have hZ : 1 ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
  unfold sr2lagNTb
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.mul_pos hS hT, Nat.mul_pos (Nat.mul_pos hS hT) hS,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS hT) hS) hT, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos hS hT) hS) hT) hX, Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos hS hT) hS) hT) hX) hZ]


/-- `NTb + 1` has rate 102 (`100·(2e₁ + 2W(t) + W(z)) ≤ 101·M`), stated at the size rate 145. -/
theorem sr2h2qdz_NTb (hM : 0 < M) : Sr2h2qdxB 145 fun n => sr2lagNTb (sr2hrdLay M n) + 1 := by
  have h2 := sr2h2qdz_pow2 hM (sr2h2qcB_expT_le M) (q := 101) (by norm_num)
  exact sr2h2qdx_mono (sr2h2qdx_le (sr2h2qdx_smul 2 h2) fun n _ => sr2h2qcB_NTb_core M n)
    (by norm_num)

/-- `nd` has rate 46 (`100·e₁ ≤ 45·M`), stated at the size rate 145. -/
theorem sr2h2qdz_ND (hM : 0 < M) : Sr2h2qdxB 145 fun n => sr2lagND (sr2hrdLay M n) := by
  have h2 := sr2h2qdz_pow2 hM (sr2h2qcB_expD_le M) (q := 45) (by norm_num)
  have h0 : Sr2h2qdxB 0 fun n => sr2hplNB M n * (M + 1) :=
    sr2h2qdz_small hM (M + 1) fun n _ => by rw [mul_comm]
  have h1 : Sr2h2qdxB 0 fun n => 11 * (sr2hplNB M n * (M + 1)) ^ 2 * 2 ^ M := by
    refine sr2h2qdx_mul0 (sr2h2qdx_smul 11 (sr2h2qdx_mono (sr2h2qdx_pow h0 2) (by simp)))
      (sr2h2qdx_const 0 _)
  have h3 := sr2h2qdx_mul h1 h2
  refine sr2h2qdx_mono (sr2h2qdx_le (by simpa using h3) fun n _ => ?_) (by norm_num)
  exact sr2h2qcB_ND_core M n

theorem sr2h2qdz_pow2WT (hM : 0 < M) :
    Sr2h2qdxB 101 fun n => 2 ^ sr2lake4WT (sr2hrdLay M n) := by
  refine sr2h2qdx_le (sr2h2qdz_pow2 hM (a := M) (q := 100) le_rfl (by norm_num)) fun n _ => ?_
  exact Nat.pow_le_pow_right (by norm_num) (sr2h2qdz_WT n)

/-- **The class table bound has rate 246.** -/
theorem sr2h2qdz_ClNB (hM : 0 < M) :
    Sr2h2qdxB 246 fun n => sr2lake6ClNB (sr2hrdLay M n) := by
  have h := sr2h2qdx_mul (sr2h2qdz_NTb hM) (sr2h2qdz_pow2WT hM)
  have h' := sr2h2qdx_add (sr2h2qdx_const 246 1) (sr2h2qdx_smul 2 (sr2h2qdx_mono h (by norm_num) : Sr2h2qdxB 246 _))
  refine sr2h2qdx_le h' fun n _ => ?_
  unfold sr2lake6ClNB sr2lake6TB
  rw [sr2h2qdz_nTy]
  have : sr2lagNTb (sr2hrdLay M n) ≤ sr2lagNTb (sr2hrdLay M n) + 1 := Nat.le_succ _
  nlinarith [Nat.mul_le_mul_right (2 ^ sr2lake4WT (sr2hrdLay M n)) this]

/-- A rate bound is a polynomial bound. -/
theorem sr2h2qdx_pb {p : ℕ} {f : ℕ → ℕ} (h : Sr2h2qdxB p f) : Sr2lakrvPB f := by
  obtain ⟨K, k, h⟩ := h
  refine ⟨K + f 0, k + p, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h1 := h N hN
  have hL : Nat.log2 N + 1 ≤ N + 1 := by have := Nat.log2_lt (n := N) (k := N) hN.ne'; have := Nat.lt_two_pow_self (n := N); omega
  have h2 : 2 ^ (p * Nat.log2 N / 100) ≤ (N + 1) ^ p := by
    have a1 : 2 ^ (p * Nat.log2 N / 100) ≤ (2 ^ Nat.log2 N) ^ p := by
      rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
    exact a1.trans (Nat.pow_le_pow_left ((Nat.log2_self_le hN.ne').trans (Nat.le_succ _)) p)
  calc f N ≤ K * (Nat.log2 N + 1) ^ k * 2 ^ (p * Nat.log2 N / 100) := h1
    _ ≤ K * (N + 1) ^ k * (N + 1) ^ p :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL k)) h2
    _ = K * (N + 1) ^ (k + p) := by ring
    _ ≤ (K + f 0) * (N + 1) ^ (k + p) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

end Sizes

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
# Hub planner core, stage D1: point data at the root (`ModSr2Hub2PlanQCoreDEdPt`)

Prefix `sr2h2qdpt`. **`sr2h2qdpt_pts`**: the root point-data library (`hPtsL`) from an externals
bundle `X` with `Sr2lakptCoreSpec X` and the bounds `Sr2h2qdPtsHyp` on the time (rate `≤ 2.7`) and
on the cells and word slack (polynomial) at `lay = sr2hrdLay M n`, `nSub ≤ 64 n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The bounds on a point-data bundle at the root layout. -/
structure Sr2h2qdPtsHyp (M : ℕ) (X : Sr2lakptExt) : Prop where
  spec : Sr2lakptCoreSpec X
  time : ∃ C k : ℕ, ∀ n nSub : ℕ, 0 < n → nSub ≤ 64 * n →
    sr2lakptCTime X n nSub n (sr2hrdLay M n) ≤ sr2plBudget C k (27 / 10) n
  size : ∃ A e : ℕ, ∀ n nSub : ℕ, nSub ≤ 64 * n →
    sr2lakptCCells X n nSub n (sr2hrdLay M n) + sr2lakptCWord X n nSub n (sr2hrdLay M n) ≤
      A * (n + 1) ^ e

/-- The need of the point-data library. -/
noncomputable def sr2h2qdptNeed (A e : ℕ) (ps : List ℕ) : Need :=
  ⟨A * (ps.getD 0 0 + 1) ^ e + 1000, A * (ps.getD 0 0 + 1) ^ e + 1000, 12⟩

theorem sr2h2qdpt_need_poly (A e : ℕ) : PolyNeedN (sr2h2qdptNeed A e) :=
  sr2lakrv_polyNeedN (f := fun N => ⟨A * (N + 1) ^ e + 1000, A * (N + 1) ^ e + 1000, 12⟩)
    (fun ps => rfl)
    (sr2lakrv_pb_add ⟨A, e, fun N => le_rfl⟩ (sr2lakrv_pb_const 1000))
    (sr2lakrv_pb_add ⟨A, e, fun N => le_rfl⟩ (sr2lakrv_pb_const 1000)) (sr2lakrv_pb_const 12)

/-- **Point data at the root** (`hPtsL`). -/
theorem sr2h2qdpt_pts {M : ℕ} (hM : 0 < M) {X : Sr2lakptExt} (hX : Sr2h2qdPtsHyp M X) :
    Sr2h2qcBLib (Sr2h2qdrPts M) := by
  obtain ⟨C, k, hbud⟩ := hX.time
  obtain ⟨A, e, hsz⟩ := hX.size
  set T := sr2lakptSk 1 (fun _ => sr2hrtTy M) with hT
  refine ⟨sr2lakptCCode X T, 0, C, k, sr2h2qdptNeed A e, sr2h2qdpt_need_poly A e,
    fun Prog o hat => ?_⟩
  intro lim d n nSub φ π μ POOL FR LAY O hn hs hdig hfr hlay hlayl hpool hPO hok
  obtain ⟨hw, hc, hsw, hd⟩ := hok
  simp only [sr2h2qdptNeed, List.getD_cons_zero] at hw hc hd
  have hsz' := hsz n nSub hs
  have hJT : (sr2hrdLay M n).JT ≤ (sr2hrdLay M n).dX + (sr2hrdLay M n).SP :=
    sr2hpl_JT_le (sr2hrt_nJ_le M)
  set S := O + sr2lakptCCells X n nSub n (sr2hrdLay M n) with hS
  have hS' : S ≤ lim.space := by omega
  have hStd : Std { lim with space := S } := by
    refine ⟨?_, ?_⟩
    · show ((S : ℕ) : ℤ) ≤ lim.word
      have : ((S : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hS'
      linarith
    · show (100 : ℤ) ≤ lim.word
      have : (1000 : ℤ) ≤ ((A * (n + 1) ^ e + 1000 : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left 1000 _
      linarith
  have hword : (((S : ℕ) + sr2lakptCWord X n nSub n (sr2hrdLay M n) : ℕ) : ℤ) ≤ lim.word := by
    have : S + sr2lakptCWord X n nSub n (sr2hrdLay M n) ≤ lim.space := by omega
    have h2 : ((S + sr2lakptCWord X n nSub n (sr2hrdLay M n) : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast this
    linarith
  have hm := hX.spec T (sr2hrdLay M n) ⟨rfl, rfl⟩ Prog (o + 0) (fun i h => by simpa using hat i h) []
    { lim with space := S } d φ π n μ POOL FR LAY O hStd (by show d + 12 ≤ lim.depth; omega)
    hdig hfr hlay hlayl hpool hPO (fun β _ => by show 0 < 1; norm_num) hJT
    (by show O + _ ≤ S; omega) (by show (((S : ℕ) + _ : ℕ) : ℤ) ≤ lim.word; exact hword)
  rw [List.append_nil] at hm
  obtain ⟨body, hb, σ'', c', he', hc'', hq', -⟩ := APSPResearch.Frontier.Meets.space_frame
    (S := S) (lim := lim) hS' hm
  exact ⟨body, hb, σ'', c', he', hc''.trans (hbud n nSub hn hs |> fun h => by exact h), hq'⟩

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
# Hub planner core, stage D1: the core time at the root layout (`ModSr2Hub2PlanQCoreDEdC`)

Prefix `sr2h2qdc`. `sr2lake6T` is monotone in the sub-pool count `nP`; at `nP = 64 n`,
`EB = sr2h2qdEB n` its rate is `246`.
-/

namespace APSPResearch.Modular.SharedRows

section Mono

theorem sr2h2qdc_fld_mono {X Y : ℕ} (h : X ≤ Y) : sr2lake6FldT X ≤ sr2lake6FldT Y := by
  have h1 := sr2lnkrexm_ldT_mono (Nat.add_le_add_right h 1) (Nat.add_le_add_right h 1)
  have h2 := sr2lnkrexm_log2_mono h
  unfold sr2lake6FldT; omega

theorem sr2h2qdc_pt_mono {X Y : ℕ} (h : X ≤ Y) : sr2lake6PtT X ≤ sr2lake6PtT Y := by
  have h1 := sr2lnkrexm_ldT_mono h h
  have h2 := sr2h2qdc_fld_mono h
  unfold sr2lake6PtT; omega

theorem sr2h2qdc_fill_mono {a b x y : ℕ} (ha : a ≤ b) (hx : x ≤ y) :
    sr2lake3FillT a x ≤ sr2lake3FillT b y := by
  unfold sr2lake3FillT
  have := Nat.mul_le_mul ha (Nat.add_le_add_right hx 30)
  omega

theorem sr2h2qdc_PtRT_mono (lay : Sr2lakLay) (numR : ℕ) {s t : ℕ} (h : s ≤ t) :
    sr2lake6PtRT lay numR s ≤ sr2lake6PtRT lay numR t := by
  unfold sr2lake6PtRT
  refine sr2h2qdc_fill_mono (by omega) (Nat.add_le_add_right (sr2h2qdc_pt_mono ?_) 40)
  unfold sr2lake6PX; omega

theorem sr2h2qdc_TE_mono (C numR numJ nE : ℕ) {s t : ℕ} (h : s ≤ t) :
    sr2lkrgTE C numR numJ s nE ≤ sr2lkrgTE C numR numJ t nE := by
  unfold sr2lkrgTE
  have h1 : Nat.log 2 (numR * s) ≤ Nat.log 2 (numR * t) := Nat.log_mono_right (Nat.mul_le_mul_left _ h)
  have h2 := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left numR h) 1)
    (Nat.add_le_add_right h1 1)
  exact Nat.mul_le_mul_left _ (by omega)

theorem sr2h2qdc_T_mono (CW CEt : ℕ) (lay : Sr2lakLay) (numR numJ EB : ℕ) {s t : ℕ} (h : s ≤ t) :
    sr2lake6T CW CEt lay numR numJ s EB ≤ sr2lake6T CW CEt lay numR numJ t EB := by
  have := sr2h2qdc_TE_mono CW numR numJ EB h
  have := sr2h2qdc_PtRT_mono lay numR h
  unfold sr2lake6T; omega

end Mono

section Rates

variable {M : ℕ}

theorem sr2h2qdc_tot (hM : 0 < M) (f : Sr2lakTy → ℕ) :
    Sr2h2qdxB 0 fun n => (sr2hrdLay M n).tot f :=
  sr2h2qdz_small hM (f (sr2hrtTy M)) fun n _ => by rw [sr2h2qcBf_tot, mul_comm]

theorem sr2h2qdc_FT (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).FT :=
  sr2h2qdc_tot hM (·.fT)
theorem sr2h2qdc_OT (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).OT :=
  sr2h2qdc_tot hM (·.oT)
theorem sr2h2qdc_UT (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).UT :=
  sr2h2qdc_tot hM (·.uT)
theorem sr2h2qdc_FS (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).FS :=
  sr2h2qdc_tot hM (·.fS)
theorem sr2h2qdc_OS (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).OS :=
  sr2h2qdc_tot hM (·.oS)
theorem sr2h2qdc_US (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).US :=
  sr2h2qdc_tot hM (·.uS)

theorem sr2h2qdc_WT (hM : 0 < M) : Sr2h2qdxB 0 fun n => sr2lake4WT (sr2hrdLay M n) :=
  sr2h2qdx_add (sr2h2qdc_FT hM) (sr2h2qdc_OT hM)

theorem sr2h2qdc_dX (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).dX :=
  sr2h2qdz_small hM (sr2hrtDXb M) fun n _ => by rw [sr2h2qdz_dX, mul_comm]

theorem sr2h2qdc_dZ (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).dZ :=
  sr2h2qdz_small hM (sr2hrtDZb M) fun n _ => by rw [sr2h2qdz_dZ, mul_comm]

theorem sr2h2qdc_labS (hM : 0 < M) : Sr2h2qdxB 145 fun n => (sr2hrdLay M n).labS :=
  sr2h2qdx_le (sr2h2qdz_NTb hM) fun n _ => (sr2h2qdz_NTb_ge _).1.trans (Nat.le_succ _)

theorem sr2h2qdc_labT (hM : 0 < M) : Sr2h2qdxB 145 fun n => (sr2hrdLay M n).labT :=
  sr2h2qdx_le (sr2h2qdz_NTb hM) fun n _ => (sr2h2qdz_NTb_ge _).2.1.trans (Nat.le_succ _)

theorem sr2h2qdc_p17X (hM : 0 < M) : Sr2h2qdxB 145 fun n => 17 ^ (sr2hrdLay M n).dX :=
  sr2h2qdx_le (sr2h2qdz_NTb hM) fun n _ => (sr2h2qdz_NTb_ge _).2.2.1.trans (Nat.le_succ _)

theorem sr2h2qdc_p17Z (hM : 0 < M) : Sr2h2qdxB 145 fun n => 17 ^ (sr2hrdLay M n).dZ :=
  sr2h2qdx_le (sr2h2qdz_NTb hM) fun n _ => (sr2h2qdz_NTb_ge _).2.2.2.trans (Nat.le_succ _)

theorem sr2h2qdc_n : Sr2h2qdxB 100 fun n => n := sr2h2qdx_id

theorem sr2h2qdc_EB : Sr2h2qdxB 238 fun n => sr2h2qdEB n := by
  have h := sr2h2qdx_mul (sr2h2qdx_mul sr2h2qdx_id sr2h2qdx_id)
    (⟨1, 0, fun n _ => by simp; exact Nat.pow_le_pow_right (by norm_num) (by omega)⟩ : Sr2h2qdxB 38 fun n => 2 ^ (Nat.log2 n * 38 / 100))
  exact sr2h2qdx_le (by simpa using h) fun n _ => by unfold sr2h2qdEB; exact le_rfl

theorem sr2h2qdc_TE (CW : ℕ) :
    Sr2h2qdxB 238 fun n => sr2lkrgTE CW n n (64 * n) (sr2h2qdEB n) := by
  have a : Sr2h2qdxB 200 fun n => n * (64 * n) :=
    sr2h2qdx_mul sr2h2qdx_id (sr2h2qdx_smul 64 sr2h2qdx_id)
  have b : Sr2h2qdxB 0 fun n => Nat.log 2 (n * (64 * n)) + 1 := by
    have := sr2h2qdx_log2 a
    simpa [Nat.log2_eq_log_two] using this
  have nn : Sr2h2qdxB 200 fun n => n * n := sr2h2qdx_mul sr2h2qdx_id sr2h2qdx_id
  have h1 : Sr2h2qdxB 238 fun n => (n * (64 * n) + 1) * (Nat.log 2 (n * (64 * n)) + 1) :=
    sr2h2qdx_mono (sr2h2qdx_mul0 (sr2h2qdx_add (sr2h2qdx_mono a (by norm_num))
      (sr2h2qdx_const 200 1)) b) (by norm_num)
  have h2 := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add h1 (sr2h2qdx_mono nn (by norm_num)))
    sr2h2qdc_EB) (sr2h2qdx_const 238 1)
  have h3 := sr2h2qdx_smul CW h2
  exact sr2h2qdx_le h3 fun n _ => by unfold sr2lkrgTE; exact le_rfl

theorem sr2h2qdc_dd (hM : 0 < M) :
    Sr2h2qdxB 0 fun n => 2 * ((sr2hrdLay M n).dX * 75 + (sr2hrdLay M n).dZ * 75 + 100) + 1000 := by
  have := sr2h2qdx_add (sr2h2qdx_smul 2 (sr2h2qdx_add (sr2h2qdx_add
    (sr2h2qdx_mul0 (sr2h2qdc_dX hM) (sr2h2qdx_const 0 75))
    (sr2h2qdx_mul0 (sr2h2qdc_dZ hM) (sr2h2qdx_const 0 75))) (sr2h2qdx_const 0 100)))
    (sr2h2qdx_const 0 1000)
  exact this

theorem sr2h2qdc_PX (hM : 0 < M) :
    Sr2h2qdxB 145 fun n => sr2lake6PX (sr2hrdLay M n) n (64 * n) := by
  have h1 : Sr2h2qdxB 145 fun n => n * sr2lake4WT (sr2hrdLay M n) :=
    sr2h2qdx_mono (sr2h2qdx_mul sr2h2qdx_id (sr2h2qdc_WT hM)) (by norm_num)
  have h2 : Sr2h2qdxB 145 fun n => 64 * n :=
    sr2h2qdx_mono (sr2h2qdx_smul 64 sr2h2qdx_id) (by norm_num)
  have h3 : Sr2h2qdxB 145 fun n => n := sr2h2qdx_mono sr2h2qdx_id (by norm_num)
  have s1 : Sr2h2qdxB 145 fun n => (sr2hrdLay M n).UT + (sr2hrdLay M n).OT + (sr2hrdLay M n).FT :=
    sr2h2qdx_mono (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdc_UT hM) (sr2h2qdc_OT hM)) (sr2h2qdc_FT hM))
      (by norm_num)
  have s2 : Sr2h2qdxB 145 fun n => (sr2hrdLay M n).US + (sr2hrdLay M n).OS + (sr2hrdLay M n).FS :=
    sr2h2qdx_mono (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdc_US hM) (sr2h2qdc_OS hM)) (sr2h2qdc_FS hM))
      (by norm_num)
  have s3 : Sr2h2qdxB 145 fun n => sr2lake4WT (sr2hrdLay M n) :=
    sr2h2qdx_mono (sr2h2qdc_WT hM) (by norm_num)
  have := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add
    (sr2h2qdx_add (sr2h2qdx_add h1 h2) h3) s1) s2) s3) (sr2h2qdc_labS hM)) (sr2h2qdc_labT hM))
    (sr2h2qdx_const 145 2)
  exact sr2h2qdx_le this fun n _ => by unfold sr2lake6PX; exact le_rfl

theorem sr2h2qdc_PtRT (hM : 0 < M) :
    Sr2h2qdxB 100 fun n => sr2lake6PtRT (sr2hrdLay M n) n (64 * n) := by
  have h1 : Sr2h2qdxB 100 fun n => n * sr2lake4WT (sr2hrdLay M n) + 64 * n + n :=
    sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_mul0 sr2h2qdx_id (sr2h2qdc_WT hM))
      (sr2h2qdx_smul 64 sr2h2qdx_id)) sr2h2qdx_id
  have h2 : Sr2h2qdxB 0 fun n => sr2lake6PtT (sr2lake6PX (sr2hrdLay M n) n (64 * n)) + 40 :=
    sr2h2qdx_add (sr2h2qdy_pt (sr2h2qdc_PX hM)) (sr2h2qdx_const 0 40)
  have := sr2h2qdy_fill h1 h2
  exact sr2h2qdx_le (by simpa using this) fun n _ => by unfold sr2lake6PtRT; exact le_rfl

theorem sr2h2qdc_NTb145 (hM : 0 < M) : Sr2h2qdxB 145 fun n => sr2lagNTb (sr2hrdLay M n) :=
  sr2h2qdx_le (sr2h2qdz_NTb hM) fun n _ => Nat.le_succ _

theorem sr2h2qdc_ToffRT (hM : 0 < M) :
    Sr2h2qdxB 145 fun n => sr2lake3ToffRT (sr2hrdLay M n) := by
  have h1 : Sr2h2qdxB 145 fun n => sr2lagNTb (sr2hrdLay M n) + 1 :=
    sr2h2qdx_add (sr2h2qdc_NTb145 hM) (sr2h2qdx_const 145 1)
  have h2 : Sr2h2qdxB 0 fun n => sr2lake3ToffT (sr2hrdLay M n) + 40 := by
    have := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_smul 12 (sr2h2qdy_ld (sr2h2qdc_NTb145 hM)))
      (sr2h2qdx_smul 400 (sr2h2qdc_WT hM))) (sr2h2qdx_const 0 4000)) (sr2h2qdx_const 0 40)
    exact sr2h2qdx_le this fun n _ => by unfold sr2lake3ToffT sr2lake4WT; omega
  have := sr2h2qdy_fill h1 h2
  exact sr2h2qdx_le (by simpa using this) fun n _ => by unfold sr2lake3ToffRT; exact le_rfl

theorem sr2h2qdc_ClXn (hM : 0 < M) :
    Sr2h2qdxB 246 fun n => sr2lake6ClXn (sr2hrdLay M n) (sr2lake6ClNB (sr2hrdLay M n)) := by
  have u : ∀ {p : ℕ} {f : ℕ → ℕ}, Sr2h2qdxB p f → p ≤ 246 → Sr2h2qdxB 246 f :=
    fun h hp => sr2h2qdx_mono h hp
  have := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add
    (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdz_ClNB hM) (u (sr2h2qdc_NTb145 hM) (by norm_num)))
    (u (sr2h2qdc_WT hM) (by norm_num))) (sr2h2qdx_const 246 1))
    (u (sr2h2qdc_labS hM) (by norm_num))) (u (sr2h2qdc_labT hM) (by norm_num)))
    (u (sr2h2qdc_p17X hM) (by norm_num))) (u (sr2h2qdc_p17Z hM) (by norm_num)))
    (sr2h2qdx_const 246 2)) (sr2h2qdx_const 246 0)
  refine sr2h2qdx_le this fun n _ => ?_
  unfold sr2lake6ClXn; rw [sr2h2qdz_nTy] <;> omega

theorem sr2h2qdc_ClRT (hM : 0 < M) :
    Sr2h2qdxB 246 fun n => sr2lake6ClRTB (sr2hrdLay M n) := by
  have hx := sr2h2qdc_ClXn hM
  have h2 : Sr2h2qdxB 0 fun n => sr2lake6ClTn (sr2hrdLay M n) (sr2lake6ClNB (sr2hrdLay M n)) +
      80 * 11 + 40 := by
    have := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add
      (sr2h2qdy_bs (sr2h2qdc_NTb145 hM)) (sr2h2qdx_smul 2 (sr2h2qdy_ld hx))) (sr2h2qdy_pop hx))
      (sr2h2qdx_add (sr2h2qdx_smul 350 (sr2h2qdc_WT hM)) (sr2h2qdx_const 0 200)))
      (sr2h2qdx_const 0 1000)) (sr2h2qdx_const 0 (80 * 11 + 40))
    exact sr2h2qdx_le this fun n _ => by unfold sr2lake6ClTn sr2lake6SigT; omega
  have := sr2h2qdy_fill (sr2h2qdz_ClNB hM) h2
  exact sr2h2qdx_le (by simpa using this) fun n _ => by unfold sr2lake6ClRTB sr2lake6ClHn; exact le_rfl

theorem sr2h2qdc_CbT (hM : 0 < M) :
    Sr2h2qdxB 0 fun n => sr2lake6CbT (sr2hrdLay M n) := by
  have := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add
    (sr2h2qdy_dd (sr2h2qdc_dX hM)) (sr2h2qdy_dd (sr2h2qdc_dZ hM))) (sr2h2qdy_zt (sr2h2qdc_WT hM)))
    (sr2h2qdx_smul 300 (sr2h2qdc_WT hM))) (sr2h2qdx_const 0 4000)) (sr2h2qdx_const 0 (80 * 17 + 70))
  exact sr2h2qdx_le this fun n _ => by unfold sr2lake6CbT sr2lake6EtT; omega

end Rates

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage D1: point-data bounds at the root, the exponential parameters
(`ModSr2Hub2PlanQCoreDEdPtB`)

Prefix `sr2h2qdptb`. Rates of `2^{17 mF}` (40), `2^{17 mO}` (130), `17^{dX}` (6), `17^{dZ}` (13).
-/

namespace APSPResearch.Modular.SharedRows

section Exp

variable {M : ℕ}

theorem sr2h2qdptb_W_le {q c : ℚ} (hq : q ≤ c) (h0 : 0 ≤ q) (hc : 0 ≤ c) (bw : ℕ) (hbw : bw ≤ M) :
    (sr2lakrW bw q : ℚ) ≤ M * c := by
  unfold sr2lakrW
  have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℚ) bw) h0)
  have h2 : (bw : ℚ) ≤ M := by exact_mod_cast hbw
  calc ((⌊(bw : ℚ) * q⌋₊ : ℕ) : ℚ) ≤ bw * q := h1
    _ ≤ bw * c := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
    _ ≤ M * c := mul_le_mul_of_nonneg_right h2 hc

theorem sr2h2qdptb_nF : 100 * (17 * (sr2hrtTy M).nF) ≤ 39 * M := by
  show 100 * (17 * (sr2lakrFM srCert2Primary.aff (sr2hrtBw M)).length) ≤ _
  have h := sr2hrt_masks_len_le (sr2hrtBw M) srCert2Primary.aff.F.sites (by
    intro s hs; simp [srCert2Primary] at hs
    rcases hs with h | h | h | h | h | h <;> rw [h] <;> norm_num)
  have hs : (srCert2Primary.aff.F.sites.map Prod.snd).sum ≤ 229 / 10000 := by
    norm_num [srCert2Primary]
  have hb : (sr2hrtBw M : ℚ) ≤ M := by exact_mod_cast sr2hrt_bw_le M
  have h2 : ((sr2lakrFM srCert2Primary.aff (sr2hrtBw M)).length : ℚ) ≤ M * (229 / 10000) :=
    h.trans (mul_le_mul hb hs (by norm_num [srCert2Primary]) (Nat.cast_nonneg _))
  have h3 : (((100 * (17 * (sr2lakrFM srCert2Primary.aff (sr2hrtBw M)).length)) : ℕ) : ℚ) ≤
      ((39 * M : ℕ) : ℚ) := by
    push_cast; nlinarith
  exact_mod_cast h3

theorem sr2h2qdptb_nO : 100 * (17 * (sr2hrtTy M).nO) ≤ 129 * M := by
  show 100 * (17 * (sr2lakrOM srCert2Primary.aff (sr2hrtBw M)).length) ≤ _
  have h := sr2hrt_masks_len_le (sr2hrtBw M) srCert2Primary.aff.O.sites (by
    intro s hs; simp [srCert2Primary] at hs
    rcases hs with h | h | h | h | h <;> rw [h] <;> norm_num)
  have hs : (srCert2Primary.aff.O.sites.map Prod.snd).sum ≤ 758 / 10000 := by
    norm_num [srCert2Primary]
  have hb : (sr2hrtBw M : ℚ) ≤ M := by exact_mod_cast sr2hrt_bw_le M
  have h2 : ((sr2lakrOM srCert2Primary.aff (sr2hrtBw M)).length : ℚ) ≤ M * (758 / 10000) :=
    h.trans (mul_le_mul hb hs (by norm_num [srCert2Primary]) (Nat.cast_nonneg _))
  have h3 : (((100 * (17 * (sr2lakrOM srCert2Primary.aff (sr2hrtBw M)).length)) : ℕ) : ℚ) ≤
      ((129 * M : ℕ) : ℚ) := by
    push_cast; nlinarith
  exact_mod_cast h3

/-- `2^{17 mF}` has rate 40. -/
theorem sr2h2qdptb_NCF (hM : 0 < M) :
    Sr2h2qdxB 40 fun n => 2 ^ (17 * (sr2hrdLay M n).mF) := by
  have := sr2h2qdz_pow2 hM (a := 17 * (sr2hrtTy M).nF) (q := 39) sr2h2qdptb_nF (by norm_num)
  refine sr2h2qdx_le this fun n _ => le_of_eq ?_
  unfold Sr2lakLay.mF; rw [sr2h2qcBf_tot, mul_left_comm]

/-- `2^{17 mO}` has rate 130. -/
theorem sr2h2qdptb_NCO (hM : 0 < M) :
    Sr2h2qdxB 130 fun n => 2 ^ (17 * (sr2hrdLay M n).mO) := by
  have := sr2h2qdz_pow2 hM (a := 17 * (sr2hrtTy M).nO) (q := 129) sr2h2qdptb_nO (by norm_num)
  refine sr2h2qdx_le this fun n _ => le_of_eq ?_
  unfold Sr2lakLay.mO; rw [sr2h2qcBf_tot, mul_left_comm]

theorem sr2h2qdptb_p17 (k B : ℕ) : 17 ^ (B * Nat.log 17 (2 ^ k)) ≤ 2 ^ (B * k) := by
  rw [mul_comm B, mul_comm B, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 17 (pow_pos (by norm_num : 0 < 2) k).ne') B

theorem sr2h2qdptb_dX : 100 * sr2lakrW (sr2hrtBw M) (srCert2Primary.aff.k - srCert2Primary.aff.y -
    srCert2Primary.aff.t - srCert2Primary.aff.z) ≤ 5 * M := by
  have h := sr2h2qdptb_W_le (M := M) (q := srCert2Primary.aff.k - srCert2Primary.aff.y -
    srCert2Primary.aff.t - srCert2Primary.aff.z) (c := 49 / 1000) (by norm_num [srCert2Primary])
    (by norm_num [srCert2Primary]) (by norm_num) _ (sr2hrt_bw_le M)
  have h3 : (((100 * sr2lakrW (sr2hrtBw M) (srCert2Primary.aff.k - srCert2Primary.aff.y -
    srCert2Primary.aff.t - srCert2Primary.aff.z)) : ℕ) : ℚ) ≤ ((5 * M : ℕ) : ℚ) := by
    push_cast; nlinarith
  exact_mod_cast h3

theorem sr2h2qdptb_dZ : 100 * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z ≤ 12 * M := by
  have h := sr2h2qdptb_W_le (M := M) (q := srCert2Primary.aff.z) (c := 115 / 1000)
    (by norm_num [srCert2Primary]) (by norm_num [srCert2Primary]) (by norm_num) _ (sr2hrt_bw_le M)
  have h3 : (((100 * sr2lakrW (sr2hrtBw M) srCert2Primary.aff.z) : ℕ) : ℚ) ≤ ((12 * M : ℕ) : ℚ) := by
    push_cast; nlinarith
  exact_mod_cast h3

/-- `17^{dX}` has rate 6. -/
theorem sr2h2qdptb_NX (hM : 0 < M) :
    Sr2h2qdxB 6 fun n => 17 ^ (sr2hrdLay M n).dX := by
  have := sr2h2qdz_pow2 hM (q := 5) (sr2h2qdptb_dX (M := M)) (by norm_num)
  refine sr2h2qdx_le this fun n _ => ?_
  show 17 ^ (sr2hplNB M n * sr2hrtDXb M) ≤ _
  exact sr2h2qdptb_p17 _ _

/-- `17^{dZ}` has rate 13. -/
theorem sr2h2qdptb_NZ (hM : 0 < M) :
    Sr2h2qdxB 13 fun n => 17 ^ (sr2hrdLay M n).dZ := by
  have := sr2h2qdz_pow2 hM (q := 12) (sr2h2qdptb_dZ (M := M)) (by norm_num)
  refine sr2h2qdx_le this fun n _ => ?_
  show 17 ^ (sr2hplNB M n * sr2hrtDZb M) ≤ _
  exact sr2h2qdptb_p17 _ _

end Exp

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
# Hub planner core, stage D1: polynomial size bounds at the root (`ModSr2Hub2PlanQCoreDEdPtBS`)

Prefix `sr2h2qdptb`. Two-variable polynomial class `sr2h2qdptbP f` (`f n s ≤ A (n+1)^e` for
`s ≤ 64 n`) with closure lemmas and the tactic `pbt`; atoms at the root layout.
-/

namespace APSPResearch.Modular.SharedRows

def sr2h2qdptbP (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ A e : ℕ, ∀ n s : ℕ, s ≤ 64 * n → f n s ≤ A * (n + 1) ^ e

theorem sr2h2qdptbP_add {f g : ℕ → ℕ → ℕ} (hf : sr2h2qdptbP f) (hg : sr2h2qdptbP g) :
    sr2h2qdptbP fun n s => f n s + g n s := by
  obtain ⟨A, e, hf⟩ := hf
  obtain ⟨B, d, hg⟩ := hg
  refine ⟨A + B, max e d, fun n s hs => ?_⟩
  have h1 : (n + 1) ^ e ≤ (n + 1) ^ max e d := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (n + 1) ^ d ≤ (n + 1) ^ max e d := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have := hf n s hs
  have := hg n s hs
  nlinarith

theorem sr2h2qdptbP_mul {f g : ℕ → ℕ → ℕ} (hf : sr2h2qdptbP f) (hg : sr2h2qdptbP g) :
    sr2h2qdptbP fun n s => f n s * g n s := by
  obtain ⟨A, e, hf⟩ := hf
  obtain ⟨B, d, hg⟩ := hg
  refine ⟨A * B, e + d, fun n s hs => ?_⟩
  calc f n s * g n s ≤ (A * (n + 1) ^ e) * (B * (n + 1) ^ d) := Nat.mul_le_mul (hf n s hs) (hg n s hs)
    _ = _ := by ring

theorem sr2h2qdptbP_const (c : ℕ) : sr2h2qdptbP fun _ _ => c := ⟨c, 0, fun n s _ => by simp⟩

theorem sr2h2qdptbP_lift {g : ℕ → ℕ} (h : Sr2lakrvPB g) : sr2h2qdptbP fun n _ => g n := by
  obtain ⟨A, e, h⟩ := h
  exact ⟨A, e, fun n s _ => h n⟩

theorem sr2h2qdptbP_n : sr2h2qdptbP fun n _ => n := ⟨1, 1, fun n s _ => by simp⟩

theorem sr2h2qdptbP_s : sr2h2qdptbP fun _ s => s :=
  ⟨64, 1, fun n s hs => by nlinarith⟩

theorem sr2h2qdptbP_mono {f g : ℕ → ℕ → ℕ} (h : sr2h2qdptbP g) (hfg : ∀ n s, s ≤ 64 * n → f n s ≤ g n s) :
    sr2h2qdptbP f := by
  obtain ⟨A, e, h⟩ := h
  exact ⟨A, e, fun n s hs => (hfg n s hs).trans (h n s hs)⟩

theorem sr2h2qdptbP_pow {f : ℕ → ℕ → ℕ} (hf : sr2h2qdptbP f) (k : ℕ) :
    sr2h2qdptbP fun n s => f n s ^ k := by
  induction k with
  | zero => simpa using sr2h2qdptbP_const 1
  | succ k ih => simpa [pow_succ] using sr2h2qdptbP_mul ih hf

/-- Close a goal `sr2h2qdptbP fun n s => e` built from `+ *` and atoms in the context. -/
macro "pbt" : tactic =>
  `(tactic| repeat (first | with_reducible exact sr2h2qdptbP_n | with_reducible exact sr2h2qdptbP_s |
    with_reducible apply sr2h2qdptbP_const | with_reducible assumption |
    with_reducible apply sr2h2qdptbP_add | with_reducible apply sr2h2qdptbP_mul))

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
# Hub planner core, stage D1: polynomial atoms at the root layout (`ModSr2Hub2PlanQCoreDEdPtBA`)

Prefix `sr2h2qdptb`. Atoms for the tactic `pbt`: layout fields, `2^x`, `17^x`, the radix, `RKr`.
-/

namespace APSPResearch.Modular.SharedRows

section Atoms

variable {M : ℕ}

theorem sr2h2qdptbA {p : ℕ} {g : ℕ → ℕ} (h : Sr2h2qdxB p g) : sr2h2qdptbP fun n _ => g n :=
  sr2h2qdptbP_lift (sr2h2qdx_pb h)

/-- `2^x` with `x ≤ nB · a` is polynomial. -/
theorem sr2h2qdptb_pow2_pb {x : ℕ → ℕ} (a : ℕ) (hM : 0 < M)
    (h : ∀ n, x n ≤ sr2hplNB M n * a) : sr2h2qdptbP fun n _ => 2 ^ x n := by
  refine sr2h2qdptbP_lift (sr2lakrv_pb_mono (sr2lakrv_pb_exp a) fun N => ?_)
  refine Nat.pow_le_pow_right (by norm_num) ((h N).trans ?_)
  rw [mul_comm a]
  exact Nat.mul_le_mul_right _ (by have := sr2hpl_nB_le_log hM N; omega) |>.trans (by
    rw [mul_comm (Nat.log2 N + 1) a])

theorem sr2h2qdptb_pow17_pb {x : ℕ → ℕ} (a : ℕ) (hM : 0 < M)
    (h : ∀ n, x n ≤ sr2hplNB M n * a) : sr2h2qdptbP fun n _ => 17 ^ x n := by
  have := sr2h2qdptb_pow2_pb (M := M) (x := fun n => 5 * x n) (5 * a) hM
    (fun n => by have := h n; nlinarith)
  refine sr2h2qdptbP_mono this fun n s _ => ?_
  show 17 ^ x n ≤ 2 ^ (5 * x n)
  rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _

theorem sr2h2qdptb_tot_pb (hM : 0 < M) (f : Sr2lakTy → ℕ) :
    sr2h2qdptbP fun n _ => (sr2hrdLay M n).tot f := sr2h2qdptbA (sr2h2qdc_tot hM f)

theorem sr2h2qdptb_2tot (hM : 0 < M) (f : Sr2lakTy → ℕ) :
    sr2h2qdptbP fun n _ => 2 ^ (sr2hrdLay M n).tot f :=
  sr2h2qdptb_pow2_pb (f (sr2hrtTy M)) hM fun n => by rw [sr2h2qcBf_tot]

theorem sr2h2qdptb_17tot (hM : 0 < M) (f : Sr2lakTy → ℕ) :
    sr2h2qdptbP fun n _ => 17 ^ (sr2hrdLay M n).tot f :=
  sr2h2qdptb_pow17_pb (f (sr2hrtTy M)) hM fun n => by rw [sr2h2qcBf_tot]

theorem sr2h2qdptb_nB (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).nB :=
  sr2h2qdptbA (sr2h2qdz_small hM 1 fun n _ => by show sr2hplNB M n ≤ 1 * sr2hplNB M n; omega)

theorem sr2h2qdptb_adX (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).dX :=
  sr2h2qdptbA (sr2h2qdc_dX hM)

theorem sr2h2qdptb_adZ (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).dZ :=
  sr2h2qdptbA (sr2h2qdc_dZ hM)

theorem sr2h2qdptb_17dX (hM : 0 < M) : sr2h2qdptbP fun n _ => 17 ^ (sr2hrdLay M n).dX :=
  sr2h2qdptbA (sr2h2qdc_p17X hM)

theorem sr2h2qdptb_17dZ (hM : 0 < M) : sr2h2qdptbP fun n _ => 17 ^ (sr2hrdLay M n).dZ :=
  sr2h2qdptbA (sr2h2qdc_p17Z hM)

theorem sr2h2qdptb_labS (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).labS :=
  sr2h2qdptbA (sr2h2qdc_labS hM)

theorem sr2h2qdptb_labT (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).labT :=
  sr2h2qdptbA (sr2h2qdc_labT hM)

theorem sr2h2qdptb_rad (hM : 0 < M) : sr2h2qdptbP fun n _ => sr2lagRad (sr2hrdLay M n) :=
  sr2h2qdptbP_mono (sr2h2qdptbP_const (272 * Nat.factorial (max (sr2hrtTy M).nF (sr2hrtTy M).nO)))
    fun n _ _ => (sr2h2qcB_rad M n hM).le

theorem sr2h2qdptb_nU (hM : 0 < M) :
    sr2h2qdptbP fun n _ => 17 ^ sr2lagNU (lay := sr2hrdLay M n) := by
  have h1 := sr2h2qdptb_17dZ hM
  have h2 := sr2h2qdptb_17dX hM
  have h3 := sr2h2qdptb_17tot hM (·.sp)
  have : sr2h2qdptbP fun n s => 17 ^ (sr2hrdLay M n).dX * 17 ^ (sr2hrdLay M n).SP := by
    apply sr2h2qdptbP_mul h2 h3
  refine sr2h2qdptbP_mono this fun n s _ => ?_
  show 17 ^ ((sr2hrdLay M n).dX + (sr2hrdLay M n).SP - (sr2hrdLay M n).JT) ≤ _
  rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

theorem sr2h2qdptb_RKr (hM : 0 < M) : sr2h2qdptbP fun n _ => sr2lagRKr (sr2hrdLay M n) := by
  have h3 := sr2h2qdptb_17tot hM (·.rho)
  refine sr2h2qdptbP_mono h3 fun n s _ => ?_
  show sr2lagRKr (sr2hrdLay M n) ≤ 17 ^ (sr2hrdLay M n).RHO
  unfold sr2lagRKr
  rw [Finset.prod_eq_one (fun β _ => by
    show (if (sr2hrtTy M).dense then _ else 1) = 1
    rw [sr2hrt_dense]; rfl), mul_one]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

theorem sr2h2qdptb_aMF (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).mF :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_aMO (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).mO :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_aRHO (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).RHO :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_aAP (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).AP :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_aSP (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).SP :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_aRL (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).RL :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_aTP (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).TP :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_aRT (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).RT :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_aJT (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).JT :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_aUS (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).US :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_aOS (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).OS :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_aFS (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).FS :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_aUT (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).UT :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_aOT (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).OT :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_aFT (hM : 0 < M) : sr2h2qdptbP fun n _ => (sr2hrdLay M n).FT :=
  sr2h2qdptb_tot_pb hM _
theorem sr2h2qdptb_2US (hM : 0 < M) : sr2h2qdptbP fun n _ => 2 ^ (sr2hrdLay M n).US :=
  sr2h2qdptb_2tot hM _
theorem sr2h2qdptb_2UT (hM : 0 < M) : sr2h2qdptbP fun n _ => 2 ^ (sr2hrdLay M n).UT :=
  sr2h2qdptb_2tot hM _
theorem sr2h2qdptb_2RL (hM : 0 < M) : sr2h2qdptbP fun n _ => 2 ^ (sr2hrdLay M n).RL :=
  sr2h2qdptb_2tot hM _
theorem sr2h2qdptb_2mF (hM : 0 < M) : sr2h2qdptbP fun n _ => 2 ^ (17 * (sr2hrdLay M n).mF) :=
  sr2h2qdptbA (sr2h2qdptb_NCF hM)
theorem sr2h2qdptb_2mO (hM : 0 < M) : sr2h2qdptbP fun n _ => 2 ^ (17 * (sr2hrdLay M n).mO) :=
  sr2h2qdptbA (sr2h2qdptb_NCO hM)

end Atoms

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
# Stage C1: polynomial counts at the root layout (`ModSr2Hub2PlanQCoreCFrP`)

Prefix `sr2h2qccfp`. The point counts `nOut, nRP, nMP` of `sr2lagPts` and the frame sizes are at
most the explicit polynomial `sr2h2qccfpCnt M n s` (`s = nSub`, `numJ ≤ n·s`), which lies in the
class `sr2h2qdptbP`.
-/

namespace APSPResearch.Modular.SharedRows

section P

variable {M n : ℕ}

theorem sr2h2qccfp_reps (φ : Sr2lakDig (sr2hrdLay M n)) :
    (sr2lagRepsX φ).card ≤ 2 ^ (17 * (sr2hrdLay M n).mF) := by
  refine (Finset.card_image_le).trans ?_
  simp [Finset.card_univ, SrSites17]
  rw [pow_mul]; norm_num

/-- The polynomial bounding the point counts (`s = nSub`, `numJ ≤ n·s`). -/
noncomputable def sr2h2qccfpCnt (M n s : ℕ) : ℕ :=
  2 ^ (sr2hrdLay M n).US * (s + 1) * 2 ^ (17 * (sr2hrdLay M n).mF) +
    2 ^ (sr2hrdLay M n).UT * (n + 1) * sr2lagRKr (sr2hrdLay M n) +
    (n * s + 1) * (2 ^ (sr2hrdLay M n).RL * 17 ^ sr2lagNU (lay := sr2hrdLay M n)) + 1

theorem sr2h2qccfp_pb (hM : 0 < M) : sr2h2qdptbP fun n s => sr2h2qccfpCnt M n s := by
  have a1 := sr2h2qdptb_2US (M := M) hM
  have a2 := sr2h2qdptb_2UT (M := M) hM
  have a3 := sr2h2qdptb_2mF (M := M) hM
  have a4 := sr2h2qdptb_RKr (M := M) hM
  have a5 := sr2h2qdptb_2RL (M := M) hM
  have a6 := sr2h2qdptb_nU (M := M) hM
  unfold sr2h2qccfpCnt
  pbt

theorem sr2h2qccfp_nOut (φ : Sr2lakDig (sr2hrdLay M n)) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) :
    (sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts numR numJ nP).nOut ≤ sr2h2qccfpCnt M n nP := by
  have h1 := sr2h2qccfp_reps φ
  have h2 : sr2lagNInvS (sr2hrdLay M n) nP ≤ 2 ^ (sr2hrdLay M n).US * (nP + 1) := by
    unfold sr2lagNInvS
    exact Nat.mul_le_mul_left _ (by have := Nat.div_le_self nP (sr2hrdLay M n).srcW; omega)
  show max 1 _ ≤ _
  unfold sr2h2qccfpCnt
  refine max_le (by omega) ?_
  have := Nat.mul_le_mul h2 h1
  omega

theorem sr2h2qccfp_nRP (φ : Sr2lakDig (sr2hrdLay M n)) {numJ nP : ℕ}
    (π : Fin numJ → Fin nP) :
    (sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts n numJ nP).nRP ≤ sr2h2qccfpCnt M n nP := by
  have h2 : sr2lagNInvT (sr2hrdLay M n) n ≤ 2 ^ (sr2hrdLay M n).UT * (n + 1) := by
    unfold sr2lagNInvT
    exact Nat.mul_le_mul_left _ (by have := Nat.div_le_self n (sr2hrdLay M n).tgtW; omega)
  show max 1 _ ≤ _
  unfold sr2h2qccfpCnt
  refine max_le (by omega) ?_
  have := Nat.mul_le_mul_right (sr2lagRKr (sr2hrdLay M n)) h2
  omega

theorem sr2h2qccfp_DKW (n : ℕ) : sr2lagDKW (sr2hrdLay M n) = 1 := by
  unfold sr2lagDKW
  exact Finset.prod_eq_one (fun β _ => by
    show (if (sr2hrtTy M).dense then _ else 1) = 1
    rw [sr2hrt_dense]; rfl)

theorem sr2h2qccfp_nMP (φ : Sr2lakDig (sr2hrdLay M n)) {numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (hJ : numJ ≤ n * nP) :
    (sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts n numJ nP).nMP ≤ sr2h2qccfpCnt M n nP := by
  show max 1 _ ≤ _
  rw [sr2h2qccfp_DKW, mul_one]
  unfold sr2h2qccfpCnt
  refine max_le (by omega) ?_
  have h2 : numJ / nP + 1 ≤ n * nP + 1 := by have := Nat.div_le_self numJ nP; omega
  have := Nat.mul_le_mul_right (2 ^ (sr2hrdLay M n).RL * 17 ^ sr2lagNU (lay := sr2hrdLay M n)) h2
  omega

end P

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C1: the numeric bundle at the root layout, part 1 (`ModSr2Hub2PlanQCoreCFrN`)

Prefix `sr2h2qccfn`. The `n`-independent parameters of `Sr2lakrfdNum` at `lay = sr2hrdLay M n`:
seeds, depths, record tables (all equal to their value at `n = 0`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Params

variable (M : ℕ)

noncomputable abbrev sr2h2qccfnLay0 : Sr2lakLay := sr2hrdLay M 0

/-- Copy bound. -/
noncomputable def sr2h2qccfnBi : ℕ := 2 * sr2hplKc M + 1
noncomputable def sr2h2qccfnMi : ℕ := sr2h2qccfnBi M + 2
noncomputable def sr2h2qccfnGG : ℕ := sr2lagNSeed (sr2hrtTy M)

/-- The record tables (independent of `n`). -/
noncomputable abbrev sr2h2qccfnRs : List Sr2IncRec := sr2lakrfyRsA (sr2hrdLay M 0) (sr2h2qccfkSM M)
noncomputable abbrev sr2h2qccfnAb : List ℕ := sr2lakrfyAbA (sr2hrdLay M 0) (sr2h2qccfkSM M)
noncomputable abbrev sr2h2qccfnY0 : List ℕ := sr2lakrfyY0A (sr2hrdLay M 0) (sr2h2qccfkSM M)
noncomputable abbrev sr2h2qccfnK0 : List ℕ := sr2lakrfyK0A (sr2hrdLay M 0) (sr2h2qccfkSM M)

theorem sr2h2qccfn_TD (n M' : ℕ) : sr2lakrfhTD (sr2hrdLay M n) M' (sr2h2qccfkSM M) =
    sr2lakrfhTD (sr2hrdLay M 0) M' (sr2h2qccfkSM M) := rfl

/-- Depth constants. -/
noncomputable def sr2h2qccfnDG : ℕ :=
  45 + sr2lnkrexDep (sr2lakrfgERC (sr2h2qccfkSM M) (sr2hrdLay M 0)) + sr2lnkrexDep sr2lakrfyEGrc
noncomputable def sr2h2qccfnDY : ℕ :=
  45 + sr2lnkrexDep (sr2lakrfyE (sr2h2qccfnRs M) (sr2h2qccfnY0 M) (sr2h2qccfnK0 M) (sr2h2qccfnAb M) 0) +
    sr2lnkrexDep (sr2lakrfyE (sr2h2qccfnRs M) (sr2h2qccfnY0 M) (sr2h2qccfnK0 M) (sr2h2qccfnAb M) 1) +
    sr2lnkrexDep (sr2lakrfyE (sr2h2qccfnRs M) (sr2h2qccfnY0 M) (sr2h2qccfnK0 M) (sr2h2qccfnAb M) 2)
noncomputable def sr2h2qccfnDp : ℕ :=
  45 + sr2lnkrexDep (sr2lakrfhEGd (sr2lakrfhTD (sr2hrdLay M 0) M (sr2h2qccfkSM M))
      ((sr2hrdLay M 0).nTy * sr2h2qccfkSM M)) + sr2lnkrexDep sr2lakrfhEHd +
    sr2lnkrexDep (sr2lakrfhEPhi (sr2h2qccfnRs M) (sr2h2qccfnAb M))
noncomputable def sr2h2qccfnDI : ℕ :=
  5 + sr2lnkrexDep (sr2lakrfiE (sr2h2qccfkSM M) (sr2h2qccfnBi M) (sr2h2qccfnMi M) (sr2h2qccfnGG M))

end Params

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
# Stage C1: the numeric bundle at the root layout, part 2 (`ModSr2Hub2PlanQCoreCFrN2`)

Prefix `sr2h2qccfn`. Space bounds of the frame top body at `lay = sr2hrdLay M n`
(`t ≤ nB`, `G ≤ Gc`, `|Φ| ≤ Cm`): the scratch layout `O`, `GD`, `PEnd` as explicit polynomials.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Cells

variable {M : ℕ}

/-- `O − SC` (bounded). -/
noncomputable def sr2h2qccfnPO (M n : ℕ) : ℕ :=
  40 + 6 * (sr2hrdLay M n).nB + (sr2hrdLay M n).nB * (sr2hrdLay M n).nB * (sr2hrdLay M n).nB

theorem sr2h2qccfn_O (hM : 0 < M) (n SC : ℕ) :
    sr2lakrftO SC (sr2hrdLay M n) ≤ SC + sr2h2qccfnPO M n := by
  have h := sr2h2qccfk_t_le (M := M) (n := n) hM
  have h2 : (sr2hrdLay M n).t * (sr2hrdLay M n).nB * (sr2hrdLay M n).nB ≤
      (sr2hrdLay M n).nB * (sr2hrdLay M n).nB * (sr2hrdLay M n).nB := by gcongr
  unfold sr2lakrftO sr2lakrftGEnd sr2h2qccfnPO
  omega

/-- `GD − SC` (bounded; `Gc` the group count bound). -/
noncomputable def sr2h2qccfnPGD (M n s J : ℕ) : ℕ :=
  sr2h2qccfnPO M n + 3 + 2 * (n * s) + n * J + 2 * (n * s * (sr2hrdLay M n).nB) +
    n * s * (sr2hrdLay M n).dX + n * s * (sr2hrdLay M n).dZ + J +
    2 * (n * s * ((sr2hrdLay M n).nB * sr2lagNSeed (sr2hrtTy M))) +
    n * J * ((sr2hrdLay M n).nB * sr2lagNSeed (sr2hrtTy M))

theorem sr2h2qccfn_GD (hM : 0 < M) (n s J SC G : ℕ) (hG : G ≤ sr2lagNSeed (sr2hrtTy M)) :
    sr2lakrftGD SC n s J G (sr2hrdLay M n) ≤ SC + sr2h2qccfnPGD M n s J := by
  have h := sr2h2qccfk_t_le (M := M) (n := n) hM
  have hO := sr2h2qccfn_O hM n SC
  have h2 : (sr2hrdLay M n).t * G ≤ (sr2hrdLay M n).nB * sr2lagNSeed (sr2hrtTy M) := by gcongr
  have h3 : n * s * ((sr2hrdLay M n).t * G) ≤
      n * s * ((sr2hrdLay M n).nB * sr2lagNSeed (sr2hrtTy M)) := Nat.mul_le_mul_left _ h2
  have h4 : n * J * ((sr2hrdLay M n).t * G) ≤
      n * J * ((sr2hrdLay M n).nB * sr2lagNSeed (sr2hrtTy M)) := Nat.mul_le_mul_left _ h2
  unfold sr2lakrftGD sr2lakrftTA sr2lakrftE2 sr2lakptEnd2 sr2lakptEnd sr2h2qccfnPGD
  unfold sr2lakrftO sr2lakrftGEnd sr2h2qccfnPO at *
  omega

end Cells

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C1: the numeric bundle at the root layout, part 3 (`ModSr2Hub2PlanQCoreCFrN3`)

Prefix `sr2h2qccfn`. `sr2h2qccfn_num`: `Sr2lakrfdNum` at `lay = sr2hrdLay M n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Num

variable (M : ℕ)

/-- Radix bound. -/
noncomputable def sr2h2qccfnRr : ℕ := 272 * Nat.factorial (max (sr2hrtTy M).nF (sr2hrtTy M).nO)

/-- The big constant. -/
noncomputable def sr2h2qccfnCY : ℕ :=
  sr2h2qccfkCm M * sr2h2qccfkCm M * sr2h2qccfkCm M + sr2h2qccfkCm M + sr2h2qccfkSM M +
    sr2h2qccfnBi M + sr2h2qccfkYC M + sr2h2qccfkKW M +
    (sr2lakrfhTD (sr2hrdLay M 0) M (sr2h2qccfkSM M)).sum +
    (sr2lakrfhTD (sr2hrdLay M 0) M (sr2h2qccfkSM M)).length +
    (sr2h2qccfnAb M).sum + (sr2h2qccfnAb M).length + (sr2h2qccfnY0 M).sum +
    (sr2h2qccfnY0 M).length + (sr2h2qccfnK0 M).sum + (sr2h2qccfnK0 M).length +
    sr2lkrfrM (sr2h2qccfnRs M) + 100

/-- The data bound of the frame (polynomial). -/
noncomputable def sr2h2qccfnY (M n s : ℕ) : ℕ :=
  (sr2h2qccfpCnt M n s + 1) * (2 ^ M * 4 * (n * n) + 1) + (sr2hrdLay M n).nB + sr2h2qccfnCY M

/-- The bound of the tables and counts. -/
noncomputable def sr2h2qccfnV (M n s J : ℕ) : ℕ :=
  n * s + n * J + (sr2hrdLay M n).nB * (sr2hrdLay M n).nB * (sr2hrdLay M n).nB +
    (sr2hrdLay M n).nB * sr2lagNSeed (sr2hrtTy M) + sr2h2qccfnCY M

theorem sr2h2qccfn_foldr_max {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).foldr max 0 ≤ c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem sr2h2qccfn_rad (n : ℕ) : sr2lagRad (sr2hrdLay M n) ≤ sr2h2qccfnRr M := by
  unfold sr2lagRad sr2h2qccfnRr
  refine Nat.mul_le_mul_left _ (Nat.factorial_le ?_)
  exact sr2h2qccfn_foldr_max _ _ _ fun x _ => le_rfl

def sr2h2qccfnPn (M n : ℕ) : ℕ := 0

/-- The space needed above `SC` (polynomial). -/
noncomputable def sr2h2qccfnQs (M n s J XQ : ℕ) : ℕ :=
  sr2h2qccfnPGD M n s J + 6 * sr2lagNSeed (sr2hrtTy M) + 10 + sr2h2qccfkCm M + 3 * (n * s) +
    n * J + XQ + (sr2hrdLay M n).nB * ((sr2hrdLay M n).nB + 1) + (sr2hrdLay M n).t +
    (sr2hrdLay M n).nB * sr2lagNSeed (sr2hrtTy M) +
    sr2h2qccfnDG M + sr2h2qccfnDY M + sr2h2qccfnDp M + sr2h2qccfnDI M + sr2h2qccfnCY M +
    sr2h2qccfnV M n s J + sr2h2qccfnY M n s

/-- The word slack above the space (polynomial). -/
noncomputable def sr2h2qccfnQw (M n s J XQ : ℕ) : ℕ :=
  XQ + 200 * sr2h2qccfnY M n s + 16 * ((sr2h2qccfnV M n s J + 2) * (sr2h2qccfnCY M + 2)) +
    ((sr2h2qccfkSM M + (sr2hrdLay M n).nB + (sr2hrdLay M n).t) *
      (sr2h2qccfkSM M + (sr2hrdLay M n).nB + (sr2hrdLay M n).t) +
      3 * (sr2h2qccfkSM M + (sr2hrdLay M n).nB + (sr2hrdLay M n).t) + 2) +
    sr2h2qccfnCY M ^ sr2h2qccfnBi M + sr2lkrfphM (sr2h2qccfnRs M) (sr2h2qccfnAb M) +
    2 * sr2h2qccfnRr M + 4 * sr2h2qccfkSM M + sr2h2qccfnBi M + sr2h2qccfnMi M +
    sr2h2qccfnGG M + 4 + sr2lakrfiN (sr2h2qccfnMi M) (sr2h2qccfnGG M) + 4 * sr2h2qccfnCY M

theorem sr2h2qccfn_num (hM : 10 ^ 98 ≤ M) {n : ℕ} (hn : 0 < n) {s J : ℕ} (hJ : J ≤ n * s)
    (lim : Limits) (d : ℕ) (X : Sr2lakptExt) (φ : Sr2lakDig (sr2hrdLay M n))
    (π : Fin J → Fin s) (menu : List (List IncFactor × ℕ)) (POOL FR LAY SC OUT XQ : ℕ)
    (hd : d + 15 < lim.depth)
    (hLS : LAY + (28 + 18 * (sr2hrdLay M n).nB) ≤ SC) (hFS : FR + sr2lagND (sr2hrdLay M n) ≤ SC)
    (hPS : POOL + J ≤ SC)
    (hOUT : OUT + 12 + 3 * (n * s) + n * J + sr2h2qccfkCm M + 6 ≤ SC)
    (hX : sr2lakptCCells X n s J (sr2hrdLay M n) + sr2lakptCWord X n s J (sr2hrdLay M n) ≤ XQ)
    (hmenu : menu[sr2lakrfiIe (sr2h2qccfnMi M) (sr2h2qccfnGG M) (sr2h2qccfnBi M)
      (sr2lagGrp φ).length (fun g => (sr2lagGTy φ g).1) (sr2lagKK φ)]? =
      some (sr2lagEnt (sr2hrdLay M n) M φ))
    (hspace : SC + sr2h2qccfnQs M n s J XQ ≤ lim.space)
    (hword : lim.space + sr2h2qccfnQw M n s J XQ ≤ lim.word) :
    Sr2lakrfdNum (numR := n) lim d X (sr2hrdLay M n) M (sr2h2qccfkSM M) φ π menu POOL FR LAY SC
      (sr2h2qccfnDG M) (sr2h2qccfnDY M) (sr2h2qccfnDp M) (sr2hrtTy M).nO
      (2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp)) (sr2h2qccfnRr M) (sr2h2qccfnCY M)
      (sr2h2qccfnV M n s J) (sr2h2qccfnY M n s) (sr2h2qccfnBi M) OUT (sr2h2qccfnBi M)
      (sr2h2qccfnMi M) (sr2h2qccfnGG M) (sr2h2qccfnDI M) (sr2h2qccfkSM M)
      (lim.space + sr2h2qccfkSM M + sr2h2qccfnBi M + sr2h2qccfnMi M + sr2h2qccfnGG M +
        sr2h2qccfkSM M + 2 + sr2lakrfiN (sr2h2qccfnMi M) (sr2h2qccfnGG M)) := by
  have hnB := sr2hpl_nB_pos (M := M) (by omega) n
  have hlay := sr2hrp_layOK hM n
  have ht := sr2h2qccfk_t_le (M := M) (n := n) (by omega)
  have hs' := hspace
  unfold sr2h2qccfnQs sr2h2qccfnPGD sr2h2qccfnPO at hs'
  have hwk : ∀ m : ℕ, m ≤ lim.space + sr2h2qccfnQw M n s J XQ → (m : ℤ) ≤ lim.word := by
    intro m hk
    have : (m : ℤ) ≤ ((lim.space + sr2h2qccfnQw M n s J XQ : ℕ) : ℤ) := by exact_mod_cast hk
    push_cast at this; omega
  have hG := sr2h2qccfk_G φ
  have hO := sr2h2qccfn_O (M := M) (by omega) n SC
  have hGD := sr2h2qccfn_GD (M := M) (by omega) n s J SC _ hG
  unfold sr2h2qccfnPO at hO
  unfold sr2h2qccfnPGD sr2h2qccfnPO at hGD
  have hCm := sr2h2qccfk_phi hM φ n π
  have hnTy : (sr2hrdLay M n).nTy = 1 := rfl
  have hAbC : ∀ x ∈ sr2h2qccfnAb M, x ≤ sr2h2qccfnCY M := fun x hx =>
    (List.le_sum_of_mem hx).trans (by unfold sr2h2qccfnCY; omega)
  have hY0C : ∀ x ∈ sr2h2qccfnY0 M, x ≤ sr2h2qccfnCY M := fun x hx =>
    (List.le_sum_of_mem hx).trans (by unfold sr2h2qccfnCY; omega)
  have hK0C : ∀ x ∈ sr2h2qccfnK0 M, x ≤ sr2h2qccfnCY M := fun x hx =>
    (List.le_sum_of_mem hx).trans (by unfold sr2h2qccfnCY; omega)
  have hAbL : (sr2h2qccfnAb M).length ≤ sr2h2qccfnCY M := by unfold sr2h2qccfnCY; omega
  have hY0L : (sr2h2qccfnY0 M).length ≤ sr2h2qccfnCY M := by unfold sr2h2qccfnCY; omega
  have hK0L : (sr2h2qccfnK0 M).length ≤ sr2h2qccfnCY M := by unfold sr2h2qccfnCY; omega
  have hRM : sr2lkrfrM (sr2h2qccfnRs M) ≤ sr2h2qccfnCY M := by unfold sr2h2qccfnCY; omega
  have hSMC : sr2h2qccfkSM M ≤ sr2h2qccfnCY M := by unfold sr2h2qccfnCY; omega
  have hBiC : sr2h2qccfnBi M ≤ sr2h2qccfnCY M := by unfold sr2h2qccfnCY; omega
  have hYCC : sr2h2qccfkYC M ≤ sr2h2qccfnCY M := by unfold sr2h2qccfnCY; omega
  have hKWC : sr2h2qccfkKW M ≤ sr2h2qccfnCY M := by unfold sr2h2qccfnCY; omega
  have hCY1 : 1 ≤ sr2h2qccfnCY M := by unfold sr2h2qccfnCY; omega
  have hV3 : (sr2hrdLay M n).t * (sr2hrdLay M n).nB * (sr2hrdLay M n).nB ≤
      (sr2hrdLay M n).nB * (sr2hrdLay M n).nB * (sr2hrdLay M n).nB := by gcongr
  have hKk := sr2h2qccfk_kk (M := M) (n := n) φ
  have hEnt := sr2h2qccfk_ent hM φ
  have hCmC : sr2h2qccfkCm M ≤ sr2h2qccfnCY M := by unfold sr2h2qccfnCY; omega
  have hCm3 : sr2h2qccfkCm M * sr2h2qccfkCm M * sr2h2qccfkCm M ≤ sr2h2qccfnCY M := by
    unfold sr2h2qccfnCY; omega
  have hPn : sr2h2qccfnPn M n ≥ 0 := Nat.zero_le _
  have hYb : (sr2h2qccfpCnt M n s + 1) * (2 ^ M * 4 * (n * n) + 1) ≤ sr2h2qccfnY M n s := by
    unfold sr2h2qccfnY; omega
  have hYP : 2 ^ M * 4 * (n * n) + 1 ≤ sr2h2qccfnY M n s :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hYb
  have hYC : sr2h2qccfpCnt M n s + 1 ≤ sr2h2qccfnY M n s :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hYb
  have hYCY : sr2h2qccfnCY M ≤ sr2h2qccfnY M n s := by unfold sr2h2qccfnY; omega
  have hYnB : (sr2hrdLay M n).nB ≤ sr2h2qccfnY M n s := by unfold sr2h2qccfnY; omega
  have hdp : ∀ {X : ℕ}, X < 6 → (sr2lakrfhDimL (sr2lagEnt (sr2hrdLay M n) M φ) X).prod ^
      (sr2hrdLay M n).t ≤ 2 ^ M * 4 * (n * n) := fun {X} hX => by
    have := sr2h2qccfk_dimpow hM hn φ hX
    rwa [sq] at this
  have hpr : ∀ {X : ℕ}, X < 6 → (sr2lakrfhDimL (sr2lagEnt (sr2hrdLay M n) M φ) X).prod ≤
      sr2h2qccfkCm M := fun {X} hX => (sr2lakrfdG_dim_prod hX).trans hEnt
  have hnO := sr2h2qccfp_nOut (M := M) (n := n) (numR := n) φ π
  have hnR := sr2h2qccfp_nRP (M := M) (n := n) φ π
  have hnM := sr2h2qccfp_nMP (M := M) (n := n) φ π hJ
  refine
    { hd := hd, hLS := hLS, hFS := hFS, hPS := hPS, hmenu := hmenu, hnB := ?hnB, hty := ?hty, hJT := ?hJT, hKn := ?hKn, hKk := ?hKk, hrad := ?hrad, hDG := ?hDG, hDG1 := ?hDG1, hDG3 := ?hDG3, hspG := ?hspG, hnnB := ?hnnB, hW1 := ?hW1, hW2 := ?hW2, hD0 := ?hD0, hD1 := ?hD1, hD2 := ?hD2, hnP := ?hnP, hnJ := ?hnJ, htG := ?htG, hV := ?hV, hW := ?hW, hXb := ?hXb, hDK := ?hDK, hspY := ?hspY, hcells := ?hcells, hword := ?hword, hDg := ?hDg, hDh := ?hDh, hDp := ?hDp, hD6 := ?hD6, hPW := ?hPW, hsp := ?hsp, ht := ?ht, h9 := ?h9, hDi := ?hDi, hspi := ?hspi, hmi := ?hmi, hSM1 := ?hSM1, hix := ?hix, hgrc := ?hgrc, hGG := ?hGG, hQ := ?hQ, hNQ := ?hNQ, hQW := ?hQW, hOUT := ?hOUT }
  case hnB =>
    exact hnB
  case hty =>
    exact fun β _ => by show 0 < 1; norm_num
  case hJT =>
    exact sr2hpl_JT_le (sr2hrt_nJ_le M)
  case hKn =>
    exact fun j hj => by
      obtain rfl : j = 0 := by have : (sr2hrdLay M n).nTy = 1 := rfl; omega
      exact le_rfl
  case hKk =>
    exact fun j hj => by
      obtain rfl : j = 0 := by have : (sr2hrdLay M n).nTy = 1 := rfl; omega
      exact le_rfl
  case hrad =>
    exact sr2h2qccfn_rad M n
  case hDG =>
    unfold sr2h2qccfnDG; omega
  case hDG1 =>
    have e := sr2lakrftG_erc (T := sr2hrdLay M 0) (lay := sr2hrdLay M n) (sr2h2qccfkSM M) rfl rfl
    rw [← e]; unfold sr2h2qccfnDG; omega
  case hDG3 =>
    unfold sr2h2qccfnDG; omega
  case hspG =>
    omega
  case hnnB =>
    omega
  case hW1 =>
    rw [hnTy]; apply hwk; unfold sr2h2qccfnQw; omega
  case hW2 =>
    rw [hnTy, one_mul]; unfold sr2lakrftGB; apply hwk; unfold sr2h2qccfnQw; omega
  case hD0 =>
    show 5 + sr2lnkrexDep (sr2lakrfyE (sr2h2qccfnRs M) (sr2h2qccfnY0 M) (sr2h2qccfnK0 M) (sr2h2qccfnAb M) 0) ≤ sr2h2qccfnDY M
    unfold sr2h2qccfnDY; omega
  case hD1 =>
    show 5 + sr2lnkrexDep (sr2lakrfyE (sr2h2qccfnRs M) (sr2h2qccfnY0 M) (sr2h2qccfnK0 M) (sr2h2qccfnAb M) 1) ≤ sr2h2qccfnDY M
    unfold sr2h2qccfnDY; omega
  case hD2 =>
    show 5 + sr2lnkrexDep (sr2lakrfyE (sr2h2qccfnRs M) (sr2h2qccfnY0 M) (sr2h2qccfnK0 M) (sr2h2qccfnAb M) 2) ≤ sr2h2qccfnDY M
    unfold sr2h2qccfnDY; omega
  case hnP =>
    omega
  case hnJ =>
    omega
  case htG =>
    have h2 : (sr2hrdLay M n).t * (sr2lagGrp φ).length ≤ (sr2hrdLay M n).nB * sr2lagNSeed (sr2hrtTy M) := by gcongr
    omega
  case hV =>
    have h2 : (sr2hrdLay M n).t * (sr2lagGrp φ).length ≤ (sr2hrdLay M n).nB * sr2lagNSeed (sr2hrtTy M) := by gcongr
    unfold sr2h2qccfnV
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun g hg => ?_, fun x _ => ?_, fun x _ => ?_,
      fun x hx => (hAbC x hx).trans (by omega), (hAbL.trans (by omega)), fun x hx => (hY0C x hx).trans (by omega),
      hY0L.trans (by omega), fun x hx => (hK0C x hx).trans (by omega), hK0L.trans (by omega)⟩
    · have := sr2h2qccfk_grc hM φ hg; omega
    · exact (sr2h2qccfk_ybf φ _ _ _).trans (by omega)
    · exact (sr2h2qccfk_kbf φ _ _ _).trans (by omega)
  case hW =>
    unfold sr2lakrfyBw
    apply hwk; unfold sr2h2qccfnQw
    have : (sr2h2qccfnV M n s J + 2) * (sr2lkrfrM (sr2h2qccfnRs M) + 2) ≤ (sr2h2qccfnV M n s J + 2) * (sr2h2qccfnCY M + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    show lim.space + 16 * ((sr2h2qccfnV M n s J + 2) * (sr2lkrfrM (sr2h2qccfnRs M) + 2)) ≤ _
    omega
  case hXb =>
    refine ⟨fun g _ => (hKk g : _ ≤ sr2h2qccfnBi M).trans hBiC, hAbL, hY0L, hK0L, hK0C, hAbC, fun x _ => (sr2h2qccfk_kbf φ _ _ _).trans (by omega)⟩
  case hDK =>
    intro k hk g hg
    have h1 := sr2lakrfdH_dv_le (sr2h2qccfnRs M) (sr2h2qccfnAb M) k (sr2lakrfyGrc φ (sr2h2qccfkSM M) g)
    have h2 : sr2lakrfyDv (sr2h2qccfnRs M) (sr2h2qccfnAb M) k (sr2lakrfyGrc φ (sr2h2qccfkSM M) g) ^ sr2lagKK φ g ≤
        sr2h2qccfnCY M ^ sr2h2qccfnBi M :=
      (Nat.pow_le_pow_left (h1.trans (by unfold sr2h2qccfnCY; omega)) _).trans
        (Nat.pow_le_pow_right hCY1 (hKk g : _ ≤ sr2h2qccfnBi M))
    apply hwk
    refine h2.trans ?_
    unfold sr2h2qccfnQw
    omega
  case hspY =>
    omega
  case hcells =>
    omega
  case hword =>
    apply hwk; unfold sr2h2qccfnQw; omega
  case hDg =>
    show 5 + sr2lnkrexDep (sr2lakrfhEGd (sr2lakrfhTD (sr2hrdLay M 0) M (sr2h2qccfkSM M)) ((sr2hrdLay M 0).nTy * sr2h2qccfkSM M)) ≤ sr2h2qccfnDp M
    unfold sr2h2qccfnDp; omega
  case hDh =>
    unfold sr2h2qccfnDp; omega
  case hDp =>
    show 5 + sr2lnkrexDep (sr2lakrfhEPhi (sr2h2qccfnRs M) (sr2h2qccfnAb M)) ≤ sr2h2qccfnDp M
    unfold sr2h2qccfnDp; omega
  case hD6 =>
    unfold sr2h2qccfnDp; omega
  case hPW =>
    have hUs := sr2lag_us_len (lay := sr2hrdLay M n) (M := M) (φ := φ)
    have hHd : ∀ x ∈ sr2lakrfhHdL (sr2lagEnt (sr2hrdLay M n) M φ) (sr2hrdLay M n).t
        (sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts n J s).nOut
        (sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts n J s).nRP
        (sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts n J s).nMP, x ≤ sr2h2qccfnY M n s := by
      intro x hx
      simp only [sr2lakrfhHdL, List.mem_cons, List.not_mem_nil, or_false] at hx
      have a0 := hpr (X := 0) (by norm_num)
      have a1 := hpr (X := 1) (by norm_num)
      have a2 := hpr (X := 2) (by norm_num)
      have a3 := hpr (X := 3) (by norm_num)
      have a4 := hpr (X := 4) (by norm_num)
      have a5 := hpr (X := 5) (by norm_num)
      have p3 := hdp (X := 3) (by norm_num)
      have p4 := hdp (X := 4) (by norm_num)
      have p5 := hdp (X := 5) (by norm_num)
      have m3 : (sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts n J s).nOut *
          (sr2lakrfhDimL (sr2lagEnt (sr2hrdLay M n) M φ) 3).prod ^ (sr2hrdLay M n).t ≤
          (sr2h2qccfpCnt M n s + 1) * (2 ^ M * 4 * (n * n) + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have m5 : (sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts n J s).nRP *
          (sr2lakrfhDimL (sr2lagEnt (sr2hrdLay M n) M φ) 5).prod ^ (sr2hrdLay M n).t ≤
          (sr2h2qccfpCnt M n s + 1) * (2 ^ M * 4 * (n * n) + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have m4 : (sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts n J s).nMP *
          (sr2lakrfhDimL (sr2lagEnt (sr2hrdLay M n) M φ) 4).prod ^ (sr2hrdLay M n).t ≤
          (sr2h2qccfpCnt M n s + 1) * (2 ^ M * 4 * (n * n) + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have m6 : (sr2lakrfhDimL (sr2lagEnt (sr2hrdLay M n) M φ) 3).prod *
          (sr2lakrfhDimL (sr2lagEnt (sr2hrdLay M n) M φ) 4).prod *
          (sr2lakrfhDimL (sr2lagEnt (sr2hrdLay M n) M φ) 5).prod ≤ sr2h2qccfnCY M :=
        (Nat.mul_le_mul (Nat.mul_le_mul a3 a4) a5).trans hCm3
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    refine
      { w1 := ?_, w2 := ?_, sw := ?_, GY := ?_, rc := ?_, kk := ?_, KY := ?_, NC := ?_, TDb := ?_,
        TDl := ?_, DY := ?_, hd := ?_, phi := ?_, bin := ?_, row := ?_, mid := ?_ }
    · apply hwk; unfold sr2h2qccfnQw; omega
    · unfold sr2lakrfhBw; apply hwk; unfold sr2h2qccfnQw
      show 64 * sr2h2qccfnY M n s + 64 + sr2lkrfphM (sr2h2qccfnRs M) (sr2h2qccfnAb M) +
        sr2lkrfrM (sr2h2qccfnRs M) + (sr2h2qccfnAb M).sum + (sr2h2qccfnAb M).length ≤ _
      have : (sr2h2qccfnAb M).sum ≤ sr2h2qccfnCY M := by unfold sr2h2qccfnCY; omega
      omega
    · apply hwk; unfold sr2h2qccfnQw; omega
    · rw [hUs]; exact (hG.trans (by unfold sr2h2qccfkSM; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _) : sr2lagNSeed (sr2hrtTy M) ≤ sr2h2qccfkSM M)).trans (hSMC.trans hYCY)
    · intro g hg; rw [hUs] at hg
      exact (sr2h2qccfk_grc hM φ hg).le.trans (hSMC.trans hYCY)
    · intro g _; exact (hKk g : _ ≤ sr2h2qccfnBi M)
    · have h : sr2h2qccfnBi M + 1 ≤ sr2h2qccfnCY M := by unfold sr2h2qccfnCY; omega
      omega
    · rw [hnTy, one_mul]; exact hSMC.trans hYCY
    · have e := sr2h2qccfn_TD M n M
      intro x hx
      have h1 : (sr2lakrfhTD (sr2hrdLay M n) M (sr2h2qccfkSM M)).sum ≤ sr2h2qccfnCY M := by
        rw [e]; unfold sr2h2qccfnCY; omega
      exact (List.le_sum_of_mem hx).trans (h1.trans hYCY)
    · have e := sr2h2qccfn_TD M n M
      have h1 : (sr2lakrfhTD (sr2hrdLay M n) M (sr2h2qccfkSM M)).length ≤ sr2h2qccfnCY M := by
        rw [e]; unfold sr2h2qccfnCY; omega
      exact h1.trans hYCY
    · intro g _ X hX
      exact ((sr2lakrfdG_dim_get hX g).trans hEnt).trans (hCmC.trans (hYCY))
    · refine ⟨fun X hX => (hpr hX).trans (hCmC.trans hYCY), (hdp (X := 3) (by norm_num)).trans (by omega),
        (hdp (X := 4) (by norm_num)).trans (by omega), (hdp (X := 5) (by norm_num)).trans (by omega), hHd, ?_, ?_, ?_, ?_⟩
      · have := sr2h2qccfk_t_le (M := M) (n := n) (by omega)
        have h : sr2h2qccfnCY M ≥ 1 := hCY1
        unfold sr2h2qccfnY at *; omega
      · omega
      · omega
      · omega
    · exact hCm.trans (hCmC.trans hYCY)
    · apply hwk
      have := hHd ((sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts n J s).nOut * (sr2lakrfhDimL (sr2lagEnt (sr2hrdLay M n) M φ) 3).prod ^ (sr2hrdLay M n).t) (by simp [sr2lakrfhHdL])
      show (sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts n J s).nOut * (sr2lnkfA (sr2lagEnt (sr2hrdLay M n) M φ)).prod ^ (sr2hrdLay M n).t ≤ _
      rw [← sr2lakrfh_dimL_A]; unfold sr2h2qccfnQw; omega
    · apply hwk
      have := hHd ((sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts n J s).nRP * (sr2lakrfhDimL (sr2lagEnt (sr2hrdLay M n) M φ) 5).prod ^ (sr2hrdLay M n).t) (by simp [sr2lakrfhHdL])
      show (sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts n J s).nRP * (sr2lnkfC (sr2lagEnt (sr2hrdLay M n) M φ)).prod ^ (sr2hrdLay M n).t ≤ _
      rw [← sr2lakrfh_dimL_C]; unfold sr2h2qccfnQw; omega
    · apply hwk
      have := hHd ((sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts n J s).nMP * (sr2lakrfhDimL (sr2lagEnt (sr2hrdLay M n) M φ) 4).prod ^ (sr2hrdLay M n).t) (by simp [sr2lakrfhHdL])
      show (sr2lagPts (lay := sr2hrdLay M n) φ π : Sr2lakPts n J s).nMP * (sr2lnkfB (sr2lagEnt (sr2hrdLay M n) M φ)).prod ^ (sr2hrdLay M n).t ≤ _
      rw [← sr2lakrfh_dimL_B]; unfold sr2h2qccfnQw; omega
  case hsp =>
    unfold sr2lakrftPEnd; omega
  case ht =>
    omega
  case h9 =>
    omega
  case hDi =>
    unfold sr2h2qccfnDI; omega
  case hspi =>
    omega
  case hmi =>
    unfold sr2h2qccfnMi; omega
  case hSM1 =>
    unfold sr2h2qccfkSM; exact Nat.le_add_left _ _
  case hix =>
    intro g hg
    have := sr2h2qccfk_grc hM φ hg
    have h2 := sr2h2qccfk_kk (M := M) (n := n) φ g
    rw [Nat.div_eq_of_lt this]; unfold sr2h2qccfnMi sr2h2qccfnBi; omega
  case hgrc =>
    intro g hg; exact (sr2h2qccfk_grc hM φ hg).le
  case hGG =>
    exact hG
  case hQ =>
    omega
  case hNQ =>
    omega
  case hQW =>
    apply hwk; unfold sr2h2qccfnQw; omega
  case hOUT =>
    have := sr2h2qccfk_phi hM φ n π
    unfold sr2lkrfwEnd; omega

end Num

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C1: the point-data hypothesis at `numJ' ≠ n` (`ModSr2Hub2PlanQCoreCFrH`)

Prefix `sr2h2qccfh`. `Sr2h2qdPtsHyp` covers `sr2lakptCTime X n nSub n lay` (`numJ = n`). The root frame
runs the point data at `numJ' = SL·nSub ≤ 64·2^{⌊L·100000001/10^8⌋}` (`SL = 2^{⌊0.3193 L⌋}`,
`nSub ≤ 64·2^{⌊0.6807 L⌋}`, `L = log₂ n`), so the bound is needed for all `numJ` up to that
(time) resp. `n·(nSub+1)` (size). `Sr2h2qccfPts M X` is that variant; it implies `Sr2h2qdPtsHyp M X`
(`sr2h2qccfh_to_dpt`), so a single bundle `X` serves stages C and D. The time rate is unchanged
(`≤ 2.7`): the dominant `numR·numJ'` term is `n^{2.01}`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The largest `numJ` of the root frame. -/
def sr2h2qccfhJmax (n : ℕ) : ℕ := 64 * 2 ^ (Nat.log2 n * 100000001 / 10 ^ 8)

/-- **The bounds on a point-data bundle at the root layout, for all frame sizes.** -/
structure Sr2h2qccfPts (M : ℕ) (X : Sr2lakptExt) : Prop where
  spec : Sr2lakptCoreSpec X
  time : ∃ C k : ℕ, ∀ n nSub J : ℕ, 0 < n → nSub ≤ 64 * n → J ≤ sr2h2qccfhJmax n →
    sr2lakptCTime X n nSub J (sr2hrdLay M n) ≤ sr2plBudget C k (27 / 10) n
  size : ∃ A e : ℕ, ∀ n nSub J : ℕ, nSub ≤ 64 * n → J ≤ n * (nSub + 1) →
    sr2lakptCCells X n nSub J (sr2hrdLay M n) + sr2lakptCWord X n nSub J (sr2hrdLay M n) ≤
      A * (n + 1) ^ e

theorem sr2h2qccfh_n_le (n : ℕ) (hn : 0 < n) : n ≤ sr2h2qccfhJmax n := by
  unfold sr2h2qccfhJmax
  have h1 : Nat.log2 n ≤ Nat.log2 n * 100000001 / 10 ^ 8 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
  have h2 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h3 : 2 ^ Nat.log2 n ≤ 2 ^ (Nat.log2 n * 100000001 / 10 ^ 8) := Nat.pow_le_pow_right (by norm_num) h1
  rw [pow_succ] at h2
  omega

theorem sr2h2qccfh_to_dpt {M : ℕ} {X : Sr2lakptExt} (h : Sr2h2qccfPts M X) : Sr2h2qdPtsHyp M X := by
  refine ⟨h.spec, ?_, ?_⟩
  · obtain ⟨C, k, hc⟩ := h.time
    exact ⟨C, k, fun n nSub hn hs => hc n nSub n hn hs (sr2h2qccfh_n_le n hn)⟩
  · obtain ⟨A, e, hc⟩ := h.size
    exact ⟨A, e, fun n nSub hs => hc n nSub n hs (by nlinarith [Nat.zero_le n, Nat.zero_le nSub])⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C1: polynomial size of the numeric bundle (`ModSr2Hub2PlanQCoreCFrN4`)

Prefix `sr2h2qccfn`. `sr2h2qccfnQT M A e n s = Qs + Qw` at `J = n·s`, `XQ = A (n+1)^e`, is in the
class `sr2h2qdptbP` (`≤ A' (n+1)^e'` for `s ≤ 64 n`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The total space + word slack of the frame call at `J = n·s`, `XQ = A (n+1)^e`. -/
noncomputable def sr2h2qccfnQT (M A e n s : ℕ) : ℕ :=
  sr2h2qccfnQs M n s (n * s) (A * (n + 1) ^ e) + sr2h2qccfnQw M n s (n * s) (A * (n + 1) ^ e)

theorem sr2h2qccfn_QT_pb {M : ℕ} (hM : 0 < M) (A e : ℕ) :
    sr2h2qdptbP fun n s => sr2h2qccfnQT M A e n s := by
  have a1 := sr2h2qdptb_nB (M := M) hM
  have a2 := sr2h2qdptb_adX (M := M) hM
  have a3 := sr2h2qdptb_adZ (M := M) hM
  have a4 : sr2h2qdptbP fun n _ => (sr2hrdLay M n).t :=
    sr2h2qdptbP_mono a1 fun n s _ => sr2h2qccfk_t_le hM
  have a5 := sr2h2qccfp_pb (M := M) hM
  have a6 : sr2h2qdptbP fun n _ => (n + 1) ^ e := by
    have := sr2h2qdptbP_pow (sr2h2qdptbP_mono (g := fun n _ => n + 1)
      (by pbt) (fun n s _ => le_rfl) : sr2h2qdptbP fun n _ => n + 1) e
    exact this
  unfold sr2h2qccfnQT sr2h2qccfnQs sr2h2qccfnQw sr2h2qccfnPGD sr2h2qccfnPO sr2h2qccfnV sr2h2qccfnY
  pbt

theorem sr2h2qccfn_Y_pb {M : ℕ} (hM : 0 < M) : sr2h2qdptbP fun n s => sr2h2qccfnY M n s := by
  have a1 := sr2h2qdptb_nB (M := M) hM
  have a5 := sr2h2qccfp_pb (M := M) hM
  have a7 : sr2h2qdptbP fun n _ => 2 ^ M * 4 * (n * n) + 1 := by pbt
  unfold sr2h2qccfnY
  pbt

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage D1: the cells and word bounds at the root (`ModSr2Hub2PlanQCoreDEdPtBZ`)

Prefix `sr2h2qdptb`. `sr2h2qdptb_size`: `CCells + CWord ≤ A (n+1)^e` for `nSub ≤ 64 n` from polynomial
bounds on `DP`, `WP`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {M : ℕ}




theorem sr2h2qdptb_tys (n j : ℕ) : (sr2hrdLay M n).tys j = sr2hrtTy M := rfl

theorem sr2h2qdptb_prodHKW (n : ℕ) :
    ∏ β ∈ Finset.range (sr2hrdLay M n).nB, sr2lakptHKW ((sr2hrdLay M n).ty β) = 1 :=
  Finset.prod_eq_one fun β _ => by
    show sr2lakptHKW (sr2hrtTy M) = 1
    unfold sr2lakptHKW; rw [sr2hrt_dense]; rfl


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage D1: the polylog stage times at the root (`ModSr2Hub2PlanQCoreDEdPtBT`)

Prefix `sr2h2qdptb`. Tactic `rtt` (rate calculus of `Sr2h2qdxB`), stage times `TA`, `TB`, `TE` and the
header time `TH` (polylog, also uniformly in `nSub ≤ 64 n`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qdptb_mul0L {p : ℕ} {f g : ℕ → ℕ} (hf : Sr2h2qdxB 0 f) (hg : Sr2h2qdxB p g) :
    Sr2h2qdxB p fun n => f n * g n := by
  simpa [mul_comm] using sr2h2qdx_mul0 hg hf

syntax "rtt" : tactic
macro_rules
  | `(tactic| rtt) =>
    `(tactic| first
      | (with_reducible apply sr2h2qdx_const; done)
      | (refine sr2h2qdx_mono (by with_reducible assumption) (by omega); done)
      | (with_reducible apply sr2h2qdx_add <;> rtt)
      | (with_reducible apply sr2h2qdx_mul0 <;> rtt)
      | (with_reducible apply sr2h2qdptb_mul0L <;> rtt))

section Pl

variable {M : ℕ}

theorem sr2h2qdptb_rnB (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).nB :=
  sr2h2qdz_small hM 1 fun n _ => by show sr2hplNB M n ≤ 1 * sr2hplNB M n; omega
theorem sr2h2qdptb_rtot (hM : 0 < M) (f : Sr2lakTy → ℕ) :
    Sr2h2qdxB 0 fun n => (sr2hrdLay M n).tot f := sr2h2qdc_tot hM f

theorem sr2h2qdptb_rmF (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).mF := sr2h2qdc_tot hM _
theorem sr2h2qdptb_rmO (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).mO := sr2h2qdc_tot hM _
theorem sr2h2qdptb_rRHO (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).RHO := sr2h2qdc_tot hM _
theorem sr2h2qdptb_rSP (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).SP := sr2h2qdc_tot hM _
theorem sr2h2qdptb_rRL (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).RL := sr2h2qdc_tot hM _
theorem sr2h2qdptb_rUS (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).US := sr2h2qdc_US hM
theorem sr2h2qdptb_rUT (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).UT := sr2h2qdc_UT hM
theorem sr2h2qdptb_rdX (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).dX := sr2h2qdc_dX hM
theorem sr2h2qdptb_rdZ (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).dZ := sr2h2qdc_dZ hM

theorem sr2h2qdptb_rrad (hM : 0 < M) : Sr2h2qdxB 0 fun n => sr2lagRad (sr2hrdLay M n) :=
  sr2h2qdx_le (sr2h2qdx_const 0 (272 * Nat.factorial (max (sr2hrtTy M).nF (sr2hrtTy M).nO)))
    fun n _ => (sr2h2qcB_rad M n hM).le

theorem sr2h2qdptb_rR (hM : 0 < M) : Sr2h2qdxB 0 fun n => sr2lakptCR (sr2hrdLay M n) := by
  have := sr2h2qdptb_rrad hM
  unfold sr2lakptCR; rtt

theorem sr2h2qdptb_rNU (hM : 0 < M) : Sr2h2qdxB 0 fun n => sr2lagNU (lay := sr2hrdLay M n) := by
  have h1 := sr2h2qdptb_rdX hM
  have h2 := sr2h2qdptb_rSP hM
  refine sr2h2qdx_le (g := fun n => (sr2hrdLay M n).dX + (sr2hrdLay M n).SP) ?_ fun n _ => Nat.sub_le _ _
  rtt

/-- `LdT` of two quantities of rates `p`, `q`. -/
theorem sr2h2qdptb_ld2 {p q : ℕ} {a b : ℕ → ℕ} (ha : Sr2h2qdxB p a) (hb : Sr2h2qdxB q b) :
    Sr2h2qdxB 0 fun n => sr2lnkrexmLdT (a n) (b n) := by
  have h := sr2h2qdy_ld (g := fun n => a n + b n)
    (sr2h2qdx_add (sr2h2qdx_mono ha (le_max_left p q)) (sr2h2qdx_mono hb (le_max_right p q)))
  exact sr2h2qdx_le h fun n _ => sr2lnkrexm_ldT_mono (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem sr2h2qdptb_hqt {p q : ℕ} {a b : ℕ → ℕ} (ha : Sr2h2qdxB p a) (hb : Sr2h2qdxB q b) :
    Sr2h2qdxB 0 fun n => sr2lakptHQT (a n) (b n) := by
  have h1 := sr2h2qdy_log ha
  have h2 : Sr2h2qdxB (p + q) fun n => (2 * a n + 2) * b n :=
    sr2h2qdx_mul (sr2h2qdx_add (sr2h2qdx_smul 2 ha) (sr2h2qdx_const p 2)) hb
  have h3 := sr2h2qdptb_ld2 ha h2
  unfold sr2lakptHQT srLog2Steps
  rtt

theorem sr2h2qdptb_rnTy (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).nTy :=
  sr2h2qdx_const 0 1

theorem sr2h2qdptb_TA (hM : 0 < M) : Sr2h2qdxB 0 fun n => sr2lakptCTA (sr2hrdLay M n) := by
  have := sr2h2qdptb_rmF hM; have := sr2h2qdptb_rmO hM
  have := sr2h2qdptb_rdX hM; have := sr2h2qdptb_rdZ hM
  unfold sr2lakptCTA; rtt

theorem sr2h2qdptb_TB (hM : 0 < M) : Sr2h2qdxB 0 fun n => sr2lakptCTB (sr2hrdLay M n) := by
  have := sr2h2qdptb_rmF hM; have := sr2h2qdptb_rmO hM
  have := sr2h2qdptb_rnB hM; have := sr2h2qdptb_rnTy hM; have := sr2h2qdptb_rR hM
  unfold sr2lakptCTB sr2lakrfxT sr2lakptSbT sr2lakptMtNT sr2lakptRotT; rtt

theorem sr2h2qdptb_TE (hM : 0 < M) : Sr2h2qdxB 0 fun n => sr2lakptCTE (sr2hrdLay M n) := by
  have := sr2h2qdptb_rmO hM; have := sr2h2qdptb_rdX hM; have := sr2h2qdptb_rR hM
  unfold sr2lakptCTE sr2lkrf2T sr2lakrfxT sr2lakptFoT sr2lakptFoK sr2lakptNoK sr2lakptLQ sr2lakptLC
    sr2lakptLR sr2lakptLJ
  simp only [sr2h2qdptb_tys, Finset.sum_const, Finset.card_range, smul_eq_mul, sr2h2qdz_nTy]
  rtt



end Pl

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C1: the time of the top call at the root (`ModSr2Hub2PlanQCoreCFrT`)

Prefix `sr2h2qccft`. `sr2lakrfdT = CTime + sr2h2qccftR`; `R` is monotone in all counts and has
rate `≤ 2.01` at the root.
-/

namespace APSPResearch.Modular.SharedRows

open Light

attribute [local gcongr] sr2lnkrexm_ldT_mono

/-- The time of the top call without the point-data core. -/
def sr2h2qccftR (Kn Kk Rr : ℕ) (lay : Sr2lakLay) (Rs : List Sr2IncRec) (Ab : List ℕ) (lTD : ℕ)
    (numR nP numJ G Xb Φl Y K tI : ℕ) : ℕ :=
  sr2lakrftGT Kn Kk Rr lay + sr2lkrfcT numJ + sr2lakrftYT Rs numR nP numJ lay.t G Xb + 600 +
    (sr2lakrftPT Rs Ab lTD G lay.t (numR * nP) (numR * numJ) Φl Y K +
      sr2lkrfwT (numR * nP) (numR * numJ) Φl + 600) + tI + 200

theorem sr2h2qccft_split (X : Sr2lakptExt) (Kn Kk Rr : ℕ) (lay : Sr2lakLay) (Rs : List Sr2IncRec)
    (Ab : List ℕ) (lTD numR nP numJ G Xb Φl Y K tI : ℕ) :
    sr2lakrfdT X Kn Kk Rr lay Rs Ab lTD numR nP numJ G Xb Φl Y K tI =
      sr2lakptCTime X numR nP numJ lay + sr2h2qccftR Kn Kk Rr lay Rs Ab lTD numR nP numJ G Xb Φl Y K tI := by
  unfold sr2lakrfdT sr2lakrftAT sr2lakrftBT sr2h2qccftR
  omega

theorem sr2h2qccft_mono (Kn Kk Rr : ℕ) (lay : Sr2lakLay) (Rs : List Sr2IncRec)
    (Ab : List ℕ) (lTD numR : ℕ) {nP nP' numJ numJ' G G' Xb Φl Φl' Y Y' K tI tI' : ℕ}
    (h1 : nP ≤ nP') (h2 : numJ ≤ numJ') (h3 : G ≤ G') (h4 : Φl ≤ Φl') (h5 : Y ≤ Y')
    (h6 : tI ≤ tI') :
    sr2h2qccftR Kn Kk Rr lay Rs Ab lTD numR nP numJ G Xb Φl Y K tI ≤
      sr2h2qccftR Kn Kk Rr lay Rs Ab lTD numR nP' numJ' G' Xb Φl' Y' K tI' := by
  unfold sr2h2qccftR sr2lakrftGT sr2lkrfcT sr2lakrftYT sr2lakrftPT sr2lkrfwT sr2lkrf2T sr2lakrfxT
    sr2lkrftT sr2lakrfhTh sr2lakrfhTp sr2lakrfhTg sr2lakrfhGdT sr2lkrfhT sr2lakrfhTc
  gcongr


section Rate

variable {M : ℕ}

theorem sr2h2qccft_Jmax : Sr2h2qdxB 101 sr2h2qccfhJmax := by
  refine ⟨64, 0, fun n hn => ?_⟩
  unfold sr2h2qccfhJmax
  have : Nat.log2 n * 100000001 / 10 ^ 8 ≤ 101 * Nat.log2 n / 100 := by omega
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
  simpa using Nat.mul_le_mul_left 64 this

theorem sr2h2qccft_t (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).t :=
  sr2h2qdx_le (sr2h2qdptb_rnB hM) fun n _ => sr2h2qccfk_t_le hM

/-- A polynomial in `(n, s)` evaluated at `s = 64 n` has some rate. -/
theorem sr2h2qccft_pb_dx {f : ℕ → ℕ → ℕ} (h : sr2h2qdptbP f) :
    ∃ p, Sr2h2qdxB p fun n => f n (64 * n) := by
  obtain ⟨A, e, h⟩ := h
  refine ⟨100 * e + 100, ?_⟩
  refine sr2h2qdx_le (g := fun n => A * (n + 1) ^ e) ?_ fun n hn => h n (64 * n) le_rfl
  refine sr2h2qdx_smul A ?_
  have h1 : Sr2h2qdxB 100 fun n => n + 1 :=
    sr2h2qdx_add sr2h2qdx_id (sr2h2qdx_mono (sr2h2qdx_const 0 1) (by norm_num))
  have := sr2h2qdx_pow h1 e
  exact sr2h2qdx_mono this (by nlinarith)


/-- The constants of the call. -/
noncomputable def sr2h2qccftlTD (M : ℕ) : ℕ := (sr2lakrfhTD (sr2hrdLay M 0) M (sr2h2qccfkSM M)).length

/-- The upper-bound instance of `R` (counts at `s = 64 n`, `J = Jmax n`, `G = nSeed`, `|Φ| = Cm`). -/
noncomputable def sr2h2qccftRU (M n : ℕ) : ℕ :=
  sr2h2qccftR (sr2hrtTy M).nO (2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp)) (sr2h2qccfnRr M)
    (sr2hrdLay M n) (sr2h2qccfnRs M) (sr2h2qccfnAb M) (sr2h2qccftlTD M) n (64 * n)
    (sr2h2qccfhJmax n) (sr2lagNSeed (sr2hrtTy M)) (sr2h2qccfnCY M) (sr2h2qccfkCm M)
    (sr2h2qccfnY M n (64 * n)) (sr2h2qccfnBi M)
    (sr2lakrfdIeT (sr2lagNSeed (sr2hrtTy M)) (sr2h2qccfnGG M) (sr2h2qccfnMi M))

theorem sr2h2qccft_RU_rate (hM : 0 < M) : Sr2h2qdxB 201 fun n => sr2h2qccftRU M n := by
  obtain ⟨p, hp⟩ := sr2h2qccft_pb_dx (sr2h2qccfn_Y_pb hM)
  have hY := sr2h2qdy_ld hp
  have hnB := sr2h2qdptb_rnB hM
  have ht := sr2h2qccft_t hM
  have hnS : Sr2h2qdxB 200 fun n => n * (64 * n) := by
    have := sr2h2qdx_mul (sr2h2qdx_smul 64 sr2h2qdx_id) sr2h2qdx_id
    exact sr2h2qdx_le (sr2h2qdx_mono this (by norm_num)) fun n _ => by nlinarith
  have hnTy := sr2h2qdptb_rnTy hM
  have hJ := sr2h2qccft_Jmax
  have hnJ : Sr2h2qdxB 201 fun n => n * sr2h2qccfhJmax n := sr2h2qdx_mul sr2h2qdx_id hJ
  have hJ' := sr2h2qdx_mono hJ (show 101 ≤ 201 by norm_num)
  unfold sr2h2qccftRU sr2h2qccftR sr2lakrftGT sr2lkrfcT sr2lakrftYT sr2lakrftPT sr2lkrfwT sr2lkrf2T
    sr2lakrfxT sr2lkrftT sr2lakrfhTh sr2lakrfhTp sr2lakrfhTg sr2lakrfhGdT sr2lkrfhT sr2lakrfhTc
    sr2lakrfgTRC sr2lakrfgTKC sr2lakrfgrT sr2lakrfyTe
  unfold sr2lakrfxT
  rtt


theorem sr2h2qccft_budget_add {C1 k1 C2 k2 : ℕ} (n : ℕ) :
    sr2plBudget C1 k1 (27 / 10) n + sr2plBudget C2 k2 (27 / 10) n ≤
      sr2plBudget (C1 + C2) (max k1 k2) (27 / 10) n := by
  unfold sr2plBudget
  have h1 : (Nat.log2 n + 1) ^ k1 ≤ (Nat.log2 n + 1) ^ max k1 k2 :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (Nat.log2 n + 1) ^ k2 ≤ (Nat.log2 n + 1) ^ max k1 k2 :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  generalize srExpSizeExact n (27 / 10) = z
  have := Nat.mul_le_mul_right z h1
  have := Nat.mul_le_mul_right z h2
  have := Nat.mul_le_mul_left C1 (Nat.mul_le_mul_right z h1)
  have := Nat.mul_le_mul_left C2 (Nat.mul_le_mul_right z h2)
  nlinarith

theorem sr2h2qccft_Y_mono (M n : ℕ) {s s' : ℕ} (h : s ≤ s') :
    sr2h2qccfnY M n s ≤ sr2h2qccfnY M n s' := by
  unfold sr2h2qccfnY sr2h2qccfpCnt
  gcongr

/-- **The time of the root frame call** is within the budget at `e = 2.7`. -/
theorem sr2h2qccft_time (hM : 10 ^ 98 ≤ M) {X : Sr2lakptExt} (hX : Sr2h2qccfPts M X) :
    ∃ C k : ℕ, ∀ n s J G Φl : ℕ, 0 < n → s ≤ 64 * n → J ≤ sr2h2qccfhJmax n →
      G ≤ sr2lagNSeed (sr2hrtTy M) → Φl ≤ sr2h2qccfkCm M →
      sr2lakrfdT X (sr2hrtTy M).nO (2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp)) (sr2h2qccfnRr M)
        (sr2hrdLay M n) (sr2h2qccfnRs M) (sr2h2qccfnAb M) (sr2h2qccftlTD M) n s J G
        (sr2h2qccfnCY M) Φl (sr2h2qccfnY M n s) (sr2h2qccfnBi M)
        (sr2lakrfdIeT G (sr2h2qccfnGG M) (sr2h2qccfnMi M)) ≤ sr2plBudget C k (27 / 10) n := by
  obtain ⟨C1, k1, h1⟩ := hX.time
  obtain ⟨C2, k2, h2⟩ := sr2h2qdx_budget (sr2h2qccft_RU_rate (M := M) (by omega)) (by norm_num)
  refine ⟨C1 + C2, max k1 k2, fun n s J G Φl hn hs hJ hG hΦ => ?_⟩
  rw [sr2h2qccft_split]
  have hc := h1 n s J hn hs hJ
  have hr := h2 n hn
  have hm : sr2h2qccftR (sr2hrtTy M).nO (2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp))
      (sr2h2qccfnRr M) (sr2hrdLay M n) (sr2h2qccfnRs M) (sr2h2qccfnAb M) (sr2h2qccftlTD M) n s J G
      (sr2h2qccfnCY M) Φl (sr2h2qccfnY M n s) (sr2h2qccfnBi M)
      (sr2lakrfdIeT G (sr2h2qccfnGG M) (sr2h2qccfnMi M)) ≤ sr2h2qccftRU M n := by
    unfold sr2h2qccftRU
    refine sr2h2qccft_mono _ _ _ _ _ _ _ _ hs hJ hG hΦ (sr2h2qccft_Y_mono M n hs) ?_
    unfold sr2lakrfdIeT sr2lakrfxT sr2lakrfiT
    gcongr
  exact le_trans (Nat.add_le_add hc (hm.trans hr)) (sr2h2qccft_budget_add n)

end Rate

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C1: the call of the generic affine top body at the root (`ModSr2Hub2PlanQCoreCFrCall`)

Prefix `sr2h2qccf`. `sr2h2qccf_top` (P4): `sr2lakrfdTop_meets` at `lay = sr2hrdLay M n`, `numR = n`,
`nP = s`, `numJ = J` with the numeric bundle `sr2h2qccfn_num`. The catalogue code is
`sr2h2qccfCat X Lc b = sr2lakrfdCode 0 1 0 0 SM M Bi mi GG T X Lc b` (the wrapper at `b` is unused).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The root skeleton layout (types only). -/
noncomputable abbrev sr2h2qccfT (M : ℕ) : Sr2lakLay := sr2lakptSk 1 (fun _ => sr2hrtTy M)

/-- The catalogue code of the generic top body at the root. -/
noncomputable def sr2h2qccfCat (M : ℕ) (X : Sr2lakptExt) (Lc : ℕ → List Stmt) (b : ℕ) : List Stmt :=
  sr2lakrfdCode 0 1 0 0 (sr2h2qccfkSM M) M (sr2h2qccfnBi M) (sr2h2qccfnMi M) (sr2h2qccfnGG M)
    (sr2h2qccfT M) X Lc b

theorem sr2h2qccf_SM (M n : ℕ) : ∀ j < (sr2hrdLay M n).nTy,
    sr2lagNSeed ((sr2hrdLay M n).tys j) + 2 ^ (((sr2hrdLay M n).tys j).ap + ((sr2hrdLay M n).tys j).tp) ≤
      sr2h2qccfkSM M := fun j _ => by
  unfold sr2h2qccfkSM
  show sr2lagNSeed (sr2hrtTy M) + 2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp) ≤ _
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **P4: the top call at the root.** -/
theorem sr2h2qccf_top {M : ℕ} (hM : 10 ^ 98 ≤ M) {n : ℕ} (hn : 0 < n) {s J : ℕ} (hJ : J ≤ n * s)
    {lim : Limits} {d : ℕ} {X : Sr2lakptExt} (hX : Sr2lakptCoreSpec X) (φ : Sr2lakDig (sr2hrdLay M n))
    (π : Fin J → Fin s) (menu : List (List IncFactor × ℕ)) {μ : ℕ → ℤ}
    {POOL FR LAY SC OUT XQ : ℕ} {P : Program} {Lc : ℕ → List Stmt} {b : ℕ}
    (hcode : ∀ j < (sr2h2qccfCat M X Lc b).length, P[b + j]? = (sr2h2qccfCat M X Lc b)[j]?)
    (hd : d + 15 < lim.depth) (hstd : Std lim)
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hlay : Seg μ LAY (sr2lakqLay (sr2hrdLay M n)))
    (hPOOL : ∀ j : Fin J, μ (POOL + j.val) = ((π j).val : ℤ))
    (hLS : LAY + (28 + 18 * (sr2hrdLay M n).nB) ≤ SC) (hFS : FR + sr2lagND (sr2hrdLay M n) ≤ SC)
    (hPS : POOL + J ≤ SC)
    (hOUT : OUT + 12 + 3 * (n * s) + n * J + sr2h2qccfkCm M + 6 ≤ SC)
    (hXQ : sr2lakptCCells X n s J (sr2hrdLay M n) + sr2lakptCWord X n s J (sr2hrdLay M n) ≤ XQ)
    (hmenu : menu[sr2lakrfiIe (sr2h2qccfnMi M) (sr2h2qccfnGG M) (sr2h2qccfnBi M)
      (sr2lagGrp φ).length (fun g => (sr2lagGTy φ g).1) (sr2lagKK φ)]? =
      some (sr2lagEnt (sr2hrdLay M n) M φ))
    (hspace : SC + sr2h2qccfnQs M n s J XQ ≤ lim.space)
    (hword : lim.space + sr2h2qccfnQw M n s J XQ ≤ lim.word) :
    Meets lim P (b + 1) d [(n : ℤ), (s : ℤ), (J : ℤ), (POOL : ℤ), (FR : ℤ), (LAY : ℤ),
        ((sr2hrdLay M n).t : ℤ), (OUT : ℤ), (SC : ℤ)] μ
      (sr2lakrfdT X (sr2hrtTy M).nO (2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp)) (sr2h2qccfnRr M)
        (sr2hrdLay M n) (sr2h2qccfnRs M) (sr2h2qccfnAb M) (sr2h2qccftlTD M) n s J
        (sr2lagGrp φ).length (sr2h2qccfnCY M) (sr2lakrftF M φ n π).Φ.length
        (sr2h2qccfnY M n s) (sr2h2qccfnBi M)
        (sr2lakrfdIeT (sr2lagGrp φ).length (sr2h2qccfnGG M) (sr2h2qccfnMi M)))
      (fun res μ' => sr2lakrftBPost M φ n π menu OUT μ μ' res) := by
  have hN := sr2h2qccfn_num M hM hn hJ lim d X φ π menu POOL FR LAY SC OUT XQ hd hLS hFS hPS hOUT hXQ
    hmenu hspace hword
  obtain ⟨-, hTop0, hAt, -, hPts⟩ := sr2lakrfd_glue_get hcode
  obtain ⟨-, hA, hGb, hGP, hcp, hYb, hYP, hB, hPb, hPP, hWr, hC, hIe, hFx, hEi⟩ :=
    sr2lakrfd_top_progs (R := []) hAt
  have hp1 := sr2lakrfd_app (R := []) hTop0
  have hlok := sr2hrp_layOK hM n
  have := sr2lakrfdTop_meets (lim := lim) (P0 := P) (R := []) (p := b + 1) (d := d)
    (x := sr2lakrfdIx b (sr2lakrfdB' Lc b)) (iIe := b + 53) (iFx := b + 51) (iEi := b + 52)
    (X := X) (T := sr2h2qccfT M) hlok φ ⟨rfl, rfl⟩ (sr2h2qccf_SM M n) hp1 hIe hFx hEi hA hB hGb hGP
    hPts hX hcp hYb hYP π hstd hN.hd hdig hlay hPOOL hN.hLS hN.hFS hN.hPS hN.hnB hN.hty hN.hJT
    hN.hKn hN.hKk hN.hrad hN.hDG hN.hDG1 hN.hDG3 hN.hspG hN.hnnB hN.hW1 hN.hW2 hN.hD0 hN.hD1
    hN.hD2 hN.hnP hN.hnJ hN.htG hN.hV hN.hW hN.hXb hN.hDK hN.hspY hN.hcells hN.hword hPb hPP hWr
    hC hN.hDg hN.hDh hN.hDp hN.hD6 hN.hPW hN.hsp hN.ht hN.h9 hN.hDi hN.hspi hN.hmi hN.hSM1
    hN.hix hN.hgrc hN.hGG hN.hQ hN.hNQ hN.hQW hN.hmenu hN.hOUT
  rw [List.append_nil] at this
  exact this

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
# Stage C1: the frame bridge (`ModSr2Hub2PlanQCoreCFrBr`)

Prefix `sr2h2qccfb`. The root frame `sr2h2qccF M A φ` is the affine frame `F'` at the pool map
`j' % nSub`, `numJ' = SL·nSub`, pulled back along `e`: every field agrees with `F'` except `mid`,
`F.mid v j = F'.mid v (e j)` (`sr2h2qccfb_mid`). `sr2h2qccfb_frameAt` rebuilds `Sr2lcFrameAt` of `F`
at a fresh header `Hd` (word 0 := 0, word 7 := new `MID`) from the frame `F'` stored in `[O, END)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qccfb_abuC {numR numJ numJ' nP : ℕ} (e : Fin numJ → Fin numJ')
    (D : Sr2lakPts numR numJ' nP) (loc : Sr2lakLoc) (π : Fin numJ → Fin nP)
    (π' : Fin numJ' → Fin nP) (hπ : ∀ j, π' (e j) = π j) (v : Fin numR) (j : Fin numJ)
    (s g c : ℕ) :
    sr2lakfAbuC loc (sr2hrePts e D) π v j s g c = sr2lakfAbuC loc D π' v (e j) s g c := by
  unfold sr2lakfAbuC sr2lakfOrdC
  have h1 : ∀ P s g c, sr2lakfAcuC loc (sr2hrePts e D) P s g c = sr2lakfAcuC loc D P s g c :=
    fun _ _ _ _ => rfl
  have h2 : ∀ P s g c, sr2lakfCuC loc (sr2hrePts e D) P s g c = sr2lakfCuC loc D P s g c :=
    fun _ _ _ _ => rfl
  simp only [h1, h2, hπ]
  rfl

theorem sr2h2qccfb_mid {numR numJ numJ' nP : ℕ} (e : Fin numJ → Fin numJ')
    (inv : Fin numJ' → Fin numJ) (d : Sr2lakDat numR numJ' nP) (π : Fin numJ → Fin nP)
    (π' : Fin numJ' → Fin nP) (hπ : ∀ j, π' (e j) = π j) (v : Fin numR) (j : Fin numJ) :
    ((sr2hreDat e inv d).frame π).mid v j = (d.frame π').mid v (e j) := by
  apply Fin.ext
  simp only [Sr2lakDat.frame, sr2lakfFrame, sr2lnkfFrame, sr2lakfAddr, Sr2lnkfAddr.midN,
    sr2hreDat, sr2lakfAbu]
  have h3 : ∀ s g, sr2lakfAbuC d.loc (sr2hrePts e d.pts) π v j s g =
      sr2lakfAbuC d.loc d.pts π' v (e j) s g := fun s g =>
    funext (sr2h2qccfb_abuC e d.pts d.loc π π' hπ v j s g)
  simp only [h3]
  rfl

/-- The concrete bridge: `F = sr2h2qccF M A φ` against the affine frame `F'` at `j' % nSub`. -/
theorem sr2h2qccfb_F (M : ℕ) {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools)
    (φ : Sr2h2qcDig M A) :
    (sr2h2qccF M A φ).ent = (sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
      (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).ent ∧
    (sr2h2qccF M A φ).t = (sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
      (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).t ∧
    (sr2h2qccF M A φ).Φ = (sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
      (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).Φ ∧
    (sr2h2qccF M A φ).nOut = (sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
      (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).nOut ∧
    (sr2h2qccF M A φ).nBin = (sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
      (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).nBin ∧
    (sr2h2qccF M A φ).nRow = (sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
      (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).nRow ∧
    (sr2h2qccF M A φ).nMid = (sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
      (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).nMid ∧
    (sr2h2qccF M A φ).nCls = (sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
      (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).nCls ∧
    (∀ P, ((sr2h2qccF M A φ).bin P).val = ((sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n))
      E.x.n (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).bin P).val) ∧
    (∀ P, ((sr2h2qccF M A φ).row P).val = ((sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n))
      E.x.n (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).row P).val) ∧
    (∀ P, ((sr2h2qccF M A φ).cls P).val = ((sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n))
      E.x.n (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).cls P).val) ∧
    (∀ v j, ((sr2h2qccF M A φ).mid v j).val = ((sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n))
      E.x.n (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).mid v
      (sr2hreE (sr2hpySL_pos E.x.n) A.sub A.srk j)).val) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun v j => ?_⟩
  exact congrArg Fin.val (sr2h2qccfb_mid (sr2hreE (sr2hpySL_pos E.x.n) A.sub A.srk)
    (sr2hreInv (sr2hpySL_pos E.x.n) A.sub A.srk ⟨0, A.hn⟩)
    (sr2lagDat (sr2hrdLay M E.x.n) M (sr2hreP (SL := sr2hpySL E.x.n)) ⟨0, A.hn⟩
      (sr2hreE (sr2hpySL_pos E.x.n) A.sub A.srk ⟨0, A.hn⟩) φ)
    A.sub (sr2hreP (SL := sr2hpySL E.x.n)) (fun j => sr2hre_P_E _ _ _ j) v j)

/-- **The frame rebuild.** The frame `F'` stored in `[O, END)` (stable region fact `hLoc`), the
memory `μ` agreeing with it there, a copy of the header `[O, O + 12)` at `Hd` with word `0` set to `0`
and word `7` to `NM`, and the table `NM[v·numJ + j] = F'.mid v (e j)`. Then `F` is at `Hd`, menu `[F.ent]`. -/
theorem sr2h2qccfb_frameAt {numR numJ numJ' nP : ℕ} {F : Sr2lcFrame numR numJ nP}
    {F' : Sr2lcFrame numR numJ' nP} (e : Fin numJ → Fin numJ')
    (hent : F.ent = F'.ent) (ht : F.t = F'.t) (hΦ : F.Φ = F'.Φ) (hOut : F.nOut = F'.nOut)
    (hBin : F.nBin = F'.nBin) (hRow : F.nRow = F'.nRow) (hMid : F.nMid = F'.nMid)
    (hCls : F.nCls = F'.nCls)
    (hb : ∀ P, (F.bin P).val = (F'.bin P).val) (hr : ∀ P, (F.row P).val = (F'.row P).val)
    (hc : ∀ P, (F.cls P).val = (F'.cls P).val)
    (hm : ∀ v j, (F.mid v j).val = (F'.mid v (e j)).val)
    {menu : List (List IncFactor × ℕ)} {μ μ' : ℕ → ℤ} {O END Hd NM : ℕ}
    (hLoc : Sr2lcFrameLoc μ' O END menu F') (hag : ∀ a, O ≤ a → a < END → μ a = μ' a)
    (hh : ∀ k, k < 12 → k ≠ 0 → k ≠ 7 → μ (Hd + k) = μ (O + k))
    (h0 : μ Hd = 0) (h7 : μ (Hd + 7) = (NM : ℤ))
    (hM : ∀ (v : Fin numR) (j : Fin numJ), μ (NM + v.val * numJ + j.val) =
      ((F'.mid v (e j)).val : ℤ)) :
    Sr2lcFrameAt μ Hd [F.ent] F := by
  obtain ⟨ie, BIN, ROW, MID, PHI, PCL, -, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
    hpcl, hbin, hrow, -, hphi⟩ := hLoc μ hag
  refine ⟨0, BIN, ROW, NM, PHI, PCL, rfl, by simpa using h0, ?_, ?_, ?_, ?_, ?_, ?_, h7, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show Hd + 1 = Hd + 1 from rfl, hh 1 (by omega) (by omega) (by omega), g1, ht]
  · rw [hh 2 (by omega) (by omega) (by omega), g2, hBin]
  · rw [hh 3 (by omega) (by omega) (by omega), g3, hRow]
  · rw [hh 4 (by omega) (by omega) (by omega), g4, hMid]
  · rw [hh 5 (by omega) (by omega) (by omega), g5]
  · rw [hh 6 (by omega) (by omega) (by omega), g6]
  · rw [hh 8 (by omega) (by omega) (by omega), g8]
  · rw [hh 9 (by omega) (by omega) (by omega), g9, hCls]
  · rw [hh 10 (by omega) (by omega) (by omega), g10]
  · rw [hh 11 (by omega) (by omega) (by omega), g11, hOut]
  · intro v a; rw [hpcl v a, hc]
  · intro v a; rw [hbin v a, hb]
  · intro v a; rw [hrow v a, hr]
  · intro v j; rw [show NM + v.val * numJ + j.val = NM + v.val * numJ + j.val from rfl, hM v j, hm]
  · rw [hΦ]; exact hphi

/-- **The `MID` table of a stored frame lies in the frame region.** -/
theorem sr2h2qccfb_mid_loc {numR numJ nP : ℕ} {F : Sr2lcFrame numR numJ nP}
    {menu : List (List IncFactor × ℕ)} {μ : ℕ → ℤ} {O END : ℕ}
    (hLoc : Sr2lcFrameLoc μ O END menu F) (hR : 0 < numR) (hJ : 0 < numJ) :
    ∃ MP : ℕ, μ (O + 7) = (MP : ℤ) ∧ O ≤ MP ∧ MP + numR * numJ ≤ END ∧
      ∀ μ'' : ℕ → ℤ, (∀ a, O ≤ a → a < END → μ'' a = μ a) →
        ∀ (v : Fin numR) (j : Fin numJ), μ'' (MP + v.val * numJ + j.val) = ((F.mid v j).val : ℤ) := by
  have hL : Sr2h2qcLoc (fun μ'' => Sr2lcFrameAt μ'' O menu F) μ O END := hLoc
  obtain ⟨ie0, BIN0, ROW0, MP, PHI0, PCL0, -, g0, g1, g2, g3, g4, g5, g6, g7, -⟩ :=
    hLoc μ (fun _ _ _ => rfl)
  have mO : O ≤ O ∧ O < END := sr2h2qdl_mem (a := O) hL fun μ'' _ h => by
    obtain ⟨ie', BIN', ROW', MID', PHI', PCL', hm', g0', -⟩ := h
    rw [g0']; positivity
  have m7 : O ≤ O + 7 ∧ O + 7 < END := sr2h2qdl_mem (a := O + 7) hL fun μ'' _ h => by
    obtain ⟨ie', BIN', ROW', MP', PHI', PCL', hm', g0', g1', g2', g3', g4', g5', g6', g7', -⟩ := h
    rw [g7']; positivity
  have hT : ∀ μ'' : ℕ → ℤ, (∀ a, O ≤ a → a < END → μ'' a = μ a) →
      ∀ (v : Fin numR) (j : Fin numJ), μ'' (MP + v.val * numJ + j.val) = ((F.mid v j).val : ℤ) := by
    intro μ'' hag v j
    obtain ⟨ie', BIN', ROW', MP', PHI', PCL', hm', g0', g1', g2', g3', g4', g5', g6', g7', g8', g9', g10', g11', hpcl', hbin', hrow', hm, -⟩ :=
      hL μ'' hag
    have e7 : (MP' : ℤ) = MP := by rw [← g7', ← g7, hag _ m7.1 m7.2]
    have e7' : MP' = MP := by exact_mod_cast e7
    subst e7'
    exact hm v j
  have hlast : (numR - 1) * numJ + (numJ - 1) + 1 = numR * numJ := by
    obtain ⟨k, rfl⟩ : ∃ k, numR = k + 1 := ⟨numR - 1, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, numJ = l + 1 := ⟨numJ - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have mB0 := sr2h2qdl_mem (a := MP + 0 * numJ + 0) hL fun μ'' hag _ => by
    rw [hT μ'' hag ⟨0, hR⟩ ⟨0, hJ⟩]; positivity
  have mB1 := sr2h2qdl_mem (a := MP + (numR - 1) * numJ + (numJ - 1)) hL fun μ'' hag _ => by
    rw [hT μ'' hag ⟨numR - 1, by omega⟩ ⟨numJ - 1, by omega⟩]; positivity
  simp only [Nat.zero_mul, Nat.add_zero] at mB0
  exact ⟨MP, g7, mB0.1, by omega, hT⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C1, the root frame: the body (`ModSr2Hub2PlanQCoreCFrBd`)

Prefix `sr2h2qccf`. Body `sr2h2qccfBody M x` (args `[TC, nPools, POOL_IN, BASE, RA, RB]`):

```
n := M[TC+7]; nSub := M[BASE+5]; SUB := M[BASE+6]; SRK := M[BASE+7]; FR := M[RA]
SL := 2^(log₂ n·799647887/2500000000); J := SL·nSub; OUT := RB + 21
POOL := OUT + 18 + Cm + 3·n·nSub + n·J; LAY := POOL + J
POOL[j'] := j' % nSub (fill, PB = LAY)
SC := lay(n, nSub, LAY)            -- the layout writer returns the end of the record
t := max 1 (M[LAY] / Kc)
END := top(n, nSub, J, POOL, FR, LAY, t, OUT, SC)
MP := M[OUT + 7]; H := SC + n²; H[0..5] := n, nSub, SUB, SRK, MP, J
MID[SC + i] := MP[(i/n)·J + SRK[i%n]·nSub + SUB[i%n]]   (fill, PB = H + 6)
copy(OUT, RB + 9, 12); M[RB+9] := 0; M[RB+16] := SC; copy(END, RB + 3, 6); return H + 6
```
Locals `0..5` args, `6 n, 7 nSub, 8 SUB, 9 SRK, 10 FR, 11 L/SL, 12 J, 13 OUT, 14 POOL, 15 LAY,
16 SC, 17 nB, 18 q/t, 19 END, 20 MP, 21 H, 22 PB, 23 junk`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Procedure indices of the body. -/
structure Sr2h2qccfIx where
  iLog : ℕ
  iDiv : ℕ
  iPow : ℕ
  iCp : ℕ
  iPF : ℕ
  iMF : ℕ
  iLay : ℕ
  iTop : ℕ
  iMax : ℕ

/-- `max 1 q`. -/
def sr2h2qccfMaxBody : Stmt := .ite (v 0 <' k 1) (.set 0 (k 1)) .skip

theorem sr2h2qccf_max_meets {lim : Limits} {P : Program} {p d q : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some sr2h2qccfMaxBody) (hq : (q : ℤ) ≤ lim.word) (hw : (1 : ℤ) ≤ lim.word) :
    Meets lim P p d [(q : ℤ)] μ 10 (fun r μ' => μ' = μ ∧ r = ((max 1 q : ℕ) : ℤ)) := by
  refine Meets.of_body hp ?_
  unfold sr2h2qccfMaxBody
  light_if h1 h2 : ((q : ℤ) < 1)
  · light_set 1
    refine ⟨rfl, ?_⟩
    simp only [frame, setLocal]
    have : q = 0 := by omega
    subst this; simp
  · light_skip
    refine ⟨rfl, ?_⟩
    simp only [frame]
    have : 1 ≤ q := by omega
    simp [Nat.max_eq_right this]

/-- The body. -/
noncomputable def sr2h2qccfBody (M : ℕ) (x : Sr2h2qccfIx) : Stmt :=
  .set 6 (.load (v 0 +' k 7)) ;; .set 7 (.load (v 3 +' k 5)) ;; .set 8 (.load (v 3 +' k 6)) ;;
  .set 9 (.load (v 3 +' k 7)) ;; .set 10 (.load (v 4)) ;;
  .call x.iLog [v 6] 11 ;; .call x.iDiv [v 11 *' k 799647887, k 2500000000] 11 ;;
  .call x.iPow [v 11] 11 ;;
  .set 12 (v 11 *' v 7) ;;
  .set 13 (v 5 +' k 21) ;;
  .set 14 (v 13 +' k (18 + sr2h2qccfkCm M) +' k 3 *' (v 6 *' v 7) +' v 6 *' v 12) ;;
  .set 15 (v 14 +' v 12) ;;
  .call x.iPF [v 12, v 14, v 15, v 3 +' k 5] 23 ;;
  .call x.iLay [v 6, v 7, v 15] 16 ;;
  .set 17 (.load (v 15)) ;;
  .call x.iDiv [v 17, k (sr2hplKc M)] 18 ;;
  .call x.iMax [v 18] 18 ;;
  .call x.iTop [v 6, v 7, v 12, v 14, v 10, v 15, v 18, v 13, v 16] 19 ;;
  .set 20 (.load (v 13 +' k 7)) ;;
  .set 21 (v 16 +' v 6 *' v 6) ;;
  .store (v 21) (v 6) ;; .store (v 21 +' k 1) (v 7) ;; .store (v 21 +' k 2) (v 8) ;;
  .store (v 21 +' k 3) (v 9) ;; .store (v 21 +' k 4) (v 20) ;; .store (v 21 +' k 5) (v 12) ;;
  .set 22 (v 21 +' k 6) ;;
  .call x.iMF [v 6 *' v 6, v 16, v 22, v 21] 23 ;;
  .call x.iCp [v 13, v 5 +' k 9, k 12] 23 ;;
  .store (v 5 +' k 9) (k 0) ;; .store (v 5 +' k 16) (v 16) ;;
  .call x.iCp [v 19, v 5 +' k 3, k 6] 23 ;;
  .set 0 (v 22)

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
# Stage C1, the root frame: the post (`ModSr2Hub2PlanQCoreCFrBp`)

Prefix `sr2h2qccf`. `sr2h2qccf_post_loc`: the final memory `μf` of the body satisfies the stable
frame fact `Sr2h2qcLoc (Sr2h2qccFrAt F (RB + 3)) μf (RB + 3) R1`, from cell-wise facts: the frame `F'`
written by the top call at `OUT = RB + 21` is untouched on `[OUT, END)`, its header is copied to
`RB + 9` (words `0` and `7` replaced), the new `MID` is at `NM`, the dimensions are at `RB + 3 …`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qccf_post_loc {numR numJ numJ' nP : ℕ} {F : Sr2lcFrame numR numJ nP}
    {F' : Sr2lcFrame numR numJ' nP} (e : Fin numJ → Fin numJ')
    (hent : F.ent = F'.ent) (ht : F.t = F'.t) (hΦ : F.Φ = F'.Φ) (hOut : F.nOut = F'.nOut)
    (hBin : F.nBin = F'.nBin) (hRow : F.nRow = F'.nRow) (hMid : F.nMid = F'.nMid)
    (hCls : F.nCls = F'.nCls)
    (hb : ∀ P, (F.bin P).val = (F'.bin P).val) (hr : ∀ P, (F.row P).val = (F'.row P).val)
    (hc : ∀ P, (F.cls P).val = (F'.cls P).val)
    (hm : ∀ v j, (F.mid v j).val = (F'.mid v (e j)).val)
    {menu : List (List IncFactor × ℕ)} {μf μ8 : ℕ → ℤ} {RB OUT END NM R1 : ℕ}
    (hloc : Sr2lcFrameLoc μ8 OUT END menu F') (hOUT : OUT = RB + 21)
    (hagr : ∀ a, OUT ≤ a → a < END → μf a = μ8 a)
    (hhd : ∀ k, 0 < k → k < 12 → k ≠ 7 → μf (RB + 9 + k) = μ8 (OUT + k))
    (h0 : μf (RB + 9) = 0) (h7 : μf (RB + 9 + 7) = (NM : ℤ))
    (hM : ∀ (v : Fin numR) (j : Fin numJ), μf (NM + v.val * numJ + j.val) =
      ((F'.mid v (e j)).val : ℤ))
    (hdim : ∀ k < 6, μf (RB + 3 + k) = (sr2lakrfhX k F.dims : ℤ))
    (a1 : OUT + 12 ≤ R1) (a2 : END ≤ R1) (a3 : NM + numR * numJ ≤ R1) (a4 : RB + 3 ≤ OUT) (a5 : OUT + 12 ≤ END) (a6 : RB + 3 ≤ NM) :
    Sr2h2qcLoc (Sr2h2qccFrAt F (RB + 3)) μf (RB + 3) R1 := by
  intro μ'' hag
  have hag' : ∀ a, OUT ≤ a → a < END → μ'' a = μ8 a := fun a h1 h2 => by
    rw [hag a (by omega) (by omega), hagr a h1 h2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hag _ le_rfl (by omega)]; exact hdim 0 (by norm_num)
  · rw [hag _ (by omega) (by omega)]; exact hdim 1 (by norm_num)
  · rw [hag _ (by omega) (by omega)]; exact hdim 2 (by norm_num)
  · rw [hag _ (by omega) (by omega)]; exact hdim 3 (by norm_num)
  · rw [hag _ (by omega) (by omega)]; exact hdim 4 (by norm_num)
  · rw [hag _ (by omega) (by omega)]; exact hdim 5 (by norm_num)
  · refine sr2h2qccfb_frameAt (Hd := RB + 3 + 6) (NM := NM) (O := OUT) (END := END) e hent ht hΦ hOut
      hBin hRow hMid hCls hb hr hc hm hloc hag' ?_ ?_ ?_ ?_
    · intro k hk hk0 hk7
      rw [show RB + 3 + 6 + k = RB + 9 + k by omega, hag _ (by omega) (by omega),
        hhd k (by omega) hk hk7, ← hagr (OUT + k) (by omega) (by omega),
        ← hag (OUT + k) (by omega) (by omega)]
    · rw [show RB + 3 + 6 = RB + 9 by omega, hag _ (by omega) (by omega), h0]
    · rw [show RB + 3 + 6 + 7 = RB + 9 + 7 by omega, hag _ (by omega) (by omega), h7]
    · intro v j
      have := sr2lkrfw_idx v j
      rw [hag _ (by omega) (by omega), hM v j]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C1, the root frame: the body run (`ModSr2Hub2PlanQCoreCFrBm`)

Prefix `sr2h2qccf`. `sr2h2qccf_body_meets`: the body `sr2h2qccfBody` meets the stage-C1 contract
(`Sr2h2qcRet` and the frame region), from the call facts of the layout writer and the top call.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The body time (without the layout and top calls `TL`, `TT`). -/
def sr2h2qccfBodyT (n nSub Kc nB TL TT : ℕ) : ℕ :=
  srLog2Steps n + srDivNatSteps (Nat.log2 n * 799647887) 2500000000 +
    (30 * (Nat.log2 n * 799647887 / 2500000000) + 30) +
    sr2lakrfxT (2 ^ (Nat.log2 n * 799647887 / 2500000000) * nSub)
      (sr2h2qccfMET (2 ^ (Nat.log2 n * 799647887 / 2500000000) * nSub) nSub) + TL +
    srDivNatSteps nB Kc + 10 + TT + sr2lakrfxT (n * n) (sr2h2qccfMET (n * n) n) +
    sr2crCopySteps 12 + sr2crCopySteps 6 + 3000

/-- The memory after the six header stores. -/
def sr2h2qccfHdr (μ : ℕ → ℤ) (H n nS SB RK MP J : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update μ H n) (H + 1) nS) (H + 2) SB) (H + 3) RK) (H + 4) MP) (H + 5) J

theorem sr2h2qccfHdr_hdr (μ : ℕ → ℤ) (H n nS SB RK MP J : ℕ) :
    sr2h2qccfHdr μ H n nS SB RK MP J H = n ∧ sr2h2qccfHdr μ H n nS SB RK MP J (H + 1) = nS ∧
    sr2h2qccfHdr μ H n nS SB RK MP J (H + 2) = SB ∧ sr2h2qccfHdr μ H n nS SB RK MP J (H + 3) = RK ∧
    sr2h2qccfHdr μ H n nS SB RK MP J (H + 4) = MP ∧ sr2h2qccfHdr μ H n nS SB RK MP J (H + 5) = J ∧
    ∀ a, (a < H ∨ H + 6 ≤ a) → sr2h2qccfHdr μ H n nS SB RK MP J a = μ a := by
  unfold sr2h2qccfHdr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩ <;> simp [Function.update_apply] <;> try omega

/-- The final memory of the body (after the header copy, the two stores, and the dims copy). -/
def sr2h2qccfFin (μ9 : ℕ → ℤ) (RB OUT SC END : ℕ) : ℕ → ℤ :=
  wrote (Function.update (Function.update (wrote μ9 (RB + 9) (fun t => μ9 (OUT + t)) 12) (RB + 9) 0)
    (RB + 16) (SC : ℤ)) (RB + 3)
    (fun t => Function.update (Function.update (wrote μ9 (RB + 9) (fun t => μ9 (OUT + t)) 12)
      (RB + 9) 0) (RB + 16) (SC : ℤ) (END + t)) 6

theorem sr2h2qccfFin_cells (μ9 : ℕ → ℤ) (RB OUT SC END : ℕ) (hOUT : OUT = RB + 21)
    (hE : OUT ≤ END) :
    (∀ a, RB + 21 ≤ a → sr2h2qccfFin μ9 RB OUT SC END a = μ9 a) ∧
    (∀ a, a < RB + 3 → sr2h2qccfFin μ9 RB OUT SC END a = μ9 a) ∧
    (∀ k, 0 < k → k < 12 → k ≠ 7 → sr2h2qccfFin μ9 RB OUT SC END (RB + 9 + k) = μ9 (OUT + k)) ∧
    sr2h2qccfFin μ9 RB OUT SC END (RB + 9) = 0 ∧
    sr2h2qccfFin μ9 RB OUT SC END (RB + 9 + 7) = (SC : ℤ) ∧
    (∀ k, k < 6 → sr2h2qccfFin μ9 RB OUT SC END (RB + 3 + k) = μ9 (END + k)) := by
  subst hOUT
  unfold sr2h2qccfFin wrote
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun k h1 h2 h3 => ?_, ?_, ?_, fun k hk => ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | (congr 1; omega) | rfl
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | (congr 1; omega) | rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The body run.** -/
theorem sr2h2qccf_body_meets {M : ℕ} (hM : 10 ^ 98 ≤ M) {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools)
    (φ : Sr2h2qcDig M A) {lim : Limits} {P : Program} {p d : ℕ} {x : Sr2h2qccfIx}
    (hp : P[p]? = some (sr2h2qccfBody M x))
    (hlog : P[x.iLog]? = some srLog2Body) (hdiv : P[x.iDiv]? = some srDivNatBody)
    (hpow : P[x.iPow]? = some paPow2Body) (hcp : P[x.iCp]? = some sr2crCopyBody)
    (hmax : P[x.iMax]? = some sr2h2qccfMaxBody) {iEP iEM : ℕ}
    (hPF : P[x.iPF]? = some (sr2lakrfxBody iEP))
    (hEP : P[iEP]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2h2qccfPE))
    (hMF : P[x.iMF]? = some (sr2lakrfxBody iEM))
    (hEM : P[iEM]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2h2qccfME))
    {TC POOL_IN BASE RA RB : ℕ} {μ : ℕ → ℤ} {SUB SRK FR : ℕ}
    (h7 : μ (TC + 7) = (E.x.n : ℤ)) (h8 : μ (BASE + 5) = (A.nSub : ℤ))
    (h9 : μ (BASE + 6) = (SUB : ℤ)) (h9' : μ (BASE + 7) = (SRK : ℤ)) (h10 : μ RA = (FR : ℤ))
    (hsub : ∀ j : Fin E.x.n, μ (SUB + j.val) = ((A.sub j).val : ℤ))
    (hsrk : ∀ j : Fin E.x.n, μ (SRK + j.val) = (A.srk j : ℤ))
    (hrk : ∀ j : Fin E.x.n, A.srk j < sr2hpySL E.x.n)
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hnd : (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd = sr2lagND (sr2hrdLay M E.x.n))
    (aTC : TC + 8 ≤ RB + 3) (aBA : BASE + 8 ≤ RB + 3) (aRA : RA < RB + 3)
    (aSU : SUB + E.x.n ≤ RB + 3) (aSR : SRK + E.x.n ≤ RB + 3)
    (aFR : FR + sr2lagND (sr2hrdLay M E.x.n) ≤ RB + 3)
    {OUT POOL LAY SC H PB LR : ℕ} (hOUT : OUT = RB + 21)
    (hPOOL : POOL = OUT + (18 + sr2h2qccfkCm M + 3 * (E.x.n * A.nSub) +
      E.x.n * (sr2hpySL E.x.n * A.nSub)))
    (hLAY : LAY = POOL + sr2hpySL E.x.n * A.nSub) (hSC : SC = LAY + LR)
    (hH : H = SC + E.x.n * E.x.n) (hPB : PB = H + 6)
    {TL TT : ℕ}
    (hLay : ∀ μ1 : ℕ → ℤ, Meets lim P x.iLay (d + 1) [(E.x.n : ℤ), (A.nSub : ℤ), (LAY : ℤ)] μ1 TL
      (fun r μ' => r = ((LAY + LR : ℕ) : ℤ) ∧ Seg μ' LAY (sr2lakqLay (sr2hrdLay M E.x.n)) ∧
        ∀ a < LAY, μ' a = μ1 a))
    (hTop : ∃ menu : List (List IncFactor × ℕ), ∀ μ4 : ℕ → ℤ,
      Sr2lcDigitsAt μ4 FR (sr2lcDigits φ) → Seg μ4 LAY (sr2lakqLay (sr2hrdLay M E.x.n)) →
      (∀ j : Fin (sr2hpySL E.x.n * A.nSub), μ4 (POOL + j.val) =
        ((sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub) j).val : ℤ)) →
      Meets lim P x.iTop (d + 1) [(E.x.n : ℤ), (A.nSub : ℤ), ((sr2hpySL E.x.n * A.nSub : ℕ) : ℤ),
        (POOL : ℤ), (FR : ℤ), (LAY : ℤ), ((sr2hrdLay M E.x.n).t : ℤ), (OUT : ℤ), (SC : ℤ)] μ4 TT
        (fun res μ' => sr2lakrftBPost M (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
          (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub)) menu OUT μ4 μ' res))
    {D1 D2 : ℕ} (hD1 : 5 + sr2lnkrexDep sr2h2qccfPE ≤ D1) (hD2 : 5 + sr2lnkrexDep sr2h2qccfME ≤ D2)
    (hsp1 : LAY + D1 ≤ lim.space) (hsp2 : PB + D2 ≤ lim.space)
    (hstd : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hW : ((2 * E.x.n + 2500000000 + 799647887 + 100 + sr2h2qccfkCm M + sr2hplKc M +
      (sr2hrdLay M E.x.n).nB + 16 * (E.x.n * E.x.n + E.x.n + 2) +
      16 * (sr2hpySL E.x.n * A.nSub + A.nSub + 2) + Nat.log2 E.x.n * 799647887 +
      2 ^ (Nat.log2 E.x.n * 799647887 / 2500000000) : ℕ) : ℤ) ≤ lim.word)
    (hmidV : (sr2h2qccF M A φ).nMid ≤ lim.space)
    {ext : ℕ} (hext : PB ≤ RB + 3 + ext) :
    Meets lim P p d [(TC : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ), (RA : ℤ), (RB : ℤ)] μ
      (sr2h2qccfBodyT E.x.n A.nSub (sr2hplKc M) (sr2hrdLay M E.x.n).nB TL TT)
      (fun r μ' => ∃ R1 : ℕ, Sr2h2qcRet (RB + 3) ext μ r μ' R1 ∧
        Sr2h2qcLoc (Sr2h2qccFrAt (sr2h2qccF M A φ) (RB + 3)) μ' (RB + 3) R1) := by
  obtain ⟨menu, hTopF⟩ := hTop
  have hn : 1 ≤ E.x.n := A.hn
  have hs : 0 < A.nSub := Nat.pos_of_ne_zero fun h => by
    have := (A.sub ⟨0, A.hn⟩).isLt; omega
  have hw0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  have hSLd : sr2hpySL E.x.n = 2 ^ (Nat.log2 E.x.n * 799647887 / 2500000000) := rfl
  have hSLp : 0 < sr2hpySL E.x.n := sr2hpySL_pos _
  have hWn : ∀ z : ℕ, z ≤ 2 * E.x.n + 2500000000 + 799647887 + 100 + sr2h2qccfkCm M +
      sr2hplKc M + (sr2hrdLay M E.x.n).nB + 16 * (E.x.n * E.x.n + E.x.n + 2) +
      16 * (sr2hpySL E.x.n * A.nSub + A.nSub + 2) + Nat.log2 E.x.n * 799647887 +
      2 ^ (Nat.log2 E.x.n * 799647887 / 2500000000) → (z : ℤ) ≤ lim.word :=
    fun z hz => le_trans (by exact_mod_cast hz) hW
  have h7' : μ ((TC : ℤ) + 7).toNat = (E.x.n : ℤ) := by
    rw [show ((TC : ℤ) + 7).toNat = TC + 7 by omega]; exact h7
  have h8' : μ ((BASE : ℤ) + 5).toNat = (A.nSub : ℤ) := by
    rw [show ((BASE : ℤ) + 5).toNat = BASE + 5 by omega]; exact h8
  have h9a : μ ((BASE : ℤ) + 6).toNat = (SUB : ℤ) := by
    rw [show ((BASE : ℤ) + 6).toNat = BASE + 6 by omega]; exact h9
  have h9b : μ ((BASE : ℤ) + 7).toNat = (SRK : ℤ) := by
    rw [show ((BASE : ℤ) + 7).toNat = BASE + 7 by omega]; exact h9'
  have h10' : μ (RA : ℤ).toNat = (FR : ℤ) := by rw [Int.toNat_natCast]; exact h10
  refine Meets.of_body hp ?_
  unfold sr2h2qccfBody sr2h2qccfBodyT
  light_set (E.x.n : ℤ) using h7'
  light_set (A.nSub : ℤ) using h8'
  light_set (SUB : ℤ) using h9a
  light_set (SRK : ℤ) using h9b
  light_set (FR : ℤ) using h10'
  light_call (srLog2_meets (μ := μ) hlog hn (hWn _ (by omega))) with r1 μ1 ⟨hμ1, rfl⟩
  subst μ1
  light_call (srDivNat_meets (μ := μ) (a := Nat.log2 E.x.n * 799647887) (b := 2500000000) hdiv
    (by norm_num) (hWn _ (by omega))) with r2 μ2 ⟨hμ2, rfl⟩
  subst μ2
  light_call (paPow2_meets hpow μ (e := Nat.log2 E.x.n * 799647887 / 2500000000)
    (hWn _ (by omega))) with r3 μ3 ⟨rfl, hμ3⟩
  subst μ3
  obtain ⟨A1, hA1⟩ : ∃ a, E.x.n * A.nSub = a := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ a, E.x.n * (sr2hpySL E.x.n * A.nSub) = a := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ a, E.x.n * E.x.n = a := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, sr2hpySL E.x.n * A.nSub = J := ⟨_, rfl⟩
  have zJ : ((2 ^ (Nat.log2 E.x.n * 799647887 / 2500000000) : ℕ) : ℤ) * (A.nSub : ℤ) = (J : ℤ) := by
    rw [← hJ, hSLd]; push_cast; ring
  have zOUT : (RB : ℤ) + 21 = (OUT : ℤ) := by rw [hOUT]; push_cast; ring
  have zA1 : (E.x.n : ℤ) * (A.nSub : ℤ) = (A1 : ℤ) := by rw [← hA1]; push_cast; ring
  have zA2 : (E.x.n : ℤ) * (J : ℤ) = (A2 : ℤ) := by rw [← hA2, ← hJ]; push_cast; ring
  have zA3 : (E.x.n : ℤ) * (E.x.n : ℤ) = (A3 : ℤ) := by rw [← hA3]; push_cast; ring
  rw [hA2, hA1] at hPOOL
  rw [hJ] at hLAY
  have zPOOL : (OUT : ℤ) + ((18 + sr2h2qccfkCm M : ℕ) : ℤ) + 3 * (A1 : ℤ) + (A2 : ℤ) = (POOL : ℤ) := by
    rw [hPOOL]; push_cast; ring
  have zLAY : (POOL : ℤ) + (J : ℤ) = (LAY : ℤ) := by rw [hLAY]; push_cast; ring
  have zJ' : (2 : ℤ) ^ (Nat.log2 E.x.n * 799647887 / 2500000000) * (A.nSub : ℤ) = (J : ℤ) := by
    rw [← zJ]; push_cast; ring
  have hJw : (J : ℤ) ≤ lim.word := by
    have : J ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hstd
  light_set (J : ℤ) using zJ, zJ'
  light_set (OUT : ℤ) using zOUT
  light_set (POOL : ℤ) using zA1, zA2, zPOOL
  light_set (LAY : ℤ) using zLAY
  have hB5 : (BASE : ℤ) + 5 = ((BASE + 5 : ℕ) : ℤ) := by push_cast; ring
  have hBw : ((BASE + 5 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show BASE + 5 ≤ lim.space by omega)) hstd
  have hpool := sr2h2qccf_pool_meets (p := x.iPF) (iE := iEP) (iDiv := x.iDiv) (iPow := x.iPow)
    (iLog := x.iLog) (d := d + 1) (D := D1) hPF hEP hdiv hpow hlog (μ := μ) (nS := A.nSub) (J := J)
    (POOL := POOL) (PB := LAY) (CTX := BASE + 5) h8 hs (by omega) (by omega) (Or.inl (by omega))
    hD1 hsp1 hstd hBw (by omega) (hWn _ (by omega)) (hWn _ (by omega))
  have hT1 : sr2lakrfxT J (sr2h2qccfMET J A.nSub) =
      sr2lakrfxT (2 ^ (Nat.log2 E.x.n * 799647887 / 2500000000) * A.nSub)
        (sr2h2qccfMET (2 ^ (Nat.log2 E.x.n * 799647887 / 2500000000) * A.nSub) A.nSub) := by
    rw [← hJ, hSLd]
  have hpool' := hpool.mono_time hT1.le
  push_cast at hpool'
  light_call hpool' with r4 μ4 ⟨hpl4, hk4⟩
  light_call (hLay μ4) with r5 μ5 ⟨hr5, hseg5, hk5⟩
  have hSC' : r5 = (SC : ℤ) := by rw [hr5, hSC]
  subst hSC'
  have hsg := sr2h2qd_seg_nB hseg5
  have hnB5 : μ5 (LAY : ℤ).toNat = ((sr2hrdLay M E.x.n).nB : ℤ) := by
    rw [Int.toNat_natCast]; exact hsg.1
  light_set ((sr2hrdLay M E.x.n).nB : ℤ) using hnB5
  light_call (srDivNat_meets (μ := μ5) (a := (sr2hrdLay M E.x.n).nB) (b := sr2hplKc M) hdiv
    (sr2hpl_Kc_pos M) (hWn _ (by omega))) with r6 μ6 ⟨hμ6, rfl⟩
  subst μ6
  light_call (sr2h2qccf_max_meets (μ := μ5) (q := (sr2hrdLay M E.x.n).nB / sr2hplKc M) hmax
    (hWn _ (by have := Nat.div_le_self (sr2hrdLay M E.x.n).nB (sr2hplKc M); omega))
    (by have := hWn 1 (by omega); simpa using this)) with r7 μ7 ⟨hμ7, rfl⟩
  subst μ7
  have hag5 : ∀ a < POOL, μ5 a = μ a := fun a ha => by
    rw [hk5 a (by omega), hk4 a (by omega) (Or.inl ha)]
  have hdig5 : Sr2lcDigitsAt μ5 FR (sr2lcDigits φ) := fun s' hs' => by
    have hl : (sr2lcDigits φ).length = sr2lagND (sr2hrdLay M E.x.n) := by
      rw [← hnd]; simp [sr2lcDigits]
    rw [hag5 _ (by omega)]; exact hdig s' hs'
  have hpool5 : ∀ j : Fin (sr2hpySL E.x.n * A.nSub), μ5 (POOL + j.val) =
      ((sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub) j).val : ℤ) := fun j => by
    have hj := j.isLt
    rw [hk5 _ (by omega), hpl4 j.val (by omega)]
    rfl
  have hJz : ((sr2hpySL E.x.n * A.nSub : ℕ) : ℤ) = (J : ℤ) := by rw [hJ]
  have htz : ((max 1 ((sr2hrdLay M E.x.n).nB / sr2hplKc M) : ℕ) : ℤ) =
      ((sr2hrdLay M E.x.n).t : ℤ) := rfl
  light_call (hTopF μ5 hdig5 hseg5 hpool5) using hJz, htz with r8 μ8 ⟨hr8, hloc8, hdim8, hk8⟩
  have hΦl := sr2h2qccfk_phi hM (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
    (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))
  have hJpos : 0 < sr2hpySL E.x.n * A.nSub := Nat.mul_pos hSLp hs
  have hlow : ∀ a < OUT, μ8 a = μ a := fun a ha => by rw [hk8 a ha, hag5 a (by omega)]
  obtain ⟨END, hEND⟩ : ∃ END, END = sr2lkrfwEnd OUT E.x.n (sr2hpySL E.x.n * A.nSub) A.nSub
      (sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
        (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).Φ.length := ⟨_, rfl⟩
  rw [← hEND] at hr8 hloc8 hdim8
  subst hr8
  have hEND6 : END + 6 ≤ POOL := by
    rw [hEND]; unfold sr2lkrfwEnd; rw [hA1, hA2]
    generalize hLg : (sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
        (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).Φ.length = L
    have hL : L ≤ sr2h2qccfkCm M := by rw [← hLg]; exact hΦl
    omega
  have hPSC : POOL ≤ SC := by omega
  obtain ⟨MP, hMP7, hMPle, hMPend, hMPtab⟩ := sr2h2qccfb_mid_loc hloc8 (by omega) hJpos
  have hMP' : μ8 ((OUT : ℤ) + 7).toNat = (MP : ℤ) := by
    rw [show ((OUT : ℤ) + 7).toNat = OUT + 7 by omega]; exact hMP7
  light_set (MP : ℤ) using hMP'
  have zH : (SC : ℤ) + (E.x.n : ℤ) * (E.x.n : ℤ) = (H : ℤ) := by rw [hH]; push_cast; ring
  have hHw : (H : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show H ≤ lim.space by omega)) hstd
  light_set (H : ℤ) using zH
  light_store H (E.x.n : ℤ)
  light_store (H + 1) (A.nSub : ℤ)
  light_store (H + 2) (SUB : ℤ)
  light_store (H + 3) (SRK : ℤ)
  light_store (H + 4) (MP : ℤ)
  light_store (H + 5) (J : ℤ)
  have zPB : (H : ℤ) + 6 = (PB : ℤ) := by rw [hPB]; push_cast; ring
  light_set (PB : ℤ) using zPB
  obtain ⟨hν0, hν1, hν2, hν3, hν4, hν5, hνr⟩ :=
    sr2h2qccfHdr_hdr μ8 H E.x.n A.nSub SUB SRK MP J
  have hHSC : H = SC + E.x.n * E.x.n := hH
  have hnn : E.x.n * E.x.n = A3 := hA3
  have hMPtab8 := hMPtab μ8 (fun _ _ _ => rfl)
  have hν : ∀ a, a < H → sr2h2qccfHdr μ8 H E.x.n A.nSub SUB SRK MP J a = μ8 a :=
    fun a ha => hνr a (Or.inl ha)
  have hn2 : ∀ z : ℕ, z ≤ 16 * (E.x.n * E.x.n + E.x.n + 2) → (z : ℤ) ≤ lim.word :=
    fun z hz => hWn z (by omega)
  let sbF : ℕ → ℕ := fun j => if h : j < E.x.n then (A.sub ⟨j, h⟩).val else 0
  let rkF : ℕ → ℕ := fun j => if h : j < E.x.n then A.srk ⟨j, h⟩ else 0
  let mpF : ℕ → ℕ := fun a => (μ8 (MP + a)).toNat
  have hSB : ∀ j < E.x.n, sr2h2qccfHdr μ8 H E.x.n A.nSub SUB SRK MP J (SUB + j) = (sbF j : ℕ) := by
    intro j hj
    rw [hν _ (by omega), hlow _ (by omega)]
    simp only [sbF, dif_pos hj]; exact hsub ⟨j, hj⟩
  have hRK : ∀ j < E.x.n, sr2h2qccfHdr μ8 H E.x.n A.nSub SUB SRK MP J (SRK + j) = (rkF j : ℕ) := by
    intro j hj
    rw [hν _ (by omega), hlow _ (by omega)]
    simp only [rkF, dif_pos hj]; exact hsrk ⟨j, hj⟩
  have hMPboth : ∀ a < E.x.n * J, μ8 (MP + a) = ((mpF a : ℕ) : ℤ) ∧
      mpF a < (sr2h2qccF M A φ).nMid := by
    intro a ha
    rw [← hJ] at ha
    have hq : a / (sr2hpySL E.x.n * A.nSub) < E.x.n :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ha)
    have hr : a % (sr2hpySL E.x.n * A.nSub) < sr2hpySL E.x.n * A.nSub := Nat.mod_lt _ hJpos
    have h1 := hMPtab8 ⟨a / (sr2hpySL E.x.n * A.nSub), hq⟩ ⟨a % (sr2hpySL E.x.n * A.nSub), hr⟩
    simp only [Nat.add_assoc, Nat.div_add_mod'] at h1
    have hlt := (sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
        (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).mid
      ⟨a / (sr2hpySL E.x.n * A.nSub), hq⟩ ⟨a % (sr2hpySL E.x.n * A.nSub), hr⟩ |>.isLt
    have hnm := (sr2h2qccfb_F M A φ).2.2.2.2.2.2.1
    refine ⟨?_, ?_⟩
    · show μ8 (MP + a) = ((μ8 (MP + a)).toNat : ℤ)
      rw [h1, Int.toNat_natCast]
    · show (μ8 (MP + a)).toNat < _
      rw [h1, Int.toNat_natCast, hnm]; exact hlt
  have hMPv : ∀ a < E.x.n * J, μ8 (MP + a) = ((mpF a : ℕ) : ℤ) := fun a ha => (hMPboth a ha).1
  have hnJ : E.x.n * J = A2 := by rw [← hJ]; exact hA2
  rw [hA2] at hMPend
  have hSCle : SC + A3 ≤ lim.space := by omega
  have hbd : ∀ j < E.x.n, rkF j * A.nSub + sbF j < J := by
    intro j hj
    simp only [rkF, sbF, dif_pos hj]
    have h1 := hrk ⟨j, hj⟩
    have h2 := (A.sub ⟨j, hj⟩).isLt
    rw [← hJ]
    calc _ < A.srk ⟨j, hj⟩ * A.nSub + A.nSub := by omega
      _ = (A.srk ⟨j, hj⟩ + 1) * A.nSub := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  have hdis : ∀ a, (H ≤ a ∧ a < H + 6) ∨ (SUB ≤ a ∧ a < SUB + E.x.n) ∨ (SRK ≤ a ∧ a < SRK + E.x.n) ∨
      (MP ≤ a ∧ a < MP + E.x.n * J) → a < SC ∨ SC + E.x.n * E.x.n ≤ a := by
    rw [hnJ, hnn]; intro a ha; omega
  have hv : E.x.n ≤ lim.space ∧ A.nSub ≤ lim.space ∧ SUB ≤ lim.space ∧ SRK ≤ lim.space ∧
      MP ≤ lim.space ∧ J ≤ lim.space ∧ E.x.n * J ≤ lim.space ∧
      (∀ j < E.x.n, rkF j ≤ lim.space ∧ sbF j ≤ lim.space ∧ rkF j * A.nSub ≤ lim.space ∧
        rkF j * A.nSub + sbF j ≤ lim.space) ∧ (∀ a < E.x.n * J, mpF a ≤ lim.space) := by
    have hnn' : E.x.n ≤ E.x.n * E.x.n := Nat.le_mul_self _
    have hnS' : A.nSub ≤ J := by rw [← hJ]; exact Nat.le_mul_of_pos_left _ hSLp
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun j hj => ?_,
      fun a ha => ?_⟩
    · have := hbd j hj
      have h3 : rkF j ≤ rkF j * A.nSub := Nat.le_mul_of_pos_right _ hs
      refine ⟨by omega, by omega, by omega, by omega⟩
    · have := (hMPboth a ha).2
      omega
  have hnnz : (E.x.n : ℤ) * (E.x.n : ℤ) = ((E.x.n * E.x.n : ℕ) : ℤ) := by push_cast; ring
  have hmid := sr2h2qccf_mid_meets (p := x.iMF) (iE := iEM) (iDiv := x.iDiv) (iPow := x.iPow)
    (iLog := x.iLog) (d := d + 1) (D := D2) hMF hEM hdiv hpow hlog
    (μ := sr2h2qccfHdr μ8 H E.x.n A.nSub SUB SRK MP J) (n := E.x.n) (nS := A.nSub) (SB := SUB)
    (RK := SRK) (MP := MP) (nJ := J) (H := H) (OUT := SC) (PB := PB) (V := lim.space)
    (sb := sbF) (rk := rkF) (mp := mpF)
    hν0 hν1 hν2 hν3 hν4 hν5 hSB hRK
    (fun a ha => by rw [hνr _ (Or.inl (by omega))]; exact hMPv a ha) hbd hn
    (by omega) (by omega) (by omega) (by omega) (by omega) hdis hD2 hsp2 hstd hHw (by omega) hstd
    (hWn _ (by omega)) hv
  push_cast at hmid
  light_call hmid with r9 μ9 ⟨hmid9, hk9⟩
  have hcp1 := sr2crCopy_meets (p := x.iCp) (d := d + 1) (SRC := OUT) (DST := RB + 9) (n := 12)
    (μ := μ9) hcp (by omega) (by omega) (Or.inr (by omega)) hstd
  push_cast at hcp1
  light_call hcp1 with r10 μ10 ⟨hr10, hμ10⟩
  subst hμ10
  light_store (RB + 9) (0 : ℤ)
  light_store (RB + 16) (SC : ℤ)
  light_call (sr2crCopy_meets (p := x.iCp) (d := d + 1) (SRC := END) (DST := RB + 3) (n := 6)
    hcp (by omega) (by omega) (Or.inr (by omega)) hstd) with r11 μ11 ⟨hr11, hμ11⟩
  subst hμ11
  light_set (PB : ℤ)
  show ∃ R1 : ℕ, Sr2h2qcRet (RB + 3) ext μ (PB : ℤ) (sr2h2qccfFin μ9 RB OUT SC END) R1 ∧
    Sr2h2qcLoc (Sr2h2qccFrAt (sr2h2qccF M A φ) (RB + 3)) (sr2h2qccfFin μ9 RB OUT SC END)
      (RB + 3) R1
  have hOE : OUT + 12 ≤ END := by rw [hEND]; unfold sr2lkrfwEnd; omega
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := sr2h2qccfFin_cells μ9 RB OUT SC END hOUT (by omega)
  have m9 : ∀ a, a < SC → μ9 a = μ8 a := fun a h1 => by
    rw [hk9 a (by omega) (Or.inl h1), hν a (by omega)]
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := sr2h2qccfb_F M A φ
  have hnpos : 0 < E.x.n := hn
  refine ⟨PB, ⟨rfl, by omega, hext, fun a ha => ?_⟩, ?_⟩
  · rw [c2 a (by omega), m9 a (by omega), hlow a (by omega)]
  · refine sr2h2qccf_post_loc (sr2hreE hSLp A.sub A.srk) b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
      (μ8 := μ8) (NM := SC) hloc8 hOUT (fun a h1 h2 => ?_) (fun k h1 h2 h3 => ?_) c4 c5
      (fun v j => ?_) (fun k hk => ?_) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    · rw [c1 a (by omega), m9 a (by omega)]
    · rw [c3 k h1 h2 h3, m9 _ (by omega)]
    · have hi : v.val * E.x.n + j.val < E.x.n * E.x.n := sr2lkrfw_idx v j
      rw [show SC + v.val * E.x.n + j.val = SC + (v.val * E.x.n + j.val) by ring,
        c1 _ (by omega), hmid9 _ hi]
      have hdv : (v.val * E.x.n + j.val) / E.x.n = v.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnpos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmd : (v.val * E.x.n + j.val) % E.x.n = j.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have h1 := hMPtab8 v (sr2hreE hSLp A.sub A.srk j)
      have e1 : (sr2hreE hSLp A.sub A.srk j).val = A.srk j * A.nSub + (A.sub j).val := by
        show (A.srk j % sr2hpySL E.x.n) * A.nSub + (A.sub j).val = _
        rw [Nat.mod_eq_of_lt (hrk j)]
      show ((μ8 (MP + (_ : ℕ))).toNat : ℤ) = _
      rw [hdv, hmd]
      simp only [rkF, sbF, dif_pos j.isLt]
      rw [← hJ, show MP + (v.val * (sr2hpySL E.x.n * A.nSub) + (A.srk j * A.nSub + (A.sub j).val)) =
        MP + v.val * (sr2hpySL E.x.n * A.nSub) + (sr2hreE hSLp A.sub A.srk j).val by rw [e1]; ring,
        h1, Int.toNat_natCast]
    · rw [c6 k hk, m9 _ (by omega)]
      exact hdim8 k hk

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
# Stage C1, the root frame: the context of region B (`ModSr2Hub2PlanQCoreCFrCx`)

Prefix `sr2h2qccf`. `sr2h2qccf_sub`: region A with `SRK` as well (`sr2h2qdx_sub` has only `SUB`).
`sr2h2qccf_ctx`: from `Sr2h2qcCtxB` the memory facts used by `sr2h2qccf_body_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qccf_sub {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools} {μ : ℕ → ℤ}
    {S R : ℕ} (hA : Sr2h2qcLoc (Sr2h2qcSubAt A S) μ S R) :
    ∃ SUB SRK : ℕ, μ S = (A.nSub : ℤ) ∧ μ (S + 1) = (SUB : ℤ) ∧ μ (S + 2) = (SRK : ℤ) ∧
      S + 2 < R ∧ SUB + E.x.n ≤ R ∧ SRK + E.x.n ≤ R ∧
      (∀ j : Fin E.x.n, μ (SUB + j.val) = ((A.sub j).val : ℤ)) ∧
      (∀ j : Fin E.x.n, μ (SRK + j.val) = (A.srk j : ℤ)) := by
  have hn := A.hn
  obtain ⟨SUB0, SRK0, ORIG0, e0, e1, e2, e3, t1, t2, t3⟩ := sr2h2qc_loc_now hA
  have m1 := sr2h2qdl_mem hA (a := S + 1) fun μ'' hag h => by
    obtain ⟨SUB', SRK', ORIG', -, e1', -⟩ := h
    rw [e1']; positivity
  have m2 := sr2h2qdl_mem hA (a := S + 2) fun μ'' hag h => by
    obtain ⟨SUB', SRK', ORIG', -, -, e2', -⟩ := h
    rw [e2']; positivity
  have hT1 : ∀ μ'' : ℕ → ℤ, (∀ b, S ≤ b → b < R → μ'' b = μ b) →
      ∀ j : Fin E.x.n, μ'' (SUB0 + j.val) = ((A.sub j).val : ℤ) := by
    intro μ'' hag j
    obtain ⟨SUB', SRK', ORIG', -, e1', -, -, tb, -⟩ := hA μ'' hag
    have : (SUB' : ℤ) = SUB0 := by rw [← e1', ← e1, hag _ m1.1 m1.2]
    have h' : SUB' = SUB0 := by exact_mod_cast this
    subst h'
    exact tb j
  have hT2 : ∀ μ'' : ℕ → ℤ, (∀ b, S ≤ b → b < R → μ'' b = μ b) →
      ∀ j : Fin E.x.n, μ'' (SRK0 + j.val) = (A.srk j : ℤ) := by
    intro μ'' hag j
    obtain ⟨SUB', SRK', ORIG', -, -, e2', -, -, tb, -⟩ := hA μ'' hag
    have : (SRK' : ℤ) = SRK0 := by rw [← e2', ← e2, hag _ m2.1 m2.2]
    have h' : SRK' = SRK0 := by exact_mod_cast this
    subst h'
    exact tb j
  have hlast := Nat.sub_add_cancel hn
  have a0 := sr2h2qdl_mem hA (a := SUB0 + (E.x.n - 1)) fun μ'' hag _ => by
    rw [hT1 μ'' hag ⟨E.x.n - 1, by omega⟩]; positivity
  have a1 := sr2h2qdl_mem hA (a := SRK0 + (E.x.n - 1)) fun μ'' hag _ => by
    rw [hT2 μ'' hag ⟨E.x.n - 1, by omega⟩]; positivity
  exact ⟨SUB0, SRK0, e0, e1, e2, m2.2, by omega, by omega, hT1 μ fun _ _ _ => rfl,
    hT2 μ fun _ _ _ => rfl⟩

theorem sr2h2qccf_ctx {M : ℕ} {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {d nPools POOL_IN BASE : ℕ} {p : ℕ → Fin nPools}
    {μ0 μ : ℕ → ℤ} (hpre : Sr2PlanCallPre E d nPools POOL_IN p μ0) (hBASE : E.PLAN_SCR ≤ BASE)
    {RA RB : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}
    (hB : Sr2h2qcCtxB M E p BASE μ0 μ RA RB A φ)
    (hnd : 0 < (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd) :
    ∃ SUB SRK FR : ℕ, μ (E.ctx.TALLY_CTX + 7) = (E.x.n : ℤ) ∧ μ (BASE + 5) = (A.nSub : ℤ) ∧
      μ (BASE + 6) = (SUB : ℤ) ∧ μ (BASE + 7) = (SRK : ℤ) ∧ μ RA = (FR : ℤ) ∧
      (∀ j : Fin E.x.n, μ (SUB + j.val) = ((A.sub j).val : ℤ)) ∧
      (∀ j : Fin E.x.n, μ (SRK + j.val) = (A.srk j : ℤ)) ∧
      (∀ j : Fin E.x.n, A.srk j < sr2hpySL E.x.n) ∧ Sr2lcDigitsAt μ FR (sr2lcDigits φ) ∧
      E.ctx.TALLY_CTX + 8 ≤ RB + 3 ∧ BASE + 8 ≤ RB + 3 ∧ RA < RB + 3 ∧ SUB + E.x.n ≤ RB + 3 ∧
      SRK + E.x.n ≤ RB + 3 ∧
      FR + (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd ≤ RB + 3 ∧
      E.ctx.TALLY_CTX + 32 ≤ BASE := by
  obtain ⟨⟨hlow, hAok, hA5, hAloc⟩, hRAB, -, hBloc⟩ := hB
  have hTC : E.ctx.TALLY_CTX + 32 ≤ BASE := by
    have := hOk.hl1; have := hOk.hl2; have := hOk.hl3; have := hOk.hl4; have := hOk.hl5
    have := hOk.hl6; have := hOk.hl7; omega
  obtain ⟨SUB, SRK, e0, e1, e2, f2, g1, g2, hs, hr⟩ := sr2h2qccf_sub hAloc
  obtain ⟨FR, f0, f1, f3, hDt⟩ := sr2h2qdx_dig hBloc hnd
  have hn7 : μ (E.ctx.TALLY_CTX + 7) = (E.x.n : ℤ) := by
    rw [hlow _ (by omega), hpre.2.2.2.1 _ ((hOk.hstat _).2 (by omega))]
    exact hOk.hctx.2.2.2.2.2.2.2.1
  exact ⟨SUB, SRK, FR, hn7, e0, e1, e2, f0, hs, hr, hAok.hrk, hDt μ fun _ _ _ => rfl,
    by omega, by omega, by omega, by omega, by omega, by omega, hTC⟩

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
# Stage C1, the root frame: the code (`ModSr2Hub2PlanQCoreCFrCd`)

Prefix `sr2h2qccf`. `sr2h2qccfCode M X o`: body at `o`, then `log2, div, pow2, copy, max, PE, ME,
PF (fill), MF (fill)` at `o + 1 … o + 9`, then the catalogue `sr2h2qccfCat M X (sr2h2qcBlCode M)` at
`b = o + 10` (top body at `b + 1`, layout writer at `b + 54`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The procedure indices of the body. -/
def sr2h2qccfIxAt (o : ℕ) : Sr2h2qccfIx :=
  ⟨o + 1, o + 2, o + 3, o + 4, o + 8, o + 9, o + 10 + 54, o + 10 + 1, o + 5⟩

/-- The code of the stage. -/
noncomputable def sr2h2qccfCode (M : ℕ) (X : Sr2lakptExt) (o : ℕ) : List Stmt :=
  [sr2h2qccfBody M (sr2h2qccfIxAt o), srLog2Body, srDivNatBody, paPow2Body, sr2crCopyBody,
    sr2h2qccfMaxBody, sr2lnkrexBody 5 2 (o + 2) (o + 3) (o + 1) sr2h2qccfPE,
    sr2lnkrexBody 5 2 (o + 2) (o + 3) (o + 1) sr2h2qccfME, sr2lakrfxBody (o + 6),
    sr2lakrfxBody (o + 7)] ++ sr2h2qccfCat M X (sr2h2qcBlCode M) (o + 10)

/-- Everything the body run needs from the code placement. -/
theorem sr2h2qccf_at {M : ℕ} {X : Sr2lakptExt} {Prog : Program} {o : ℕ}
    (hAt : sr2hbAt Prog o (sr2h2qccfCode M X o)) :
    Prog[o]? = some (sr2h2qccfBody M (sr2h2qccfIxAt o)) ∧ Prog[o + 1]? = some srLog2Body ∧
    Prog[o + 2]? = some srDivNatBody ∧ Prog[o + 3]? = some paPow2Body ∧
    Prog[o + 4]? = some sr2crCopyBody ∧ Prog[o + 5]? = some sr2h2qccfMaxBody ∧
    Prog[o + 6]? = some (sr2lnkrexBody 5 2 (o + 2) (o + 3) (o + 1) sr2h2qccfPE) ∧
    Prog[o + 7]? = some (sr2lnkrexBody 5 2 (o + 2) (o + 3) (o + 1) sr2h2qccfME) ∧
    Prog[o + 8]? = some (sr2lakrfxBody (o + 6)) ∧ Prog[o + 9]? = some (sr2lakrfxBody (o + 7)) ∧
    (∀ j < (sr2h2qccfCat M X (sr2h2qcBlCode M) (o + 10)).length,
      Prog[o + 10 + j]? = (sr2h2qccfCat M X (sr2h2qcBlCode M) (o + 10))[j]?) := by
  have g : ∀ k (hk : k < 10), Prog[o + k]? = some ((sr2h2qccfCode M X o)[k]'(by
      simp [sr2h2qccfCode]; omega)) := fun k hk => hAt k _
  refine ⟨by simpa [sr2h2qccfCode] using g 0 (by norm_num), by simpa [sr2h2qccfCode] using g 1 (by norm_num),
    by simpa [sr2h2qccfCode] using g 2 (by norm_num), by simpa [sr2h2qccfCode] using g 3 (by norm_num),
    by simpa [sr2h2qccfCode] using g 4 (by norm_num), by simpa [sr2h2qccfCode] using g 5 (by norm_num),
    by simpa [sr2h2qccfCode] using g 6 (by norm_num), by simpa [sr2h2qccfCode] using g 7 (by norm_num),
    by simpa [sr2h2qccfCode] using g 8 (by norm_num), by simpa [sr2h2qccfCode] using g 9 (by norm_num),
    fun j hj => ?_⟩
  have hR := sr2h2qc_at_right (l1 := [sr2h2qccfBody M (sr2h2qccfIxAt o), srLog2Body, srDivNatBody,
    paPow2Body, sr2crCopyBody, sr2h2qccfMaxBody, sr2lnkrexBody 5 2 (o + 2) (o + 3) (o + 1) sr2h2qccfPE,
    sr2lnkrexBody 5 2 (o + 2) (o + 3) (o + 1) sr2h2qccfME, sr2lakrfxBody (o + 6),
    sr2lakrfxBody (o + 7)]) hAt
  have := hR j hj
  rw [List.getElem?_eq_getElem hj]
  simpa using this

/-- The layout writer is placed at `o + 64`. -/
theorem sr2h2qccf_lay_at {M : ℕ} {X : Sr2lakptExt} {Prog : Program} {o : ℕ}
    (hc : ∀ j < (sr2h2qccfCat M X (sr2h2qcBlCode M) (o + 10)).length,
      Prog[o + 10 + j]? = (sr2h2qccfCat M X (sr2h2qcBlCode M) (o + 10))[j]?) :
    sr2hbAt Prog (o + 10 + 54) (sr2h2qcBlCode M (o + 10 + 54)) := by
  obtain ⟨-, -, -, hl, -⟩ := sr2lakrfd_glue_get hc
  intro k hk
  rw [hl k hk, List.getElem?_eq_getElem hk]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C1, the root frame: monotonicity in the limits (`ModSr2Hub2PlanQCoreCFrLm`)

Prefix `sr2h2qccf`. A run within the limits `⟨w, S, D⟩` is a run within `⟨w, S', D'⟩` for `S ≤ S'`,
`D ≤ D'` (same word bound). Used to apply the top call with the space `S = SC + Qs` that its word
hypothesis `S + Qw ≤ word` is stated for (`lim.space` itself is unconstrained above).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qccf_safe_mono {lim lim' : Limits} (hw : lim.word ≤ lim'.word)
    (hs : lim.space ≤ lim'.space) {σ : State} :
    ∀ {e : Expr}, e.Safe lim σ → e.Safe lim' σ
  | .const n, h => le_trans h hw
  | .var _, h => h
  | .op o a b, ⟨h1, h2, h3⟩ =>
    ⟨sr2h2qccf_safe_mono hw hs h1, sr2h2qccf_safe_mono hw hs h2, le_trans h3 hw⟩
  | .load a, ⟨h1, h2, h3⟩ => ⟨sr2h2qccf_safe_mono hw hs h1, h2, lt_of_lt_of_le h3 (by exact_mod_cast hs)⟩

theorem sr2h2qccf_csafe_mono {lim lim' : Limits} (hw : lim.word ≤ lim'.word)
    (hs : lim.space ≤ lim'.space) {σ : State} :
    ∀ {c : Cond}, c.Safe lim σ → c.Safe lim' σ
  | .lt a b, ⟨h1, h2⟩ => ⟨sr2h2qccf_safe_mono hw hs h1, sr2h2qccf_safe_mono hw hs h2⟩
  | .eq a b, ⟨h1, h2⟩ => ⟨sr2h2qccf_safe_mono hw hs h1, sr2h2qccf_safe_mono hw hs h2⟩

theorem sr2h2qccf_exec_mono {lim lim' : Limits} (hw : lim.word ≤ lim'.word)
    (hs : lim.space ≤ lim'.space) (hd : lim.depth ≤ lim'.depth) {P : Program} {d : ℕ} {s : Stmt}
    {σ σ' : State} {c : ℕ} (h : Exec lim P d s σ σ' c) : Exec lim' P d s σ σ' c := by
  induction h with
  | skip => exact Exec.skip
  | set h => exact Exec.set (sr2h2qccf_safe_mono hw hs h)
  | store ha he hA =>
    exact Exec.store (sr2h2qccf_safe_mono hw hs ha) (sr2h2qccf_safe_mono hw hs he)
      ⟨hA.1, lt_of_lt_of_le hA.2 (by exact_mod_cast hs)⟩
  | seq _ _ ih1 ih2 => exact Exec.seq ih1 ih2
  | iteTrue hc hh _ ih => exact Exec.iteTrue (sr2h2qccf_csafe_mono hw hs hc) hh ih
  | iteFalse hc hh _ ih => exact Exec.iteFalse (sr2h2qccf_csafe_mono hw hs hc) hh ih
  | whileFalse hc hh => exact Exec.whileFalse (sr2h2qccf_csafe_mono hw hs hc) hh
  | whileTrue hc hh _ _ ih1 ih2 => exact Exec.whileTrue (sr2h2qccf_csafe_mono hw hs hc) hh ih1 ih2
  | call ha hp hdd _ ih =>
    exact Exec.call (fun e he => sr2h2qccf_safe_mono hw hs (ha e he)) hp (lt_of_lt_of_le hdd hd) ih

theorem sr2h2qccf_meets_mono {lim lim' : Limits} (hw : lim.word ≤ lim'.word)
    (hs : lim.space ≤ lim'.space) (hd : lim.depth ≤ lim'.depth) {P : Program} {p d : ℕ}
    {vals : List ℤ} {μ : ℕ → ℤ} {T : ℕ} {R : ℤ → (ℕ → ℤ) → Prop}
    (h : Meets lim P p d vals μ T R) : Meets lim' P p d vals μ T R := by
  obtain ⟨body, hb, σ', c, he, hc, hq⟩ := h
  exact ⟨body, hb, σ', c, sr2h2qccf_exec_mono hw hs hd he, hc, hq⟩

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
# Hub redesign: the selection rule gives the merged geometry hypotheses (`ModSr2Hub2SelGeo`)

Prefix `sr2h2y`. The merged analogue of `sr2hpy_ok` (ModSr2HubPlanSel4):

**`sr2h2y_ok`**: `S.OK orig`, `S.LabOK` and `p j = orig (sub j)` give
`(S.geo2 orig S.Fr.ξ).Ok p`.

* §1 mass-chunk tags (`sr2hp2cTagM`): first components, tag `≤ total mass / cap`, unique tag of
  an element of a nodup list, `MCh` is a sublist;
* §2 canonical merged pieces: layers of a packed row lie in `Lays` (so in `rows τ`), packed rows
  are `pairs.map g` with `pairs` nodup, so **a layer lies in at most one packed row** (empty mass
  chunks may repeat in `RowPcs`, nonempty ones may not); key membership and `keys2` nodup;
  existence (`sr2h2y_covEx`) and uniqueness (`sr2h2y_covKey`, `sr2h2y_covRow`) of the cover;
* §3 `sr2h2y_ok`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Mass-chunk tags -/

section TagM

variable {α : Type*} (m : α → ℕ) (cap : ℕ)

theorem sr2h2y_tag_fst (l : List α) (acc : ℕ) :
    (sr2hp2cTagM m cap l acc).map Prod.fst = l := by
  induction l generalizing acc with
  | nil => rfl
  | cons y t ih => simp only [sr2hp2cTagM, List.map_cons, ih]

theorem sr2h2y_tag_le (l : List α) (acc : ℕ) :
    ∀ z ∈ sr2hp2cTagM m cap l acc, z.2 ≤ (acc + (l.map m).sum) / cap := by
  induction l generalizing acc with
  | nil => intro z hz; simp [sr2hp2cTagM] at hz
  | cons y t ih =>
    intro z hz
    simp only [sr2hp2cTagM, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact Nat.div_le_div_right (by omega)
    · have := ih (acc + m y) z hz
      simpa [List.map_cons, List.sum_cons, Nat.add_assoc] using this

theorem sr2h2y_tag_mem (l : List α) (acc : ℕ) {y : α} (hy : y ∈ l) :
    ∃ c, (y, c) ∈ sr2hp2cTagM m cap l acc := by
  rw [← sr2h2y_tag_fst m cap l acc] at hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  exact ⟨z.2, hz⟩

theorem sr2h2y_tag_uniq (l : List α) (hl : l.Nodup) (acc : ℕ) {y : α} {c₁ c₂ : ℕ}
    (h₁ : (y, c₁) ∈ sr2hp2cTagM m cap l acc) (h₂ : (y, c₂) ∈ sr2hp2cTagM m cap l acc) :
    c₁ = c₂ := by
  induction l generalizing acc with
  | nil => simp [sr2hp2cTagM] at h₁
  | cons a t ih =>
    have hnt : ∀ c acc', (a, c) ∉ sr2hp2cTagM m cap t acc' := fun c acc' h =>
      (List.nodup_cons.1 hl).1
        (by rw [← sr2h2y_tag_fst m cap t acc']; exact List.mem_map.2 ⟨_, h, rfl⟩)
    simp only [sr2hp2cTagM, List.mem_cons, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | h₁ <;> rcases h₂ with ⟨h, rfl⟩ | h₂
    · rfl
    · exact absurd h₂ (hnt _ _)
    · subst h; exact absurd h₁ (hnt _ _)
    · exact ih (List.nodup_cons.1 hl).2 _ h₁ h₂

theorem sr2h2y_mem_mch (l : List α) (cl : ℕ) (y : α) :
    y ∈ sr2hp2cMCh m cap l cl ↔ (y, cl) ∈ sr2hp2cTagM m cap l 0 := by
  unfold sr2hp2cMCh
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨z, ⟨hz, rfl⟩, rfl⟩; exact hz
  · intro h; exact ⟨(y, cl), ⟨h, rfl⟩, rfl⟩

theorem sr2h2y_mch_sub (l : List α) (cl : ℕ) : (sr2hp2cMCh m cap l cl).Sublist l := by
  unfold sr2hp2cMCh
  have h := (List.filter_sublist (p := fun y : α × ℕ => decide (y.2 = cl))
    (l := sr2hp2cTagM m cap l 0)).map Prod.fst
  rwa [sr2h2y_tag_fst] at h

end TagM

/-! ### Chunks with a unique marked element -/

section ChQ

variable {β : Type*} (Q : β → Prop)

/-- `Q` holds at most at one index of `l`. -/
def sr2h2yQU (l : List β) : Prop :=
  ∀ a₁ a₂ (h₁ : a₁ < l.length) (h₂ : a₂ < l.length), Q l[a₁] → Q l[a₂] → a₁ = a₂

theorem sr2h2y_ch_uniq {l : List β} (hu : sr2h2yQU Q l) {b c₁ c₂ : ℕ} {y₁ y₂ : β}
    (h₁ : y₁ ∈ sr2hpcCh l b c₁) (h₂ : y₂ ∈ sr2hpcCh l b c₂) (q₁ : Q y₁) (q₂ : Q y₂) :
    c₁ = c₂ := by
  obtain ⟨i₁, a₁, b₁, hi₁, e₁⟩ := (sr2hpc_mem_ch_iff l b c₁ y₁).1 h₁
  obtain ⟨i₂, a₂, b₂, hi₂, e₂⟩ := (sr2hpc_mem_ch_iff l b c₂ y₂).1 h₂
  have hi : i₁ = i₂ := hu i₁ i₂ hi₁ hi₂ (e₁ ▸ q₁) (e₂ ▸ q₂)
  subst hi
  have k₁ : i₁ / b = c₁ := Nat.div_eq_of_lt_le a₁ (by simpa [Nat.add_mul] using b₁)
  have k₂ : i₁ / b = c₂ := Nat.div_eq_of_lt_le a₂ (by simpa [Nat.add_mul] using b₂)
  rw [← k₁, ← k₂]

theorem sr2h2y_map_qu {γ : Type*} {P : List γ} (hP : P.Nodup) (g : γ → β)
    (hg : ∀ q₁ q₂, Q (g q₁) → Q (g q₂) → q₁ = q₂) : sr2h2yQU Q (P.map g) := by
  intro a₁ a₂ h₁ h₂ q₁ q₂
  simp only [List.getElem_map] at q₁ q₂
  exact (hP.getElem_inj_iff).1 (hg _ _ q₁ q₂)

theorem sr2h2y_ch_qu {l : List β} (hu : sr2h2yQU Q l) (b c : ℕ) :
    sr2h2yQU Q (sr2hpcCh l b c) := by
  intro a₁ a₂ h₁ h₂ q₁ q₂
  unfold sr2hpcCh at h₁ h₂ q₁ q₂
  simp only [List.length_take, List.length_drop, lt_min_iff] at h₁ h₂
  simp only [List.getElem_take, List.getElem_drop] at q₁ q₂
  have := hu _ _ (by omega) (by omega) q₁ q₂
  omega

end ChQ

/-! ## 2. Canonical merged pieces -/

section Canon

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2y_mem_lays {τ c : ℕ} {v : Fin E.x.n}
    {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)} :
    x ∈ sr2hp2cLays E sub Fr lab τ c v ↔ x ∈ sr2hpcRows E sub Fr lab τ ∧ x.1.1 = v ∧
      ∃ j ∈ sr2hp2cColCh E sub Fr lab τ c, sub j = x.2.2 ∧
        ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty := by
  unfold sr2hp2cLays
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, sr2hpcEn]

theorem sr2h2y_lays_nodup (τ c : ℕ) (v : Fin E.x.n) :
    (sr2hp2cLays E sub Fr lab τ c v).Nodup :=
  (sr2hpc_rows_nodup E sub Fr lab τ).filter _

theorem sr2h2y_mem_layCh {τ c : ℕ} {v : Fin E.x.n} {cl : ℕ}
    {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)} :
    x ∈ sr2hp2cLayCh E sub Fr lab τ c v cl ↔
      (x, cl) ∈ sr2hp2cTagM (sr2hp2cMass E sub Fr lab τ c) (sr2hp2cCap E (sr2hpcParT E lab τ))
        (sr2hp2cLays E sub Fr lab τ c v) 0 :=
  sr2h2y_mem_mch _ _ _ _ _

theorem sr2h2y_layCh_sub (τ c : ℕ) (v : Fin E.x.n) (cl : ℕ) :
    (sr2hp2cLayCh E sub Fr lab τ c v cl).Sublist (sr2hp2cLays E sub Fr lab τ c v) :=
  sr2h2y_mch_sub _ _ _ _

theorem sr2h2y_layCh_nodup (τ c : ℕ) (v : Fin E.x.n) (cl : ℕ) :
    (sr2hp2cLayCh E sub Fr lab τ c v cl).Nodup :=
  (sr2h2y_lays_nodup E sub Fr lab τ c v).sublist (sr2h2y_layCh_sub E sub Fr lab τ c v cl)

/-- The (block, mass chunk) pairs of the packed rows. -/
noncomputable def sr2h2yPairs (τ c : ℕ) : List (Fin E.x.n × ℕ) :=
  (sr2hp2cBlocks E sub Fr lab τ).flatMap fun v =>
    (List.range (sr2hp2cNRP E sub Fr lab τ c v)).map fun cl => (v, cl)

theorem sr2h2y_rowPcs_eq (τ c : ℕ) :
    sr2hp2cRowPcs E sub Fr lab τ c =
      (sr2h2yPairs E sub Fr lab τ c).map fun q => (q.1, sr2hp2cLayCh E sub Fr lab τ c q.1 q.2) := by
  unfold sr2hp2cRowPcs sr2h2yPairs
  rw [List.map_flatMap]
  simp only [List.map_map]
  rfl

theorem sr2h2y_pairs_nodup (τ c : ℕ) : (sr2h2yPairs E sub Fr lab τ c).Nodup := by
  unfold sr2h2yPairs
  rw [List.nodup_flatMap]
  refine ⟨fun v _ => (List.nodup_range).map fun a b h => (Prod.mk.inj h).2, ?_⟩
  refine (List.nodup_dedup _).imp fun {v w} hvw => ?_
  intro q hq hq'
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hq
  obtain ⟨_, -, h⟩ := List.mem_map.1 hq'
  exact hvw (congrArg Prod.fst h).symm

theorem sr2h2y_mem_pairs {τ c : ℕ} {q : Fin E.x.n × ℕ} :
    q ∈ sr2h2yPairs E sub Fr lab τ c ↔
      q.1 ∈ sr2hp2cBlocks E sub Fr lab τ ∧ q.2 < sr2hp2cNRP E sub Fr lab τ c q.1 := by
  unfold sr2h2yPairs
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨v, hv, cl, hcl, rfl⟩; exact ⟨hv, hcl⟩
  · intro h; exact ⟨q.1, h.1, q.2, h.2, rfl⟩

/-- A layer of a packed row is one of its block's active layers. -/
theorem sr2h2y_rowPcs_lays {τ c : ℕ}
    {row : Fin E.x.n × List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub))}
    (hrow : row ∈ sr2hp2cRowPcs E sub Fr lab τ c)
    {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)} (hx : x ∈ row.2) :
    x ∈ sr2hp2cLays E sub Fr lab τ c row.1 := by
  rw [sr2h2y_rowPcs_eq] at hrow
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hrow
  exact (sr2h2y_layCh_sub E sub Fr lab τ c q.1 q.2).subset hx

/-- **A layer lies in at most one packed row.** -/
theorem sr2h2y_rowPcs_qu (τ c : ℕ) (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :
    sr2h2yQU (fun row : Fin E.x.n × List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) =>
      x ∈ row.2) (sr2hp2cRowPcs E sub Fr lab τ c) := by
  have key : ∀ (q : Fin E.x.n × ℕ), x ∈ sr2hp2cLayCh E sub Fr lab τ c q.1 q.2 →
      q.1 = x.1.1 ∧ (x, q.2) ∈ sr2hp2cTagM (sr2hp2cMass E sub Fr lab τ c)
        (sr2hp2cCap E (sr2hpcParT E lab τ)) (sr2hp2cLays E sub Fr lab τ c x.1.1) 0 := by
    intro q hq
    have h1 : q.1 = x.1.1 :=
      ((sr2h2y_mem_lays E sub Fr lab).1
        ((sr2h2y_layCh_sub E sub Fr lab τ c q.1 q.2).subset hq)).2.1.symm
    refine ⟨h1, ?_⟩
    rw [← h1]; exact (sr2h2y_mem_layCh E sub Fr lab).1 hq
  rw [sr2h2y_rowPcs_eq]
  refine sr2h2y_map_qu _ (sr2h2y_pairs_nodup E sub Fr lab τ c) _ fun q₁ q₂ h₁ h₂ => ?_
  obtain ⟨e₁, t₁⟩ := key q₁ h₁
  obtain ⟨e₂, t₂⟩ := key q₂ h₂
  exact Prod.ext (e₁.trans e₂.symm)
    (sr2h2y_tag_uniq _ _ _ (sr2h2y_lays_nodup E sub Fr lab τ c x.1.1) 0 t₁ t₂)

/-! ### Keys -/

theorem sr2h2y_mem_keys (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :
    k ∈ sr2hp2cKeys E sub Fr lab ↔
      k.2.2.2 < 2 * sr2hpcNCh (sr2hpcCols E sub Fr lab k.1) (sr2hpcBC (sr2hpcParT E lab k.1)) ∧
      k.2.2.1 < sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab k.1 (k.2.2.2 / 2))
        (sr2hpcBR (sr2hpcParT E lab k.1)) ∧
      sr2hp2cTag E sub Fr lab k.1 k.2.2.1 k.2.2.2 = some k.2.1 := by
  obtain ⟨τ, b, cr, cc⟩ := k
  unfold sr2hp2cKeys
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_range, List.mem_filterMap,
    Option.map_eq_some_iff, Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨τ', cc', hcc, cr', hcr, b', htag, rfl, rfl, rfl, rfl⟩
    exact ⟨hcc, hcr, htag⟩
  · rintro ⟨hcc, hcr, htag⟩
    exact ⟨τ, cc, hcc, cr, hcr, b, htag, rfl, rfl, rfl, rfl⟩

theorem sr2h2y_keys_nodup : (sr2hp2cKeys E sub Fr lab).Nodup := by
  unfold sr2hp2cKeys
  rw [List.nodup_flatMap]
  refine ⟨fun τ _ => ?_, (List.nodup_finRange _).imp fun {τ₁ τ₂} hτ => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun cc _ => ?_, (List.nodup_range).imp fun {c₁ c₂} hc => ?_⟩
    · refine List.Nodup.filterMap ?_ List.nodup_range
      intro a a' k ha ha'
      simp only [Option.mem_def, Option.map_eq_some_iff] at ha ha'
      obtain ⟨_, -, rfl⟩ := ha
      obtain ⟨_, -, h⟩ := ha'
      simp only [Prod.mk.injEq] at h
      exact h.2.2.1.symm
    · intro k hk hk'
      simp only [List.mem_filterMap, Option.map_eq_some_iff] at hk hk'
      obtain ⟨_, -, _, -, rfl⟩ := hk
      obtain ⟨_, -, _, -, h⟩ := hk'
      simp only [Prod.mk.injEq] at h
      exact hc h.2.2.2.symm
  · intro k hk hk'
    simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at hk hk'
    obtain ⟨_, -, _, -, _, -, rfl⟩ := hk
    obtain ⟨_, -, _, -, _, -, h⟩ := hk'
    simp only [Prod.mk.injEq] at h
    exact hτ h.1.symm

/-! ### The cover -/

/-- Packed rows of a key's piece lie in the packed rows of its column chunk. -/
theorem sr2h2y_piece_rows_sub (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :
    (sr2hp2cPiece E sub Fr lab k).rows ⊆ sr2hp2cRowPcs E sub Fr lab k.1 (k.2.2.2 / 2) :=
  sr2hpc_ch_sub _ _ _

/-- A layer of a piece's row is a row of the piece's tuple, at the row's block. -/
theorem sr2h2y_piece_lay (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ)
    {row : Fin E.x.n × List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub))}
    (hrow : row ∈ (sr2hp2cPiece E sub Fr lab k).rows)
    {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)} (hx : x ∈ row.2) :
    x ∈ sr2hpcRows E sub Fr lab k.1 ∧ x.1.1 = row.1 :=
  let h := (sr2h2y_mem_lays E sub Fr lab).1
    (sr2h2y_rowPcs_lays E sub Fr lab (sr2h2y_piece_rows_sub E sub Fr lab k hrow) hx)
  ⟨h.1, h.2.1⟩

/-- **Cover, existence**: a row `x` of tuple `τ`, an enabled donor name `j` of it and a slab
read `i` of `τ` lie in a (row, column, slab) cell of some merged piece. -/
theorem sr2h2y_covEx (hpair : Sr2lakEtupPair sub lab) {τ : Fin lab.nT}
    {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)} (hx : x ∈ sr2hpcRows E sub Fr lab τ)
    {j : Fin E.x.n} (hj : sub j = x.2.2) (hL : ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty)
    {i : Fin E.x.n} (hi : i ∈ sr2hpcSlab E sub Fr lab τ) :
    ∃ k ∈ sr2hp2cKeys E sub Fr lab,
      (∃ row ∈ (sr2hp2cPiece E sub Fr lab k).rows, x ∈ row.2) ∧
      j ∈ (sr2hp2cPiece E sub Fr lab k).cols ∧ i ∈ (sr2hp2cPiece E sub Fr lab k).slab := by
  have hjc := (sr2hpc_rtup E sub Fr lab hpair hx j hj hL).1
  obtain ⟨a', ha', hji⟩ := List.mem_iff_getElem.1 hjc
  obtain ⟨h3, h4⟩ := sr2hpc_mem_ch (sr2hpc_BC_pos (sr2hpcParT E lab τ)) a' ha'
  rw [hji] at h3
  set c := a' / sr2hpcBC (sr2hpcParT E lab τ) with hc
  set v := x.1.1 with hv
  -- the layer is active on column chunk `c`
  have hxL : x ∈ sr2hp2cLays E sub Fr lab τ c v :=
    (sr2h2y_mem_lays E sub Fr lab).2 ⟨hx, rfl, j, h3, hj, hL⟩
  obtain ⟨cl, hcl⟩ := sr2h2y_tag_mem (sr2hp2cMass E sub Fr lab τ c)
    (sr2hp2cCap E (sr2hpcParT E lab τ)) _ 0 hxL
  have hcl_lt : cl < sr2hp2cNRP E sub Fr lab τ c v := by
    have hle := sr2h2y_tag_le (sr2hp2cMass E sub Fr lab τ c)
      (sr2hp2cCap E (sr2hpcParT E lab τ)) _ 0 _ hcl
    unfold sr2hp2cNRP
    split_ifs with hnil
    · exact absurd hnil (List.ne_nil_of_mem hxL)
    unfold sr2hp2cMassV
    simp only [zero_add] at hle
    omega
  have hvb : v ∈ sr2hp2cBlocks E sub Fr lab τ := by
    unfold sr2hp2cBlocks
    rw [List.mem_dedup]
    exact List.mem_map.2 ⟨x, hx, rfl⟩
  set row := (v, sr2hp2cLayCh E sub Fr lab τ c v cl) with hrow
  have hrowP : row ∈ sr2hp2cRowPcs E sub Fr lab τ c := by
    rw [sr2h2y_rowPcs_eq]
    exact List.mem_map.2 ⟨(v, cl), (sr2h2y_mem_pairs E sub Fr lab).2 ⟨hvb, hcl_lt⟩, rfl⟩
  have hxrow : x ∈ row.2 := (sr2h2y_mem_layCh E sub Fr lab).2 hcl
  obtain ⟨a, ha, hra⟩ := List.mem_iff_getElem.1 hrowP
  obtain ⟨h1, h2⟩ := sr2hpc_mem_ch (sr2hpc_BR_pos (sr2hpcParT E lab τ)) a ha
  rw [hra] at h1
  set cr := a / sr2hpcBR (sr2hpcParT E lab τ) with hcr
  set cc := 2 * c + i.val % 2 with hcc
  have e1 : cc / 2 = c := by omega
  have e2 : cc % 2 = i.val % 2 := by omega
  have hrowK : row ∈ sr2hp2cRowsK E sub Fr lab τ cr cc := by
    unfold sr2hp2cRowsK; rw [e1]; exact h1
  obtain ⟨b, hb⟩ : ∃ b, sr2hp2cTag E sub Fr lab τ cr cc = some b := by
    unfold sr2hp2cTag
    cases hch : (sr2hp2cRowsK E sub Fr lab τ cr cc).flatMap (fun r => r.2) with
    | nil =>
      have : x ∈ (sr2hp2cRowsK E sub Fr lab τ cr cc).flatMap (fun r => r.2) :=
        List.mem_flatMap.2 ⟨row, hrowK, hxrow⟩
      rw [hch] at this; exact absurd this List.not_mem_nil
    | cons y ys => exact ⟨Fr.outer y.1, rfl⟩
  refine ⟨(τ, b, cr, cc), (sr2h2y_mem_keys E sub Fr lab _).2 ⟨?_, ?_, hb⟩,
    ⟨row, hrowK, hxrow⟩, ?_, ?_⟩
  · show cc < 2 * sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))
    omega
  · show cr < sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ (cc / 2)) _; rw [e1]; exact h2
  · show j ∈ sr2hp2cColCh E sub Fr lab τ (cc / 2); rw [e1]; exact h3
  · show i ∈ sr2hpcSlabH E sub Fr lab τ (cc % 2); rw [e2]
    exact (sr2hpc_mem_slabH E sub Fr lab).2 ⟨hi, rfl⟩

/-- **Cover, uniqueness of the key**: two merged pieces whose rows contain a layer `x`, whose
columns contain an enabled donor name `j` of `x` and whose slabs contain `i` are the same key. -/
theorem sr2h2y_covKey (hpair : Sr2lakEtupPair sub lab) {k₁ k₂ : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ}
    (hk₁ : k₁ ∈ sr2hp2cKeys E sub Fr lab) (hk₂ : k₂ ∈ sr2hp2cKeys E sub Fr lab)
    {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)}
    {row₁ row₂ : Fin E.x.n × List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub))}
    (hr₁ : row₁ ∈ (sr2hp2cPiece E sub Fr lab k₁).rows)
    (hr₂ : row₂ ∈ (sr2hp2cPiece E sub Fr lab k₂).rows) (hx₁ : x ∈ row₁.2) (hx₂ : x ∈ row₂.2)
    {j : Fin E.x.n} (hj : sub j = x.2.2) (hL : ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty)
    (hj₁ : j ∈ (sr2hp2cPiece E sub Fr lab k₁).cols)
    (hj₂ : j ∈ (sr2hp2cPiece E sub Fr lab k₂).cols) {i : Fin E.x.n}
    (hi₁ : i ∈ (sr2hp2cPiece E sub Fr lab k₁).slab) (hi₂ : i ∈ (sr2hp2cPiece E sub Fr lab k₂).slab) :
    k₁ = k₂ := by
  have hm₁ := (sr2h2y_mem_keys E sub Fr lab k₁).1 hk₁
  have hm₂ := (sr2h2y_mem_keys E sub Fr lab k₂).1 hk₂
  have hrx₁ := (sr2h2y_piece_lay E sub Fr lab k₁ hr₁ hx₁).1
  have hrx₂ := (sr2h2y_piece_lay E sub Fr lab k₂ hr₂ hx₂).1
  have hp₁ := ((sr2hpc_mem_slabH E sub Fr lab).1 hi₁).2
  have hp₂ := ((sr2hpc_mem_slabH E sub Fr lab).1 hi₂).2
  obtain ⟨τ₁, b₁, c₁, d₁⟩ := k₁
  obtain ⟨τ₂, b₂, c₂, d₂⟩ := k₂
  simp only at hm₁ hm₂ hrx₁ hrx₂ hp₁ hp₂
  have hτ : τ₁ = τ₂ := Fin.ext <|
    (sr2hpc_rtup E sub Fr lab hpair hrx₁ j hj hL).2.symm.trans
      (sr2hpc_rtup E sub Fr lab hpair hrx₂ j hj hL).2
  subst hτ
  have hd2 : d₁ / 2 = d₂ / 2 :=
    sr2hpc_ch_uniq (sr2hpc_cols_nodup E sub Fr lab _) (sr2hpc_BC_pos _) hj₁ hj₂
  have hd : d₁ = d₂ := by omega
  subst hd
  have hc : c₁ = c₂ :=
    sr2h2y_ch_uniq _ (sr2h2y_rowPcs_qu E sub Fr lab τ₁ (d₁ / 2) x) hr₁ hr₂ hx₁ hx₂
  subst hc
  have hb : b₁ = b₂ := Option.some_injective _ (hm₁.2.2.symm.trans hm₂.2.2)
  rw [hb]

/-- **Cover, uniqueness of the row**: in one piece, a layer lies in at most one row. -/
theorem sr2h2y_covRow (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ)
    (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :
    sr2h2yQU (fun row : Fin E.x.n × List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) =>
      x ∈ row.2) (sr2hp2cPiece E sub Fr lab k).rows :=
  sr2h2y_ch_qu _ (sr2h2y_rowPcs_qu E sub Fr lab _ _ x) _ _

end Canon

/-! ## 3. The geometry hypotheses -/

section Ok

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M) {nPools : ℕ}
  (orig : Fin S.nSub → Fin nPools)


/-- A layer of a merged piece's row is a row of the piece's tuple, at the row's block. -/
theorem sr2h2y_lay (ξ : ℕ → ZMod (2 ^ E.w)) (pc : Fin (S.geo2 orig ξ).nPc)
    (r' : Fin ((S.geo2 orig ξ).pcs pc).rows.length) (x : (S.geo2 orig ξ).Lay)
    (hx : x ∈ (S.geo2 orig ξ).pcLay pc r') :
    x ∈ sr2hpcRows E S.sub S.Fr S.dat.lab (S.keys2.get pc).1 ∧
      x.1.1 = (S.geo2 orig ξ).pcV pc r' :=
  sr2h2y_piece_lay E S.sub S.Fr S.dat.lab (S.keys2.get pc) (List.get_mem _ _) hx

/-- **The selection rule gives the merged geometry hypotheses.** -/
theorem sr2h2y_ok (p : ℕ → Fin nPools) (hS : S.OK orig) (hlab : S.LabOK)
    (hsub : ∀ j : Fin E.x.n, p j.val = orig (S.sub j)) : (S.geo2 orig S.Fr.ξ).Ok p := by
  have hlab' : ∀ x ∈ sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F,
      S.dat.lab.etup x < S.dat.lab.nT := by
    rw [hS.frame]; exact fun x hx => (hlab x hx).1
  refine ⟨hsub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hframe
    intro b
    have hF : Sr2lcFrameOK [S.dat.ent] (rootInstOfListInst E.x E.w) S.sub S.Fr.F := by
      rw [hS.frame]
      exact sr2lakf_ok (List.mem_singleton_self _) hS.hI hS.hRP hS.hMP hS.hloc hS.hpts
    have hl : Sr2lnkLocFun S.Fr.F.dims S.Fr.F.Φ := by
      rw [hS.frame]
      exact sr2lakf_locFun _ _ _ _ _ hS.hloc
    exact sr2hpx_frameOK S.Fr S.sub orig 0 Fin.elim0 hF hl hS.hdec b
  · -- hlayV
    intro pc r' x hx
    exact (sr2h2y_lay S orig S.Fr.ξ pc r' x hx).2
  · -- hlayD
    intro pc r' x hx
    exact (sr2hpc_redge E S.sub S.Fr S.dat.lab (sr2h2y_lay S orig S.Fr.ξ pc r' x hx).1).1.symm
  · -- hlayAcc
    intro pc r' x hx
    obtain ⟨ho, hb, hr, hne⟩ :=
      sr2hpc_redge E S.sub S.Fr S.dat.lab (sr2h2y_lay S orig S.Fr.ξ pc r' x hx).1
    exact (sr2hpx_acc_iff S.Fr S.sub orig 0 Fin.elim0 _ x.2 x.1 ho.symm rfl).2
      ⟨hb.symm, hr.symm, fun h => hne h.symm⟩
  · -- hphase
    intro b b' P; rfl
  · -- hlayNodup
    intro pc r'
    have hrow := sr2h2y_piece_rows_sub E S.sub S.Fr S.dat.lab (S.keys2.get pc)
      (List.get_mem ((S.geo2 orig S.Fr.ξ).pcs pc).rows r')
    rw [sr2h2y_rowPcs_eq] at hrow
    obtain ⟨q, -, hq⟩ := List.mem_map.1 hrow
    show (((S.geo2 orig S.Fr.ξ).pcs pc).rows.get r').2.Nodup
    rw [← hq]
    exact sr2h2y_layCh_nodup E S.sub S.Fr S.dat.lab _ _ _ _
  · -- hcovEx
    intro b R D j i r hR hD hj hacc hL hey hrb hri
    obtain ⟨hb, hr, hne⟩ := (sr2hpx_acc_iff S.Fr S.sub orig 0 Fin.elim0 b D R hD hR).1 hacc
    obtain ⟨τ, hτ⟩ := sr2hpc_rcov E S.sub S.Fr S.dat.lab hlab' R D j hj hL hb.symm hr.symm
      (fun h => hne h.symm)
    have hi : i ∈ sr2hpcSlab E S.sub S.Fr S.dat.lab τ := by
      rw [← hri]
      exact sr2hpc_rslab E S.sub S.Fr S.dat.lab hτ j r hj hL (by rw [hri]; exact hey) hrb
    obtain ⟨k, hk, ⟨row, hrow, hxrow⟩, hjk, hik⟩ :=
      sr2h2y_covEx E S.sub S.Fr S.dat.lab hS.hpair hτ hj hL hi
    obtain ⟨pc, hpc⟩ : ∃ pc : Fin (S.geo2 orig S.Fr.ξ).nPc, S.keys2.get pc = k :=
      List.mem_iff_get.1 hk
    subst hpc
    have hjk' : j ∈ ((S.geo2 orig S.Fr.ξ).pcs pc).cols := hjk
    have hik' : i ∈ ((S.geo2 orig S.Fr.ξ).pcs pc).slab := hik
    obtain ⟨r', hr'⟩ := List.get_of_mem hrow
    obtain ⟨j', hj'⟩ := List.get_of_mem hjk'
    obtain ⟨i', hi'⟩ := List.get_of_mem hik'
    refine ⟨pc, r', j', i', ?_, hj', hi'⟩
    show (R, D) ∈ ((sr2hp2cPiece E S.sub S.Fr S.dat.lab (S.keys2.get pc)).rows.get r').2
    rw [hr']; exact hxrow
  · -- hcovInj
    rintro ⟨pc₁, r₁, j₁⟩ ⟨pc₂, r₂, j₂⟩ x i₁ i₂ r hx₁ hx₂ hJ - hI₁ hI₂ - hL
    dsimp only at hx₁ hx₂ hJ hI₁ hI₂ hL ⊢
    unfold Sr2hp2Geo.pcAct at hx₁ hx₂
    rw [List.mem_filter, decide_eq_true_iff] at hx₁ hx₂
    have hj : S.sub ((S.geo2 orig S.Fr.ξ).pcJ pc₁ j₁) = x.2.2 := hx₁.2
    have hk := sr2h2y_covKey E S.sub S.Fr S.dat.lab hS.hpair (k₁ := S.keys2.get pc₁)
      (k₂ := S.keys2.get pc₂) (i := E.readI r) (List.get_mem _ _) (List.get_mem _ _)
      (List.get_mem ((S.geo2 orig S.Fr.ξ).pcs pc₁).rows r₁) (List.get_mem ((S.geo2 orig S.Fr.ξ).pcs pc₂).rows r₂) hx₁.1 hx₂.1 hj hL
      (List.get_mem ((S.geo2 orig S.Fr.ξ).pcs pc₁).cols j₁) (by rw [hJ]; exact List.get_mem ((S.geo2 orig S.Fr.ξ).pcs pc₂).cols j₂)
      (by rw [← hI₁]; exact List.get_mem ((S.geo2 orig S.Fr.ξ).pcs pc₁).slab i₁)
      (by rw [← hI₂]; exact List.get_mem ((S.geo2 orig S.Fr.ξ).pcs pc₂).slab i₂)
    have hpc : pc₁ = pc₂ := (sr2h2y_keys_nodup E S.sub S.Fr S.dat.lab).get_inj_iff.1 hk
    subst hpc
    have hr : r₁ = r₂ := Fin.ext <|
      sr2h2y_covRow E S.sub S.Fr S.dat.lab (S.keys2.get pc₁) x _ _ r₁.isLt r₂.isLt hx₁.1 hx₂.1
    have hj' : j₁ = j₂ :=
      (List.nodup_iff_injective_get.1
        (sr2hpc_ch_nodup (sr2hpc_cols_nodup E S.sub S.Fr S.dat.lab _) _ _)) hJ
    subst hr; subst hj'; rfl

end Ok

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign: the debits rate over merged pieces (`ModSr2Hub2RateDebits`)

Its
proof never unfolds `locSteps` (the `DebCert` local-steps clause bounds `Σ locSteps` directly)
and `Sr2HubPiece2.steps`/`DebCert`/`sr2hbPieceProxy2` have the old shapes, so the same proof
(copied, names adapted) proves `sr2hb2_debitsRate`. Changes: the moment clause has **no padding
factor** `n^{pad}` (merged pieces pay it through their count), and the slack is
`sr2hb2Delta = 10⁻⁸` (`bill + δ₂ < srCeilExp2Q`; the bins rate has its own exponent, so nothing
else spends this margin).
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter


/-- The 12 charged endpoints of one moment, in base `n ≥ 1`, are at most `12 n^{bill + δ}`. -/
theorem sr2hr2_endpoints_le (hR : Sr2RootChargeOK) {ug : ℚ × ℚ} (hug : ug ∈ sr2plMoments)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ f : Fin 6,
      ((n : ℝ) ^ (((3 - ug.2 - srC2 * (srFamSaving2 f (srFamChargedL2 f) -
          ug.1 * srFamChargedL2 f) + sr2hb2Delta : ℚ) : ℝ)) +
        (n : ℝ) ^ (((3 - ug.2 - srC2 * (srFamSaving2 f (srFamStop2 f) -
          ug.1 * srFamStop2 f) + sr2hb2Delta : ℚ) : ℝ))) ≤
      12 * (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : ∀ f : Fin 6, ((n : ℝ) ^ (((3 - ug.2 - srC2 * (srFamSaving2 f (srFamChargedL2 f) -
          ug.1 * srFamChargedL2 f) + sr2hb2Delta : ℚ) : ℝ)) +
        (n : ℝ) ^ (((3 - ug.2 - srC2 * (srFamSaving2 f (srFamStop2 f) -
          ug.1 * srFamStop2 f) + sr2hb2Delta : ℚ) : ℝ))) ≤ 2 * (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) := by
    intro f
    have h1 := hR.1 ug hug f _ le_rfl (sr2hr_charged_le f)
    have h2 := hR.1 ug hug f _ (sr2hr_charged_le f) le_rfl
    have e1 := Real.rpow_le_rpow_of_exponent_le hn' (show (((3 - ug.2 - srC2 *
      (srFamSaving2 f (srFamChargedL2 f) - ug.1 * srFamChargedL2 f) + sr2hb2Delta : ℚ) : ℝ)) ≤
        ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) by exact_mod_cast (show _ ≤ _ by linarith [h1]))
    have e2 := Real.rpow_le_rpow_of_exponent_le hn' (show (((3 - ug.2 - srC2 *
      (srFamSaving2 f (srFamStop2 f) - ug.1 * srFamStop2 f) + sr2hb2Delta : ℚ) : ℝ)) ≤
        ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) by exact_mod_cast (show _ ≤ _ by linarith [h2]))
    linarith
  calc _ ≤ ∑ _f : Fin 6, 2 * (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) :=
        Finset.sum_le_sum fun f _ => hle f
    _ = _ := by simp; ring

/-- **R8 debits rate.** -/
theorem sr2hb2_debitsRate_done : stub_pi% @sr2hb2_debitsRate.stmt := by
  intro hR ε hε N0c stepsC C K hC0 hstep k
  have hbc : ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) + ε / 4 < ((srCeilExp2Q : ℚ) : ℝ) + ε / 2 := by
    have : ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) < ((srCeilExp2Q : ℚ) : ℝ) := by
      exact_mod_cast srCeil_gt_bill_add (δ := sr2hb2Delta) (by norm_num [sr2hb2Delta])
    linarith
  obtain ⟨eD, heD1, heD2⟩ := exists_rat_btwn hbc
  have hbill0 : (0 : ℝ) ≤ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) := by norm_num [srPrimaryBill2, sr2hb2Delta]
  have heD0 : (0 : ℝ) ≤ (eD : ℝ) := by linarith
  have heD0' : (0 : ℚ) ≤ eD := by exact_mod_cast heD0
  set A : ℝ := 8 * (32 + 24 * C) + 40 with hA
  have hA40 : 40 ≤ A := by rw [hA]; nlinarith
  refine ⟨Nat.ceil (2 * A), k + K, eD, heD0', by rw [srCeilExp2_eq]; exact heD2.le, ?_⟩
  intro E nPools p L hDC hN0
  obtain ⟨cls, xs, hchild, _htail, hmom, hloc⟩ := hDC
  set n := E.x.n with hn
  set Lg := Nat.log2 n with hLg
  set lk : ℝ := ((Lg + 1 : ℕ) : ℝ) ^ k with hlk
  set lK : ℝ := ((Lg + 1 : ℕ) : ℝ) ^ K with hlK
  have hlk1 : 1 ≤ lk := one_le_pow₀ (by norm_num)
  have hlK1 : 1 ≤ lK := one_le_pow₀ (by norm_num)
  set XD := (2 : ℝ) ^ ((Lg : ℝ) * (eD : ℝ)) with hXD
  have hXD1 : 1 ≤ XD := sr2hr_X_one_le Lg heD0
  have hBud := sr2hr_budget_ge (Nat.ceil (2 * A)) (k + K) n heD0'
  have hCA : 2 * A ≤ (Nat.ceil (2 * A) : ℝ) := Nat.le_ceil _
  rw [← hLg, ← hXD, pow_add, ← hlk, ← hlK] at hBud
  -- it suffices to bound the total by `A · lk · lK · XD`
  suffices hT : (∑ pc, (((L.pieces pc).steps stepsC : ℕ) : ℝ) + 32 * L.nPieces) + 40 ≤
      A * (lk * lK * XD) by
    have hfin : ((∑ pc, ((L.pieces pc).steps stepsC + 32) + 40 : ℕ) : ℝ) ≤
        (sr2plBudget (Nat.ceil (2 * A)) (k + K) eD n : ℝ) := by
      have e : ((∑ pc, ((L.pieces pc).steps stepsC + 32) + 40 : ℕ) : ℝ) =
          (∑ pc, (((L.pieces pc).steps stepsC : ℕ) : ℝ) + 32 * L.nPieces) + 40 := by
        push_cast; rw [Finset.sum_add_distrib]; simp; ring
      rw [e]
      have h0 : (0 : ℝ) ≤ lk * lK * XD := by positivity
      have := mul_le_mul_of_nonneg_right hCA h0
      nlinarith
    exact_mod_cast hfin
  have hprod1 : 1 ≤ lk * lK * XD := by
    have := mul_le_mul hlk1 hlK1 zero_le_one (by positivity)
    nlinarith
  -- local, tail and child parts
  have hsplit : ∀ pc, (((L.pieces pc).steps stepsC : ℕ) : ℝ) = ((L.pieces pc).locSteps : ℝ) +
      (if (L.pieces pc).tail = true then
        (1000 * ((L.pieces pc).R_rect + 1) * (E.x.n + E.x.q + 1) : ℝ)
      else (stepsC (L.pieces pc).N (L.pieces pc).f (L.pieces pc).e (L.pieces pc).IwM : ℝ)) := by
    intro pc
    unfold Sr2HubPiece2.steps
    split_ifs <;> push_cast <;> ring
  simp only [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite]
  have hfilt : Finset.univ.filter (fun pc => ¬ (L.pieces pc).tail = true) =
      Finset.univ.filter (fun pc => (L.pieces pc).tail = false) := by
    ext pc; simp
  rw [hfilt]
  set Sloc := ∑ pc, ((L.pieces pc).locSteps : ℝ)
  set Stail := ∑ pc ∈ Finset.univ.filter (fun pc => (L.pieces pc).tail = true),
    (1000 * ((L.pieces pc).R_rect + 1) * (E.x.n + E.x.q + 1) : ℝ)
  set Schild := ∑ pc ∈ Finset.univ.filter (fun pc => (L.pieces pc).tail = false),
    (stepsC (L.pieces pc).N (L.pieces pc).f (L.pieces pc).e (L.pieces pc).IwM : ℝ)
  have hloc0 : 0 ≤ Sloc := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have htail0 : 0 ≤ Stail := Finset.sum_nonneg fun _ _ => by positivity
  have hchild0 : 0 ≤ Schild := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · -- `n = 0`: no pieces
    have hz : (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) = 0 := by
      rw [hn0, Nat.cast_zero, Real.zero_rpow (by norm_num [srPrimaryBill2, sr2hb2Delta])]
    rw [hz, mul_zero] at hloc
    have hP0 : L.nPieces = 0 := by
      have : (L.nPieces : ℝ) ≤ 0 := by linarith
      exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le _)
    have hS : Schild = 0 := by
      simp only [Schild]
      apply Finset.sum_eq_zero; intro pc _; exact absurd pc.isLt (by omega)
    rw [hS]
    have : (L.nPieces : ℝ) = 0 := by exact_mod_cast hP0
    nlinarith
  · have hn1' : 1 ≤ n := hn1
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1'
    -- `n^{bill} ≤ 8 · X(bill)`
    have hnb : (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) ≤
        8 * (2 : ℝ) ^ ((Lg : ℝ) * ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)) := by
      refine (sr2hr_npow_le hn1' hbill0).trans ?_
      gcongr
      calc (2 : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) ≤ (2 : ℝ) ^ ((3 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [srPrimaryBill2, sr2hb2Delta])
        _ = 8 := by norm_num
    set Xb := (2 : ℝ) ^ ((Lg : ℝ) * ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)) with hXb
    set Xe := (2 : ℝ) ^ ((Lg : ℝ) * (ε / 4)) with hXe
    have hXe1 : 1 ≤ Xe := sr2hr_X_one_le Lg (by positivity)
    have hXbe : Xb * Xe ≤ XD := by
      rw [hXb, hXe, hXD, sr2hr_X_mul]; exact sr2hr_X_mono _ heD1.le
    -- child pieces
    have hprox0 : ∀ pc, 0 ≤ sr2hbPieceProxy2 (L.pieces pc) := by
      intro pc; unfold sr2hbPieceProxy2; positivity
    have hpc : ∀ pc ∈ Finset.univ.filter (fun pc => (L.pieces pc).tail = false),
        (stepsC (L.pieces pc).N (L.pieces pc).f (L.pieces pc).e (L.pieces pc).IwM : ℝ) ≤
          C * lK * Xe * (sr2hbPieceProxy2 (L.pieces pc)) := by
      intro pc hpc
      have htl : (L.pieces pc).tail = false := (Finset.mem_filter.1 hpc).2
      obtain ⟨hN, hxs, -, -, hfam⟩ := hchild pc htl
      rw [hxs] at hfam
      have h1 := hstep _ _ _ (L.pieces pc).IwM (hN0 pc htl) hfam
      have hNpos : 0 < (L.pieces pc).N := by rw [hN]; positivity
      rw [sr2hr_childCost_eq C K (ε / 4) hNpos] at h1
      have hrt := sr2hr_rootN n (r := ε / 4) (by positivity)
      rw [← hN] at hrt
      obtain ⟨hlog, hNe⟩ := hrt
      have hlog0 : 0 ≤ Real.log ((L.pieces pc).N : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (L.pieces pc).N := by exact_mod_cast hNpos
        have := Real.log_nonneg this; linarith
      have hlogK : (Real.log ((L.pieces pc).N : ℝ) + 1) ^ K ≤ lK := by
        rw [hlK]; push_cast; exact pow_le_pow_left₀ hlog0 hlog K
      have hpx : sr2hbPieceProxy2 (L.pieces pc) =
          (1 + ((L.pieces pc).IwM : ℝ) / ((L.pieces pc).N : ℝ) ^ (((srH2 -
            srExchRate (L.pieces pc).N (L.pieces pc).e - srFamOrder2 (L.pieces pc).f
            (srExchRate (L.pieces pc).N (L.pieces pc).e) : ℚ) : ℝ))) *
          ((L.pieces pc).N : ℝ) ^ (((srH2 - srExchRate (L.pieces pc).N (L.pieces pc).e -
            srFamSaving2 (L.pieces pc).f (srExchRate (L.pieces pc).N (L.pieces pc).e) : ℚ) : ℝ)) :=
        rfl
      rw [← hpx] at h1
      have hp0 := hprox0 pc
      have hNe0 : 0 ≤ ((L.pieces pc).N : ℝ) ^ (ε / 4) := by positivity
      calc _ ≤ C * (Real.log ((L.pieces pc).N : ℝ) + 1) ^ K * sr2hbPieceProxy2 (L.pieces pc) *
            ((L.pieces pc).N : ℝ) ^ (ε / 4) := h1
        _ ≤ C * lK * sr2hbPieceProxy2 (L.pieces pc) * Xe := by
            gcongr
        _ = C * lK * Xe * (sr2hbPieceProxy2 (L.pieces pc)) := by ring
    -- the two moment classes
    have hcls : (∑ pc ∈ Finset.univ.filter (fun pc => (L.pieces pc).tail = false),
        sr2hbPieceProxy2 (L.pieces pc)) ≤ 2 * (lk * (12 * (n : ℝ) ^
          ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ))) := by
      rw [← Finset.sum_fiberwise (Finset.univ.filter (fun pc => (L.pieces pc).tail = false)) cls]
      have hm : ∀ m : Fin 2, (∑ pc ∈ (Finset.univ.filter (fun pc => (L.pieces pc).tail = false)).filter
          (fun pc => cls pc = m), sr2hbPieceProxy2 (L.pieces pc)) ≤
          lk * (12 * (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)) := by
        intro m
        have hug : sr2plMoments.getD m.val (0, 0) ∈ sr2plMoments := by
          fin_cases m <;> simp [sr2plMoments]
        have h := hmom m _ hug rfl
        have hf : (Finset.univ.filter (fun pc => (L.pieces pc).tail = false)).filter
            (fun pc => cls pc = m) =
            Finset.univ.filter (fun pc => cls pc = m ∧ (L.pieces pc).tail = false) := by
          ext pc; simp [and_comm]
        rw [hf]
        refine h.trans ?_
        exact mul_le_mul_of_nonneg_left (sr2hr2_endpoints_le hR hug hn1') (by positivity)
      calc _ ≤ ∑ _m : Fin 2, lk * (12 * (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)) :=
            Finset.sum_le_sum fun m _ => hm m
        _ = _ := by simp
    have hSchild : Schild ≤ C * lK * Xe * (2 * (lk * (12 * (n : ℝ) ^
        ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)))) := by
      calc Schild ≤ ∑ pc ∈ Finset.univ.filter (fun pc => (L.pieces pc).tail = false),
            C * lK * Xe * (sr2hbPieceProxy2 (L.pieces pc)) :=
            Finset.sum_le_sum hpc
        _ = C * lK * Xe * ∑ pc ∈ Finset.univ.filter (fun pc => (L.pieces pc).tail = false),
            (sr2hbPieceProxy2 (L.pieces pc)) := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hcls (by positivity)
    have hnP0 : (0 : ℝ) ≤ L.nPieces := Nat.cast_nonneg _
    have hnbX : (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) * Xe ≤ 8 * XD := by
      calc _ ≤ 8 * Xb * Xe := mul_le_mul_of_nonneg_right hnb (by positivity)
        _ = 8 * (Xb * Xe) := by ring
        _ ≤ 8 * XD := by linarith
    have hnb0 : 0 ≤ (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) := by positivity
    -- final linear combination
    clear_value Sloc Stail Schild Xb Xe XD lk lK
    have hnbXe : (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) ≤ 8 * XD :=
      le_trans (le_mul_of_one_le_right hnb0 hXe1) hnbX
    set P := lk * lK * XD with hP
    have hP0 : 0 ≤ P := by positivity
    have h2 : lk * (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) ≤ 8 * P := by
      calc lk * (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) ≤ lk * (8 * XD) :=
            mul_le_mul_of_nonneg_left hnbXe (by positivity)
        _ ≤ lK * (lk * (8 * XD)) := le_mul_of_one_le_left (by positivity) hlK1
        _ = 8 * P := by rw [hP]; ring
    have hL2 : Schild ≤ 192 * (C * P) := by
      refine hSchild.trans ?_
      have e : C * lK * Xe * (2 * (lk * (12 * (n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)))) =
          24 * C * (lk * lK) * ((n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ) * Xe) := by ring
      rw [e]
      have h0 : 0 ≤ 24 * C * (lk * lK) := by positivity
      calc _ ≤ 24 * C * (lk * lK) * (8 * XD) := mul_le_mul_of_nonneg_left hnbX h0
        _ = 192 * (C * P) := by rw [hP]; ring
    have hAP : A * P = 256 * P + 192 * (C * P) + 40 * P := by rw [hA]; ring
    rw [hAP]
    have hloc' : (L.nPieces : ℝ) + Sloc + Stail ≤ 8 * P := hloc.trans h2
    linarith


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
# Hub redesign, root moment: merged pieces per tuple (`ModSr2Hub2RootMomCnt`)

Prefix `sr2h2mn`. For tuple `τ`, with `K = NCh(cols τ, bC)`, `bR`, and `cap = N^{1−ν}`, the keys
of `τ` number at most `Σ_{cc < 2K} NCh(rowPcs(cc/2), bR)` (`sr2h2mn_keys_le`), and

`Σ_{cc < 2K} NCh(rowPcs(cc/2), bR) ≤ 2K + 2·(K·|blocks τ| + mass τ / cap) / bR`
(**`sr2h2mn_cnt_le`**),

where `mass τ = Σ_{(R,D) ∈ rows τ} Σ_{j, sub j = D.2} |L(D.1, j)|` (`sr2h2mnMass`).
`sr2h2mn_mass_le` identifies it with the edge mass of tuple `τ` (pair-level labelling).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Generic list lemmas -/

theorem sr2h2mn_take_sum {α : Type*} (l : List α) (f : α → ℕ) (b : ℕ) : ∀ k : ℕ,
    ∑ c ∈ range k, ((sr2hpcCh l b c).map f).sum = ((l.take (k * b)).map f).sum
  | 0 => by simp
  | k + 1 => by
    rw [sum_range_succ, sr2h2mn_take_sum l f b k, Nat.add_mul, one_mul, List.take_add,
      List.map_append, List.sum_append]
    rfl

/-- Chunks partition the list. -/
theorem sr2h2mn_chunk_sum {α : Type*} (l : List α) (f : α → ℕ) {b : ℕ} (hb : 0 < b) :
    ∑ c ∈ range (sr2hpcNCh l b), ((sr2hpcCh l b c).map f).sum = (l.map f).sum := by
  rw [sr2h2mn_take_sum, List.take_of_length_le]
  have := Nat.lt_div_mul_add (a := l.length + b - 1) hb
  unfold sr2hpcNCh; omega

theorem sr2h2mn_filter_ite {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum = (l.map fun x => if p x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => by_cases ha : p a <;> simp [ha, ih]

theorem sr2h2mn_filter_zero {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ)
    (h : ∀ x ∈ l, p x = false → f x = 0) : ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    by_cases ha : p a = true
    · simp [ha, ih']
    · have h0 := h a List.mem_cons_self (by simpa using ha)
      simp [ha, ih', h0]

theorem sr2h2mn_sum_comm {α β : Type*} (l : List α) (s : Finset β) (g : β → α → ℕ) :
    ∑ v ∈ s, (l.map (g v)).sum = (l.map fun x => ∑ v ∈ s, g v x).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [sum_add_distrib, ih]

/-- Fibres over the distinct keys. -/
theorem sr2h2mn_fiber {α β : Type*} [DecidableEq β] (l : List α) (k : α → β) (φ : α → ℕ) :
    ((l.map k).dedup.map fun v => ((l.filter fun x => decide (k x = v)).map φ).sum).sum =
      (l.map φ).sum := by
  rw [← List.sum_toFinset _ (List.nodup_dedup _)]
  simp_rw [sr2h2mn_filter_ite]
  rw [sr2h2mn_sum_comm]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp only [decide_eq_true_eq]
  rw [Finset.sum_ite_eq, if_pos (List.mem_toFinset.2 (List.mem_dedup.2 (List.mem_map_of_mem hx)))]

/-- `⌈a/b⌉ ≤ a/b + 1`. -/
theorem sr2h2mn_nch_le {α : Type*} (l : List α) {b : ℕ} (hb : 0 < b) :
    (sr2hpcNCh l b : ℝ) ≤ (l.length : ℝ) / b + 1 := by
  unfold sr2hpcNCh
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  calc (((l.length + b - 1) / b : ℕ) : ℝ) ≤ ((l.length + b - 1 : ℕ) : ℝ) / b := Nat.cast_div_le
    _ ≤ ((l.length : ℝ) + b) / b := by
        gcongr; exact_mod_cast (by omega : l.length + b - 1 ≤ l.length + b)
    _ = (l.length : ℝ) / b + 1 := by field_simp

theorem sr2h2mn_range_two (φ : ℕ → ℝ) : ∀ K : ℕ,
    ∑ cc ∈ range (2 * K), φ (cc / 2) = 2 * ∑ c ∈ range K, φ c
  | 0 => by simp
  | K + 1 => by
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sr2h2mn_range_two φ K, sum_range_succ]
    have h1 : (2 * K) / 2 = K := by omega
    have h2 : (2 * K + 1) / 2 = K := by omega
    rw [h1, h2]; ring

/-! ## 2. Pieces per tuple -/

section Cnt

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- **Donor mass of tuple `τ`** over its rows. -/
noncomputable def sr2h2mnMass (τ : ℕ) : ℕ :=
  ((sr2hpcRows E sub Fr lab τ).map fun x =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin E.x.n => sub j = x.2.2),
      ((rootInstOfListInst E.x E.w).L x.2.1 j).card).sum

theorem sr2h2mn_cap_pos (P : Sr2hpyPar E) : 0 < sr2hp2cCap E P := by
  unfold sr2hp2cCap srExpSizeExact; positivity

theorem sr2h2mn_rowPcs_len (τ c : ℕ) :
    (sr2hp2cRowPcs E sub Fr lab τ c).length =
      ((sr2hp2cBlocks E sub Fr lab τ).map (sr2hp2cNRP E sub Fr lab τ c)).sum := by
  unfold sr2hp2cRowPcs
  rw [List.length_flatMap]
  simp

theorem sr2h2mn_nrp_le (τ c : ℕ) (v : Fin E.x.n) :
    (sr2hp2cNRP E sub Fr lab τ c v : ℝ) ≤
      1 + (sr2hp2cMassV E sub Fr lab τ c v : ℝ) / sr2hp2cCap E (sr2hpcParT E lab τ) := by
  unfold sr2hp2cNRP
  split_ifs
  · have : (0 : ℝ) ≤ (sr2hp2cMassV E sub Fr lab τ c v : ℝ) / sr2hp2cCap E (sr2hpcParT E lab τ) := by
      positivity
    simp only [CharP.cast_eq_zero]; linarith
  · push_cast
    have := Nat.cast_div_le (α := ℝ) (m := sr2hp2cMassV E sub Fr lab τ c v)
      (n := sr2hp2cCap E (sr2hpcParT E lab τ))
    linarith

/-- Mass of a layer on a column chunk, as a sum over the chunk. -/
theorem sr2h2mn_mass_eq (τ c : ℕ) (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :
    sr2hp2cMass E sub Fr lab τ c x =
      ((sr2hp2cColCh E sub Fr lab τ c).map fun j =>
        if sub j = x.2.2 then ((rootInstOfListInst E.x E.w).L x.2.1 j).card else 0).sum := by
  unfold sr2hp2cMass
  rw [sr2h2mn_filter_ite]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  by_cases h : sub j = x.2.2 <;> simp [h]

/-- Inactive layers carry no mass on the chunk. -/
theorem sr2h2mn_massV_eq (τ c : ℕ) (v : Fin E.x.n) :
    sr2hp2cMassV E sub Fr lab τ c v =
      (((sr2hpcRows E sub Fr lab τ).filter fun x => decide (x.1.1 = v)).map
        (sr2hp2cMass E sub Fr lab τ c)).sum := by
  have e : sr2hp2cLays E sub Fr lab τ c v =
      ((sr2hpcRows E sub Fr lab τ).filter fun x => decide (x.1.1 = v)).filter
        (fun x => (sr2hp2cColCh E sub Fr lab τ c).any fun j => sr2hpcEn E sub x.2 j) := by
    unfold sr2hp2cLays; rw [List.filter_filter]; congr 1; funext x; exact Bool.and_comm _ _
  unfold sr2hp2cMassV; rw [e]
  refine sr2h2mn_filter_zero _ _ _ fun x _ hx => ?_
  rw [sr2h2mn_mass_eq]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
  by_cases hs : sub j = x.2.2
  · rw [if_pos hs]
    by_contra hne
    have hne' : ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty :=
      Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
    have : (sr2hp2cColCh E sub Fr lab τ c).any (fun j => sr2hpcEn E sub x.2 j) = true :=
      List.any_eq_true.2 ⟨j, hj, by simp [sr2hpcEn, hs, hne']⟩
    rw [this] at hx; exact Bool.noConfusion hx
  · rw [if_neg hs]

/-- Summing the chunk masses of all blocks gives the layer masses. -/
theorem sr2h2mn_massV_sum (τ c : ℕ) :
    ((sr2hp2cBlocks E sub Fr lab τ).map (sr2hp2cMassV E sub Fr lab τ c)).sum =
      ((sr2hpcRows E sub Fr lab τ).map (sr2hp2cMass E sub Fr lab τ c)).sum := by
  rw [List.map_congr_left fun v _ => sr2h2mn_massV_eq E sub Fr lab τ c v]
  exact sr2h2mn_fiber (sr2hpcRows E sub Fr lab τ)
    (fun x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub) => x.1.1) _

/-- Summing a layer's mass over the column chunks. -/
theorem sr2h2mn_mass_chunks (τ : ℕ) (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :
    ∑ c ∈ range (sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))),
        sr2hp2cMass E sub Fr lab τ c x ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin E.x.n => sub j = x.2.2),
        ((rootInstOfListInst E.x E.w).L x.2.1 j).card := by
  simp_rw [sr2h2mn_mass_eq]
  unfold sr2hp2cColCh
  rw [sr2h2mn_chunk_sum _ _ (sr2hpc_BC_pos _), ← List.sum_toFinset _ (sr2hpc_cols_nodup E sub Fr lab τ),
    Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem sr2h2mn_list_le {α : Type*} (l : List α) (f g : α → ℕ) {cap : ℝ}
    (h : ∀ v ∈ l, (f v : ℝ) ≤ 1 + (g v : ℝ) / cap) :
    ((l.map f).sum : ℝ) ≤ l.length + ((l.map g).sum : ℝ) / cap := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_div] at *
    linarith

/-- **Packed rows over all column chunks.** -/
theorem sr2h2mn_rows_sum (τ : ℕ) :
    ∑ c ∈ range (sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))),
        ((sr2hp2cRowPcs E sub Fr lab τ c).length : ℝ) ≤
      (sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ)) : ℝ) *
          (sr2hp2cBlocks E sub Fr lab τ).length +
        (sr2h2mnMass E sub Fr lab τ : ℝ) / sr2hp2cCap E (sr2hpcParT E lab τ) := by
  set K := sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))
  set cap := sr2hp2cCap E (sr2hpcParT E lab τ)
  have hcap : (0 : ℝ) < cap := by exact_mod_cast sr2h2mn_cap_pos E _
  have h1 : ∀ c, ((sr2hp2cRowPcs E sub Fr lab τ c).length : ℝ) ≤
      (sr2hp2cBlocks E sub Fr lab τ).length +
        (((sr2hpcRows E sub Fr lab τ).map (sr2hp2cMass E sub Fr lab τ c)).sum : ℝ) / cap := by
    intro c
    rw [sr2h2mn_rowPcs_len, ← sr2h2mn_massV_sum]
    exact sr2h2mn_list_le _ _ _ fun v _ => sr2h2mn_nrp_le E sub Fr lab τ c v
  have h2 : ∑ c ∈ range K, ((sr2hpcRows E sub Fr lab τ).map (sr2hp2cMass E sub Fr lab τ c)).sum ≤
      sr2h2mnMass E sub Fr lab τ := by
    rw [sr2h2mn_sum_comm]
    unfold sr2h2mnMass
    exact List.sum_le_sum fun x _ => sr2h2mn_mass_chunks E sub Fr lab τ x
  have h2' : (∑ c ∈ range K,
      (((sr2hpcRows E sub Fr lab τ).map (sr2hp2cMass E sub Fr lab τ c)).sum : ℝ)) ≤
      sr2h2mnMass E sub Fr lab τ := by exact_mod_cast h2
  calc ∑ c ∈ range K, ((sr2hp2cRowPcs E sub Fr lab τ c).length : ℝ)
      ≤ ∑ c ∈ range K, ((sr2hp2cBlocks E sub Fr lab τ).length +
          (((sr2hpcRows E sub Fr lab τ).map (sr2hp2cMass E sub Fr lab τ c)).sum : ℝ) / cap) :=
        sum_le_sum fun c _ => h1 c
    _ = (K : ℝ) * (sr2hp2cBlocks E sub Fr lab τ).length + (∑ c ∈ range K,
          (((sr2hpcRows E sub Fr lab τ).map (sr2hp2cMass E sub Fr lab τ c)).sum : ℝ)) / cap := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_div]
    _ ≤ _ := by gcongr

/-- **Pieces per tuple, the count.** -/
theorem sr2h2mn_cnt_le (τ : ℕ) :
    ∑ cc ∈ range (2 * sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))),
        (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ (cc / 2)) (sr2hpcBR (sr2hpcParT E lab τ)) : ℝ) ≤
      2 * (sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ)) : ℝ) +
        2 * ((sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ)) : ℝ) *
            (sr2hp2cBlocks E sub Fr lab τ).length +
          (sr2h2mnMass E sub Fr lab τ : ℝ) / sr2hp2cCap E (sr2hpcParT E lab τ)) /
          sr2hpcBR (sr2hpcParT E lab τ) := by
  set K := sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))
  set bR := sr2hpcBR (sr2hpcParT E lab τ)
  have hbR : (0 : ℝ) < bR := by exact_mod_cast sr2hpc_BR_pos _
  rw [sr2h2mn_range_two (fun c => (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ c) bR : ℝ)) K]
  have h := sr2h2mn_rows_sum E sub Fr lab τ
  calc 2 * ∑ c ∈ range K, (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ c) bR : ℝ)
      ≤ 2 * ∑ c ∈ range K, (((sr2hp2cRowPcs E sub Fr lab τ c).length : ℝ) / bR + 1) := by
        gcongr with c; exact sr2h2mn_nch_le _ (sr2hpc_BR_pos _)
    _ = 2 * K + 2 * (∑ c ∈ range K, ((sr2hp2cRowPcs E sub Fr lab τ c).length : ℝ)) / bR := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div]; ring
    _ ≤ _ := by gcongr

theorem sr2h2mn_flatMap_sum {α β : Type*} (l : List α) (F : α → List β) (g : β → ℝ) :
    ((l.flatMap F).map g).sum = (l.map fun a => ((F a).map g).sum).sum := by
  rw [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]; rfl

theorem sr2h2mn_range_sum (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem sr2h2mn_filterMap_le {α β : Type*} (l : List α) (F : α → Option β) (g : β → ℝ) (c : ℝ)
    (hg : ∀ a b, F a = some b → g b ≤ c) (h0 : 0 ≤ c) :
    ((l.filterMap F).map g).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.filterMap_cons]
    cases hF : F a with
    | none => simp only [List.length_cons]; push_cast; linarith
    | some b =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast; linarith [hg a b hF]

/-- **Keys by tuple**: a sum over the merged pieces of a nonnegative function of the tuple. -/
theorem sr2h2mn_keys_le (h : Fin lab.nT → ℝ) (h0 : ∀ τ, 0 ≤ h τ) :
    ∑ pc : Fin (sr2hp2cKeys E sub Fr lab).length, h ((sr2hp2cKeys E sub Fr lab).get pc).1 ≤
      ∑ τ : Fin lab.nT, h τ *
        ∑ cc ∈ range (2 * sr2hpcNCh (sr2hpcCols E sub Fr lab τ.val)
            (sr2hpcBC (sr2hpcParT E lab τ.val))),
          (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ.val (cc / 2))
            (sr2hpcBR (sr2hpcParT E lab τ.val)) : ℝ) := by
  have e1 : ∑ pc : Fin (sr2hp2cKeys E sub Fr lab).length, h ((sr2hp2cKeys E sub Fr lab).get pc).1 =
      ((sr2hp2cKeys E sub Fr lab).map fun k => h k.1).sum := by
    simp only [List.get_eq_getElem]
    exact Fin.sum_univ_fun_getElem _ (fun k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ => h k.1)
  rw [e1]
  unfold sr2hp2cKeys
  rw [sr2h2mn_flatMap_sum (g := fun k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ => h k.1),
    ← Fin.sum_univ_def]
  refine sum_le_sum fun τ _ => ?_
  rw [sr2h2mn_flatMap_sum, sr2h2mn_range_sum, mul_sum]
  refine sum_le_sum fun cc _ => ?_
  have := sr2h2mn_filterMap_le (List.range (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ.val (cc / 2))
      (sr2hpcBR (sr2hpcParT E lab τ.val))))
    (fun cr => (sr2hp2cTag E sub Fr lab τ.val cr cc).map fun b => (τ, b, cr, cc))
    (fun k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ => h k.1) (h τ) (fun a b hb => by
      obtain ⟨b', -, rfl⟩ := Option.map_eq_some_iff.1 hb
      exact le_rfl) (h0 τ)
  rw [List.length_range] at this
  linarith

/-- **The donor mass of a tuple is its edge mass** (pair-level labelling). -/
theorem sr2h2mn_mass_edges (hpair : Sr2lakEtupPair sub lab) (τ : ℕ) :
    sr2h2mnMass E sub Fr lab τ =
      ∑ x ∈ (sr2lcEdges (rootInstOfListInst E.x E.w) sub Fr.F).filter (fun x => lab.etup x = τ),
        ((rootInstOfListInst E.x E.w).L x.1 x.2.1).card := by
  classical
  set inst := rootInstOfListInst E.x E.w
  unfold sr2h2mnMass
  rw [← List.sum_toFinset _ (sr2hpc_rows_nodup E sub Fr lab τ)]
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun a _ _ => (a.1.2.1, a.2, a.1.1.1, a.1.1.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x, j⟩ h₁ h₂
    obtain ⟨hx, -⟩ := Finset.mem_product.1 h₁
    have hx' := List.mem_toFinset.1 hx
    have hs : sub j = x.2.2 := by by_contra h; exact h₂ (if_neg h)
    have hL : (inst.L x.2.1 j).Nonempty := by
      rw [if_pos hs] at h₂; exact Finset.card_pos.1 (Nat.pos_of_ne_zero h₂)
    obtain ⟨hb, hr, hne, -⟩ := (sr2hpc_mem_rows E sub Fr lab).1 hx'
    have ht := (sr2hpc_rtup E sub Fr lab hpair hx' j hs hL).2
    have hD : (x.2.1, sub j) = x.2 := by rw [hs]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hL, ?_, ?_, ?_⟩
    · show (x.2.1, sub j) ≠ x.1
      rw [hD]; exact fun h => hne (h.symm)
    · show Fr.F.bin (x.2.1, sub j) = Fr.F.bin x.1
      rw [hD]; exact hb.symm
    · show Fr.F.row (x.2.1, sub j) = Fr.F.row x.1
      rw [hD]; exact hr.symm
  · rintro ⟨x, j⟩ h₁ h₂ ⟨y, j'⟩ h₁' h₂' he
    have hs : sub j = x.2.2 := by by_contra h; exact h₂ (if_neg h)
    have hs' : sub j' = y.2.2 := by by_contra h; exact h₂' (if_neg h)
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3, h4⟩ := he
    subst h2
    have : x = y := by
      obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
      obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
      simp only at h1 h3 h4 hs hs'
      subst h1 h3 h4
      rw [← hs, ← hs']
    rw [this]
  · rintro ⟨v, j, r, s⟩ hb h₂
    obtain ⟨-, hL, hne, hbin, hrow⟩ := Finset.mem_filter.1 hb
    have ht : lab.etup (v, j, r, s) = τ := by by_contra h; exact h₂ (if_neg h)
    refine ⟨(((r, s), (v, sub j)), j), ?_, ?_, rfl⟩
    · refine Finset.mem_product.2 ⟨List.mem_toFinset.2 ((sr2hpc_mem_rows E sub Fr lab).2
        ⟨hbin.symm, hrow.symm, fun h => hne h.symm, j, (sr2hpc_en_iff E sub).2 ⟨rfl, hL⟩, ht⟩),
        Finset.mem_univ _⟩
    · simp only [if_pos rfl]; rw [if_pos ht] at h₂; exact h₂
  · rintro ⟨x, j⟩ h₁ h₂
    have hs : sub j = x.2.2 := by by_contra h; exact h₂ (if_neg h)
    have hx' := List.mem_toFinset.1 (Finset.mem_product.1 h₁).1
    have hL : (inst.L x.2.1 j).Nonempty := by
      rw [if_pos hs] at h₂; exact Finset.card_pos.1 (Nat.pos_of_ne_zero h₂)
    have ht := (sr2hpc_rtup E sub Fr lab hpair hx' j hs hL).2
    simp only [if_pos hs]
    rw [if_pos ht]

end Cnt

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
# Hub redesign, root moment: mass of a packed row (`ModSr2Hub2RootMomRow`)

Prefix `sr2h2mr`. A mass chunk `sr2hp2cMCh m cap l cl` has total mass `≤ cap + Mx` when every
element has mass `≤ Mx` (**`sr2h2mr_mch_le`**). With `Mx ≤ bC ≤ cap` this is the row mass
`< 2·cap` of a merged piece.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section MCh

variable {α : Type*} (m : α → ℕ) (cap cl Mx : ℕ)

/-- Mass of the elements tagged `cl`, from accumulator `acc`. -/
def sr2h2mrS (l : List α) (acc : ℕ) : ℕ :=
  (((sr2hp2cTagM m cap l acc).filter fun y => decide (y.2 = cl)).map fun y => m y.1).sum

theorem sr2h2mr_S_cons (y : α) (t : List α) (acc : ℕ) :
    sr2h2mrS m cap cl (y :: t) acc =
      (if acc / cap = cl then m y else 0) + sr2h2mrS m cap cl t (acc + m y) := by
  unfold sr2h2mrS
  simp only [sr2hp2cTagM, List.filter_cons]
  by_cases h : acc / cap = cl <;> simp [h]

theorem sr2h2mr_S_zero (hcap : 0 < cap) (l : List α) (acc : ℕ) (hacc : (cl + 1) * cap ≤ acc) :
    sr2h2mrS m cap cl l acc = 0 := by
  induction l generalizing acc with
  | nil => rfl
  | cons y t ih =>
    rw [sr2h2mr_S_cons, ih _ (by omega), if_neg]
    intro h
    have := Nat.div_mul_le_self acc cap
    have := (Nat.le_div_iff_mul_le hcap).2 hacc
    omega

theorem sr2h2mr_S_le (hcap : 0 < cap) (l : List α) (hM : ∀ y ∈ l, m y ≤ Mx) (acc : ℕ)
    (hacc : acc < (cl + 1) * cap) :
    sr2h2mrS m cap cl l acc + max acc (cl * cap) ≤ (cl + 1) * cap + Mx := by
  induction l generalizing acc with
  | nil =>
    simp only [sr2h2mrS, sr2hp2cTagM, List.filter_nil, List.map_nil, List.sum_nil, zero_add]
    have : cl * cap ≤ (cl + 1) * cap := Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  | cons y t ih =>
    have hy := hM y List.mem_cons_self
    have ih' := ih fun z hz => hM z (List.mem_cons_of_mem _ hz)
    rw [sr2h2mr_S_cons]
    have hL : cl * cap ≤ (cl + 1) * cap := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hdiv : acc / cap = cl ↔ cl * cap ≤ acc := by
      constructor
      · intro h; rw [← h]; exact Nat.div_mul_le_self acc cap
      · intro h
        have h1 : cl ≤ acc / cap := (Nat.le_div_iff_mul_le hcap).2 h
        have h2 : acc / cap < cl + 1 := (Nat.div_lt_iff_lt_mul hcap).2 hacc
        omega
    by_cases hc : cl * cap ≤ acc
    · rw [if_pos (hdiv.2 hc)]
      by_cases hF : (cl + 1) * cap ≤ acc + m y
      · rw [sr2h2mr_S_zero m cap cl hcap t _ hF]; omega
      · have := ih' (acc + m y) (by omega); omega
    · rw [if_neg (fun h => hc (hdiv.1 h))]
      by_cases hF : (cl + 1) * cap ≤ acc + m y
      · rw [sr2h2mr_S_zero m cap cl hcap t _ hF]; omega
      · have := ih' (acc + m y) (by omega); omega

/-- **Mass of a chunk**: `≤ cap + Mx`. -/
theorem sr2h2mr_mch_le (hcap : 0 < cap) (l : List α) (hM : ∀ y ∈ l, m y ≤ Mx) :
    ((sr2hp2cMCh m cap l cl).map m).sum ≤ cap + Mx := by
  have h := sr2h2mr_S_le m cap cl Mx hcap l hM 0 (by positivity)
  have e : ((sr2hp2cMCh m cap l cl).map m).sum = sr2h2mrS m cap cl l 0 := by
    unfold sr2hp2cMCh sr2h2mrS; rw [List.map_map]; rfl
  rw [e]
  have : (cl + 1) * cap = cl * cap + cap := by ring
  have : max 0 (cl * cap) = cl * cap := max_eq_right (Nat.zero_le _)
  omega

end MCh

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
# Hub redesign, root moment: candidate occurrences of a merged piece (`ModSr2Hub2RootMomCand`)

Prefix `sr2h2md`.
* `sr2h2md_cand_le` (any merged geometry): `pcCand2 ≤ (Σ_{rows} Σ_{layers} LM)·n`, using
  `|E(v,i)| ≤ 1` at the root (`sr2h2md_root_E_card`).
* **`sr2h2md_cand_canon`** (canonical pieces of a selection): `pcCand2 ≤ bR·(cap + bC)·n`, with
  `bR = N^{1−x}`, `cap = N^{1−ν}`, `bC = N^{1−ν−x}` of the piece's tuple. Uses the mass chunks
  (`sr2h2mr_mch_le`) and `|L(v,j)| ≤ 1` (`sr2h2md_root_L_card`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2h2md_root_E_card (x : ListInst) (w : ℕ) (v i : Fin x.n) :
    ((rootInstOfListInst x w).E v i).card ≤ 1 := by
  unfold rootInstOfListInst SrListInst.ofRoot
  dsimp only
  split_ifs <;> simp

theorem sr2h2md_root_L_card (x : ListInst) (w : ℕ) (v j : Fin x.n) :
    ((rootInstOfListInst x w).L v j).card ≤ 1 := by
  unfold rootInstOfListInst SrListInst.ofRoot
  dsimp only
  split_ifs <;> simp

section Gen

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)

/-- Mass of a layer on the piece's columns. -/
def sr2h2mdLM (x : G.Lay) : ℕ :=
  ∑ j' : Fin (G.pcs pc).cols.length,
    if G.base.sub (G.pcJ pc j') = x.2.2 then
      ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).card else 0

theorem sr2h2md_cand_le :
    G.pcCand2 pc ≤ (∑ r' : Fin (G.pcs pc).rows.length,
      ((G.pcLay pc r').map (sr2h2mdLM G pc)).sum) * E.x.n := by
  unfold Sr2hp2Geo.pcCand2
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r' _ => ?_
  have e : ((G.pcLay pc r').map (sr2h2mdLM G pc)).sum = ∑ j' : Fin (G.pcs pc).cols.length,
      ((G.pcAct pc r' j').map fun x =>
        ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).card).sum := by
    symm
    simp only [Sr2hp2Geo.pcAct, sr2h2mn_filter_ite]
    rw [sr2h2mn_sum_comm]
    unfold sr2h2mdLM
    congr 1
    refine List.map_congr_left fun x _ => Finset.sum_congr rfl fun j' _ => ?_
    by_cases h : G.base.sub (G.pcJ pc j') = x.2.2 <;> simp [h]
  rw [e, Finset.sum_mul]
  refine Finset.sum_le_sum fun j' _ => ?_
  set A := ((G.pcAct pc r' j').map fun x =>
    ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).card).sum
  calc (∑ i : Fin E.x.n, if srRootEyMask E.x i (G.pcJ pc j') = true then
        A * ((rootInstOfListInst E.x E.w).E (G.pcV pc r') i).card else 0)
      ≤ ∑ _i : Fin E.x.n, A := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · calc A * ((rootInstOfListInst E.x E.w).E (G.pcV pc r') i).card ≤ A * 1 :=
                Nat.mul_le_mul_left _ (sr2h2md_root_E_card _ _ _ _)
            _ = A := mul_one _
        · exact Nat.zero_le _
    _ = A * E.x.n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

end Gen

section Canon

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- Layer mass bound: `mass_c(x) ≤ bC`. -/
theorem sr2h2md_mass_le (τ c : ℕ) (x : (Fin E.x.n × Fin S.nSub) × (Fin E.x.n × Fin S.nSub)) :
    sr2hp2cMass E S.sub S.Fr S.dat.lab τ c x ≤ sr2hpcBC (sr2hpcParT E S.dat.lab τ) := by
  rw [sr2h2mn_mass_eq]
  unfold sr2hp2cColCh
  refine le_trans ?_ (sr2hpc_ch_len (sr2hpcCols E S.sub S.Fr S.dat.lab τ) _ c)
  calc _ ≤ ((sr2hpcCh (sr2hpcCols E S.sub S.Fr S.dat.lab τ) (sr2hpcBC (sr2hpcParT E S.dat.lab τ))
        c).map fun _ => 1).sum := by
        refine List.sum_le_sum fun j _ => ?_
        split_ifs
        · exact sr2h2md_root_L_card _ _ _ _
        · exact Nat.zero_le _
    _ = _ := by simp

/-- **Candidate occurrences of a canonical merged piece.** -/
theorem sr2h2md_cand_canon {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))
    (pc : Fin S.nPc2) :
    (S.geo2 orig ξ).pcCand2 pc ≤
      sr2hpcBR (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) *
        (sr2hp2cCap E (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val) +
          sr2hpcBC (sr2hpcParT E S.dat.lab (S.keys2.get pc).1.val)) * E.x.n := by
  set G := S.geo2 orig ξ
  set k := S.keys2.get pc with hk
  set τ := k.1.val
  set c := k.2.2.2 / 2
  set bR := sr2hpcBR (sr2hpcParT E S.dat.lab τ)
  set bC := sr2hpcBC (sr2hpcParT E S.dat.lab τ)
  set cap := sr2hp2cCap E (sr2hpcParT E S.dat.lab τ)
  have hrows : (G.pcs pc).rows = sr2hp2cRowsK E S.sub S.Fr S.dat.lab τ k.2.2.1 k.2.2.2 := rfl
  have hcols : (G.pcs pc).cols = sr2hp2cColCh E S.sub S.Fr S.dat.lab τ c := rfl
  have hcap : 0 < cap := sr2h2mn_cap_pos E _
  -- each row
  have hrow : ∀ r' : Fin (G.pcs pc).rows.length,
      ((G.pcLay pc r').map (sr2h2mdLM G pc)).sum ≤ cap + bC := by
    intro r'
    have hmem : (G.pcs pc).rows.get r' ∈ sr2hp2cRowPcs E S.sub S.Fr S.dat.lab τ c := by
      have h : (G.pcs pc).rows.get r' ∈ (G.pcs pc).rows := List.get_mem _ _
      exact sr2hpc_ch_sub (sr2hp2cRowPcs E S.sub S.Fr S.dat.lab τ c) _ k.2.2.1 h
    unfold sr2hp2cRowPcs at hmem
    obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 hmem
    obtain ⟨cl, -, hcl⟩ := List.mem_map.1 hv
    have hlay : G.pcLay pc r' = sr2hp2cLayCh E S.sub S.Fr S.dat.lab τ c v cl := by
      unfold Sr2hp2Geo.pcLay; rw [← hcl]
    have hLM : ∀ x : (Fin E.x.n × Fin S.nSub) × (Fin E.x.n × Fin S.nSub),
        sr2h2mdLM G pc x = sr2hp2cMass E S.sub S.Fr S.dat.lab τ c x := by
      intro x
      refine Eq.trans ?_ (sr2h2mn_mass_eq E S.sub S.Fr S.dat.lab τ c x).symm
      unfold sr2h2mdLM Sr2hp2Geo.pcJ
      exact Fin.sum_univ_fun_getElem (sr2hp2cColCh E S.sub S.Fr S.dat.lab τ c) (fun j =>
        if S.sub j = x.2.2 then ((rootInstOfListInst E.x E.w).L x.2.1 j).card else 0)
    have e2 : ((G.pcLay pc r').map (sr2h2mdLM G pc)).sum =
        ((sr2hp2cLayCh E S.sub S.Fr S.dat.lab τ c v cl).map
          (sr2hp2cMass E S.sub S.Fr S.dat.lab τ c)).sum := by
      rw [hlay]; exact congrArg List.sum (List.map_congr_left fun x _ => hLM x)
    rw [e2]
    unfold sr2hp2cLayCh
    exact sr2h2mr_mch_le _ _ _ _ hcap _ fun y _ => sr2h2md_mass_le S τ c y
  have hsum : ∑ r' : Fin (G.pcs pc).rows.length, ((G.pcLay pc r').map (sr2h2mdLM G pc)).sum ≤
      bR * (cap + bC) := by
    calc _ ≤ ∑ _r' : Fin (G.pcs pc).rows.length, (cap + bC) := Finset.sum_le_sum fun r' _ => hrow r'
      _ = (G.pcs pc).rows.length * (cap + bC) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ bR * (cap + bC) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [hrows]; exact sr2hpc_ch_len _ _ _
  calc G.pcCand2 pc ≤ _ := sr2h2md_cand_le G pc
    _ ≤ bR * (cap + bC) * E.x.n := Nat.mul_le_mul hsum le_rfl

end Canon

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
# Hub redesign, root moment: proxy reduction (`ModSr2Hub2RootMomRed`)

Prefix `sr2h2mq`. Per merged piece, `proxy2 ≤ N^{H−x−s} + wt2·IwM` (`sr2h2mq_proxy_le`, using
`wtR2 ≤ wt2`, `wt2_bounds2`), so the moment sum of class `m` is at most the count part
`Σ N^{H−x−s}` plus the merged test `test2 m` (**`sr2h2mq_cls_le`**). The phase clause
`Sr2h2sPhase` then bounds `test2 m ≤ 3·candTest2 m`, and `sr2h2md_cand_canon` bounds `cand2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- Count part of a merged piece: `N^{H−x−s_f(x)}`. -/
noncomputable def cnt2 (pc : Fin S.nPc2) : ℝ :=
  let x := srExchRate (S.pcs2 pc).N (S.pcs2 pc).e
  ((S.pcs2 pc).N : ℝ) ^ (((srH2 - x - srFamSaving2 (S.pcs2 pc).f x : ℚ) : ℝ))

/-- Exact phase weight `N^{H−x−s}/N^{H−x−d}`. -/
noncomputable def wtR2 (pc : Fin S.nPc2) : ℝ :=
  let x := srExchRate (S.pcs2 pc).N (S.pcs2 pc).e
  ((S.pcs2 pc).N : ℝ) ^ (((srH2 - x - srFamSaving2 (S.pcs2 pc).f x : ℚ) : ℝ)) /
    ((S.pcs2 pc).N : ℝ) ^ (((srH2 - x - srFamOrder2 (S.pcs2 pc).f x : ℚ) : ℝ))

theorem wt2_bounds (pc : Fin S.nPc2) : S.wtR2 pc ≤ S.wt2 pc ∧ S.wt2 pc ≤ 2 * S.wtR2 pc := by
  have hN : (S.pcs2 pc).N = 2 ^ ((Nat.log2 E.x.n * 199401) / 200000) := rfl
  have h := sr2hpy_dyad_bounds ((Nat.log2 E.x.n * 199401) / 200000)
    (srH2 - srExchRate (S.pcs2 pc).N (S.pcs2 pc).e -
      srFamSaving2 (S.pcs2 pc).f (srExchRate (S.pcs2 pc).N (S.pcs2 pc).e))
    (srH2 - srExchRate (S.pcs2 pc).N (S.pcs2 pc).e -
      srFamOrder2 (S.pcs2 pc).f (srExchRate (S.pcs2 pc).N (S.pcs2 pc).e))
  have e : ∀ x d s : ℚ, (srH2 - x - s) - (srH2 - x - d) = d - s := fun _ _ _ => by ring
  rw [e, ← hN] at h
  exact h


/-- **Proxy of a merged piece.** -/
theorem sr2h2mq_proxy_le {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (p : ℕ → Fin nPools)
    (ξ : ℕ → ZMod (2 ^ E.w)) (Ad : Sr2hp2Addr E (S.geo2 orig ξ)) (pc : Fin S.nPc2) :
    sr2hbPieceProxy2 ((S.geo2 orig ξ).pcRec p Ad pc) ≤
      S.cnt2 pc + S.wt2 pc * ((S.geo2 orig ξ).pcIwM2 pc : ℝ) := by
  have hN : (0 : ℝ) < ((S.pcs2 pc).N : ℝ) := by
    have : (S.pcs2 pc).N = 2 ^ ((Nat.log2 E.x.n * 199401) / 200000) := rfl
    rw [this]; positivity
  unfold sr2hbPieceProxy2
  have hw := (S.wt2_bounds pc).1
  unfold wtR2 at hw
  unfold cnt2
  set xx := srExchRate (S.pcs2 pc).N (S.pcs2 pc).e
  set a := ((S.pcs2 pc).N : ℝ) ^ (((srH2 - xx - srFamSaving2 (S.pcs2 pc).f xx : ℚ) : ℝ))
  set b := ((S.pcs2 pc).N : ℝ) ^ (((srH2 - xx - srFamOrder2 (S.pcs2 pc).f xx : ℚ) : ℝ))
  set I : ℝ := ((S.geo2 orig ξ).pcIwM2 pc : ℝ)
  show (1 + I / b) * a ≤ a + S.wt2 pc * I
  have hb : 0 < b := Real.rpow_pos_of_pos hN _
  have hI : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have e : (1 + I / b) * a = a + a / b * I := by field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_right hw hI
  linarith

/-- **The class sum** is at most the count part plus the merged test. -/
theorem sr2h2mq_cls_le {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (p : ℕ → Fin nPools)
    (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ)) (m : Fin 2) :
    ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
        S.rc (S.rk2 pc) = m ∧ (S.pcs2 pc).tail = false),
      sr2hbPieceProxy2 ((S.geo2 orig S.Fr.ξ).pcRec p Ad pc) ≤
    ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
        S.rc (S.rk2 pc) = m ∧ (S.pcs2 pc).tail = false), S.cnt2 pc +
      S.test2 orig S.Fr.ξ ⟨m.val, by omega⟩ := by
  have hm : (⟨m.val, by omega⟩ : Fin 3).val < 2 := m.isLt
  unfold test2
  rw [if_pos hm]
  have hf : (Finset.univ.filter fun pc : Fin S.nPc2 =>
      (S.rc (S.rk2 pc)).val = (⟨m.val, by omega⟩ : Fin 3).val ∧ (S.pcs2 pc).tail = false) =
      Finset.univ.filter fun pc : Fin S.nPc2 => S.rc (S.rk2 pc) = m ∧ (S.pcs2 pc).tail = false := by
    ext pc; simp [Fin.ext_iff]
  rw [hf, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun pc _ => S.sr2h2mq_proxy_le orig p S.Fr.ξ Ad pc

end Sr2hpySel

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
# Hub redesign, root moment: the `IwM` part (`ModSr2Hub2RootMomIwM`)

Prefix `sr2h2mi`.

* `sr2h2mi_ord_bds`: on the anchor interval, `0 ≤ w_f(x) ≤ srWMax2`.
* `sr2h2mi_wRed_ge`: `2^{L·w_f(x)} ≤ 2·2^{wRed}` for the canonical child order, where
  `L = log₂ N`. When `wRed = E.w` this uses `hwinLo` and the order inequality
  `c·srWMax2 ≤ srP2`. The exact excess is given by `srP2_sub_cWMax2`.
* **`sr2h2mi_piece_le`**: for a non-tail canonical piece, `wt2·cand2/2^{wRed} ≤ 64·cnt2`.
* **`sr2h2mi_cls_le`**: with the merged phase clause, the moment sum of class `m` is at most
  `193·Σ cnt2` over the non-tail pieces of class `m`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Exact numbers -/


/-- Orders on the anchor interval lie in `[0, wMax]`. -/
theorem sr2h2mi_ord_bds (f : Fin 6) {x : ℚ} (hx : srInFamInterval2 f x) :
    0 ≤ srFamOrder2 f x ∧ srFamOrder2 f x ≤ srWMax2 := by
  obtain ⟨h1, h2⟩ := hx
  fin_cases f <;>
    simp only [srFamOrder2, srFamAnchorR2, srFamAnchorL2, srFamAnchorW0_2, srFamAnchorW1_2,
      srFamStop2, srWMax2] at h1 h2 ⊢ <;>
    constructor <;>
    · rw [div_eq_mul_inv]; norm_num; nlinarith

/-! ## 2. Powers of two -/

theorem sr2h2mi_Npow (L : ℕ) (a : ℝ) : ((2 ^ L : ℕ) : ℝ) ^ a = (2 : ℝ) ^ ((L : ℝ) * a) := by
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

theorem sr2h2mi_ES_le (L : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    ((srExpSizeExact (2 ^ L) r : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * (r : ℝ)) := by
  unfold srExpSizeExact
  rw [Nat.log2_two_pow]
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (srDyadicExpExact_le_mul L hr)

theorem sr2h2mi_ES_ge (L : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    (2 : ℝ) ^ ((L : ℝ) * (r : ℝ) - 1) ≤ ((srExpSizeExact (2 ^ L) r : ℕ) : ℝ) := by
  unfold srExpSizeExact
  rw [Nat.log2_two_pow]
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (srDyadicExpExact_ge_sub L hr)

/-- `n ≤ 8·2^{L(1+J)}` for `L = ⌊log₂ n·c⌋`. -/
theorem sr2h2mi_n_le (n : ℕ) :
    (n : ℝ) ≤ 8 * (2 : ℝ) ^ ((((Nat.log2 n * 199401) / 200000 : ℕ) : ℝ) * ((1 + srJ2 : ℚ) : ℝ)) := by
  set m := Nat.log2 n
  set L := (m * 199401) / 200000
  have hlt : n < 2 ^ (m + 1) := Nat.lt_log2_self
  have hL : ((m * 199401 : ℕ) : ℝ) < (L : ℝ) * 200000 + 200000 := by
    have := Nat.lt_div_mul_add (a := m * 199401) (b := 200000) (by norm_num)
    exact_mod_cast this
  push_cast at hL
  have hJ : ((1 + srJ2 : ℚ) : ℝ) = 200000 / 199401 := by norm_num [srJ2]
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ (((m : ℝ) + 1)) := by
    rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast hlt.le
  refine hn.trans ?_
  rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [hJ]
  nlinarith

/-! ## 3. The reduced order -/

/-- **The reduced order is large enough**: `2^{L·w} ≤ 2·2^{wRed}`. -/
theorem sr2h2mi_wRed_ge (n Ew : ℕ) (hEw : srQWinExp2 n ≤ Ew) {w : ℚ} (hw0 : 0 ≤ w)
    (hw1 : w ≤ srWMax2) :
    (2 : ℝ) ^ ((((Nat.log2 n * 199401) / 200000 : ℕ) : ℝ) * (w : ℝ)) ≤
      2 * (2 : ℝ) ^ (min Ew (srDyadicExpExact ((Nat.log2 n * 199401) / 200000) w + 3) : ℕ) := by
  set m := Nat.log2 n
  set L := (m * 199401) / 200000
  rw [← Real.rpow_natCast, show (2 : ℝ) * (2 : ℝ) ^ (((min Ew (srDyadicExpExact L w + 3) : ℕ)) : ℝ)
      = (2 : ℝ) ^ ((((min Ew (srDyadicExpExact L w + 3) : ℕ)) : ℝ) + 1) by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rcases le_total Ew (srDyadicExpExact L w + 3) with h | h
  · rw [min_eq_left h]
    -- `L·w ≤ m·c·wMax ≤ m·p ≤ Ew + 1`
    have hL : (L : ℝ) * 200000 ≤ ((m * 199401 : ℕ) : ℝ) := by
      have := Nat.div_mul_le_self (m * 199401) 200000; exact_mod_cast this
    push_cast at hL
    have hE : ((m * 799647887 : ℕ) : ℝ) < ((srQWinExp2 n : ℕ) : ℝ) * 2500000000 + 2500000000 := by
      have := Nat.lt_div_mul_add (a := m * 799647887) (b := 2500000000) (by norm_num)
      unfold srQWinExp2; exact_mod_cast this
    push_cast at hE
    have hE' : ((srQWinExp2 n : ℕ) : ℝ) ≤ (Ew : ℝ) := by exact_mod_cast hEw
    have hw1' : (w : ℝ) ≤ 16041 / 50000 := by
      have : (w : ℝ) ≤ ((srWMax2 : ℚ) : ℝ) := by exact_mod_cast hw1
      have e : ((srWMax2 : ℚ) : ℝ) = 16041 / 50000 := by norm_num [srWMax2]
      linarith
    have hw0' : (0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw0
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    have h1 : (L : ℝ) * (w : ℝ) ≤ (L : ℝ) * (16041 / 50000) := mul_le_mul_of_nonneg_left hw1' hL0
    nlinarith
  · rw [min_eq_right h]
    have := srDyadicExpExact_ge_sub L hw0
    push_cast
    linarith

end APSPResearch.Modular.SharedRows

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2h2mi_stop_le (f : Fin 6) : srFamStop2 f ≤ 79 / 250 := by
  fin_cases f <;> norm_num [srFamStop2]

/-- `2^{⌈q⌉} ≤ 2·2^q`. -/
theorem sr2h2mi_ceil_le (q : ℚ) : (2 : ℝ) ^ (⌈q⌉) ≤ 2 * (2 : ℝ) ^ ((q : ℝ)) := by
  rw [← Real.rpow_intCast, show (2 : ℝ) * (2 : ℝ) ^ ((q : ℝ)) = (2 : ℝ) ^ ((q : ℝ) + 1) by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := Int.ceil_lt_add_one q
  have : ((⌈q⌉ : ℚ) : ℝ) < ((q + 1 : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at this
  exact_mod_cast this.le

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- **Per piece**: the `IwM` candidate part is at most `64×` the count part. -/
theorem sr2h2mi_piece_le (hlo : srQWinLo2 E.x.n ≤ E.x.q) (hq : E.x.q = 2 ^ E.w) {nPools : ℕ}
    (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w)) (pc : Fin S.nPc2)
    (ht : (S.pcs2 pc).tail = false) :
    S.wt2 pc * (((S.geo2 orig ξ).pcCand2 pc : ℝ) / 2 ^ (S.pcs2 pc).wRed) ≤ 64 * S.cnt2 pc := by
  set τ := (S.keys2.get pc).1.val
  set sig := S.dat.lab.sig τ
  set P := sr2hpcPar E sig with hPdef
  have hPT : sr2hpcParT E S.dat.lab τ = P := rfl
  have eN : (S.pcs2 pc).N = P.N := rfl
  have ef : (S.pcs2 pc).f = P.f := rfl
  have ee : (S.pcs2 pc).e = P.e := rfl
  have ew : (S.pcs2 pc).wRed = P.wRed := rfl
  have ht' : P.tail = false := ht
  set L := (Nat.log2 E.x.n * 199401) / 200000 with hLdef
  have hPN : P.N = 2 ^ L := rfl
  set x := srExchRate P.N P.e with hxdef
  obtain ⟨hF1, hF2, hF3, -⟩ := sr2hpc_par_F E sig ht'
  have hx0 : 0 ≤ x := sr2hpc_x_nonneg _ _
  have hxs : x ≤ 79 / 250 := hF2.trans (sr2h2mi_stop_le _)
  obtain ⟨hw0, hw1⟩ := sr2h2mi_ord_bds P.f hF3
  set w := srFamOrder2 P.f x
  set s := srFamSaving2 P.f x
  -- the four size bounds
  have hcand := sr2h2md_cand_canon S orig ξ pc
  rw [hPT] at hcand
  have hbR : ((sr2hpcBR P : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * ((1 - x : ℚ) : ℝ)) := by
    unfold sr2hpcBR; rw [hPN]; exact sr2h2mi_ES_le L (r := 1 - x) (by linarith)
  have hcap : ((sr2hp2cCap E P : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * ((1 - srNu2 : ℚ) : ℝ)) := by
    unfold sr2hp2cCap; rw [hPN]; exact sr2h2mi_ES_le L (by norm_num [srNu2])
  have hbC : ((sr2hpcBC P : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) * ((1 - srNu2 : ℚ) : ℝ)) := by
    unfold sr2hpcBC; rw [if_neg (by simp [ht']), hPN]
    refine (sr2h2mi_ES_le L (r := 1 - srNu2 - x) (by norm_num [srNu2]; linarith)).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : ((1 - srNu2 - x : ℚ) : ℝ) ≤ ((1 - srNu2 : ℚ) : ℝ) := by exact_mod_cast (by linarith)
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  have hn := sr2h2mi_n_le E.x.n
  rw [← hLdef] at hn
  -- the reduced order
  have hEw : srQWinExp2 E.x.n ≤ E.w := by
    have : 2 ^ srQWinExp2 E.x.n ≤ 2 ^ E.w := by
      have := hlo; unfold srQWinLo2 at this; rw [hq] at this; exact this
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  have hR := sr2h2mi_wRed_ge E.x.n E.w hEw hw0 hw1
  have hwR : P.wRed = min E.w (srDyadicExpExact L w + 3) := by
    rw [hPdef, sr2hpc_par_wRed_nt E sig ht']
    show min E.w (srDyadicExpExact (Nat.log2 (2 ^ L)) w + 3) = _
    rw [Nat.log2_two_pow]
  rw [← hLdef, ← hwR] at hR
  -- the weight
  have hwt : S.wt2 pc ≤ 2 * (2 : ℝ) ^ ((L : ℝ) * ((w - s : ℚ) : ℝ)) := by
    unfold wt2
    rw [eN, ef, ee, hPN, Nat.log2_two_pow]
    refine (sr2h2mi_ceil_le _).trans (le_of_eq ?_)
    push_cast; rfl
  have hcnt : S.cnt2 pc = (2 : ℝ) ^ ((L : ℝ) * ((srH2 - x - s : ℚ) : ℝ)) := by
    unfold cnt2; rw [eN, ef, ee, hPN, sr2h2mi_Npow]; rfl
  rw [hcnt, ew]
  -- abstract
  set A := (2 : ℝ) ^ ((L : ℝ) * ((1 - x : ℚ) : ℝ))
  set Bc := (2 : ℝ) ^ ((L : ℝ) * ((1 - srNu2 : ℚ) : ℝ))
  set Cn := (2 : ℝ) ^ ((L : ℝ) * ((1 + srJ2 : ℚ) : ℝ))
  set W := (2 : ℝ) ^ ((L : ℝ) * ((w - s : ℚ) : ℝ))
  set Q := (2 : ℝ) ^ ((L : ℝ) * (w : ℝ))
  set T := (2 : ℝ) ^ ((L : ℝ) * ((srH2 - x - s : ℚ) : ℝ))
  have hTQ : T * Q = W * A * Bc * Cn := by
    simp only [T, Q, W, A, Bc, Cn, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; simp only [srH2]; push_cast; ring
  have hQ : 0 < Q := by positivity
  have hRp : (0 : ℝ) < 2 ^ P.wRed := by positivity
  have hA : 0 ≤ A := by positivity
  have hBc : 0 ≤ Bc := by positivity
  have hCn : 0 ≤ Cn := by positivity
  have hW : 0 ≤ W := by positivity
  have hcand' : ((S.geo2 orig ξ).pcCand2 pc : ℝ) ≤ A * (2 * Bc) * (8 * Cn) := by
    have h1 : ((S.geo2 orig ξ).pcCand2 pc : ℝ) ≤
        ((sr2hpcBR P : ℕ) : ℝ) * (((sr2hp2cCap E P : ℕ) : ℝ) + ((sr2hpcBC P : ℕ) : ℝ)) *
          (E.x.n : ℝ) := by exact_mod_cast hcand
    refine h1.trans ?_
    gcongr
    · linarith
  have hc0 : (0 : ℝ) ≤ ((S.geo2 orig ξ).pcCand2 pc : ℝ) := Nat.cast_nonneg _
  have hdiv : ((S.geo2 orig ξ).pcCand2 pc : ℝ) / 2 ^ P.wRed ≤ A * (2 * Bc) * (8 * Cn) * (2 / Q) := by
    rw [div_le_iff₀ hRp]
    calc ((S.geo2 orig ξ).pcCand2 pc : ℝ) ≤ A * (2 * Bc) * (8 * Cn) := hcand'
      _ = A * (2 * Bc) * (8 * Cn) * (2 / Q) * (Q / 2) := by field_simp
      _ ≤ A * (2 * Bc) * (8 * Cn) * (2 / Q) * 2 ^ P.wRed := by
          gcongr; linarith
  calc S.wt2 pc * (((S.geo2 orig ξ).pcCand2 pc : ℝ) / 2 ^ P.wRed)
      ≤ (2 * W) * (A * (2 * Bc) * (8 * Cn) * (2 / Q)) :=
        mul_le_mul hwt hdiv (div_nonneg hc0 hRp.le) (by positivity)
    _ = 64 * (W * A * Bc * Cn) / Q := by field_simp; ring
    _ = 64 * T := by rw [← hTQ]; field_simp

/-- **The class sum with the phase clause**: at most `193·Σ cnt2`. -/
theorem sr2h2mi_cls_le (hlo : srQWinLo2 E.x.n ≤ E.x.q) (hq : E.x.q = 2 ^ E.w) {nPools : ℕ}
    (orig : Fin S.nSub → Fin nPools) (p : ℕ → Fin nPools) (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ))
    (hph : Sr2h2sPhase S orig) (m : Fin 2) :
    ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
        S.rc (S.rk2 pc) = m ∧ (S.pcs2 pc).tail = false),
      sr2hbPieceProxy2 ((S.geo2 orig S.Fr.ξ).pcRec p Ad pc) ≤
    193 * ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
        S.rc (S.rk2 pc) = m ∧ (S.pcs2 pc).tail = false), S.cnt2 pc := by
  have h1 := S.sr2h2mq_cls_le orig p Ad m
  have h2 := hph ⟨m.val, by omega⟩
  have hm : (⟨m.val, by omega⟩ : Fin 3).val < 2 := m.isLt
  have hf : (Finset.univ.filter fun pc : Fin S.nPc2 =>
      (S.rc (S.rk2 pc)).val = (⟨m.val, by omega⟩ : Fin 3).val ∧ (S.pcs2 pc).tail = false) =
      Finset.univ.filter fun pc : Fin S.nPc2 => S.rc (S.rk2 pc) = m ∧ (S.pcs2 pc).tail = false := by
    ext pc; simp [Fin.ext_iff]
  have h3 : S.candTest2 orig ⟨m.val, by omega⟩ ≤
      ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
        S.rc (S.rk2 pc) = m ∧ (S.pcs2 pc).tail = false), 64 * S.cnt2 pc := by
    unfold candTest2
    rw [if_pos hm, hf]
    refine Finset.sum_le_sum fun pc hpc => ?_
    exact S.sr2h2mi_piece_le hlo hq orig S.Fr.ξ pc (Finset.mem_filter.1 hpc).2.2
  rw [← Finset.mul_sum] at h3
  linarith

end Sr2hpySel

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the moment and local-steps clauses at the root (`ModSr2HubRootMom`)

Prefix `sr2hrq`. Targets: `Sr2hrbMom`, `Sr2hrbLoc` (`ModSr2HubRootBridge`).

*Single-donor pieces cannot carry the moment bound (step 1 is false).* The rows of a tuple
are in bijection with donor points `D`, because `R` is fixed by `(D, τb)` through the relative
map. So `|rows(τ)| ≈ bR·n^{0.67}` for dense `L`, and each tuple has `≈ n^{0.67}` pieces, not
`O(1)`. This breaks `Sr2hrbMom` by about `n^{0.49}`.
`Sr2hrbMom`/`Sr2hrbLoc` will be restated over the merged pieces
`Sr2HubPiece2`. Do not build further on the old `Sr2HubPiece`.

*Piece-independent results (all built green; usable unchanged after the redesign)*, step 2:
* `ModSr2HubRootMomBq`: floored widths `W = ⌊bw q⌋` (`sr2hrqb_W_le/ge`), floored section values
  `sr2hrqb_joB_le` (`JoB ≤ KJ·E(joint)`) and `sr2hrqb_sepB_le`
  (`SepB ≤ (len+1)^{#s}·3^{#s}·KS·E(sep)`).
* `ModSr2HubRootMomBqFac`: abstract block-factor algebra `sr2hrqb_main1/main2/pure_abs`.
* `ModSr2HubRootMomBqRt`: floored roundings (`sr2hrqb_two_W_le`, `inv_W_le`, `clog_le`,
  `log_inv_le`, `pow_log_le`) and the equal-key values `sr2hrqb_AM_le`, `sr2hrqb_AP_le`.
* `ModSr2HubRootMomBqBlk`: root ledger facts (kernel `decide`), the floored source-label count
  `sr2hrqb_src`, and the root block factors `sr2hrqb_blkQ1/Q2/Q3`, each `≤ K·E(bw, g_p)` at
  `sr2hrdLay M n`. Needs `10^6 ≤ sr2hrtBw M`.
* `ModSr2HubRootMomBqCls`: `sr2hrqb_secOK_main/pure`, i.e. `Sr2lateSecOK (sr2hrdLay M n) u_p p Bq`
  for any rational `Bq ≥ (K1^nB + K2^nB)·E(g_0)^nB` (or `K3^nB·E(g_1)^nB`). The constants
  `sr2hrqbK1/K2/K3 M` do not depend on `n`, and are polynomial in `M` through
  `(|masks|+1)^{#sites}`. So `K^nB = N^{O(log M / M)}`. With `sr2late_cls_mean_le` this gives
  `mean_p ≤ 4·labS·labT·Bq_p`, and `u_p = fun _ => if p = 0 then powers.1 else powers.2`
  matches `sr2hrdCls`. Also `sr2hrqb_sel`: the root table passes the selection tests with `C = 5`.

  Also `sr2hrqb_E_pow_le`: `E(bw,g)^nB ≤ 2^{-(1−10^{-8})·g·(log₂ n + 1)}` (the gains count in
  base `n`, because `M·nB ≥ log₂ n + 1`), and `sr2hrqb_gains_pos`.

*Interface notes (from a34d7fbd7c30ca12c, staged interface green; MomBqBlk/BqCls rebuilt clean
against it):* `Sel` has a field `srk`. `rg`, `sr2hrdDat`, `sr2hrdT/Out/Tail/Child` and `Sr2hrdTB`
take `srk` right after `sub`, e.g. `Sr2hrdTB M E S.sub S.srk S.φ`. `sr2hrdCls M E sub p` is
unchanged.
`Sr2hpySel.wt = 2^⌈log₂N·(d_f − s_f)⌉` with `wt_bounds : wtR ≤ wt ≤ 2·wtR`; absorb the 2 in
`kS`. `Sr2hrRootMeans` (now the estimator obligations) is proved for `sr2hrdD`.

*Still to do (after the redesign):* steps 3–4 below, restated over merged pieces. Bound
`K^nB ≤ 2^{log₂K·(log₂ n + M)/M}` when the class sum is assembled.

1. **Class-test allowance (FIXED, staged in `ModSr2HubRootData`).** The root gains, from `#eval` of
   `sr2LGains srCert2Primary.aff srCert2Primary.powers`, are `(0.047770, 0.001651)`, and
   `t + y = 0.011184`. So the main-class mean is `≈ 4·labS·labT·Bq ≈ N^{y+t−gain} = N^{−0.037} ≪ 1`.
   With allowance `mean + 1`, the test bound allows `T_0 ≤ 16`. That admits `16·N^{ux}` main codes
   at crossing `x`, each with `N^x` tuples, each with one piece of floor
   `N^{H−x−d}·n^{pad} = n^{3−t−y}·N^{−x−d}` (`sr2hrq_floor_exp`). The per-code exponent
   `3−t−y−c(d_f(x)−ux)` reaches `2.8898 > bill` (f = 3, 4, 5). The allowance is now `sr2hrdTh` (the
   exact mean, or `1` if the mean is `0`), and `sr2hrd_tb_cls : T_p φ ≤ 8 · mean_p`. Loc had the
   same problem through the main tail tuples (`2.8886` at `x = 0.316`).
2.
   Fix A: piece keys
   `(τ, b, cr, c)` with `cr` a row chunk of **all** rows of `τ` and `b` only a tag (the outer bin
   of the chunk's first row, `sr2hpcTag`; `ModSr2HubPlanCanon`). Per-row bins:
   `Sr2hpGeo.Ok4` + `sr2hpg4_geom` (`ModSr2HubPlanGeom4`), R4 with pieces split by row bin
   (`sr2hprw_fgn_eq`, `ModSr2HubPlanR4Row`), `sr2hpy_ok : … → Ok4` (Sel4, `OK.pbin` removed),
   `Ok4` in Stubs4/RootMath/RootBridge. No Assembly-imported file changed. Pieces per tuple are now
   `≤ 2·NCh(rows_τ, bR)·NCh(cols_τ, bC)`.

**Route after the fixes** (Mom, class `p`):
* per piece, proxy·`n^{pad}` = `n^{3−s−v}·N^{−x−d}·(1 + IwM/N^{H−x−w})` (`sr2hrq_floor_exp`,
  `sr2hrq_N_rpow_le`);
* "1" part: pieces per tuple `≤ 2·NCh(rows_τ)·NCh(cols_τ)` (needs deterministic row/column bounds
  per tuple from the label structure, as `sr2latu_cR_le` in the layered link), `2^σ` tuples per
  base code, then `Σ_c N^{−ux_c} ≤ T_p ≤ 8·mean_p ≤ 32·labS·labT·Bq_p` (`sr2late_cls_mean_le`,
  `Sr2lateSecOK` at the root layout from `sr2lbq_main_cmb`/`pure_cmb` with `Y := sr2lbqYty`; the
  per-block bounds must be re-proved at `sr2hrtTy`, because `sr2lbq_hBq0/1` are stated for
  `sr2lakLay L …`, not for the root layout `sr2hplLay`);
* `IwM` part: `OK.phase` (`t < 2`) and `sr2hpz_mean_le`; the dyadic `wt` costs a factor 2;
* last step: `d_f` is affine on the family interval, so the charge is at most the larger endpoint.
Loc: per piece `locSteps ≲ n·N^{1−x}`; `Iw + sols` from `OK.phase` (`t = 2`); tail pieces through
the class moments at `x ∈ (0.316, 1]`.

**Next steps for whoever continues** (order matters):
0.
   The Mom/Loc proofs use `OK.phase`/`OK.pe`/`wt`, so do not
   build on the current Sel4 `OK` before that lands.
1. `sr2hrq_rows_le`: deterministic bound `|sr2hpcRows τ| ≤ C·bR(τ)` (rows per tuple; analogue of
   `sr2latu_cR_le`), plus `|sr2hpcCols τ| ≤ C·bC(τ)`. Then pieces per key-tuple
   `≤ 2(C+1)^2` from `sr2hpc_mem_keys` (cr < NCh(rows), c/2 < NCh(cols)).
2. Per-block `Bq` bounds at the root layout `sr2hrtTy` (`sr2lbq_hBq0/1` are only stated for
   `sr2lakLay`); then `Sr2lateSecOK` and `sr2late_cls_mean_le` give `mean_p ≤ 4·labS·labT·Bq_p`.
3. Sum: Σ_{pc ∈ class m} floor ≤ Σ_τ pieces(τ)·n^{3−s−v}·N^{−x_τ−d(x_τ)} ≤ … ≤ T_p·max_x … ,
   with `sr2hrd_tb_cls` (`T_p ≤ 8·mean_p`, from `Sr2hrbCtx`), then the affine-endpoint step.
4. `IwM` part from `OK.phase` (t < 2) and `sr2hpz_mean_le`; Loc as in the route above.

Pitfalls: `sr2hrbPc` and `sr2hrb_eqT/N/F/E` instead of unifying `nPieces`;
`sr2hdCsrCast` needs `(by rfl)`.
-/

namespace APSPResearch.Modular.SharedRows


/-- The root base `N = 2^⌊c·log₂ n⌋` is at most `n^c`: `N^a ≤ n^{c·a}` for `a ≥ 0`. -/
theorem sr2hrq_N_rpow_le {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    ((sr2hpcN n : ℕ) : ℝ) ^ a ≤ (n : ℝ) ^ (((srC2 : ℚ) : ℝ) * a) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : (2 : ℝ) ^ (Nat.log2 n : ℝ) ≤ n := by
    have h := Nat.log2_self_le (Nat.one_le_iff_ne_zero.1 hn)
    rw [Real.rpow_natCast]; exact_mod_cast h
  have hj : (((Nat.log2 n * 199401) / 200000 : ℕ) : ℝ) ≤ ((srC2 : ℚ) : ℝ) * (Nat.log2 n : ℝ) := by
    have h1 : (((Nat.log2 n * 199401) / 200000 : ℕ) : ℝ) * 200000 ≤ ((Nat.log2 n * 199401 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self _ _
    push_cast at h1
    have : ((srC2 : ℚ) : ℝ) = 199401 / 200000 := by norm_num [srC2]
    rw [this]; linarith
  have hN : ((sr2hpcN n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((srC2 : ℚ) : ℝ) := by
    unfold sr2hpcN
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    calc (2 : ℝ) ^ ((((Nat.log2 n * 199401) / 200000 : ℕ) : ℝ))
        ≤ (2 : ℝ) ^ (((srC2 : ℚ) : ℝ) * (Nat.log2 n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hj
      _ = ((2 : ℝ) ^ (Nat.log2 n : ℝ)) ^ ((srC2 : ℚ) : ℝ) := by
          rw [← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (n : ℝ) ^ ((srC2 : ℚ) : ℝ) :=
          Real.rpow_le_rpow (by positivity) hL (by norm_num [srC2])
  calc ((sr2hpcN n : ℕ) : ℝ) ^ a ≤ ((n : ℝ) ^ ((srC2 : ℚ) : ℝ)) ^ a :=
        Real.rpow_le_rpow (by positivity) hN ha
    _ = (n : ℝ) ^ (((srC2 : ℚ) : ℝ) * a) := by rw [← Real.rpow_mul hn0.le]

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
# Hub redesign, root moment: base change and the affine endpoint step (`ModSr2Hub2RootMomEnd`)

Prefix `sr2h2me`. Piece-independent.
* `sr2h2me_N_ge`: `n^c ≤ 4·N` for the root base `N = sr2hpcN n` (`n ≥ 1`).
* `sr2h2me_N_neg_le`: `N^{-a} ≤ 16·n^{-c·a}` for `a ≤ 2`.
* `sr2h2me_aff`: `d_f(x) − u·x` is affine in `x`.
* **`sr2h2me_end`**: on the charged interval of family `f`,
  `N^{-(d_f(x) − u x)} ≤ 16·(n^{-c(d_f(L_f) − u L_f)} + n^{-c(d_f(S_f) − u S_f)})` for `u ≥ 0`.
-/

namespace APSPResearch.Modular.SharedRows

/-- `n^c ≤ 4·N`. -/
theorem sr2h2me_N_ge {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((srC2 : ℚ) : ℝ) ≤ 4 * ((sr2hpcN n : ℕ) : ℝ) := by
  set L := Nat.log2 n with hL
  have hlt : n < 2 ^ (L + 1) := Nat.lt_log2_self (n := n)
  have hc : ((srC2 : ℚ) : ℝ) = 199401 / 200000 := by norm_num [srC2]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ ((srC2 : ℚ) : ℝ) ≤ (2 : ℝ) ^ (((L : ℝ) + 1) * ((srC2 : ℚ) : ℝ)) := by
    have : (n : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) + 1) := by
      rw [show ((L : ℝ) + 1) = ((L + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact_mod_cast hlt.le
    calc (n : ℝ) ^ ((srC2 : ℚ) : ℝ) ≤ ((2 : ℝ) ^ ((L : ℝ) + 1)) ^ ((srC2 : ℚ) : ℝ) :=
          Real.rpow_le_rpow hn0.le this (by rw [hc]; norm_num)
      _ = _ := by rw [← Real.rpow_mul (by norm_num)]
  have hk : ((L : ℝ) + 1) * ((srC2 : ℚ) : ℝ) ≤ (((L * 199401) / 200000 : ℕ) : ℝ) + 2 := by
    have h2 : ((L * 199401 : ℕ) : ℝ) < (((L * 199401) / 200000 : ℕ) : ℝ) * 200000 + 200000 := by
      have := Nat.lt_div_mul_add (a := L * 199401) (b := 200000) (by norm_num)
      exact_mod_cast this
    push_cast at h2
    rw [hc]; nlinarith
  have hN : ((sr2hpcN n : ℕ) : ℝ) = (2 : ℝ) ^ ((((L * 199401) / 200000 : ℕ) : ℝ)) := by
    unfold sr2hpcN; rw [Real.rpow_natCast]; push_cast; rfl
  calc (n : ℝ) ^ ((srC2 : ℚ) : ℝ) ≤ (2 : ℝ) ^ (((L : ℝ) + 1) * ((srC2 : ℚ) : ℝ)) := h1
    _ ≤ (2 : ℝ) ^ ((((L * 199401) / 200000 : ℕ) : ℝ) + 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
    _ = 4 * ((sr2hpcN n : ℕ) : ℝ) := by
        rw [Real.rpow_add (by norm_num), hN]; norm_num; ring

/-- `N^{-a} ≤ 16·n^{-c·a}` for `a ≤ 2`. -/
theorem sr2h2me_N_neg_le {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ≤ 2) :
    ((sr2hpcN n : ℕ) : ℝ) ^ (-a) ≤ 16 * (n : ℝ) ^ (-(((srC2 : ℚ) : ℝ) * a)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < ((sr2hpcN n : ℕ) : ℝ) := by unfold sr2hpcN; positivity
  rcases le_or_gt 0 a with h0 | h0
  · -- N ≥ n^c / 4
    have hge := sr2h2me_N_ge hn
    have hnc : (0 : ℝ) < (n : ℝ) ^ ((srC2 : ℚ) : ℝ) := by positivity
    calc ((sr2hpcN n : ℕ) : ℝ) ^ (-a) ≤ ((n : ℝ) ^ ((srC2 : ℚ) : ℝ) / 4) ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = (4 : ℝ) ^ a * (n : ℝ) ^ (-(((srC2 : ℚ) : ℝ) * a)) := by
          rw [Real.div_rpow hnc.le (by norm_num), ← Real.rpow_mul hn0.le, Real.rpow_neg
            (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv, inv_inv]
          ring_nf
      _ ≤ 16 * (n : ℝ) ^ (-(((srC2 : ℚ) : ℝ) * a)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (4 : ℝ) ^ a ≤ (4 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
            _ = 16 := by norm_num
  · have h := sr2hrq_N_rpow_le hn (a := -a) (by linarith)
    calc ((sr2hpcN n : ℕ) : ℝ) ^ (-a) ≤ (n : ℝ) ^ (((srC2 : ℚ) : ℝ) * (-a)) := h
      _ = (n : ℝ) ^ (-(((srC2 : ℚ) : ℝ) * a)) := by ring_nf
      _ ≤ 16 * (n : ℝ) ^ (-(((srC2 : ℚ) : ℝ) * a)) := by
          have : (0 : ℝ) ≤ (n : ℝ) ^ (-(((srC2 : ℚ) : ℝ) * a)) := by positivity
          linarith

/-- `d_f(x) − u·x` is affine. -/
theorem sr2h2me_aff (f : Fin 6) (u : ℚ) : ∃ α β : ℚ, ∀ x : ℚ, srFamSaving2 f x - u * x = α + β * x :=
  ⟨(srFamAnchorR2 f * srFamAnchorD0_2 f - srFamAnchorL2 f * srFamAnchorD1_2 f) /
      (srFamAnchorR2 f - srFamAnchorL2 f),
    (srFamAnchorD1_2 f - srFamAnchorD0_2 f) / (srFamAnchorR2 f - srFamAnchorL2 f) - u,
    fun x => by unfold srFamSaving2; ring⟩

/-- An affine function on `[a, b]` lies between its endpoint values. -/
theorem sr2h2me_aff_between {α β a b x : ℚ} (h1 : a ≤ x) (h2 : x ≤ b) :
    min (α + β * a) (α + β * b) ≤ α + β * x ∧ α + β * x ≤ max (α + β * a) (α + β * b) := by
  rcases le_or_gt 0 β with hb | hb
  · constructor
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact le_trans (by nlinarith) (le_max_right _ _)
  · constructor
    · exact (min_le_right _ _).trans (by nlinarith)
    · exact le_trans (by nlinarith) (le_max_left _ _)

theorem sr2h2me_sav_end_le (f : Fin 6) :
    srFamSaving2 f (srFamChargedL2 f) ≤ 2 ∧ srFamSaving2 f (srFamStop2 f) ≤ 2 := by
  fin_cases f <;>
    norm_num [srFamSaving2, srFamChargedL2, srFamStop2, srFamAnchorR2, srFamAnchorL2,
      srFamAnchorD0_2, srFamAnchorD1_2]

theorem sr2h2me_charged_nonneg (f : Fin 6) : 0 ≤ srFamChargedL2 f := by
  fin_cases f <;> norm_num [srFamChargedL2]

/-- **The affine endpoint step.** -/
theorem sr2h2me_end {n : ℕ} (hn : 1 ≤ n) (f : Fin 6) {u : ℚ} (hu : 0 ≤ u) {x : ℚ}
    (h1 : srFamChargedL2 f ≤ x) (h2 : x ≤ srFamStop2 f) :
    ((sr2hpcN n : ℕ) : ℝ) ^ (-(((srFamSaving2 f x - u * x : ℚ)) : ℝ)) ≤
      16 * ((n : ℝ) ^ (((-(srC2 * (srFamSaving2 f (srFamChargedL2 f) - u * srFamChargedL2 f)) : ℚ)) : ℝ) +
        (n : ℝ) ^ (((-(srC2 * (srFamSaving2 f (srFamStop2 f) - u * srFamStop2 f)) : ℚ)) : ℝ)) := by
  obtain ⟨α, β, hab⟩ := sr2h2me_aff f u
  have hx := sr2h2me_aff_between (α := α) (β := β) h1 h2
  rw [← hab, ← hab, ← hab] at hx
  set aL := srFamSaving2 f (srFamChargedL2 f) - u * srFamChargedL2 f
  set aS := srFamSaving2 f (srFamStop2 f) - u * srFamStop2 f
  set a := srFamSaving2 f x - u * x
  obtain ⟨hdL, hdS⟩ := sr2h2me_sav_end_le f
  have hL0 := sr2h2me_charged_nonneg f
  have haL : aL ≤ 2 := by
    have : 0 ≤ u * srFamChargedL2 f := mul_nonneg hu hL0
    simp only [aL]; linarith
  have haS : aS ≤ 2 := by
    have : 0 ≤ u * srFamStop2 f := mul_nonneg hu (hL0.trans (h1.trans h2))
    simp only [aS]; linarith
  have ha2 : a ≤ 2 := hx.2.trans (max_le haL haS)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hstep := sr2h2me_N_neg_le hn (a := (a : ℝ)) (by exact_mod_cast ha2)
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hc0 : (0 : ℝ) ≤ ((srC2 : ℚ) : ℝ) := by norm_num [srC2]
  rcases le_total aL aS with hle | hle
  · have hm : aL ≤ a := by have := hx.1; rwa [min_eq_left hle] at this
    have : -(((srC2 : ℚ) : ℝ) * (a : ℝ)) ≤ (((-(srC2 * aL)) : ℚ) : ℝ) := by
      push_cast
      have : ((aL : ℚ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hm
      nlinarith
    have := Real.rpow_le_rpow_of_exponent_le hn1 this
    have : (0 : ℝ) ≤ (n : ℝ) ^ (((-(srC2 * aS)) : ℚ) : ℝ) := by positivity
    linarith
  · have hm : aS ≤ a := by have := hx.1; rwa [min_eq_right hle] at this
    have : -(((srC2 : ℚ) : ℝ) * (a : ℝ)) ≤ (((-(srC2 * aS)) : ℚ) : ℝ) := by
      push_cast
      have : ((aS : ℚ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hm
      nlinarith
    have := Real.rpow_le_rpow_of_exponent_le hn1 this
    have : (0 : ℝ) ≤ (n : ℝ) ^ (((-(srC2 * aL)) : ℚ) : ℝ) := by positivity
    linarith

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
# Hub redesign, root moment: tuple counts against the label ranges (`ModSr2Hub2RootMomTup`)

Prefix `sr2h2mt`.
* `sr2h2mt_cols_le`, `sr2h2mt_blocks_le`: `|cols τ| ≤ cJ τ`, `|blocks τ| ≤ cR τ` (valid
  labelling, pair-level tuples).
* `sr2h2mt_cJ_mul`: `cJ τ · 2^σ = CJ0` for the affine labelling (`sr2lakzi_nc`), next to
  `sr2latu_cR_mul` (`cR τ · 2^σ = CR0`).
* `sr2h2mt_pcs_le`: pieces of a non-tail tuple
  `≤ 2κ(1 + ρ) + 8·mass·2^σ / 2^{L(2−ν)}`, `κ = 2·CJ0/2^{L(1−ν)} + 1`, `ρ = 2·CR0/2^L`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Columns and blocks against the label ranges -/

section Lab

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

theorem sr2h2mt_mem_cols {τ : ℕ} {j : Fin E.x.n} :
    j ∈ sr2hpcCols E sub Fr lab τ ↔ ∃ x ∈ sr2hpcRows E sub Fr lab τ, sr2hpcEn E sub x.2 j = true := by
  unfold sr2hpcCols
  simp [List.mem_filter, List.any_eq_true]

/-- The edge of an enabled donor of a row. -/
theorem sr2h2mt_edge_mem {τ : ℕ} {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)}
    (hx : x ∈ sr2hpcRows E sub Fr lab τ) {j : Fin E.x.n} (hj : sub j = x.2.2)
    (hL : ((rootInstOfListInst E.x E.w).L x.2.1 j).Nonempty) :
    (x.2.1, j, x.1.1, x.1.2) ∈ sr2lcEdges (rootInstOfListInst E.x E.w) sub Fr.F := by
  obtain ⟨hb, hr, hne, -⟩ := (sr2hpc_mem_rows E sub Fr lab).1 hx
  have hD : (x.2.1, sub j) = x.2 := by rw [hj]
  simp only [sr2lcEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hL, ?_, ?_, ?_⟩
  · show (x.2.1, sub j) ≠ x.1
    rw [hD]; exact fun h => hne h.symm
  · show Fr.F.bin (x.2.1, sub j) = Fr.F.bin x.1
    rw [hD]; exact hb.symm
  · show Fr.F.row (x.2.1, sub j) = Fr.F.row x.1
    rw [hD]; exact hr.symm

theorem sr2h2mt_cols_le (hpair : Sr2lakEtupPair sub lab)
    (hlab : Sr2lvtLabOK (rootInstOfListInst E.x E.w) sub Fr.F lab) (τ : ℕ) :
    (sr2hpcCols E sub Fr lab τ).length ≤ lab.cJ τ := by
  classical
  rw [← List.toFinset_card_of_nodup (sr2hpc_cols_nodup E sub Fr lab τ)]
  have hsub : (sr2hpcCols E sub Fr lab τ).toFinset ⊆ (range (lab.cJ τ)).image (lab.jOf τ) := by
    intro j hj
    obtain ⟨x, hx, hen⟩ := (sr2h2mt_mem_cols E sub Fr lab).1 (List.mem_toFinset.1 hj)
    obtain ⟨hs, hL⟩ := (sr2hpc_en_iff E sub).1 hen
    have hy := sr2h2mt_edge_mem E sub Fr lab hx hs hL
    have ht := (sr2hpc_rtup E sub Fr lab hpair hx j hs hL).2
    obtain ⟨-, -, h3, -, h5⟩ := hlab _ hy
    rw [ht] at h3 h5
    exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 h3, h5⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem sr2h2mt_blocks_le (hpair : Sr2lakEtupPair sub lab)
    (hlab : Sr2lvtLabOK (rootInstOfListInst E.x E.w) sub Fr.F lab) (τ : ℕ) :
    (sr2hp2cBlocks E sub Fr lab τ).length ≤ lab.cR τ := by
  classical
  unfold sr2hp2cBlocks
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
  have hsub : ((sr2hpcRows E sub Fr lab τ).map fun x => x.1.1).dedup.toFinset ⊆
      (range (lab.cR τ)).image (lab.vOf τ) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 (List.mem_toFinset.1 hv))
    obtain ⟨-, -, -, j, hen, ht⟩ := (sr2hpc_mem_rows E sub Fr lab).1 hx
    obtain ⟨hs, hL⟩ := (sr2hpc_en_iff E sub).1 hen
    have hy := sr2h2mt_edge_mem E sub Fr lab hx hs hL
    obtain ⟨-, h2, -, h4, -⟩ := hlab _ hy
    rw [ht] at h2 h4
    exact Finset.mem_image.2 ⟨_, Finset.mem_range.2 h2, h4⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

end Lab

/-! ## 2. The column label range times `2^σ` -/

section CJ

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
  (v₀ : Fin numR) (j₀ : Fin numJ)

/-- The full column label range of a base tuple. -/
def sr2h2mtCJ0 (lay : Sr2lakLay) (numJ nP : ℕ) : ℕ :=
  (numJ / nP + 1) * (2 ^ lay.US * sr2lagNOvS lay nP) * 2 ^ (lay.FS + lay.OS)

theorem sr2h2mt_cJ_mul (τ : ℕ) :
    (sr2lagLab φ π v₀ j₀).cJ τ * 2 ^ sr2lagSig φ (sr2lagTbAt φ τ) = sr2h2mtCJ0 lay numJ nP := by
  simp only [sr2lagLab, sr2h2mtCJ0]
  have h := sr2lakzi_nc φ (sr2lagTbAt φ τ)
  rw [mul_assoc, ← pow_add]
  congr 2

end CJ

/-! ## 3. Pieces per tuple, real form -/

theorem sr2h2mt_pcs_real {K cols bC bl bR ms cap cJ cR CJ0 CR0 tE ta tL : ℝ}
    (hK : K ≤ cols / bC + 1) (hcols : cols ≤ cJ) (hbl : bl ≤ cR) (hcJ : cJ * tE = CJ0)
    (hcR : cR * tE = CR0) (hbC : ta / (2 * tE) ≤ bC) (hbR : tL / (2 * tE) ≤ bR)
    (hcap : ta / 2 ≤ cap) (htE : 0 < tE) (hta : 0 < ta) (htL : 0 < tL) (hcols0 : 0 ≤ cols)
    (hbl0 : 0 ≤ bl) (hms : 0 ≤ ms) (hK0 : 0 ≤ K) :
    2 * K + 2 * (K * bl + ms / cap) / bR ≤
      2 * ((2 * CJ0 / ta + 1) * (1 + 2 * CR0 / tL)) + 8 * ms * tE / (tL * ta) := by
  have hbC0 : 0 < bC := lt_of_lt_of_le (by positivity) hbC
  have hbR0 : 0 < bR := lt_of_lt_of_le (by positivity) hbR
  have hcap0 : 0 < cap := lt_of_lt_of_le (by positivity) hcap
  have hcJ0 : 0 ≤ cJ := le_trans hcols0 hcols
  have hcR0 : 0 ≤ cR := le_trans hbl0 hbl
  have h2C : ta ≤ 2 * tE * bC := by
    rw [div_le_iff₀ (by positivity)] at hbC; linarith
  have h2R : tL ≤ 2 * tE * bR := by
    rw [div_le_iff₀ (by positivity)] at hbR; linarith
  have h2c : ta ≤ 2 * cap := by linarith
  set κ := 2 * CJ0 / ta + 1
  set ρ := 2 * CR0 / tL
  have hκ : K ≤ κ := by
    refine hK.trans ?_
    have : cols / bC ≤ 2 * CJ0 / ta := by
      rw [div_le_div_iff₀ hbC0 hta]
      calc cols * ta ≤ cJ * ta := mul_le_mul_of_nonneg_right hcols hta.le
        _ ≤ cJ * (2 * tE * bC) := mul_le_mul_of_nonneg_left h2C hcJ0
        _ = 2 * (cJ * tE) * bC := by ring
        _ = 2 * CJ0 * bC := by rw [hcJ]
    simp only [κ]; linarith
  have hρ : bl / bR ≤ ρ := by
    rw [div_le_div_iff₀ hbR0 htL]
    calc bl * tL ≤ cR * tL := mul_le_mul_of_nonneg_right hbl htL.le
      _ ≤ cR * (2 * tE * bR) := mul_le_mul_of_nonneg_left h2R hcR0
      _ = 2 * (cR * tE) * bR := by ring
      _ = 2 * CR0 * bR := by rw [hcR]
  have hm : ms / cap / bR ≤ 4 * ms * tE / (tL * ta) := by
    rw [div_div, div_le_div_iff₀ (mul_pos hcap0 hbR0) (mul_pos htL hta)]
    have : tL * ta ≤ (2 * tE * bR) * (2 * cap) := mul_le_mul h2R h2c hta.le (by positivity)
    calc ms * (tL * ta) ≤ ms * ((2 * tE * bR) * (2 * cap)) := mul_le_mul_of_nonneg_left this hms
      _ = 4 * ms * tE * (cap * bR) := by ring
  have e1 : 2 * K + 2 * (K * bl + ms / cap) / bR =
      2 * K + 2 * K * (bl / bR) + 2 * (ms / cap / bR) := by
    field_simp
    ring
  rw [e1]
  have hκ0 : 0 ≤ κ := hK0.trans hκ
  have h3 : K * (bl / bR) ≤ κ * ρ := mul_le_mul hκ hρ (div_nonneg hbl0 hbR0.le) hκ0
  have h4 : 8 * ms * tE / (tL * ta) = 2 * (4 * ms * tE / (tL * ta)) := by ring
  rw [h4]
  nlinarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign, root moment: the count part at a selection (`ModSr2Hub2RootMomTupS`)

Prefix `sr2h2ms`.  For class `m`
with power `u = u_m`, base `N = 2^L`, `L ≥ 1`:

`Σ_{non-tail pieces of class m} cnt2 ≤ (A + B·max 1 μ_tot/(labS·labT))·T_m`
(**`sr2h2ms_count`**), with `T_m = sr2hrdCls M E sub m φ` (root class test),
`A = 32Φ·2^{LH}·(2·CJ0/2^{L(1−ν)} + 1)(1 + 2·CR0/2^L)`, `B = 128Φ·2^{LH}/(2^L·2^{L(1−ν)})`, and
`Φ = Σ_f (n^{−c(s_f(L_f)−u L_f)} + n^{−c(s_f(S_f)−u S_f)})` (`sr2h2msPhi`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The class power `u_m`. -/
def sr2h2msU (m : ℕ) : ℚ := if m = 0 then srCert2Primary.powers.1 else srCert2Primary.powers.2

theorem sr2h2ms_U_nonneg (m : ℕ) : 0 ≤ sr2h2msU m := by
  unfold sr2h2msU; split_ifs <;> norm_num [srCert2Primary]

/-- The endpoint sum `Φ`. -/
noncomputable def sr2h2msPhi (n : ℕ) (u : ℚ) : ℝ :=
  ∑ f : Fin 6,
    ((n : ℝ) ^ (((-(srC2 * (srFamSaving2 f (srFamChargedL2 f) - u * srFamChargedL2 f))) : ℚ) : ℝ) +
      (n : ℝ) ^ (((-(srC2 * (srFamSaving2 f (srFamStop2 f) - u * srFamStop2 f))) : ℚ) : ℝ))

theorem sr2h2ms_Phi_nonneg (n : ℕ) (u : ℚ) : 0 ≤ sr2h2msPhi n u := by
  unfold sr2h2msPhi; positivity

/-- `L = ⌊log₂ n · c⌋`. -/
abbrev sr2h2msL (n : ℕ) : ℕ := (Nat.log2 n * 199401) / 200000

/-- The constant `A` of the class link. -/
noncomputable def sr2h2msA (n : ℕ) (u : ℚ) (CJ0 CR0 : ℕ) : ℝ :=
  32 * sr2h2msPhi n u * (2 : ℝ) ^ ((sr2h2msL n : ℝ) * ((srH2 : ℚ) : ℝ)) *
    ((2 * (CJ0 : ℝ) / (2 : ℝ) ^ ((sr2h2msL n : ℝ) * ((1 - srNu2 : ℚ) : ℝ)) + 1) *
      (1 + 2 * (CR0 : ℝ) / (2 : ℝ) ^ (sr2h2msL n : ℝ)))

/-- The constant `B` of the class link. -/
noncomputable def sr2h2msB (n : ℕ) (u : ℚ) : ℝ :=
  128 * sr2h2msPhi n u * (2 : ℝ) ^ ((sr2h2msL n : ℝ) * ((srH2 : ℚ) : ℝ)) /
    ((2 : ℝ) ^ (sr2h2msL n : ℝ) * (2 : ℝ) ^ ((sr2h2msL n : ℝ) * ((1 - srNu2 : ℚ) : ℝ)))

theorem sr2h2ms_A_nonneg (n : ℕ) (u : ℚ) (CJ0 CR0 : ℕ) : 0 ≤ sr2h2msA n u CJ0 CR0 := by
  unfold sr2h2msA; have := sr2h2ms_Phi_nonneg n u; positivity

theorem sr2h2ms_B_nonneg (n : ℕ) (u : ℚ) : 0 ≤ sr2h2msB n u := by
  unfold sr2h2msB; have := sr2h2ms_Phi_nonneg n u; positivity

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)

/-- The labelling of a root selection is the affine labelling on hub names (pulled back). -/
theorem sr2h2ms_lab_sig (τ : ℕ) :
    (S.dat.lab.sig τ).sum = sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
      (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) :=
  sr2latu_sig_sum (lay := sr2hrdLay M E.x.n) S.φ (sr2hreP (SL := sr2hpySL E.x.n)) ⟨0, S.hn⟩
    (sr2hreE (sr2hpySL_pos E.x.n) S.sub S.srk ⟨0, S.hn⟩) (fun _ _ => Nat.zero_lt_one) τ

theorem sr2h2ms_cR_mul (τ : ℕ) :
    S.dat.lab.cR τ * 2 ^ (S.dat.lab.sig τ).sum = sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n := by
  rw [sr2h2ms_lab_sig]
  exact sr2latu_cR_mul (lay := sr2hrdLay M E.x.n) S.φ (sr2hreP (SL := sr2hpySL E.x.n)) ⟨0, S.hn⟩
    (sr2hreE (sr2hpySL_pos E.x.n) S.sub S.srk ⟨0, S.hn⟩) τ

theorem sr2h2ms_cJ_mul (τ : ℕ) :
    S.dat.lab.cJ τ * 2 ^ (S.dat.lab.sig τ).sum =
      sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub := by
  rw [sr2h2ms_lab_sig]
  exact sr2h2mt_cJ_mul (lay := sr2hrdLay M E.x.n) S.φ (sr2hreP (SL := sr2hpySL E.x.n)) ⟨0, S.hn⟩
    (sr2hreE (sr2hpySL_pos E.x.n) S.sub S.srk ⟨0, S.hn⟩) τ

/-- The crossing exponent of the class factor is `u·σ` (one base type). -/
theorem sr2h2ms_exp_eq (u : ℚ) (τ : ℕ) :
    sr2lattExp (lay := sr2hrdLay M E.x.n) (fun _ => u) S.φ
        (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) =
      u * (sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
        (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) : ℚ) := by
  have h := sr2latu_sigG_sum (lay := sr2hrdLay M E.x.n) S.φ (fun _ _ => Nat.zero_lt_one)
    (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ)
  unfold sr2lattExp
  rw [← Finset.mul_sum, ← Nat.cast_sum, h]

set_option maxHeartbeats 1600000 in
/-- **One non-tail tuple**: its count part times its piece count is a class-link term. -/
theorem sr2h2ms_tup {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (hlab : Sr2lvtLabOK (rootInstOfListInst E.x E.w) S.sub S.Fr.F S.dat.lab)
    (hL1 : 1 ≤ sr2h2msL E.x.n) (u : ℚ) (hu : 0 ≤ u) (τ : ℕ)
    (ht : (sr2hpcParT E S.dat.lab τ).tail = false) :
    ((sr2hpcParT E S.dat.lab τ).N : ℝ) ^ (((srH2 - srExchRate (sr2hpcParT E S.dat.lab τ).N
        (sr2hpcParT E S.dat.lab τ).e - srFamSaving2 (sr2hpcParT E S.dat.lab τ).f
          (srExchRate (sr2hpcParT E S.dat.lab τ).N (sr2hpcParT E S.dat.lab τ).e) : ℚ) : ℝ)) *
      (∑ cc ∈ range (2 * sr2hpcNCh (sr2hpcCols E S.sub S.Fr S.dat.lab τ)
          (sr2hpcBC (sr2hpcParT E S.dat.lab τ))),
        (sr2hpcNCh (sr2hp2cRowPcs E S.sub S.Fr S.dat.lab τ (cc / 2))
          (sr2hpcBR (sr2hpcParT E S.dat.lab τ)) : ℝ)) ≤
    (sr2h2msA E.x.n u (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
        (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) * (2 : ℝ)⁻¹ ^ sr2lagSig (lay := sr2hrdLay M E.x.n)
          S.φ (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) +
      sr2h2msB E.x.n u * (sr2h2mnMass E S.sub S.Fr S.dat.lab τ : ℝ)) *
      ((sr2lattF (lay := sr2hrdLay M E.x.n) (fun _ => u) S.φ
        (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) : ℚ) : ℝ) := by
  set P := sr2hpcParT E S.dat.lab τ with hPdef
  set L := sr2h2msL E.x.n with hLdef
  have hPN : P.N = 2 ^ L := rfl
  set e := P.e with hedef
  have heσ : e = sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ
      (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) := S.sr2h2ms_lab_sig τ
  set σ := sr2lagSig (lay := sr2hrdLay M E.x.n) S.φ (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ)
  set x := srExchRate P.N P.e with hxdef
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hxL : (L : ℝ) * (x : ℝ) = (e : ℝ) := by
    have : x = (e : ℚ) / (L : ℚ) := by
      rw [hxdef, hPN]; unfold srExchRate; rw [Nat.log2_two_pow, max_eq_right (by exact_mod_cast hL1)]
    rw [this]; push_cast; field_simp
  obtain ⟨hF1, hF2, hF3, -⟩ := sr2hpc_par_F E (S.dat.lab.sig τ) ht
  have hx0 : 0 ≤ x := sr2hpc_x_nonneg _ _
  have hxs : x ≤ 79 / 250 := hF2.trans (sr2h2mi_stop_le _)
  set sv := srFamSaving2 P.f x
  -- the count part
  have hcnt : ((P.N : ℕ) : ℝ) ^ (((srH2 - x - sv : ℚ) : ℝ)) =
      (2 : ℝ) ^ ((L : ℝ) * ((srH2 : ℚ) : ℝ)) * (2 : ℝ)⁻¹ ^ σ *
        ((2 ^ L : ℕ) : ℝ) ^ (-(((sv - u * x : ℚ)) : ℝ)) * (2 : ℝ) ^ (-((u * σ : ℚ) : ℝ)) := by
    rw [hPN, sr2h2mi_Npow, sr2h2mi_Npow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    rw [← heσ]
    push_cast
    linear_combination (-(1 : ℝ) - (u : ℝ)) * hxL
  have hend := sr2h2me_end (n := E.x.n) (by have := S.hn; omega) P.f hu hF1 hF2
  have hN : sr2hpcN E.x.n = 2 ^ L := rfl
  rw [hN] at hend
  have hF := sr2latt_rpow_le_F (lay := sr2hrdLay M E.x.n) (fun _ => u) S.φ
    (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ)
  rw [S.sr2h2ms_exp_eq u τ] at hF
  set Fq := ((sr2lattF (lay := sr2hrdLay M E.x.n) (fun _ => u) S.φ
    (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) : ℚ) : ℝ)
  set Φ := sr2h2msPhi E.x.n u
  have hΦ : ((2 ^ L : ℕ) : ℝ) ^ (-(((sv - u * x : ℚ)) : ℝ)) ≤ 16 * Φ := by
    refine hend.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    unfold Φ sr2h2msPhi
    exact Finset.single_le_sum (f := fun f : Fin 6 =>
      (E.x.n : ℝ) ^ (((-(srC2 * (srFamSaving2 f (srFamChargedL2 f) - u * srFamChargedL2 f))) : ℚ) : ℝ) +
      (E.x.n : ℝ) ^ (((-(srC2 * (srFamSaving2 f (srFamStop2 f) - u * srFamStop2 f))) : ℚ) : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ P.f)
  have hΦ0 : 0 ≤ Φ := sr2h2ms_Phi_nonneg _ _
  have hFq0 : 0 ≤ Fq := by
    simp only [Fq]; exact_mod_cast (sr2lattF_pos _ _ _).le
  -- the piece count
  set tE : ℝ := (2 : ℝ) ^ e
  set ta : ℝ := (2 : ℝ) ^ ((L : ℝ) * ((1 - srNu2 : ℚ) : ℝ))
  set tL : ℝ := (2 : ℝ) ^ (L : ℝ)
  have htE : 0 < tE := by positivity
  have hta : 0 < ta := by positivity
  have htL : 0 < tL := by positivity
  have hν : (0 : ℚ) ≤ 1 - srNu2 - x := by norm_num [srNu2]; linarith
  have hbC : ta / (2 * tE) ≤ ((sr2hpcBC P : ℕ) : ℝ) := by
    have h := sr2h2mi_ES_ge L (r := 1 - srNu2 - x) hν
    unfold sr2hpcBC; rw [if_neg (by simp [ht] : ¬ P.tail = true), hPN]
    refine le_trans (le_of_eq ?_) h
    simp only [ta, tE]
    rw [← Real.rpow_natCast, div_eq_iff (by positivity), show (2 : ℝ) * (2 : ℝ) ^ (e : ℝ) =
      (2 : ℝ) ^ ((e : ℝ) + 1) by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring,
      ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; linear_combination (1 : ℝ) * hxL
  have hbR : tL / (2 * tE) ≤ ((sr2hpcBR P : ℕ) : ℝ) := by
    have h := sr2h2mi_ES_ge L (r := 1 - x) (by linarith)
    unfold sr2hpcBR; rw [hPN]
    refine le_trans (le_of_eq ?_) h
    simp only [tL, tE]
    rw [← Real.rpow_natCast, div_eq_iff (by positivity), show (2 : ℝ) * (2 : ℝ) ^ (e : ℝ) =
      (2 : ℝ) ^ ((e : ℝ) + 1) by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring,
      ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; linear_combination (1 : ℝ) * hxL
  have hcap : ta / 2 ≤ ((sr2hp2cCap E P : ℕ) : ℝ) := by
    have h := sr2h2mi_ES_ge L (r := 1 - srNu2) (by norm_num [srNu2])
    unfold sr2hp2cCap; rw [hPN]
    refine le_trans (le_of_eq ?_) h
    simp only [ta]
    rw [div_eq_iff (by norm_num), show (2 : ℝ) ^ ((L : ℝ) * ((1 - srNu2 : ℚ) : ℝ) - 1) * 2 =
      (2 : ℝ) ^ ((L : ℝ) * ((1 - srNu2 : ℚ) : ℝ) - 1 + 1) by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]]
    congr 1; ring
  have hcJ : ((S.dat.lab.cJ τ : ℕ) : ℝ) * tE =
      (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub : ℝ) := by
    have := S.sr2h2ms_cJ_mul τ; simp only [tE]; exact_mod_cast this
  have hcR : ((S.dat.lab.cR τ : ℕ) : ℝ) * tE = (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n : ℝ) := by
    have := S.sr2h2ms_cR_mul τ; simp only [tE]; exact_mod_cast this
  have hcols : ((sr2hpcCols E S.sub S.Fr S.dat.lab τ).length : ℝ) ≤ (S.dat.lab.cJ τ : ℝ) := by
    exact_mod_cast sr2h2mt_cols_le E S.sub S.Fr S.dat.lab hS.hpair hlab τ
  have hbl : ((sr2hp2cBlocks E S.sub S.Fr S.dat.lab τ).length : ℝ) ≤ (S.dat.lab.cR τ : ℝ) := by
    exact_mod_cast sr2h2mt_blocks_le E S.sub S.Fr S.dat.lab hS.hpair hlab τ
  have hpcs := sr2h2mt_pcs_real (sr2h2mn_nch_le _ (sr2hpc_BC_pos P)) hcols hbl hcJ hcR hbC hbR hcap
    htE hta htL (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg
      (sr2h2mnMass E S.sub S.Fr S.dat.lab τ)) (Nat.cast_nonneg _)
  have hcs := (sr2h2mn_cnt_le E S.sub S.Fr S.dat.lab τ).trans hpcs
  -- assemble
  set cs := ∑ cc ∈ range (2 * sr2hpcNCh (sr2hpcCols E S.sub S.Fr S.dat.lab τ)
      (sr2hpcBC (sr2hpcParT E S.dat.lab τ))),
    (sr2hpcNCh (sr2hp2cRowPcs E S.sub S.Fr S.dat.lab τ (cc / 2))
      (sr2hpcBR (sr2hpcParT E S.dat.lab τ)) : ℝ)
  have hcs0 : 0 ≤ cs := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set ms : ℝ := (sr2h2mnMass E S.sub S.Fr S.dat.lab τ : ℝ)
  set κ := 2 * (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub : ℝ) / ta + 1
  set ρ := 2 * (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n : ℝ) / tL
  have hms0 : 0 ≤ ms := Nat.cast_nonneg _
  have hκ0 : 0 ≤ κ := by simp only [κ]; positivity
  have hρ0 : 0 ≤ ρ := by simp only [ρ]; positivity
  set G := (2 : ℝ) ^ ((L : ℝ) * ((srH2 : ℚ) : ℝ))
  have hG0 : 0 ≤ G := by positivity
  set hv := (2 : ℝ)⁻¹ ^ σ
  have hv0 : 0 ≤ hv := by positivity
  have hvE : hv * tE = 1 := by
    simp only [hv, tE, heσ]; rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  have hc1 : ((P.N : ℕ) : ℝ) ^ (((srH2 - x - sv : ℚ) : ℝ)) ≤ G * hv * (16 * Φ) * Fq := by
    rw [hcnt]
    have h2 : (2 : ℝ) ^ (-((u * σ : ℚ) : ℝ)) ≤ Fq := by
      have : ((u * σ : ℚ) : ℝ) = ((u * (σ : ℚ) : ℚ) : ℝ) := rfl
      exact hF
    gcongr
  have hA : sr2h2msA E.x.n u (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
      (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) = 32 * Φ * G * (κ * (1 + ρ)) := by
    unfold sr2h2msA; ring
  have hB : sr2h2msB E.x.n u = 128 * Φ * G / (tL * ta) := rfl
  rw [hA, hB]
  calc ((P.N : ℕ) : ℝ) ^ (((srH2 - x - sv : ℚ) : ℝ)) * cs
      ≤ (G * hv * (16 * Φ) * Fq) * (2 * (κ * (1 + ρ)) + 8 * ms * tE / (tL * ta)) :=
        mul_le_mul hc1 hcs hcs0 (by positivity)
    _ = (32 * Φ * G * (κ * (1 + ρ)) * hv + 128 * Φ * G / (tL * ta) * ms * (hv * tE)) * Fq := by
        field_simp; ring
    _ = _ := by rw [hvE, mul_one]

/-- The class-`m` non-tail count weight of a tuple. -/
noncomputable def sr2h2msG (τ : ℕ) : ℝ :=
  if (sr2hpcParT E S.dat.lab τ).tail = false then
    ((sr2hpcParT E S.dat.lab τ).N : ℝ) ^ (((srH2 - srExchRate (sr2hpcParT E S.dat.lab τ).N
        (sr2hpcParT E S.dat.lab τ).e - srFamSaving2 (sr2hpcParT E S.dat.lab τ).f
          (srExchRate (sr2hpcParT E S.dat.lab τ).N (sr2hpcParT E S.dat.lab τ).e) : ℚ) : ℝ)) *
      (∑ cc ∈ range (2 * sr2hpcNCh (sr2hpcCols E S.sub S.Fr S.dat.lab τ)
          (sr2hpcBC (sr2hpcParT E S.dat.lab τ))),
        (sr2hpcNCh (sr2hp2cRowPcs E S.sub S.Fr S.dat.lab τ (cc / 2))
          (sr2hpcBR (sr2hpcParT E S.dat.lab τ)) : ℝ))
  else 0

/-- The class-`m` non-tail count of a tuple (as a function on tuples). -/
noncomputable def sr2h2msH (m : Fin 2) (τ : Fin S.dat.lab.nT) : ℝ :=
  if S.rc τ = m ∧ (sr2hpcParT E S.dat.lab τ.val).tail = false then
    ((sr2hpcParT E S.dat.lab τ.val).N : ℝ) ^ (((srH2 - srExchRate (sr2hpcParT E S.dat.lab τ.val).N
      (sr2hpcParT E S.dat.lab τ.val).e - srFamSaving2 (sr2hpcParT E S.dat.lab τ.val).f
        (srExchRate (sr2hpcParT E S.dat.lab τ.val).N (sr2hpcParT E S.dat.lab τ.val).e) : ℚ) : ℝ))
  else 0

set_option maxHeartbeats 1600000 in
/-- **The count part at a selection** (class `m`). -/
theorem sr2h2ms_count {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (hT : Sr2hrdTB M E S.sub S.srk S.φ) (hM : 10 ^ 98 ≤ M) (hL1 : 1 ≤ sr2h2msL E.x.n)
    (m : Fin 2) :
    ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
        S.rc (S.rk2 pc) = m ∧ (S.pcs2 pc).tail = false), S.cnt2 pc ≤
      (sr2h2msA E.x.n (sr2h2msU m)
          (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
          (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n) +
        sr2h2msB E.x.n (sr2h2msU m) *
          ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ) /
          (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ)) *
        ((sr2hrdCls M E S.sub m.val S.φ : ℚ) : ℝ) := by
  classical
  have hlab : Sr2lvtLabOK (rootInstOfListInst E.x E.w) S.sub S.Fr.F S.dat.lab := by
    rw [hS.frame]
    exact (sr2hrd_hlab hT (sr2hrtRecC_done M hM) S.hn hS.hsubdec hS.hrk).1
  have hu : 0 ≤ sr2h2msU m := sr2h2ms_U_nonneg _
  have h0 : ∀ τ, 0 ≤ S.sr2h2msH m τ := fun τ => by unfold sr2h2msH; split_ifs <;> positivity
  have e1 : ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
        S.rc (S.rk2 pc) = m ∧ (S.pcs2 pc).tail = false), S.cnt2 pc =
      ∑ pc : Fin S.nPc2, S.sr2h2msH m ((S.keys2.get pc).1) := by
    rw [Finset.sum_filter]; rfl
  rw [e1]
  refine (sr2h2mn_keys_le E S.sub S.Fr S.dat.lab (S.sr2h2msH m) h0).trans ?_
  -- to a range sum with the population filter
  have e2 : ∑ τ : Fin S.dat.lab.nT, S.sr2h2msH m τ *
        ∑ cc ∈ range (2 * sr2hpcNCh (sr2hpcCols E S.sub S.Fr S.dat.lab τ.val)
            (sr2hpcBC (sr2hpcParT E S.dat.lab τ.val))),
          (sr2hpcNCh (sr2hp2cRowPcs E S.sub S.Fr S.dat.lab τ.val (cc / 2))
            (sr2hpcBR (sr2hpcParT E S.dat.lab τ.val)) : ℝ) =
      ∑ τ ∈ range S.dat.lab.nT, (if S.dat.lab.pop τ = m.val then S.sr2h2msG τ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun τ => if S.dat.lab.pop τ = m.val then S.sr2h2msG τ else 0)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hp : S.dat.lab.pop τ.val < 2 := sr2lag_pop_lt (lay := sr2hrdLay M E.x.n) S.φ
      (sr2hreP (SL := sr2hpySL E.x.n) (nSub := S.nSub)) ⟨0, S.hn⟩
      (sr2hreE (sr2hpySL_pos E.x.n) S.sub S.srk ⟨0, S.hn⟩) τ.val
    have hrc : S.rc τ = m ↔ S.dat.lab.pop τ.val = m.val := by
      unfold rc; constructor
      · intro h1; split_ifs at h1 with h2 <;> subst h1 <;> simp <;> omega
      · intro h1; rcases m with ⟨_ | _ | _, hm⟩ <;> simp_all <;> omega
    simp only [sr2h2msH, sr2h2msG]
    by_cases ha : S.dat.lab.pop τ.val = m.val <;> by_cases hb : (sr2hpcParT E S.dat.lab τ.val).tail = false <;>
      simp [ha, hb, hrc]
  rw [e2]
  have hA0 := sr2h2ms_A_nonneg E.x.n (sr2h2msU m)
    (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub)
    (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n)
  have hB0 := sr2h2ms_B_nonneg E.x.n (sr2h2msU m)
  have hR := sr2hrtRecC_done M hM
  have H := sr2lal_hyp (numR := E.x.n) S.φ (sr2hreP (SL := sr2hpySL E.x.n) (nSub := S.nSub))
    (sr2hrt_layOK hR E.x.n)
    (fun _ => sr2lag_rankB_lt (sr2hrt_layOK hR E.x.n) S.φ (sr2late_pinj S.φ (sr2hrd_tb_pi hT)) _ _)
  have hinj := sr2hre_E_inj (sr2hpySL_pos E.x.n) S.sub S.srk hS.hsubdec hS.hrk
  have hlink := sr2h2mh_link S.φ (rootInstOfListInst E.x E.w) S.sub
    (sr2hreE (sr2hpySL_pos E.x.n) S.sub S.srk)
    (sr2hreInv (sr2hpySL_pos E.x.n) S.sub S.srk ⟨0, S.hn⟩) ⟨0, S.hn⟩
    (sr2hreE (sr2hpySL_pos E.x.n) S.sub S.srk ⟨0, S.hn⟩)
    ⟨fun _ => 0, fun _ => ⟨0, S.hn⟩, fun _ => 0⟩ H
    (sr2hre_inv_E (sr2hpySL_pos E.x.n) S.sub S.srk _ hinj)
    (sr2hre_P_E (sr2hpySL_pos E.x.n) S.sub S.srk) m.val (fun _ => sr2h2msU m) hA0 hB0 S.sr2h2msG
    (fun τ _ _ => by
      unfold sr2h2msG
      split_ifs with ht
      · have := S.sr2h2ms_tup hS hlab hL1 (sr2h2msU m) hu τ ht
        have hm : (sr2h2mnMass E S.sub S.Fr S.dat.lab τ : ℝ) =
            (sr2h2mhMass (rootInstOfListInst E.x E.w) S.sub (S.dat.frame S.sub) S.dat.lab τ : ℝ) := by
          rw [sr2h2mn_mass_edges E S.sub S.Fr S.dat.lab hS.hpair τ, sr2h2mh_mass_def, hS.frame]
        rw [hm] at this
        exact this
      · have := sr2lattF_pos (lay := sr2hrdLay M E.x.n) (fun _ => sr2h2msU m) S.φ
          (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ)
        have : (0 : ℝ) ≤ ((sr2lattF (lay := sr2hrdLay M E.x.n) (fun _ => sr2h2msU m) S.φ
          (sr2lagTbAt (lay := sr2hrdLay M E.x.n) S.φ τ) : ℚ) : ℝ) := by exact_mod_cast this.le
        exact mul_nonneg (add_nonneg (mul_nonneg hA0 (pow_nonneg (by norm_num) _))
          (mul_nonneg hB0 (Nat.cast_nonneg _))) this)
  exact hlink

end Sr2hpySel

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
# Root `Bq` with floored widths: the block factors at the root type (`ModSr2HubRootMomBqBlk`)

Prefix `sr2hrqb`.

* `sr2hrqb_blkQ1`, `sr2hrqb_blkQ2` (main class, `p = 0`), `sr2hrqb_blkQ3` (pure class, `p = 1`).

Hypothesis: `10^6 ≤ bw` (true for `M ≥ 10^12`), so every site width is positive and the
source-label count fits.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Root affine record. -/
abbrev sr2hrqbA : Sr2Affine := srCert2Primary.aff

/-- Main tilt of a root block. -/
noncomputable def sr2hrqbY0 : ℕ → ℝ :=
  sr2lbqYv sr2hrqbA.F.sites (sr2lklZ sr2hrqbA.F.weights srCert2Primary.powers.1) sr2hrqbA.O.sites
    (sr2lklZ sr2hrqbA.O.weights srCert2Primary.powers.1)

/-- Pure tilt of a root block. -/
noncomputable def sr2hrqbY1 : ℕ → ℝ :=
  sr2lbqYv [] [] sr2hrqbA.O.sites (sr2lklZ sr2hrqbA.O.weights srCert2Primary.powers.2)

/-! ## 1. Ledger facts (kernel-checked) -/

theorem sr2hrqb_zF0 : ∀ i < sr2hrqbA.F.sites.length,
    0 < (sr2lklZ sr2hrqbA.F.weights srCert2Primary.powers.1).getD i 0 := by decide +kernel

theorem sr2hrqb_zO0 : ∀ i < sr2hrqbA.O.sites.length,
    0 < (sr2lklZ sr2hrqbA.O.weights srCert2Primary.powers.1).getD i 0 := by decide +kernel

theorem sr2hrqb_zO1 : ∀ i < sr2hrqbA.O.sites.length,
    0 < (sr2lklZ sr2hrqbA.O.weights srCert2Primary.powers.2).getD i 0 := by decide +kernel

theorem sr2hrqb_mF : ∀ s ∈ sr2hrqbA.F.sites, (1 : ℚ) / 10 ^ 6 ≤ s.2 := by decide +kernel

theorem sr2hrqb_mO : ∀ s ∈ sr2hrqbA.O.sites, (1 : ℚ) / 10 ^ 6 ≤ s.2 := by decide +kernel

theorem sr2hrqb_rates : (0 : ℚ) ≤ sr2hrqbA.vy ∧ sr2hrqbA.vy ≤ sr2hrqbA.y ∧ 0 ≤ sr2hrqbA.vt ∧
    sr2hrqbA.vt ≤ sr2hrqbA.t ∧ 0 ≤ sr2hrqbA.z ∧ 0 ≤ sr2hrqbA.xf ∧
    0 ≤ sr2hrqbA.k - sr2hrqbA.y - sr2hrqbA.t - sr2hrqbA.z ∧ 0 ≤ sr2hrqbA.y ∧ 0 ≤ sr2hrqbA.t ∧
    (1 : ℚ) / 10 ^ 4 ≤ sr2hrqbA.y + (sr2hrqbA.k - sr2hrqbA.y - sr2hrqbA.t - sr2hrqbA.z) -
      sr2hrqbA.vy - sr2hrqbA.xf := by
  norm_num [sr2hrqbA, srCert2Primary]

theorem sr2hrqb_powers_mem :
    srCert2Primary.powers.1 ∈ [srCert2Primary.powers.1, srCert2Primary.powers.2] ∧
      srCert2Primary.powers.2 ∈ [srCert2Primary.powers.1, srCert2Primary.powers.2] := by simp

/-! ## 2. Widths -/

section W

variable {bw : ℕ} (hbw : 10 ^ 6 ≤ bw)
include hbw

theorem sr2hrqb_W_pos {s : ℕ × ℚ} (hs : (1 : ℚ) / 10 ^ 6 ≤ s.2) : 0 < sr2lakrW bw s.2 := by
  unfold sr2lakrW
  apply Nat.floor_pos.2
  have : (10 ^ 6 : ℚ) ≤ bw := by exact_mod_cast hbw
  calc (1 : ℚ) = 10 ^ 6 * (1 / 10 ^ 6) := by norm_num
    _ ≤ bw * s.2 := mul_le_mul this hs (by norm_num) (by positivity)



/-- **The source-label count** at floored widths. -/
theorem sr2hrqb_src :
    (2 : ℝ) ^ ((sr2lakrW bw sr2hrqbA.y - sr2lakrAp sr2hrqbA bw -
        Nat.clog 2 (17 ^ sr2lakrSp sr2hrqbA bw)) + sr2lakrAp sr2hrqbA bw) *
      (17 : ℝ) ^ sr2lakrSp sr2hrqbA bw ≤ sr2lbqE bw (-(sr2hrqbA.y : ℝ)) := by
  obtain ⟨hvy0, hvyy, -, -, -, hxf0, hf0, hy0, -, hsl⟩ := sr2hrqb_rates
  set a := sr2hrqbA
  set Wy := sr2lakrW bw a.y
  set Wvy := sr2lakrW bw a.vy
  set Wxf := sr2lakrW bw a.xf
  set Wf := sr2lakrW bw (a.k - a.y - a.t - a.z)
  set c := Nat.clog 2 (17 ^ sr2lakrSp a bw)
  have hc : c ≤ 5 + Wxf - Wf := sr2lbq_clog_sp _ _
  have hB : Wvy ≤ Wy := Nat.floor_le_floor (mul_le_mul_of_nonneg_left hvyy (Nat.cast_nonneg _))
  have hA : Wvy + 5 + Wxf ≤ Wy + Wf := by
    have h1 := sr2hrqb_W_le bw hvy0 (q := a.vy)
    have h2 := sr2hrqb_W_le bw hxf0
    have h3 := sr2hrqb_W_ge bw a.y
    have h4 := sr2hrqb_W_ge bw (a.k - a.y - a.t - a.z)
    have hb : (10 ^ 6 : ℝ) ≤ bw := by exact_mod_cast hbw
    have hs : ((1 / 10 ^ 4 : ℚ) : ℝ) ≤ ((a.y + (a.k - a.y - a.t - a.z) - a.vy - a.xf : ℚ) : ℝ) := by
      exact_mod_cast hsl
    push_cast at hs
    have : ((Wvy + 5 + Wxf : ℕ) : ℝ) ≤ ((Wy + Wf : ℕ) : ℝ) := by
      push_cast
      have : (bw : ℝ) * (1 / 10 ^ 4) ≤ (bw : ℝ) * ((a.y : ℝ) + ((a.k : ℝ) - a.y - a.t - a.z) -
          a.vy - a.xf) := mul_le_mul_of_nonneg_left hs (by positivity)
      push_cast at h3 h4
      nlinarith
    exact_mod_cast this
  have hfit : Wvy + c ≤ Wy := by omega
  have hsp : (17 : ℝ) ^ sr2lakrSp a bw ≤ (2 : ℝ) ^ c := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (17 ^ sr2lakrSp a bw)
    exact_mod_cast this
  have he : Wy - sr2lakrAp a bw - c + sr2lakrAp a bw + c = Wy := by
    show Wy - Wvy - c + Wvy + c = Wy; omega
  calc (2 : ℝ) ^ (Wy - sr2lakrAp a bw - c + sr2lakrAp a bw) * (17 : ℝ) ^ sr2lakrSp a bw
      ≤ (2 : ℝ) ^ (Wy - sr2lakrAp a bw - c + sr2lakrAp a bw) * (2 : ℝ) ^ c :=
        mul_le_mul_of_nonneg_left hsp (by positivity)
    _ = (2 : ℝ) ^ Wy := by rw [← pow_add, he]
    _ ≤ _ := sr2hrqb_two_W_le bw hy0

end W

/-! ## 3. Generic floored facts at `a = sr2hrqbA` -/

theorem sr2hrqb_tgt (bw : ℕ) :
    (2 : ℝ) ^ (sr2lakrTp sr2hrqbA bw + (sr2lakrW bw sr2hrqbA.t - sr2lakrTp sr2hrqbA bw)) ≤
      sr2lbqE bw (-(sr2hrqbA.t : ℝ)) := by
  obtain ⟨-, -, -, hvtt, -, -, -, -, ht0, -⟩ := sr2hrqb_rates
  have hle : sr2lakrTp sr2hrqbA bw ≤ sr2lakrW bw sr2hrqbA.t :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left hvtt (Nat.cast_nonneg _))
  rw [Nat.add_sub_cancel' hle]
  exact sr2hrqb_two_W_le bw ht0

theorem sr2hrqb_inv_apt (bw : ℕ) :
    (2 : ℝ)⁻¹ ^ (sr2lakrAp sr2hrqbA bw + sr2lakrTp sr2hrqbA bw) ≤
      4 * sr2lbqE bw ((sr2hrqbA.vy + sr2hrqbA.vt : ℚ) : ℝ) := by
  rw [pow_add]
  have h1 := sr2hrqb_inv_W_le bw sr2hrqbA.vy
  have h2 := sr2hrqb_inv_W_le bw sr2hrqbA.vt
  have e : sr2lbqE bw ((sr2hrqbA.vy + sr2hrqbA.vt : ℚ) : ℝ) =
      sr2lbqE bw (sr2hrqbA.vy : ℝ) * sr2lbqE bw (sr2hrqbA.vt : ℝ) := by
    rw [sr2lbqE_mul]; push_cast; rfl
  rw [e]
  calc (2 : ℝ)⁻¹ ^ sr2lakrAp sr2hrqbA bw * (2 : ℝ)⁻¹ ^ sr2lakrTp sr2hrqbA bw
      ≤ (2 * sr2lbqE bw (sr2hrqbA.vy : ℝ)) * (2 * sr2lbqE bw (sr2hrqbA.vt : ℝ)) :=
        mul_le_mul h1 h2 (by positivity) (by have := sr2lbqE_pos (bw : ℝ) (sr2hrqbA.vy : ℝ); linarith)
    _ = _ := by ring

theorem sr2hrqb_dX (bw : ℕ) :
    (17 : ℝ) ^ sr2lakrDX sr2hrqbA bw ≤
      sr2lbqE bw (-((sr2hrqbA.k - sr2hrqbA.y - sr2hrqbA.t - sr2hrqbA.z : ℚ) : ℝ)) :=
  sr2hrqb_pow_log_le bw sr2hrqb_rates.2.2.2.2.2.2.1

theorem sr2hrqb_dZ (bw : ℕ) :
    (17 : ℝ) ^ sr2lakrDZ sr2hrqbA bw ≤ sr2lbqE bw (-(sr2hrqbA.z : ℝ)) :=
  sr2hrqb_pow_log_le bw sr2hrqb_rates.2.2.2.2.1

/-! ## 4. The block factors at the root layout -/

/-- Separated-section constant of a root section at block length `bw`. -/
noncomputable def sr2hrqbKSec (bw : ℕ) (sites : List (ℕ × ℚ)) (scales : List (ℚ × List ℚ))
    (u : ℚ) : ℝ :=
  (((sr2lakrMasks bw sites).length + 1 : ℕ) : ℝ) ^ sites.length *
    ((3 : ℝ) ^ sites.length * sr2hrqbKS sites scales u)

theorem sr2hrqbKSec_nonneg (bw : ℕ) (sites : List (ℕ × ℚ)) (scales : List (ℚ × List ℚ)) (u : ℚ) :
    0 ≤ sr2hrqbKSec bw sites scales u := by
  unfold sr2hrqbKSec; have := sr2hrqbKS_nonneg sites scales u; positivity

section Root

variable (M n : ℕ) (hbw : 10 ^ 6 ≤ sr2hrtBw M)
include hbw

/-- The floored `SepB` at a root section, with the tilt hypotheses unpacked. -/
theorem sr2hrqb_sepB_root {sites : List (ℕ × ℚ)} {scales : List (ℚ × List ℚ)} {powers : List ℚ}
    {u : ℚ} (hu : u ∈ powers) (hm : ∀ s ∈ sites, (1 : ℚ) / 10 ^ 6 ≤ s.2)
    (hnd : (sites.map Prod.fst).Nodup) {Y : ℕ → ℝ} (hY : Sr2lbqTilt Y sites scales u) :
    sr2lsecSepB (sr2lakrMasks (sr2hrtBw M) sites) u Y ≤ sr2hrqbKSec (sr2hrtBw M) sites scales u *
      sr2lbqE (sr2hrtBw M) (srLookupQ (srEvalMaskSection 17 sites scales powers).sepVals u : ℝ) := by
  have h := sr2hrqb_sepB_le (bw := sr2hrtBw M) (fun s hs => lt_of_lt_of_le (by norm_num) (hm s hs))
    (fun s hs => sr2hrqb_W_pos hbw (hm s hs)) hnd scales powers hu Y (fun i => (hY i).1)
    (fun i => (hY i).2)
  unfold sr2hrqbKSec sr2lbqE
  calc _ ≤ _ := h
    _ = _ := by ring_nf

/-- **Main class, `lsR ≠ lsD` root block factor.** -/
theorem sr2hrqb_blkQ1 (C : ℕ → ℚ) (hC0 : ∀ β, 0 ≤ C β) (β : ℕ) :
    sr2lbqQ1 (sr2hrdLay M n) (fun _ => srCert2Primary.powers.1) (fun _ => sr2hrqbY0) C
        (fun _ => sr2hrtDXb M) (fun _ => sr2hrtDZb M) β ≤
      sr2hrqbKSec (sr2hrtBw M) sr2hrqbA.F.sites sr2hrqbA.F.weights srCert2Primary.powers.1 *
        (4 * ((C β : ℝ) * sr2hrqbKJ sr2hrqbA.O.sites srCert2Primary.powers.1 + 68) +
          sr2hrqbKSec (sr2hrtBw M) sr2hrqbA.O.sites sr2hrqbA.O.weights srCert2Primary.powers.1) *
        sr2lbqE (sr2hrtBw M) ((sr2LGains sr2hrqbA srCert2Primary.powers).1 : ℚ) := by
  obtain ⟨hndF, hndO, hcons⟩ := sr2hrk_mask_facts 0
  simp only at hcons
  have hYF : Sr2lbqTilt sr2hrqbY0 sr2hrqbA.F.sites sr2hrqbA.F.weights srCert2Primary.powers.1 :=
    sr2lbq_tilt1' hndF sr2hrqb_zF0 rfl
  have hYO : Sr2lbqTilt sr2hrqbY0 sr2hrqbA.O.sites sr2hrqbA.O.weights srCert2Primary.powers.1 :=
    sr2lbq_tilt2' hndO hcons sr2hrqb_zO0 rfl
  have hYp : ∀ j, 0 < sr2hrqbY0 j := sr2lbqYv_pos sr2hrqb_zF0 sr2hrqb_zO0
  have hmO0 : ∀ s ∈ sr2hrqbA.O.sites, 0 ≤ s.2 := fun s hs =>
    le_trans (by norm_num) (sr2hrqb_mO s hs)
  have hC' : (0 : ℝ) ≤ C β := by exact_mod_cast hC0 β
  have hAM := sr2hrqb_AM_le (sr2ltkTab (sr2hrdLay M n) β) (sr2hrtBw M) sr2hrqbA sr2hrqbA.O.weights
    [srCert2Primary.powers.1, srCert2Primary.powers.2] sr2hrqb_powers_mem.1 (hC0 β) hmO0 rfl rfl rfl
  have hSF := sr2hrqb_sepB_root M hbw (powers := [srCert2Primary.powers.1])
    (List.mem_singleton_self _) sr2hrqb_mF hndF hYF
  have hSO := sr2hrqb_sepB_root M hbw (powers := [srCert2Primary.powers.1, srCert2Primary.powers.2])
    sr2hrqb_powers_mem.1 sr2hrqb_mO hndO hYO
  unfold sr2lbqQ1 sr2lbqAM
  exact sr2hrqb_main1_abs sr2hrqbA srCert2Primary.powers.1 srCert2Primary.powers.2
    (by positivity) (by positivity) (by positivity) (by positivity)
    (sr2lsec_sepB_nonneg _ _ _ hYp) (by positivity) (by
      have := sr2lbq_thQ_prod_nonneg (sr2ltkTab (sr2hrdLay M n) β) srCert2Primary.powers.1
      push_cast at this ⊢; positivity)
    (sr2lsec_sepB_nonneg _ _ _ hYp) (sr2hrqbKSec_nonneg _ _ _ _) (by norm_num)
    (by have := sr2hrqbKJ_nonneg sr2hrqbA.O.sites srCert2Primary.powers.1; positivity)
    (sr2hrqbKSec_nonneg _ _ _ _)
    (sr2hrqb_src hbw) (sr2hrqb_tgt _) (sr2hrqb_dX _) (sr2hrqb_dZ _) hSF (sr2hrqb_inv_apt _)
    hAM hSO

/-- **Main class, `lsR = lsD` root block factor.** -/
theorem sr2hrqb_blkQ2 (C : ℕ → ℚ) (hC0 : ∀ β, 0 ≤ C β) (β : ℕ) :
    sr2lbqQ2 (sr2hrdLay M n) (fun _ => srCert2Primary.powers.1) (fun _ => sr2hrqbY0) C
        (fun _ => sr2hrtDXb M) (fun _ => sr2hrtDZb M) β ≤
      sr2hrqbKJ sr2hrqbA.F.sites srCert2Primary.powers.1 *
        (2 * ((C β : ℝ) * sr2hrqbKJ sr2hrqbA.O.sites srCert2Primary.powers.1 + 68) +
          sr2hrqbKSec (sr2hrtBw M) sr2hrqbA.O.sites sr2hrqbA.O.weights srCert2Primary.powers.1) *
        sr2lbqE (sr2hrtBw M) ((sr2LGains sr2hrqbA srCert2Primary.powers).1 : ℚ) := by
  obtain ⟨-, hndO, hcons⟩ := sr2hrk_mask_facts 0
  simp only at hcons
  have hYO : Sr2lbqTilt sr2hrqbY0 sr2hrqbA.O.sites sr2hrqbA.O.weights srCert2Primary.powers.1 :=
    sr2lbq_tilt2' hndO hcons sr2hrqb_zO0 rfl
  have hYp : ∀ j, 0 < sr2hrqbY0 j := sr2lbqYv_pos sr2hrqb_zF0 sr2hrqb_zO0
  have hmF0 : ∀ s ∈ sr2hrqbA.F.sites, 0 ≤ s.2 := fun s hs =>
    le_trans (by norm_num) (sr2hrqb_mF s hs)
  have hmO0 : ∀ s ∈ sr2hrqbA.O.sites, 0 ≤ s.2 := fun s hs =>
    le_trans (by norm_num) (sr2hrqb_mO s hs)
  have hAM := sr2hrqb_AM_le (sr2ltkTab (sr2hrdLay M n) β) (sr2hrtBw M) sr2hrqbA sr2hrqbA.O.weights
    [srCert2Primary.powers.1, srCert2Primary.powers.2] sr2hrqb_powers_mem.1 (hC0 β) hmO0 rfl rfl rfl
  have hJF := sr2hrqb_joB_le (sr2hrtBw M) sr2hrqbA.F.sites sr2hrqbA.F.weights
    [srCert2Primary.powers.1] (List.mem_singleton_self _) hmF0
  have hSO := sr2hrqb_sepB_root M hbw (powers := [srCert2Primary.powers.1, srCert2Primary.powers.2])
    sr2hrqb_powers_mem.1 sr2hrqb_mO hndO hYO
  unfold sr2lbqQ2 sr2lbqAM
  exact sr2hrqb_main2_abs sr2hrqbA srCert2Primary.powers.1 srCert2Primary.powers.2
    (by positivity) (by positivity) (by positivity)
    (by unfold sr2lsecJoB; exact prod_nonneg fun q _ => sr2lbq_thQ_nonneg _ _) (by positivity)
    (by
      have := sr2lbq_thQ_prod_nonneg (sr2ltkTab (sr2hrdLay M n) β) srCert2Primary.powers.1
      push_cast at this ⊢; have := hC0 β; positivity)
    (sr2lsec_sepB_nonneg _ _ _ hYp) (sr2hrqbKJ_nonneg _ _) (by norm_num)
    (by have := sr2hrqbKJ_nonneg sr2hrqbA.O.sites srCert2Primary.powers.1
        have : (0 : ℝ) ≤ C β := by exact_mod_cast hC0 β
        positivity)
    (sr2hrqbKSec_nonneg _ _ _ _)
    (sr2hrqb_tgt _) (sr2hrqb_dX _) (sr2hrqb_dZ _) hJF (sr2hrqb_inv_W_le _ _) hAM hSO

/-- **Pure class root block factor.** -/
theorem sr2hrqb_blkQ3 (C : ℕ → ℚ) (hC0 : ∀ β, 0 ≤ C β) (β : ℕ) :
    sr2lbqQ3 (sr2hrdLay M n) (fun _ => srCert2Primary.powers.2) (fun _ => sr2hrqbY1) C
        (fun _ => sr2hrtDZb M) β ≤
      (2 * ((C β : ℝ) * sr2hrqbKJ sr2hrqbA.O.sites srCert2Primary.powers.2 + 2) +
          sr2hrqbKSec (sr2hrtBw M) sr2hrqbA.O.sites sr2hrqbA.O.weights srCert2Primary.powers.2) *
        sr2lbqE (sr2hrtBw M) ((sr2LGains sr2hrqbA srCert2Primary.powers).2 : ℚ) := by
  obtain ⟨-, hndO, -⟩ := sr2hrk_mask_facts 1
  have hc0 : Sr2lbqCons [] [] sr2hrqbA.O.sites
      (sr2lklZ sr2hrqbA.O.weights srCert2Primary.powers.2) := fun i1 _ h1 => by simp at h1
  have hYO : Sr2lbqTilt sr2hrqbY1 sr2hrqbA.O.sites sr2hrqbA.O.weights srCert2Primary.powers.2 :=
    sr2lbq_tilt2' hndO hc0 sr2hrqb_zO1 rfl
  have hYp : ∀ j, 0 < sr2hrqbY1 j :=
    sr2lbqYv_pos (fun i hi => absurd hi (by simp)) sr2hrqb_zO1
  have hmO0 : ∀ s ∈ sr2hrqbA.O.sites, 0 ≤ s.2 := fun s hs =>
    le_trans (by norm_num) (sr2hrqb_mO s hs)
  have hAP := sr2hrqb_AP_le (sr2ltkTab (sr2hrdLay M n) β) (sr2hrtBw M) sr2hrqbA sr2hrqbA.O.weights
    [srCert2Primary.powers.1, srCert2Primary.powers.2] sr2hrqb_powers_mem.2 (hC0 β) hmO0 rfl rfl
  have hSO := sr2hrqb_sepB_root M hbw (powers := [srCert2Primary.powers.1, srCert2Primary.powers.2])
    sr2hrqb_powers_mem.2 sr2hrqb_mO hndO hYO
  unfold sr2lbqQ3 sr2lbqAP
  exact sr2hrqb_pure_abs sr2hrqbA srCert2Primary.powers.1 srCert2Primary.powers.2
    (by positivity) (by positivity) (by positivity)
    (by
      have := sr2lbq_thQ_prod_nonneg (sr2ltkTab (sr2hrdLay M n) β) srCert2Primary.powers.2
      push_cast at this ⊢; have := hC0 β; positivity)
    (sr2lsec_sepB_nonneg _ _ _ hYp) (by norm_num)
    (by have := sr2hrqbKJ_nonneg sr2hrqbA.O.sites srCert2Primary.powers.2
        have : (0 : ℝ) ≤ C β := by exact_mod_cast hC0 β
        positivity)
    (sr2hrqbKSec_nonneg _ _ _ _)
    (sr2hrqb_tgt _) (sr2hrqb_dZ _) (sr2hrqb_inv_W_le _ _) hAP hSO

end Root

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Root `Bq` with floored widths: section bounds at the root layout (`ModSr2HubRootMomBqCls`)

Prefix `sr2hrqb`.

* `sr2hrqb_secOK_main`: any rational `Bq ≥ (K1^nB + K2^nB) · E(bw, g_0)^nB` is a main-class
  section bound;
* `sr2hrqb_secOK_pure`: any rational `Bq ≥ K3^nB · E(bw, g_1)^nB` is a pure-class section bound.

With `sr2late_cls_mean_le` this gives `mean_p ≤ 4 labS labT Bq_p`. Hypothesis `10^6 ≤ bw`.
These results do not depend on the hub piece record.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Main `lsR ≠ lsD` block constant (selection constant `C = 5`). -/
noncomputable def sr2hrqbK1 (M : ℕ) : ℝ :=
  sr2hrqbKSec (sr2hrtBw M) sr2hrqbA.F.sites sr2hrqbA.F.weights srCert2Primary.powers.1 *
    (4 * (((5 : ℚ) : ℝ) * sr2hrqbKJ sr2hrqbA.O.sites srCert2Primary.powers.1 + 68) +
      sr2hrqbKSec (sr2hrtBw M) sr2hrqbA.O.sites sr2hrqbA.O.weights srCert2Primary.powers.1)

/-- Main `lsR = lsD` block constant. -/
noncomputable def sr2hrqbK2 (M : ℕ) : ℝ :=
  sr2hrqbKJ sr2hrqbA.F.sites srCert2Primary.powers.1 *
    (2 * (((5 : ℚ) : ℝ) * sr2hrqbKJ sr2hrqbA.O.sites srCert2Primary.powers.1 + 68) +
      sr2hrqbKSec (sr2hrtBw M) sr2hrqbA.O.sites sr2hrqbA.O.weights srCert2Primary.powers.1)

/-- Pure block constant. -/
noncomputable def sr2hrqbK3 (M : ℕ) : ℝ :=
  2 * (((5 : ℚ) : ℝ) * sr2hrqbKJ sr2hrqbA.O.sites srCert2Primary.powers.2 + 2) +
    sr2hrqbKSec (sr2hrtBw M) sr2hrqbA.O.sites sr2hrqbA.O.weights srCert2Primary.powers.2

/-- The root block table passes the selection tests (`C = 5`). -/
theorem sr2hrqb_sel (M n β : ℕ) :
    sr2lakrlOK [srCert2Primary.powers.1, srCert2Primary.powers.2]
      (sr2ltkTab (sr2hrdLay M n) β) := by
  have hmsk : ∀ m ∈ (sr2hrtTy M).oM, m < 2 ^ 17 := fun m hm =>
    sr2hrt_mask_lt M m (List.mem_append_right _ hm)
  have hu : ∀ u ∈ [srCert2Primary.powers.1, srCert2Primary.powers.2], 0 ≤ u := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> norm_num [srCert2Primary]
  exact sr2lakrl_ok hmsk hu

theorem sr2hrqb_JT (M n : ℕ) :
    (sr2hrdLay M n).JT ≤ (sr2hrdLay M n).dX + (sr2hrdLay M n).SP :=
  sr2hpl_JT_le (sr2hrt_nJ_le M)

theorem sr2hrqb_sum_const (M n d : ℕ) :
    (sr2hrdLay M n).nB * d = ∑ β ∈ range (sr2hrdLay M n).nB, (fun _ => d) β := by
  simp [sum_const, card_range]

section Root

variable (M n : ℕ) (hbw : 10 ^ 6 ≤ sr2hrtBw M)
include hbw

omit hbw in
theorem sr2hrqb_prod_le {Q : ℕ → ℝ} {K g : ℝ} (hQ0 : ∀ β, 0 ≤ Q β)
    (hQ : ∀ β, Q β ≤ K * sr2lbqE (sr2hrtBw M) g) :
    ∏ β ∈ range (sr2hrdLay M n).nB, Q β ≤
      K ^ (sr2hrdLay M n).nB * sr2lbqE (sr2hrtBw M) g ^ (sr2hrdLay M n).nB := by
  calc ∏ β ∈ range (sr2hrdLay M n).nB, Q β
      ≤ ∏ β ∈ range (sr2hrdLay M n).nB, (K * sr2lbqE (sr2hrtBw M) g) :=
        prod_le_prod (fun β _ => hQ0 β) (fun β _ => hQ β)
    _ = _ := by rw [prod_const, card_range, mul_pow]

/-- **Main-class section bound at the root layout.** -/
theorem sr2hrqb_secOK_main (Bq : ℚ)
    (hBq : (sr2hrqbK1 M ^ (sr2hrdLay M n).nB + sr2hrqbK2 M ^ (sr2hrdLay M n).nB) *
      sr2lbqE (sr2hrtBw M) ((sr2LGains sr2hrqbA srCert2Primary.powers).1 : ℚ) ^
        (sr2hrdLay M n).nB ≤ (Bq : ℝ)) :
    Sr2lateSecOK (sr2hrdLay M n)
      (fun _ => if (0 : ℕ) = 0 then srCert2Primary.powers.1 else srCert2Primary.powers.2) 0 Bq := by
  have hY : ∀ j, 0 < sr2hrqbY0 j := sr2lbqYv_pos sr2hrqb_zF0 sr2hrqb_zO0
  have hu : ∀ g : ℕ, (0 : ℚ) ≤ (fun _ : ℕ => if (0 : ℕ) = 0 then srCert2Primary.powers.1 else
      srCert2Primary.powers.2) g := fun _ => by norm_num [srCert2Primary]
  have hty : ∀ β < (sr2hrdLay M n).nB, (sr2hrdLay M n).blkTy β < (sr2hrdLay M n).nTy :=
    fun _ _ => Nat.zero_lt_one
  have hC5 : ∀ β, (0 : ℚ) ≤ (fun _ : ℕ => (5 : ℚ)) β := fun _ => by norm_num
  refine sr2lsok_main_OK _ hu hty (fun _ => sr2hrqbY0) (fun _ j => hY j)
    (fun _ _ m hm => sr2hrt_mask_lt M m (List.mem_append_left _ hm))
    (fun _ _ m hm => sr2hrt_mask_lt M m (List.mem_append_right _ hm)) (sr2hrqb_JT M n)
    (fun _ => (5 : ℚ)) (fun β _ => ((sr2hrqb_sel M n β).1 _ (by simp)).2) Bq (fun ls _ lt _ => ?_)
  refine (sr2lbq_main_cmb _ _ (fun _ j => hY j) _ hC5 (fun _ => sr2hrtDXb M)
    (fun _ => sr2hrtDZb M) (sr2hrqb_sum_const M n _) (sr2hrqb_sum_const M n _) ls lt).trans ?_
  refine le_trans (add_le_add (sr2hrqb_prod_le M n ?_ (sr2hrqb_blkQ1 M n hbw _ hC5))
    (sr2hrqb_prod_le M n ?_ (sr2hrqb_blkQ2 M n hbw _ hC5))) ?_
  · intro β
    have := sr2lsec_sepB_nonneg (sr2hrtTy M).fM srCert2Primary.powers.1 sr2hrqbY0 hY
    have := sr2lsec_sepB_nonneg (sr2hrtTy M).oM srCert2Primary.powers.1 sr2hrqbY0 hY
    have := sr2lbq_AM_nonneg (lay := sr2hrdLay M n) (fun _ => srCert2Primary.powers.1) _ hC5 β
    unfold sr2lbqQ1
    simp only [Sr2lakLay.ty, sr2hplLay] at *
    positivity
  · intro β
    have := sr2lsec_sepB_nonneg (sr2hrtTy M).oM srCert2Primary.powers.1 sr2hrqbY0 hY
    have := sr2lbq_JoB_nonneg (sr2hrtTy M).fM srCert2Primary.powers.1
    have := sr2lbq_AM_nonneg (lay := sr2hrdLay M n) (fun _ => srCert2Primary.powers.1) _ hC5 β
    unfold sr2lbqQ2
    simp only [Sr2lakLay.ty, sr2hplLay] at *
    positivity
  · exact (le_of_eq (by unfold sr2hrqbK1 sr2hrqbK2; push_cast; ring)).trans hBq

/-- **Pure-class section bound at the root layout.** -/
theorem sr2hrqb_secOK_pure (Bq : ℚ)
    (hBq : sr2hrqbK3 M ^ (sr2hrdLay M n).nB *
      sr2lbqE (sr2hrtBw M) ((sr2LGains sr2hrqbA srCert2Primary.powers).2 : ℚ) ^
        (sr2hrdLay M n).nB ≤ (Bq : ℝ)) :
    Sr2lateSecOK (sr2hrdLay M n)
      (fun _ => if (1 : ℕ) = 0 then srCert2Primary.powers.1 else srCert2Primary.powers.2) 1 Bq := by
  have hY : ∀ j, 0 < sr2hrqbY1 j :=
    sr2lbqYv_pos (fun i hi => absurd hi (by simp)) sr2hrqb_zO1
  have hu : ∀ g : ℕ, (0 : ℚ) ≤ (fun _ : ℕ => if (1 : ℕ) = 0 then srCert2Primary.powers.1 else
      srCert2Primary.powers.2) g := fun _ => by norm_num [srCert2Primary]
  have hty : ∀ β < (sr2hrdLay M n).nB, (sr2hrdLay M n).blkTy β < (sr2hrdLay M n).nTy :=
    fun _ _ => Nat.zero_lt_one
  have hC5 : ∀ β, (0 : ℚ) ≤ (fun _ : ℕ => (5 : ℚ)) β := fun _ => by norm_num
  refine sr2lsok_pure_OK _ hu hty (fun _ => sr2hrqbY1) (fun _ j => hY j)
    (fun _ _ m hm => sr2hrt_mask_lt M m (List.mem_append_right _ hm)) (sr2hrqb_JT M n)
    (fun _ => (5 : ℚ)) (fun β _ => ((sr2hrqb_sel M n β).1 _ (by simp)).1) Bq (fun ls _ lt _ => ?_)
  refine (sr2lbq_pure_cmb _ _ (fun _ j => hY j) _ hC5 (fun _ => sr2hrtDZb M)
    (sr2hrqb_sum_const M n _) ls lt).trans ?_
  refine le_trans (sr2hrqb_prod_le M n ?_ (sr2hrqb_blkQ3 M n hbw _ hC5)) ?_
  · intro β
    have := sr2lsec_sepB_nonneg (sr2hrtTy M).oM srCert2Primary.powers.2 sr2hrqbY1 hY
    have := sr2lbq_AP_nonneg (lay := sr2hrdLay M n) (fun _ => srCert2Primary.powers.2) _ hC5 β
    unfold sr2lbqQ3
    simp only [Sr2lakLay.ty, sr2hplLay] at *
    positivity
  · exact hBq

end Root

/-! ## Exponent in base `n` -/

/-- `bw ≥ (1 − 10^{-8}) M`. -/
theorem sr2hrqb_bw_ge (M : ℕ) : (1 - 1 / 10 ^ 92 : ℝ) * M ≤ (sr2hrtBw M : ℝ) := by
  have h0 := sr2hrt_bw_add M
  have h0' : ((sr2hrtBw M : ℕ) : ℝ) + ((M / 10 ^ 93 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast h0
  have h2 : ((M / 10 ^ 93 : ℕ) : ℝ) ≤ (M : ℝ) / 10 ^ 93 := by
    rw [le_div_iff₀ (by positivity)]
    have := Nat.div_mul_le_self M (10 ^ 93)
    exact_mod_cast this
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  linarith

/-- **The block product of the gain factor in base `n`**: `E(bw, g)^nB ≤ 2^{-(1−10^{-8}) g (log₂ n + 1)}`. -/
theorem sr2hrqb_E_pow_le {M : ℕ} (hM : 0 < M) (n : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    sr2lbqE (sr2hrtBw M) g ^ (sr2hrdLay M n).nB ≤
      (2 : ℝ) ^ (-((1 - 1 / 10 ^ 92 : ℝ) * g * ((Nat.log2 n : ℝ) + 1))) := by
  unfold sr2lbqE
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hnB := sr2hpl_nB_M hM n
  have hnB' : ((Nat.log2 n : ℝ) + 1) ≤ (M : ℝ) * ((sr2hplNB M n : ℕ) : ℝ) := by
    exact_mod_cast hnB
  have hbw := sr2hrqb_bw_ge M
  have hc : (0 : ℝ) ≤ 1 - 1 / 10 ^ 92 := by norm_num
  have hN0 : (0 : ℝ) ≤ ((sr2hplNB M n : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : (1 - 1 / 10 ^ 92 : ℝ) * ((Nat.log2 n : ℝ) + 1) ≤
      (sr2hrtBw M : ℝ) * ((sr2hplNB M n : ℕ) : ℝ) := by
    calc (1 - 1 / 10 ^ 92 : ℝ) * ((Nat.log2 n : ℝ) + 1)
        ≤ (1 - 1 / 10 ^ 92 : ℝ) * ((M : ℝ) * ((sr2hplNB M n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hnB' hc
      _ = ((1 - 1 / 10 ^ 92 : ℝ) * M) * ((sr2hplNB M n : ℕ) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbw hN0
  show -((sr2hrtBw M : ℝ) * g) * ((sr2hplNB M n : ℕ) : ℝ) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left key hg]

/-- The root gains are positive. -/
theorem sr2hrqb_gains_pos : 0 < (sr2LGains sr2hrqbA srCert2Primary.powers).1 ∧
    0 < (sr2LGains sr2hrqbA srCert2Primary.powers).2 := by
  decide +kernel

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign, root moment: the block constants (`ModSr2Hub2RootMomK`)

Prefix `sr2h2mk`. Every `srLg` exponent in `sr2hrqbKJ`, `sr2hrqbKS` at the root template is
`≤ 4` in absolute value (`decide +kernel`), so `KJ, KS ≤ 16^{#sites}`, and with `#masks ≤ M`:

`K1 + K2 + 1 ≤ (M+1)^{11}·2^{64}` and `K3 + 1 ≤ (M+1)^{11}·2^{64}` (`sr2h2mk_K12_le`,
`sr2h2mk_K3_le`), hence `≤ 2^{7·10⁻¹⁰·bw}` for `M ≥ 10^{12}` (`sr2h2mk_K_rate`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## The `srLg` exponents -/

theorem sr2h2mk_lgJ_F1 : ∀ s ∈ sr2hrqbA.F.sites,
    |srLg ((srScale : ℚ) / (sr2lklThJ 17 srCert2Primary.powers.1 s.1 : ℚ))| ≤ 4 := by
  decide +kernel

theorem sr2h2mk_lgJ_O1 : ∀ s ∈ sr2hrqbA.O.sites,
    |srLg ((srScale : ℚ) / (sr2lklThJ 17 srCert2Primary.powers.1 s.1 : ℚ))| ≤ 4 := by
  decide +kernel

theorem sr2h2mk_lgJ_O2 : ∀ s ∈ sr2hrqbA.O.sites,
    |srLg ((srScale : ℚ) / (sr2lklThJ 17 srCert2Primary.powers.2 s.1 : ℚ))| ≤ 4 := by
  decide +kernel

theorem sr2h2mk_lgS (sites : List (ℕ × ℚ)) (scales : List (ℚ × List ℚ)) (u : ℚ)
    (h : ∀ i : Fin sites.length, |srLg ((sr2lklZ scales u).getD i.val 0 *
      (∑ j : Fin sites.length, (sites.get j).2) /
        sr2lklRowF 17 u scales (fun j => (sites.get j).1) (fun j => (sites.get j).2) i)| ≤ 4) :
    sr2hrqbKS sites scales u ≤ 16 ^ sites.length := by
  unfold sr2hrqbKS
  calc ∏ i : Fin sites.length, (2 : ℝ) ^ |(srLg ((sr2lklZ scales u).getD i.val 0 *
        (∑ j : Fin sites.length, (sites.get j).2) /
          sr2lklRowF 17 u scales (fun j => (sites.get j).1) (fun j => (sites.get j).2) i) : ℝ)|
      ≤ ∏ _i : Fin sites.length, (16 : ℝ) := by
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro i _
        have hi := h i
        have : |(srLg ((sr2lklZ scales u).getD i.val 0 *
            (∑ j : Fin sites.length, (sites.get j).2) /
              sr2lklRowF 17 u scales (fun j => (sites.get j).1) (fun j => (sites.get j).2) i) : ℝ)|
            ≤ 4 := by
          rw [← Rat.cast_abs]; exact_mod_cast hi
        calc (2 : ℝ) ^ |(srLg _ : ℝ)| ≤ (2 : ℝ) ^ (4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) this
          _ = 16 := by norm_num
    _ = 16 ^ sites.length := by simp

theorem sr2h2mk_KJ (sites : List (ℕ × ℚ)) (u : ℚ)
    (h : ∀ s ∈ sites, |srLg ((srScale : ℚ) / (sr2lklThJ 17 u s.1 : ℚ))| ≤ 4) :
    sr2hrqbKJ sites u ≤ 16 ^ sites.length := by
  unfold sr2hrqbKJ
  induction sites with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    have h1 : (2 : ℝ) ^ |(srLg ((srScale : ℚ) / (sr2lklThJ 17 u s.1 : ℚ)) : ℝ)| ≤ 16 := by
      have : |(srLg ((srScale : ℚ) / (sr2lklThJ 17 u s.1 : ℚ)) : ℝ)| ≤ 4 := by
        rw [← Rat.cast_abs]; exact_mod_cast h s (List.mem_cons_self ..)
      calc (2 : ℝ) ^ |(srLg _ : ℝ)| ≤ (2 : ℝ) ^ (4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) this
        _ = 16 := by norm_num
    have h2 := ih fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
    have h0 : 0 ≤ (l.map fun s => (2 : ℝ) ^ |(srLg ((srScale : ℚ) / (sr2lklThJ 17 u s.1 : ℚ)) : ℝ)|).prod :=
      List.prod_nonneg fun y hy => by obtain ⟨t, -, rfl⟩ := List.mem_map.1 hy; positivity
    calc _ ≤ 16 * 16 ^ l.length := mul_le_mul h1 h2 h0 (by norm_num)
      _ = _ := by ring

theorem sr2h2mk_lgS_F1 : ∀ i : Fin sr2hrqbA.F.sites.length,
    |srLg ((sr2lklZ sr2hrqbA.F.weights srCert2Primary.powers.1).getD i.val 0 *
      (∑ j : Fin sr2hrqbA.F.sites.length, (sr2hrqbA.F.sites.get j).2) /
        sr2lklRowF 17 srCert2Primary.powers.1 sr2hrqbA.F.weights
          (fun j => (sr2hrqbA.F.sites.get j).1)
          (fun j => (sr2hrqbA.F.sites.get j).2) i)| ≤ 4 := by
  decide +kernel

theorem sr2h2mk_lgS_O1 : ∀ i : Fin sr2hrqbA.O.sites.length,
    |srLg ((sr2lklZ sr2hrqbA.O.weights srCert2Primary.powers.1).getD i.val 0 *
      (∑ j : Fin sr2hrqbA.O.sites.length, (sr2hrqbA.O.sites.get j).2) /
        sr2lklRowF 17 srCert2Primary.powers.1 sr2hrqbA.O.weights
          (fun j => (sr2hrqbA.O.sites.get j).1)
          (fun j => (sr2hrqbA.O.sites.get j).2) i)| ≤ 4 := by
  decide +kernel

theorem sr2h2mk_lgS_O2 : ∀ i : Fin sr2hrqbA.O.sites.length,
    |srLg ((sr2lklZ sr2hrqbA.O.weights srCert2Primary.powers.2).getD i.val 0 *
      (∑ j : Fin sr2hrqbA.O.sites.length, (sr2hrqbA.O.sites.get j).2) /
        sr2lklRowF 17 srCert2Primary.powers.2 sr2hrqbA.O.weights
          (fun j => (sr2hrqbA.O.sites.get j).1)
          (fun j => (sr2hrqbA.O.sites.get j).2) i)| ≤ 4 := by
  decide +kernel

/-! ## The block constants -/

theorem sr2h2mk_masks_le (M : ℕ) (sites : List (ℕ × ℚ)) (h0 : ∀ s ∈ sites, 0 ≤ s.2)
    (h1 : (sites.map fun s => s.2).sum ≤ 1) :
    (sr2lakrMasks (sr2hrtBw M) sites).length ≤ M := by
  rw [sr2lakry_masks_len]
  have h := sr2h2mw_sites_le (sr2hrtBw M) sites (fun _ => 1) h0
  simp only [mul_one, Nat.cast_one] at h
  have hb : ((sr2hrtBw M : ℕ) : ℚ) ≤ M := by exact_mod_cast sr2hrt_bw_le M
  have : (((sites.map fun s => sr2lakrW (sr2hrtBw M) s.2).sum : ℕ) : ℚ) ≤ M := by
    refine h.trans ?_
    calc (sr2hrtBw M : ℚ) * (sites.map fun s => s.2).sum ≤ (sr2hrtBw M : ℚ) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ M := by rw [mul_one]; exact hb
  exact_mod_cast this

theorem sr2h2mk_KSec_le (M : ℕ) (sites : List (ℕ × ℚ)) (scales : List (ℚ × List ℚ)) (u : ℚ)
    (h0 : ∀ s ∈ sites, 0 ≤ s.2) (h1 : (sites.map fun s => s.2).sum ≤ 1)
    (hS : sr2hrqbKS sites scales u ≤ 16 ^ sites.length) :
    sr2hrqbKSec (sr2hrtBw M) sites scales u ≤ ((M : ℝ) + 1) ^ sites.length * 48 ^ sites.length := by
  unfold sr2hrqbKSec
  have hm : (((sr2lakrMasks (sr2hrtBw M) sites).length + 1 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by
    have := sr2h2mk_masks_le M sites h0 h1
    push_cast; exact_mod_cast (by omega : (sr2lakrMasks (sr2hrtBw M) sites).length + 1 ≤ M + 1)
  have hS0 := sr2hrqbKS_nonneg sites scales u
  calc (((sr2lakrMasks (sr2hrtBw M) sites).length + 1 : ℕ) : ℝ) ^ sites.length *
        ((3 : ℝ) ^ sites.length * sr2hrqbKS sites scales u)
      ≤ ((M : ℝ) + 1) ^ sites.length * ((3 : ℝ) ^ sites.length * 16 ^ sites.length) := by
        gcongr
    _ = _ := by rw [← mul_pow]; norm_num

theorem sr2h2mk_F_ok : (∀ s ∈ sr2hrqbA.F.sites, 0 ≤ s.2) ∧
    (sr2hrqbA.F.sites.map fun s => s.2).sum ≤ 1 ∧
    sr2hrqbA.F.sites.length = 6 := by
  refine ⟨?_, ?_, rfl⟩
  · decide +kernel
  · simp only [sr2hrqbA, srCert2Primary]; norm_num

theorem sr2h2mk_O_ok : (∀ s ∈ sr2hrqbA.O.sites, 0 ≤ s.2) ∧
    (sr2hrqbA.O.sites.map fun s => s.2).sum ≤ 1 ∧
    sr2hrqbA.O.sites.length = 5 := by
  refine ⟨?_, ?_, rfl⟩
  · decide +kernel
  · simp only [sr2hrqbA, srCert2Primary]; norm_num

theorem sr2h2mk_K12_le (M : ℕ) :
    sr2hrqbK1 M + sr2hrqbK2 M + 1 ≤ ((M : ℝ) + 1) ^ 11 * 2 ^ 64 := by
  obtain ⟨hF0, hF1, hF6⟩ := sr2h2mk_F_ok
  obtain ⟨hO0, hO1, hO5⟩ := sr2h2mk_O_ok
  have sF := sr2h2mk_KSec_le M _ sr2hrqbA.F.weights srCert2Primary.powers.1 hF0 hF1
    (sr2h2mk_lgS _ _ _ sr2h2mk_lgS_F1)
  have sO := sr2h2mk_KSec_le M _ sr2hrqbA.O.weights srCert2Primary.powers.1 hO0 hO1
    (sr2h2mk_lgS _ _ _ sr2h2mk_lgS_O1)
  have jO := sr2h2mk_KJ _ _ sr2h2mk_lgJ_O1
  have jF := sr2h2mk_KJ _ _ sr2h2mk_lgJ_F1
  rw [hF6] at sF jF; rw [hO5] at sO jO
  have hX : (1 : ℝ) ≤ (M : ℝ) + 1 := by have : (0 : ℝ) ≤ M := Nat.cast_nonneg _; linarith
  set X := (M : ℝ) + 1
  have hJO0 := sr2hrqbKJ_nonneg sr2hrqbA.O.sites srCert2Primary.powers.1
  have hJF0 := sr2hrqbKJ_nonneg sr2hrqbA.F.sites srCert2Primary.powers.1
  have hSO0 := sr2hrqbKSec_nonneg (sr2hrtBw M) sr2hrqbA.O.sites sr2hrqbA.O.weights
    srCert2Primary.powers.1
  have hSF0 := sr2hrqbKSec_nonneg (sr2hrtBw M) sr2hrqbA.F.sites sr2hrqbA.F.weights
    srCert2Primary.powers.1
  have hX5 : (1 : ℝ) ≤ X ^ 5 := one_le_pow₀ hX
  have hX6 : (1 : ℝ) ≤ X ^ 6 := one_le_pow₀ hX
  have e11 : X ^ 11 = X ^ 6 * X ^ 5 := by ring
  have k1 : sr2hrqbK1 M ≤ X ^ 6 * 48 ^ 6 * (X ^ 5 * (4 * (5 * 16 ^ 5 + 68) + 48 ^ 5)) := by
    unfold sr2hrqbK1
    have : 4 * (((5 : ℚ) : ℝ) * sr2hrqbKJ sr2hrqbA.O.sites srCert2Primary.powers.1 + 68) +
        sr2hrqbKSec (sr2hrtBw M) sr2hrqbA.O.sites sr2hrqbA.O.weights
          srCert2Primary.powers.1 ≤ X ^ 5 * (4 * (5 * 16 ^ 5 + 68) + 48 ^ 5) := by
      push_cast
      have : 4 * (5 * (16 : ℝ) ^ 5 + 68) ≤ X ^ 5 * (4 * (5 * 16 ^ 5 + 68)) :=
        le_mul_of_one_le_left (by norm_num) hX5
      nlinarith
    exact mul_le_mul sF this (add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) hJO0) (by norm_num))) hSO0) (by positivity)
  have k2 : sr2hrqbK2 M ≤ 16 ^ 6 * (X ^ 5 * (2 * (5 * 16 ^ 5 + 68) + 48 ^ 5)) := by
    unfold sr2hrqbK2
    have : 2 * (((5 : ℚ) : ℝ) * sr2hrqbKJ sr2hrqbA.O.sites srCert2Primary.powers.1 + 68) +
        sr2hrqbKSec (sr2hrtBw M) sr2hrqbA.O.sites sr2hrqbA.O.weights
          srCert2Primary.powers.1 ≤ X ^ 5 * (2 * (5 * 16 ^ 5 + 68) + 48 ^ 5) := by
      push_cast
      have : 2 * (5 * (16 : ℝ) ^ 5 + 68) ≤ X ^ 5 * (2 * (5 * 16 ^ 5 + 68)) :=
        le_mul_of_one_le_left (by norm_num) hX5
      nlinarith
    exact mul_le_mul jF this (add_nonneg (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) hJO0) (by norm_num))) hSO0) (by norm_num)
  have hX11 : (1 : ℝ) ≤ X ^ 11 := one_le_pow₀ hX
  have k2' : 16 ^ 6 * (X ^ 5 * (2 * (5 * 16 ^ 5 + 68) + 48 ^ 5)) ≤ X ^ 11 * 16 ^ 6 *
      (2 * (5 * 16 ^ 5 + 68) + 48 ^ 5) := by
    have : X ^ 5 ≤ X ^ 11 := pow_le_pow_right₀ hX (by norm_num)
    nlinarith
  have k1' : X ^ 6 * 48 ^ 6 * (X ^ 5 * (4 * (5 * 16 ^ 5 + 68) + 48 ^ 5)) =
      X ^ 11 * (48 ^ 6 * (4 * (5 * 16 ^ 5 + 68) + 48 ^ 5)) := by rw [e11]; ring
  have : (1 : ℝ) ≤ X ^ 11 * 1 := by linarith
  nlinarith

theorem sr2h2mk_K3_le (M : ℕ) : sr2hrqbK3 M + 1 ≤ ((M : ℝ) + 1) ^ 11 * 2 ^ 64 := by
  obtain ⟨hO0, hO1, hO5⟩ := sr2h2mk_O_ok
  have sO := sr2h2mk_KSec_le M _ sr2hrqbA.O.weights srCert2Primary.powers.2 hO0 hO1
    (sr2h2mk_lgS _ _ _ sr2h2mk_lgS_O2)
  have jO := sr2h2mk_KJ _ _ sr2h2mk_lgJ_O2
  rw [hO5] at sO jO
  have hX : (1 : ℝ) ≤ (M : ℝ) + 1 := by have : (0 : ℝ) ≤ M := Nat.cast_nonneg _; linarith
  set X := (M : ℝ) + 1
  have hX5 : X ^ 5 ≤ X ^ 11 := pow_le_pow_right₀ hX (by norm_num)
  have hX11 : (1 : ℝ) ≤ X ^ 11 := one_le_pow₀ hX
  unfold sr2hrqbK3
  push_cast
  nlinarith

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 1600000 in
/-- `(M+1)^{11}·2^{64} ≤ 2^{7·10⁻¹⁰·bw}` for `M ≥ 10^{12}` (F1: rate on `bw = sr2hrtBw M`). -/
theorem sr2h2mk_K_rate {M : ℕ} (hM : 10 ^ 98 ≤ M) :
    ((M : ℝ) + 1) ^ 11 * 2 ^ 64 ≤ (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * (sr2hrtBw M : ℝ)) := by
  set l := Nat.log2 M
  have hM0 : M ≠ 0 := by omega
  have h1 : M < 2 ^ (l + 1) := Nat.lt_log2_self
  have h2 : 2 ^ l ≤ M := Nat.log2_self_le hM0
  have hbw := sr2hrt_bw_add M
  -- `11 l + 75 ≤ 7·10⁻¹⁰·bw`
  have key : ((11 * l + 75 : ℕ) : ℝ) ≤ (7 / 10 ^ 93 : ℝ) * (sr2hrtBw M : ℝ) := by
    clear_value l
    generalize sr2hrtBw M = bw at hbw ⊢
    rcases Nat.lt_or_ge l 321 with hl | hl
    · have : (11 * l + 75 : ℕ) ≤ 4000 := by omega
      have hM' : ((10 ^ 96 * 9 : ℕ) : ℝ) ≤ (bw : ℝ) := by
        have : 10 ^ 96 * 9 ≤ bw := by omega
        exact_mod_cast this
      have : ((11 * l + 75 : ℕ) : ℝ) ≤ 4000 := by exact_mod_cast this
      push_cast at hM'; nlinarith
    · have hind : ∀ k, 321 ≤ k → 2 * 10 ^ 93 * (11 * k + 75) ≤ 7 * 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k _ ih => rw [pow_succ]; omega
      have := hind l hl
      have h3 : 10 ^ 93 * (11 * l + 75) ≤ 7 * bw := by
        generalize 2 ^ l = P at this h2
        have hq := Nat.mul_div_le M (10 ^ 93)
        generalize M / 10 ^ 93 = q at hbw hq
        generalize 11 * l + 75 = z at this ⊢
        omega
      have h4 : ((10 ^ 93 * (11 * l + 75) : ℕ) : ℝ) ≤ ((7 * bw : ℕ) : ℝ) := by
        exact_mod_cast h3
      push_cast at h4 ⊢
      nlinarith
  have hX : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (l + 1) := by exact_mod_cast h1
  calc ((M : ℝ) + 1) ^ 11 * 2 ^ 64 ≤ ((2 : ℝ) ^ (l + 1)) ^ 11 * 2 ^ 64 := by
        gcongr
    _ = (2 : ℝ) ^ ((11 * l + 75 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, ← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) key

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign, root moment: the section bound and the width numerics (`ModSr2Hub2RootMomFin`)

Prefix `sr2h2mf`.
* `sr2h2mf_Bq`: for each class `p < 2` a rational `Bq` with `Sr2lateSecOK` at the root layout and
  `Bq ≤ 3·2^{ε(log₂ n + M)}·2^{−θ g_p log₂ n}` (`ε = 7·10⁻¹⁰`, `θ = 1 − 10⁻⁸`);
* `sr2h2mf_X`: the real estimate `sr2h2mu_tot` at the root layout of a selection.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The class power function of the root class test `p`. -/
abbrev sr2h2mfU (p : ℕ) : ℕ → ℚ := fun _ => if p = 0 then srCert2Primary.powers.1 else srCert2Primary.powers.2

/-- The class gain. -/
abbrev sr2h2mfG (p : ℕ) : ℚ := (sr2plMoments.getD p (0, 0)).2

theorem sr2h2mf_K_nonneg (M : ℕ) : 0 ≤ sr2hrqbK1 M ∧ 0 ≤ sr2hrqbK2 M ∧ 0 ≤ sr2hrqbK3 M := by
  have a := sr2hrqbKSec_nonneg (sr2hrtBw M) sr2hrqbA.F.sites sr2hrqbA.F.weights srCert2Primary.powers.1
  have b := sr2hrqbKSec_nonneg (sr2hrtBw M) sr2hrqbA.O.sites sr2hrqbA.O.weights srCert2Primary.powers.1
  have c := sr2hrqbKSec_nonneg (sr2hrtBw M) sr2hrqbA.O.sites sr2hrqbA.O.weights srCert2Primary.powers.2
  have d := sr2hrqbKJ_nonneg sr2hrqbA.O.sites srCert2Primary.powers.1
  have e := sr2hrqbKJ_nonneg sr2hrqbA.F.sites srCert2Primary.powers.1
  have f := sr2hrqbKJ_nonneg sr2hrqbA.O.sites srCert2Primary.powers.2
  refine ⟨?_, ?_, ?_⟩
  · unfold sr2hrqbK1
    exact mul_nonneg a (add_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (by norm_num) d) (by norm_num))) b)
  · unfold sr2hrqbK2
    exact mul_nonneg e (add_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (by norm_num) d) (by norm_num))) b)
  · unfold sr2hrqbK3
    exact add_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (by norm_num) f) (by norm_num))) c

theorem sr2h2mf_gains : (sr2LGains sr2hrqbA srCert2Primary.powers).1 ≤ 1 / 20 ∧
    (sr2LGains sr2hrqbA srCert2Primary.powers).2 ≤ 1 / 20 := by
  decide +kernel

/-- `K^B ≤ 2^{ε(log₂ n + M)}` for `1 ≤ K ≤ 2^{ε·bw}` (F1: `bw·nB ≤ log₂ n + M`). -/
theorem sr2h2mf_KB {M n : ℕ} (hM : 0 < M) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : K ≤ (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * (sr2hrtBw M : ℝ))) :
    K ^ sr2hplNB M n ≤ (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * ((Nat.log2 n : ℝ) + M)) := by
  have hB : sr2hrtBw M * sr2hplNB M n ≤ Nat.log2 n + M := sr2hpl_nB_bw_le hM n
  have hB' : (sr2hrtBw M : ℝ) * (sr2hplNB M n : ℝ) ≤ (Nat.log2 n : ℝ) + M := by exact_mod_cast hB
  calc K ^ sr2hplNB M n ≤ ((2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * (sr2hrtBw M : ℝ))) ^ sr2hplNB M n :=
        pow_le_pow_left₀ (by linarith) hK _
    _ = (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * (sr2hrtBw M : ℝ) * (sr2hplNB M n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith

/-- **The section bound of class `p`.** -/
theorem sr2h2mf_Bq {M : ℕ} (hM : 10 ^ 98 ≤ M) (n p : ℕ) (hp : p < 2) :
    ∃ Bq : ℚ, Sr2lateSecOK (sr2hrdLay M n) (sr2h2mfU p) p Bq ∧
      (Bq : ℝ) ≤ 3 * (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * ((Nat.log2 n : ℝ) + M)) *
        (2 : ℝ) ^ (-((1 - 1 / 10 ^ 92 : ℝ) * ((sr2h2mfG p : ℚ) : ℝ) * (Nat.log2 n : ℝ))) := by
  have hM0 : 0 < M := by omega
  have hbw : 10 ^ 6 ≤ sr2hrtBw M := by have := sr2hrt_bw_add M; omega
  obtain ⟨k1, k2, k3⟩ := sr2h2mf_K_nonneg M
  obtain ⟨hg1, hg2⟩ := sr2h2mf_gains
  obtain ⟨hp1, hp2⟩ := sr2hrqb_gains_pos
  have hrate := sr2h2mk_K_rate hM
  set B := (sr2hrdLay M n).nB
  have hBdef : B = sr2hplNB M n := rfl
  -- common tail: from `q ≤ Kt^B · E^B` to the claim
  have tail : ∀ (g : ℚ) (Kt : ℝ), 0 ≤ g → 1 ≤ Kt → Kt ≤ ((M : ℝ) + 1) ^ 11 * 2 ^ 64 →
      ∀ q : ℝ, q ≤ 3 * Kt ^ B * sr2lbqE (sr2hrtBw M) (g : ℝ) ^ B →
      q ≤ 3 * (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * ((Nat.log2 n : ℝ) + M)) *
        (2 : ℝ) ^ (-((1 - 1 / 10 ^ 92 : ℝ) * (g : ℝ) * (Nat.log2 n : ℝ))) := by
    intro g Kt hg hK1 hKt q hq
    refine hq.trans ?_
    have h1 := sr2h2mf_KB (n := n) hM0 hK1 (hKt.trans hrate)
    have h2 := sr2hrqb_E_pow_le hM0 n (g := (g : ℝ)) (by exact_mod_cast hg)
    have h3 : (2 : ℝ) ^ (-((1 - 1 / 10 ^ 92 : ℝ) * (g : ℝ) * ((Nat.log2 n : ℝ) + 1))) ≤
        (2 : ℝ) ^ (-((1 - 1 / 10 ^ 92 : ℝ) * (g : ℝ) * (Nat.log2 n : ℝ))) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (0 : ℝ) ≤ (1 - 1 / 10 ^ 92 : ℝ) * (g : ℝ) := by
        have : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
        positivity
      nlinarith
    rw [hBdef] at *
    have hE0 : 0 ≤ sr2lbqE (sr2hrtBw M) (g : ℝ) ^ sr2hplNB M n := (pow_pos (sr2lbqE_pos _ _) _).le
    calc 3 * Kt ^ sr2hplNB M n * sr2lbqE (sr2hrtBw M) (g : ℝ) ^ sr2hplNB M n
        ≤ 3 * (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * ((Nat.log2 n : ℝ) + M)) *
          (2 : ℝ) ^ (-((1 - 1 / 10 ^ 92 : ℝ) * (g : ℝ) * ((Nat.log2 n : ℝ) + 1))) := by
          gcongr
          exact h2
      _ ≤ _ := by gcongr
  interval_cases p
  · -- main class
    set g : ℚ := (sr2LGains sr2hrqbA srCert2Primary.powers).1
    set E := sr2lbqE (sr2hrtBw M) ((g : ℚ) : ℝ) ^ B
    have hE : 0 < E := pow_pos (sr2lbqE_pos _ _) _
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right
      ((sr2hrqbK1 M ^ B + sr2hrqbK2 M ^ B) * E) hE)
    refine ⟨q, sr2hrqb_secOK_main M n hbw q hq1.le, ?_⟩
    set Kt := sr2hrqbK1 M + sr2hrqbK2 M + 1
    have hK1 : 1 ≤ Kt := by simp only [Kt]; linarith
    have hKB : 1 ≤ Kt ^ B := one_le_pow₀ hK1
    have a1 : sr2hrqbK1 M ^ B ≤ Kt ^ B := pow_le_pow_left₀ k1 (by simp only [Kt]; linarith) _
    have a2 : sr2hrqbK2 M ^ B ≤ Kt ^ B := pow_le_pow_left₀ k2 (by simp only [Kt]; linarith) _
    have hq : (q : ℝ) ≤ 3 * Kt ^ B * sr2lbqE (sr2hrtBw M) (g : ℝ) ^ B := by
      have : (q : ℝ) ≤ (sr2hrqbK1 M ^ B + sr2hrqbK2 M ^ B) * E + E := hq2.le
      simp only [E] at this ⊢
      nlinarith
    exact tail g Kt (le_of_lt hp1) hK1 (sr2h2mk_K12_le M) q hq
  · -- pure class
    set g : ℚ := (sr2LGains sr2hrqbA srCert2Primary.powers).2
    set E := sr2lbqE (sr2hrtBw M) ((g : ℚ) : ℝ) ^ B
    have hE : 0 < E := pow_pos (sr2lbqE_pos _ _) _
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (sr2hrqbK3 M ^ B * E) hE)
    refine ⟨q, sr2hrqb_secOK_pure M n hbw q hq1.le, ?_⟩
    set Kt := sr2hrqbK3 M + 1
    have hK1 : 1 ≤ Kt := by simp only [Kt]; linarith
    have hKB : 1 ≤ Kt ^ B := one_le_pow₀ hK1
    have a1 : sr2hrqbK3 M ^ B ≤ Kt ^ B := pow_le_pow_left₀ k3 (by simp only [Kt]; linarith) _
    have hq : (q : ℝ) ≤ 3 * Kt ^ B * sr2lbqE (sr2hrtBw M) (g : ℝ) ^ B := by
      have : (q : ℝ) ≤ sr2hrqbK3 M ^ B * E + E := hq2.le
      simp only [E] at this ⊢
      nlinarith
    exact tail g Kt (le_of_lt hp2) hK1 (sr2h2mk_K3_le M) q hq

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign, root moment: the moment clause (`ModSr2Hub2RootMomDone`)

Prefix `sr2h2md2`. **`sr2h2f_mom_done : type_of% @sr2h2f_mom`** (`Sr2hrb2Mom`).

Chain, for class `m` (`u, g` its power and gain, `ST = labS·labT`):
`Σ proxy ≤ 193·Σ cnt2` (`sr2h2mi_cls_le`, phase clause) `≤ 193·(A + B·μ/ST)·T_m`
(`sr2h2ms_count`, class link) `≤ 193·(A + B·μ/ST)·7·4·ST·Bq` (`sr2hrd_tb_cls`,
`sr2late_cls_mean_le`, `sr2h2mf_Bq`) `= 193·28·32·Φ·X·Bq` and `X·Bq ≤ 2^{13+3M}·2^{m(3−g+δ)}`
(`sr2h2mu_tot` at the root widths, `sr2h2md2_X`). The constant is absorbed by `log₂ n + 1` for
`log₂ n ≥ 2^{31+3M}`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2h2md2_H : ((srH2 : ℚ) : ℝ) = 3 + 599 / 199401 - 33 / 6250 := by
  norm_num [srH2, srJ2, srNu2]

theorem sr2h2md2_nu : ((1 - srNu2 : ℚ) : ℝ) = 1 - 33 / 6250 := by
  norm_num [srNu2]

theorem sr2h2md2_p : ((1 - srCert2.p : ℚ) : ℝ) = 1 - 799647887 / 2500000000 := by
  norm_num [srCert2]

/-- The bracket `X` of the final estimate. -/
noncomputable def sr2h2md2X (n : ℕ) (CJ0 CR0 ST μ : ℝ) : ℝ :=
  (2 : ℝ) ^ ((sr2h2msL n : ℝ) * (3 + 599 / 199401 - 33 / 6250)) *
      (2 * CJ0 / (2 : ℝ) ^ ((sr2h2msL n : ℝ) * (1 - 33 / 6250)) + 1) *
        (1 + 2 * CR0 / (2 : ℝ) ^ (sr2h2msL n : ℝ)) * ST +
    4 * (2 : ℝ) ^ ((sr2h2msL n : ℝ) * (3 + 599 / 199401 - 33 / 6250)) /
      ((2 : ℝ) ^ (sr2h2msL n : ℝ) * (2 : ℝ) ^ ((sr2h2msL n : ℝ) * (1 - 33 / 6250))) * μ

theorem sr2h2md2_AB (n : ℕ) (u : ℚ) (CJ0 CR0 : ℕ) (ST μ : ℝ) :
    sr2h2msA n u CJ0 CR0 * ST + sr2h2msB n u * μ =
      32 * sr2h2msPhi n u * sr2h2md2X n CJ0 CR0 ST μ := by
  unfold sr2h2msA sr2h2msB sr2h2md2X
  rw [sr2h2md2_H, sr2h2md2_nu]
  ring

theorem sr2h2md2_alg {S1 S2 A B μ ST T Bq X Φ : ℝ} (h1 : S1 ≤ 193 * S2)
    (h2 : S2 ≤ (A + B * μ / ST) * T) (hT : T ≤ 7 * (4 * ST * Bq)) (hST : 0 < ST) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hμ : 0 ≤ μ) (hAB : A * ST + B * μ = 32 * Φ * X) :
    S1 ≤ 193 * 28 * (32 * Φ * X) * Bq := by
  have hAB0 : 0 ≤ A + B * μ / ST := by positivity
  calc S1 ≤ 193 * S2 := h1
    _ ≤ 193 * ((A + B * μ / ST) * T) := by linarith
    _ ≤ 193 * ((A + B * μ / ST) * (7 * (4 * ST * Bq))) := by gcongr
    _ = 193 * 28 * (A * ST + B * μ) * Bq := by field_simp; ring
    _ = _ := by rw [hAB]

theorem sr2h2md2_fin {S1 Φ X Bq K P Q C : ℝ} (hcls : S1 ≤ 193 * 28 * (32 * Φ * X) * Bq)
    (hX : X * Bq ≤ K * P) (hP : P ≤ Q) (hC : 193 * 28 * 32 * K ≤ C) (hΦ : 0 ≤ Φ) (hK : 0 ≤ K)
    (hP0 : 0 ≤ P) : S1 ≤ C * (Q * Φ) := by
  calc S1 ≤ 193 * 28 * 32 * Φ * (X * Bq) := by linarith
    _ ≤ 193 * 28 * 32 * Φ * (K * P) := by gcongr
    _ = (193 * 28 * 32 * K) * (P * Φ) := by ring
    _ ≤ C * (Q * Φ) := by gcongr; linarith

theorem sr2h2md2_rhs (n : ℕ) (hn : (0 : ℝ) < n) (u g : ℚ) :
    ∑ f : Fin 6,
      ((n : ℝ) ^ (((3 - g - srC2 * (srFamSaving2 f (srFamChargedL2 f) -
          u * srFamChargedL2 f) + sr2hb2Delta : ℚ) : ℝ)) +
        (n : ℝ) ^ (((3 - g - srC2 * (srFamSaving2 f (srFamStop2 f) -
          u * srFamStop2 f) + sr2hb2Delta : ℚ) : ℝ))) =
      (n : ℝ) ^ (3 - (g : ℝ) + 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) * sr2h2msPhi n u := by
  simp only [sr2h2msPhi, Finset.mul_sum, mul_add]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Real.rpow_add hn, ← Real.rpow_add hn]
  congr 2 <;> · simp only [sr2hb2Delta]; push_cast; ring

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)

theorem sr2h2md2_labS_pos : 0 < (sr2hrdLay M E.x.n).labS := by
  unfold Sr2lakLay.labS; positivity

theorem sr2h2md2_labT_pos : 0 < (sr2hrdLay M E.x.n).labT := by
  unfold Sr2lakLay.labT; positivity

set_option maxHeartbeats 1600000 in
/-- **The class bound with a section bound `Bq`.** -/
theorem sr2h2md2_cls {N0 kThreshNum : ℕ} {planNeed : List ℕ → Need}
    (hOk : Sr2PlanEnv.Ok N0 kThreshNum planNeed E) {nPools : ℕ} {p : ℕ → Fin nPools}
    {orig : Fin S.nSub → Fin nPools} (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ))
    (hC : Sr2hrb2Ctx M E p S orig) (hM : 10 ^ 98 ≤ M) (hL1 : 1 ≤ sr2h2msL E.x.n) (m : Fin 2)
    (Bq : ℚ) (hsec : Sr2lateSecOK (sr2hrdLay M E.x.n) (sr2h2mfU m.val) m.val Bq) :
    ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
        S.rc (S.rk2 pc) = m ∧ (S.pcs2 pc).tail = false),
      sr2hbPieceProxy2 ((S.geo2 orig S.Fr.ξ).pcRec p Ad pc) ≤
    193 * 28 * (32 * sr2h2msPhi E.x.n (sr2h2msU m) *
      sr2h2md2X E.x.n (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub : ℝ)
        (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n : ℝ)
        (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ)
        ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ)) * (Bq : ℝ) := by
  have hS : S.OK orig := hC.1
  have hph : Sr2h2sPhase S orig := hC.2.1
  have hT : Sr2hrdTB M E S.sub S.srk S.φ := hC.2.2.2
  have h1 := S.sr2h2mi_cls_le hOk.hwinLo hOk.hq orig p Ad hph m
  have h2 := S.sr2h2ms_count hS hT hM hL1 m
  have h3 := sr2hrd_tb_cls hT m.val m.isLt
  have h4 := sr2late_cls_mean_le (lay := sr2hrdLay M E.x.n) (inst := rootInstOfListInst E.x E.w)
    (π := S.sub) (sr2h2mfU m.val) m.val hsec
  have hST : (0 : ℝ) < (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (sr2h2md2_labS_pos (E := E) (M := M)) (sr2h2md2_labT_pos (E := E) (M := M))
  have hT7 : ((sr2hrdCls M E S.sub m.val S.φ : ℚ) : ℝ) ≤
      7 * (4 * (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ) * (Bq : ℝ)) := by
    have e : ((sr2hrdMean (sr2hrdCls M E S.sub m.val) : ℚ) : ℝ) =
        (∑ φ : Sr2lakDig (sr2hrdLay M E.x.n), ((sr2hrdCls M E S.sub m.val φ : ℚ) : ℝ)) /
          (Fintype.card (Sr2lakDig (sr2hrdLay M E.x.n)) : ℝ) := by
      unfold sr2hrdMean; push_cast; rfl
    have h3' : ((sr2hrdCls M E S.sub m.val S.φ : ℚ) : ℝ) ≤
        7 * ((sr2hrdMean (sr2hrdCls M E S.sub m.val) : ℚ) : ℝ) := by
      exact_mod_cast h3
    rw [e] at h3'
    exact h3'.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))
  exact sr2h2md2_alg h1 h2 hT7 hST
    (sr2h2ms_A_nonneg _ _ _ _) (sr2h2ms_B_nonneg _ _) (Nat.cast_nonneg _) (sr2h2md2_AB _ _ _ _ _ _)

/-- **The final estimate at the root widths.** -/
theorem sr2h2md2_X {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (hM : 10 ^ 98 ≤ M) (Bq : ℚ) (g : ℝ) (hg0 : 0 ≤ g) (hg1 : g ≤ 1 / 20)
    (hBq : (Bq : ℝ) ≤ 3 * (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * ((Nat.log2 E.x.n : ℝ) + M)) *
      (2 : ℝ) ^ (-((1 - 1 / 10 ^ 92 : ℝ) * g * (Nat.log2 E.x.n : ℝ)))) (hBq0 : 0 ≤ (Bq : ℝ)) :
    sr2h2md2X E.x.n (sr2h2mtCJ0 (sr2hrdLay M E.x.n) (sr2hpySL E.x.n * S.nSub) S.nSub : ℝ)
        (sr2latuCR0 (sr2hrdLay M E.x.n) E.x.n : ℝ)
        (((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT : ℕ) : ℝ)
        ((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) : ℕ) : ℝ) * (Bq : ℝ) ≤
      (2 : ℝ) ^ ((13 + 3 * M : ℕ) : ℝ) *
        (2 : ℝ) ^ ((Nat.log2 E.x.n : ℝ) * (3 - g + 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) := by
  set n := E.x.n
  set lg := Nat.log2 n
  set lay := sr2hrdLay M n
  set B := sr2hplNB M n
  set bw := sr2hrtBw M
  have hn0 : 0 < n := S.hn
  have hM0 : 0 < M := by omega
  have hbw : 10 ^ 5 ≤ bw := by have := sr2hrt_bw_add M; simp only [bw]; omega
  have hbwM : bw ≤ M := sr2hrt_bw_le M
  have hnSub : 0 < S.nSub := Fin.pos (S.sub ⟨0, hn0⟩)
  -- `L ≤ c·lg`
  have hL : ((sr2h2msL n : ℕ) : ℝ) ≤ (199401 / 200000 : ℝ) * lg := by
    have h := Nat.div_mul_le_self (lg * 199401) 200000
    have h' : ((sr2h2msL n : ℕ) : ℝ) * 200000 ≤ (lg : ℝ) * 199401 := by exact_mod_cast h
    linarith
  -- `Λ = B·bw ≤ lg + M`
  have hΛ : ((B * bw : ℕ) : ℝ) ≤ (lg : ℝ) + M := by
    have h1 := sr2hpl_nB_bw_le hM0 n
    have h2 : B * bw ≤ lg + M := by rw [mul_comm]; exact h1
    exact_mod_cast h2
  -- `n ≤ 2·2^lg`
  have hn : (n : ℝ) ≤ 2 * (2 : ℝ) ^ (lg : ℝ) := by
    have h := (Nat.lt_log2_self (n := n)).le
    have h' : (n : ℝ) ≤ ((2 ^ (lg + 1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Real.rpow_natCast]; push_cast at h'; rw [pow_succ] at h'; linarith
  -- `SL`, `nSub`
  have hSL : (sr2hpySL n : ℝ) ≤ (2 : ℝ) ^ ((lg : ℝ) * (799647887 / 2500000000)) := by
    unfold sr2hpySL
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h := Nat.div_mul_le_self (lg * 799647887) 2500000000
    have h' : ((lg * 799647887 / 2500000000 : ℕ) : ℝ) * 2500000000 ≤ (lg : ℝ) * 799647887 := by
      exact_mod_cast h
    push_cast; linarith
  have hSub : (S.nSub : ℝ) ≤ 64 * (2 : ℝ) ^ ((lg : ℝ) * (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) := by
    have h := hS.hnSub
    have h' : (S.nSub : ℝ) ≤ 64 * ((2 ^ (lg * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) : ℕ) : ℝ) := by exact_mod_cast h
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h2 := Nat.div_mul_le_self (lg * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001) (10 ^ 98)
    have h2' : ((lg * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98 : ℕ) : ℝ) * 10 ^ 98 ≤ (lg : ℝ) * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 := by
      exact_mod_cast h2
    push_cast; linarith
  -- widths
  have hsrc : (lay.srcW : ℝ) ≤ (2 : ℝ) ^ (((B * bw : ℕ) : ℝ) * (1 - 799647887 / 2500000000)) := by
    have := sr2h2mw_srcW_le M n hbw; rw [sr2h2md2_p] at this; exact this
  have htgt : (lay.tgtW : ℝ) ≤ (2 : ℝ) ^ ((B * bw : ℕ) : ℝ) := by
    have h : (lay.tgtW : ℝ) ≤ ((2 ^ (B * bw) : ℕ) : ℝ) := by exact_mod_cast sr2h2mw_tgtW_le M n
    rw [Real.rpow_natCast]; push_cast at h ⊢; exact h
  have hlab : ∀ (q : ℚ) (X : ℕ), 0 ≤ q → X ≤ 2 ^ (B * sr2lakrW bw q) →
      (X : ℝ) ≤ (2 : ℝ) ^ (((B * bw : ℕ) : ℝ) * (q : ℝ)) := by
    intro q X hq hX
    have h1 : (X : ℝ) ≤ ((2 ^ (B * sr2lakrW bw q) : ℕ) : ℝ) := by exact_mod_cast hX
    refine h1.trans ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h2 : (sr2lakrW bw q : ℚ) ≤ bw * q := sr2hrnn_W_le bw hq
    have h3 : (sr2lakrW bw q : ℝ) ≤ (bw : ℝ) * (q : ℝ) := by exact_mod_cast h2
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  have hlS := hlab srCert2Primary.aff.y lay.labS (by norm_num [srCert2Primary])
    (sr2h2mw_labS_le M n hbw)
  have hlT := hlab srCert2Primary.aff.t lay.labT (by norm_num [srCert2Primary])
    (sr2h2mw_labT_le M n)
  have ey : ((srCert2Primary.aff.y : ℚ) : ℝ) = 20647941 / 2500000000 := by
    norm_num [srCert2Primary]
  have et : ((srCert2Primary.aff.t : ℚ) : ℝ) = 2994981 / 1000000000 := by
    norm_num [srCert2Primary]
  rw [ey] at hlS; rw [et] at hlT
  -- tuple constants
  have hJ := sr2h2mw_CJ0_le lay (sr2hpySL n * S.nSub) S.nSub
  rw [Nat.mul_div_cancel _ hnSub] at hJ
  have hJ' : (sr2h2mtCJ0 lay (sr2hpySL n * S.nSub) S.nSub : ℝ) * (lay.labS : ℝ) ≤
      ((sr2hpySL n : ℝ) + 1) * ((S.nSub : ℝ) + (lay.srcW : ℝ)) := by
    have : ((sr2hpySL n + 1 : ℕ) : ℝ) = (sr2hpySL n : ℝ) + 1 := by push_cast; ring
    rw [← this]
    unfold sr2h2mtCJ0
    rw [Nat.mul_div_cancel _ hnSub]
    exact hJ
  have hR := sr2h2mw_CR0_le lay n
  -- the mass
  have hμ : (((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w))) : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : sr2lattMuTot (rootInstOfListInst E.x E.w) ≤ n * n := by
      unfold sr2lattMuTot
      calc ∑ v : Fin n, ∑ j : Fin n, ((rootInstOfListInst E.x E.w).L v j).card
          ≤ ∑ _v : Fin n, n := Finset.sum_le_sum fun v _ => (rootInstOfListInst E.x E.w).hcapB v
        _ = n * n := by simp
    have h2 : max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w)) ≤ n * n :=
      max_le (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hn0.ne' hn0.ne')) h1
    have : (((max 1 (sr2lattMuTot (rootInstOfListInst E.x E.w))) : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
      exact_mod_cast h2
    rw [sq]; push_cast at this ⊢; exact this
  have hfin := sr2h2mu_tot (m := lg) (M := M) (Lr := (sr2h2msL n : ℝ)) (Λ := ((B * bw : ℕ) : ℝ))
    (Nat.cast_nonneg _) hL hΛ (Nat.cast_nonneg _) hn hSL hSub hsrc htgt hlS hlT hJ' hR hμ
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hg0 hg1 hBq hBq0
  unfold sr2h2md2X
  refine le_trans (le_of_eq ?_) hfin
  push_cast
  ring

end Sr2hpySel

set_option maxHeartbeats 1600000 in
/-- **The moment clause** of the merged debit certificate. -/
theorem sr2h2f_mom_done : stub_pi% @sr2h2f_mom.stmt := by
  intro M hM
  refine ⟨1, 2 ^ (2 ^ (31 + 3 * M)), ?_⟩
  intro k hk N0 kThreshNum planNeed E hN1 hN0 hOk nPools p S orig Ad hC m ug _ hugm
  have hnN : 2 ^ (2 ^ (31 + 3 * M)) ≤ E.x.n := le_trans hN1 hOk.hN0
  have hn0 : E.x.n ≠ 0 := by
    have : 0 < 2 ^ (2 ^ (31 + 3 * M)) := by positivity
    omega
  set lg := Nat.log2 E.x.n with hlg
  have hlgB : 2 ^ (31 + 3 * M) ≤ lg := (Nat.le_log2 hn0).2 hnN
  have h31 : 31 ≤ 2 ^ (31 + 3 * M) := le_trans (by norm_num) (Nat.lt_two_pow_self (n := 31 + 3 * M)).le
  have hL1 : 1 ≤ sr2h2msL E.x.n := by
    show 1 ≤ lg * 199401 / 200000
    exact (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  obtain ⟨Bq, hsec, hBq⟩ := sr2h2mf_Bq hM E.x.n m.val m.isLt
  have hBq0 : (0 : ℝ) ≤ (Bq : ℝ) := by
    refine le_trans (Finset.sum_nonneg fun c _ => ?_) (hsec 0 0)
    split_ifs
    · exact sr2lateSec_nonneg _ c
    · exact le_rfl
  -- class data
  have hug : ug.1 = sr2h2msU m ∧ ug.2 = sr2h2mfG m.val := by
    subst hugm; fin_cases m <;> exact ⟨rfl, rfl⟩
  obtain ⟨hgp1, hgp2⟩ := sr2hrqb_gains_pos
  obtain ⟨hgu1, hgu2⟩ := sr2h2mf_gains
  have hg : 0 ≤ ((sr2h2mfG m.val : ℚ) : ℝ) ∧ ((sr2h2mfG m.val : ℚ) : ℝ) ≤ 1 / 20 := by
    fin_cases m
    · show (0 : ℝ) ≤ (((sr2LGains sr2hrqbA srCert2Primary.powers).1 : ℚ) : ℝ) ∧
        (((sr2LGains sr2hrqbA srCert2Primary.powers).1 : ℚ) : ℝ) ≤ 1 / 20
      refine ⟨by exact_mod_cast hgp1.le, ?_⟩
      have h := (Rat.cast_le (K := ℝ)).2 hgu1; push_cast at h; exact h
    · show (0 : ℝ) ≤ (((sr2LGains sr2hrqbA srCert2Primary.powers).2 : ℚ) : ℝ) ∧
        (((sr2LGains sr2hrqbA srCert2Primary.powers).2 : ℚ) : ℝ) ≤ 1 / 20
      refine ⟨by exact_mod_cast hgp2.le, ?_⟩
      have h := (Rat.cast_le (K := ℝ)).2 hgu2; push_cast at h; exact h
  have hcls := S.sr2h2md2_cls hOk Ad hC hM hL1 m Bq hsec
  have hX := S.sr2h2md2_X hC.1 hM Bq _ hg.1 hg.2 hBq hBq0
  -- the target
  have hnR : (0 : ℝ) < E.x.n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  rw [sr2h2md2_rhs E.x.n hnR ug.1 ug.2, hug.1, hug.2]
  have he : 0 ≤ 3 - ((sr2h2mfG m.val : ℚ) : ℝ) + 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by linarith [hg.2]
  have h2n : (2 : ℝ) ^ ((lg : ℝ) * (3 - ((sr2h2mfG m.val : ℚ) : ℝ) + 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) ≤
      (E.x.n : ℝ) ^ (3 - ((sr2h2mfG m.val : ℚ) : ℝ) + 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    apply Real.rpow_le_rpow (by positivity) _ he
    exact_mod_cast Nat.log2_self_le hn0
  have hC : (193 * 28 * 32 : ℝ) * (2 : ℝ) ^ ((13 + 3 * M : ℕ) : ℝ) ≤
      ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k := by
    have h1 : (193 * 28 * 32 : ℝ) * (2 : ℝ) ^ ((13 + 3 * M : ℕ) : ℝ) ≤
        ((2 ^ (31 + 3 * M) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; push_cast
      rw [pow_add, pow_add (2 : ℝ) 31]
      have : (0 : ℝ) < 2 ^ (3 * M) := by positivity
      nlinarith
    have h2 : ((2 ^ (31 + 3 * M) : ℕ) : ℝ) ≤ ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ (31 + 3 * M) ≤ Nat.log2 E.x.n + 1)
    have h3 : ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ≤ ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k := by
      have : (1 : ℝ) ≤ ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ Nat.log2 E.x.n + 1)
      calc ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) = ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ this hk
    linarith
  exact sr2h2md2_fin hcls hX h2n hC (sr2h2ms_Phi_nonneg _ _) (by positivity) (by positivity)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign planner RAM: L1, the program assembly (`ModSr2Hub2PlanQAsm`)

Prefix `sr2h2q`. `sr2h2q_ram_of_lib`: a planner library (`Sr2h2qPlanLib`, for every block size,
IP need and child solver) gives `Sr2hp2Ram rg Q`. The program is
`P_IP ++ Pc' ++ [bins body, debits body] ++ binCode ++ pieceCode ++ planner code`, where `Pc'` is
the child program relocated behind `P_IP` (`Program.behind`), so the IP solver keeps its entry
and the child solver's entry is `ic + |P_IP|`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A code block in the middle of a program is placed at its offset. -/
theorem sr2h2q_at_mid (X C Y : Program) : sr2hbAt (X ++ C ++ Y) X.length C := by
  intro k hk
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

/-- Placement survives appending procedures. -/
theorem sr2h2q_at_append {P : Program} {o : ℕ} {C : List Stmt} (h : sr2hbAt P o C)
    (R : Program) : sr2hbAt (P ++ R) o C := fun k hk => getElem?_append_of_eq_some (h k hk) R

/-- The child solver relocated behind a program. -/
theorem sr2h2q_child_behind {fam : Fin 6 → Prop} {N0 : ℕ} {Q P : Program} {i : ℕ}
    {steps : ℕ → Fin 6 → ℕ → ℕ → ℕ} {need : List ℕ → Need}
    (h : SrChildSolves2 fam N0 P i steps need) (R0 : Program) :
    SrChildSolves2 fam N0 (Program.behind Q P ++ R0) (i + Q.length) steps need := by
  intro R lim dp N f e numR numI numJ w inst eyMask T_TAB E_OFF E_I E_D L_OFF L_VAL EY_MASK
    SOLS_OUT SCRATCH μ csr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    h21
  have hM := h [] lim dp N f e numR numI numJ w inst eyMask T_TAB E_OFF E_I E_D L_OFF L_VAL
    EY_MASK SOLS_OUT SCRATCH μ csr h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    h19 h20 h21
  have hb := (sr2cd_meets_behind (Q := Q) hM).append (R0 ++ R)
  rw [← List.append_assoc] at hb
  exact hb

/-- **L1: the RAM half from a planner library.** -/
theorem sr2h2q_ram_of_lib {rg : Sr2hpRootGeo} {Q : Sr2h2rSelPred rg}
    (hL : ∀ M : ℕ, 10 ^ 98 ≤ M → ∀ need_IP : List ℕ → Need, PolyNeedN need_IP →
      ∀ (N0c : ℕ) (needC : List ℕ → Need), PolyNeedN needC → Sr2h2qHyps →
      Sr2h2qPlanLib rg Q M need_IP N0c needC) :
    Sr2hp2Ram rg Q := by
  intro binCode pieceCode binEntry pieceEntry M hM P_IP iIP T_IP need_IP hIP hpIP Pc ic N0c
    stepsC needC hC hpC hPrice hCharge hOrd hCover
  obtain ⟨code, entry, N0, kT, CP, kP, eP, planNeed, hN0, hk1, hk2, hpoly, heP0, heP1, hlib⟩ :=
    hL M hM need_IP hpIP N0c needC hpC ⟨hPrice, hCharge, hOrd, hCover⟩
  -- the layout of the program
  set A : Program := Program.behind P_IP Pc with hA
  set ic' : ℕ := ic + P_IP.length with hic'
  set oBin : ℕ := A.length + 2 with hoBin
  set oPiece : ℕ := oBin + (binCode oBin iIP).length with hoPiece
  set oL : ℕ := oPiece + (pieceCode oPiece ic').length with hoL
  set X1 : Program := A ++ [srRootPrimaryBinsBody (oBin + binEntry),
    srRootAllDebitsLoopFixedBody (oPiece + pieceEntry)] with hX1
  set P : Program := X1 ++ binCode oBin iIP ++ pieceCode oPiece ic' ++ code oL with hP
  have hX1len : X1.length = oBin := by simp [hX1, hoBin]
  have hBinAt : sr2hbAt P oBin (binCode oBin iIP) := by
    have := sr2h2q_at_mid X1 (binCode oBin iIP) (pieceCode oPiece ic' ++ code oL)
    rw [hX1len] at this
    simpa [hP, List.append_assoc] using this
  have hPieceAt : sr2hbAt P oPiece (pieceCode oPiece ic') := by
    have := sr2h2q_at_mid (X1 ++ binCode oBin iIP) (pieceCode oPiece ic') (code oL)
    rw [List.length_append, hX1len] at this
    simpa [hP, List.append_assoc] using this
  have hLibAt : sr2hbAt P oL (code oL) := by
    have := sr2h2q_at_mid (X1 ++ binCode oBin iIP ++ pieceCode oPiece ic') (code oL) []
    rw [List.length_append, List.length_append, hX1len] at this
    simpa [hP, List.append_assoc] using this
  have hPA : P = A ++ ([srRootPrimaryBinsBody (oBin + binEntry),
      srRootAllDebitsLoopFixedBody (oPiece + pieceEntry)] ++ binCode oBin iIP ++
      pieceCode oPiece ic' ++ code oL) := by
    simp [hP, hX1, List.append_assoc]
  refine ⟨{
    N0 := N0, kThreshNum := kT, P_plan := P, iPlan := oL + entry, iBins := A.length,
    iDebits := A.length + 1, oBin := oBin, oPiece := oPiece, iIP := iIP, ic := ic',
    planNeed := planNeed, CP := CP, kP := kP, eP := eP, hN0 := hN0, hkThresh_lo := hk1,
    hkThresh_hi := hk2, hPoly := hpoly, heP := ⟨heP0, heP1⟩,
    hBinsBody := ?_, hDebitsBody := ?_, hBinAt := hBinAt, hPieceAt := hPieceAt,
    hIP := ?_, hChild := ?_, hPlan := ?_ }⟩
  · intro Rext
    rw [hPA, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  · intro Rext
    rw [hPA, List.append_assoc, List.getElem?_append_right (by omega),
      show A.length + 1 - A.length = 1 by omega]
    rfl
  · rw [hPA, hA, Program.behind, List.append_assoc]
    exact hIP.append _
  · rw [hPA]
    exact sr2h2q_child_behind hC _
  · intro Rext E hOk d nPools POOL_IN p μ hpre hd
    exact hlib (P ++ Rext) oL (sr2h2q_at_append hLibAt Rext) E hOk d nPools POOL_IN p μ hpre hd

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
# Hub redesign planner RAM: the root tables `DENSE` and `MODT` (`ModSr2Hub2PlanQTab`)

Prefix `sr2h2q`. Two procedures of the planner (L2, `ModSr2Hub2PlanQStubs`):

* `sr2h2qDenseBody` (args `E_OFF, E_I, E_D, n, DENSE`, cells `DENSE[0, n²)` already `−1`):
  scatters a list instance's `E` CSR, `DENSE[v·n + eI p] := eD p`. With cells of size `≤ 1`
  (`sr2h2q_dense_meets`) the result is the `hdense` clause of `Sr2h2rCtxAt`.
* `sr2h2qModtBody` (args `MODT, w, q`): `MODT[r·q + x] := x mod 2^r` for `r ≤ w`, `x < q`
  (`sr2h2q_modt_meets`).

`sr2h2q_forShapeVar`: counting loops over frame shapes with a round-dependent cost.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Counting loops with variable cost -/

/-- Counting loops with round costs `b j` (a copy of `pp_forVar` of `ModA1sPEPart`). -/
theorem sr2h2q_forVar {lim : Limits} {P : Program} {d : ℕ} {σ : State} {i : ℕ} {hi : Expr}
    {body : Stmt} {T : ℕ} {Q : State → Prop}
    (I : ℕ → State → Prop) (n : ℕ) (b : ℕ → ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 })
    (round : ∀ (j : ℕ) (σ : State), j < n → σ.loc i = j → I j σ →
      Ends lim P d body σ (b j) fun σ' =>
        σ'.loc i = j ∧ I (j + 1) { σ' with loc := Function.update σ'.loc i ((j : ℤ) + 1) })
    (done : ∀ σ : State, σ.loc i = n → I n σ → Q σ)
    (bound : ∀ (j : ℕ) (σ : State), j ≤ n → σ.loc i = j → I j σ →
      hi.Safe lim σ ∧ hi.val σ = n)
    (hn : (n : ℤ) ≤ lim.word)
    (hT : ∑ j ∈ Finset.range n, (hi.cost + b j + 7) + hi.cost + 5 ≤ T) :
    Ends lim P d (Stmt.for i hi body) σ T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine Ends.seq 2 (∑ j ∈ Finset.range n, (hi.cost + b j + 7) + hi.cost + 3)
    (Ends.set (by simpa using h0) (by simp) ?_) (by omega)
  refine (Ends.while (fun j σ => σ.loc i = j ∧ I j σ) n (fun j => b j + 4)
    ⟨by simp, by simpa using start⟩ ?_ ?_).mono ?_ (fun _ h => h)
  · rintro j σ hj ⟨hc, hI⟩
    obtain ⟨hs, hv⟩ := bound j σ hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, Ends.seq (b j) 4 ((round j σ hj hc hI).mono le_rfl ?_) le_rfl⟩
    · change σ.loc i < hi.val σ; rw [hc, hv]; exact_mod_cast hj
    · rintro σ' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ) + 1 := by simp [hc']
      have hj' : (j : ℤ) + 1 ≤ n := by exact_mod_cast hj
      refine Ends.set ⟨trivial, by change ((1 : ℕ) : ℤ) ≤ lim.word; push_cast; omega,
        by change |(v i +' k 1).val σ'| ≤ lim.word; rw [hval, abs_of_nonneg (by omega)]; omega⟩
        (by simp) ⟨by simp [hc'], by rw [hval]; exact hI'⟩
  · rintro σ ⟨hc, hI⟩
    obtain ⟨hs, hv⟩ := bound n σ le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, done σ hc hI⟩
    change ¬ σ.loc i < hi.val σ; rw [hc, hv]; exact lt_irrefl _
  · simp only [Cond.cost, Expr.cost, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul] at hT ⊢
    omega

/-- **Counting loops over frame shapes with variable round costs** (`Ends.forShape` with `b j`). -/
theorem sr2h2q_forShapeVar {lim : Limits} {P : Program} {d : ℕ} {β : Type} {loc μ : ℕ → ℤ}
    {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ} {Q : State → Prop}
    (S : ℕ → β → (ℕ → ℤ) → State) (I : ℕ → (ℕ → ℤ) → Prop) (n : ℕ) (b : ℕ → ℕ) (s₀ : β)
    (start : I 0 μ)
    (round : ∀ (j : ℕ) (s : β) (μ' : ℕ → ℤ), j < n → I j μ' →
      Ends lim P d body (S j s μ') (b j) fun σ' => ∃ s' μ'', σ' = S j s' μ'' ∧ I (j + 1) μ'')
    (done : ∀ (s : β) (μ' : ℕ → ℤ), I n μ' → Q (S n s μ'))
    (first : (⟨Function.update loc i 0, μ⟩ : State) = S 0 s₀ μ)
    (bound : ∀ (j : ℕ) (s : β) (μ' : ℕ → ℤ), j ≤ n → I j μ' → hi.Gives lim (S j s μ') n)
    (counter : ∀ (j : ℕ) (s : β) (μ' : ℕ → ℤ), (S j s μ').loc i = j)
    (next : ∀ (j : ℕ) (s : β) (μ' : ℕ → ℤ),
      (⟨Function.update (S j s μ').loc i ((j : ℤ) + 1), (S j s μ').mem⟩ : State) =
        S (j + 1) s μ')
    (hn : (n : ℤ) ≤ lim.word)
    (hT : ∑ j ∈ Finset.range n, (hi.cost + b j + 7) + hi.cost + 5 ≤ T) :
    Ends lim P d (Stmt.for i hi body) ⟨loc, μ⟩ T Q := by
  refine sr2h2q_forVar (fun j σ' => ∃ s μ', σ' = S j s μ' ∧ I j μ') n b ⟨s₀, μ, first, start⟩
    ?_ ?_ ?_ hn hT
  · rintro j _ hj - ⟨s, μ', rfl, hI⟩
    refine (round j s μ' hj hI).mono le_rfl ?_
    rintro _ ⟨s', μ'', rfl, hI'⟩
    exact ⟨counter j s' μ'', s', μ'', next j s' μ'', hI'⟩
  · rintro _ - ⟨s, μ', rfl, hI⟩
    exact done s μ' hI
  · rintro j _ hj - ⟨s, μ', rfl, hI⟩
    exact bound j s μ' hj hI

/-- Padding a frame with zeros does not change it. -/
theorem sr2h2q_frame_pad (l : List ℤ) : frame (l ++ [0]) = frame l := by
  funext y
  simp only [frame]
  rcases Nat.lt_or_ge y l.length with h | h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ h, List.getD_eq_default _ _ h]
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'; simp
    · rw [List.getD_eq_default]; simp; omega

/-- Address normalization for loads `base + i + 1`. -/
@[simp] theorem sr2h2q_toNat_add1 (a b : ℕ) : ((a : ℤ) + (b : ℤ) + 1).toNat = a + b + 1 := by
  omega

/-! ## 2. `DENSE` -/

/-- Scatter of an `E` CSR: args `0 E_OFF, 1 E_I, 2 E_D, 3 n, 4 DENSE`; locals `5 v, 6 p, 7 hi`. -/
def sr2h2qDenseBody : Stmt :=
  Stmt.for 5 (v 3)
    (.set 6 (M (v 0 +' v 5)) ;;
     .set 7 (M (v 0 +' v 5 +' k 1)) ;;
     .while (v 6 <' v 7)
       (.store (v 4 +' v 5 *' v 3 +' M (v 1 +' v 6)) (M (v 2 +' v 6)) ;;
        .set 6 (v 6 +' k 1)))

/-- Time of the scatter. -/
def sr2h2qDenseT (n nE : ℕ) : ℕ := 60 * nE + 80 * n + 20

section Dense

variable {n w : ℕ} {inst : SrListInst n n n w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)

/-- Position `q` lies in row `u`. -/
def sr2h2qInRow (u q : ℕ) : Prop := csr.eOff u ≤ q ∧ q < csr.eOff (u + 1)

/-- Cell `(u, i)` was reached by a position below `Pq`. -/
def sr2h2qSeen (Pq : ℕ) (u i : ℕ) : Prop :=
  ∃ q, sr2h2qInRow csr u q ∧ q < Pq ∧ (csr.eI q).val = i

/-- The scatter invariant after the positions below `Pq`. -/
def sr2h2qDInv (DENSE Pq : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ a, (a < DENSE ∨ DENSE + n * n ≤ a) → μ' a = μ0 a) ∧
  ∀ u i : ℕ, u < n → i < n →
    (sr2h2qSeen csr Pq u i → ∃ q, sr2h2qInRow csr u q ∧ (csr.eI q).val = i ∧
      μ' (DENSE + u * n + i) = ((csr.eD q).val : ℤ)) ∧
    (¬ sr2h2qSeen csr Pq u i → μ' (DENSE + u * n + i) = -1)

/-- Offsets are monotone up to `n`. -/
theorem sr2h2q_eOff_le {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) : csr.eOff j ≤ csr.eOff k := by
  induction k with
  | zero => obtain rfl : j = 0 := by omega
            exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with h | h
    · rw [h]
    · exact le_trans (ih (by omega) (by omega)) (csr.heOff_mono k (by omega))

theorem sr2h2q_inRow_unique {u u' q : ℕ} (hu : u < n) (hu' : u' < n)
    (h : sr2h2qInRow csr u q) (h' : sr2h2qInRow csr u' q) : u = u' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := sr2h2q_eOff_le csr (show u + 1 ≤ u' by omega) hu'.le
    exact absurd (lt_of_lt_of_le h.2 this) (not_lt.2 h'.1)
  · have := sr2h2q_eOff_le csr (show u' + 1 ≤ u by omega) hu.le
    exact absurd (lt_of_lt_of_le h'.2 this) (not_lt.2 h.1)


/-- One scatter step keeps the invariant. -/
theorem sr2h2q_dInv_step {DENSE vr q : ℕ} {μ' : ℕ → ℤ} (hvr : vr < n)
    (hq : sr2h2qInRow csr vr q) (hI : sr2h2qDInv csr DENSE q μ') :
    sr2h2qDInv csr DENSE (q + 1)
      (Function.update μ' (DENSE + vr * n + (csr.eI q).val) ((csr.eD q).val : ℤ)) := by
  obtain ⟨hfr, hc⟩ := hI
  have hiq := (csr.eI q).isLt
  have hcell : ∀ u i : ℕ, u < n → i < n → DENSE + u * n + i < DENSE + n * n := by
    intro u i hu hi
    have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hu
    rw [Nat.succ_mul] at this; omega
  have hinj : ∀ u i : ℕ, u < n → i < n →
      (DENSE + u * n + i = DENSE + vr * n + (csr.eI q).val ↔ u = vr ∧ i = (csr.eI q).val) := by
    intro u i hu hi
    constructor
    · intro h
      have h1 : u * n + i = vr * n + (csr.eI q).val := by omega
      have h2 := congrArg (· / n) h1
      have h3 := congrArg (· % n) h1
      simp only [Nat.mul_comm u n, Nat.mul_comm vr n, Nat.mul_add_div (by omega : 0 < n),
        Nat.mul_add_mod, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hiq, Nat.mod_eq_of_lt hi,
        Nat.mod_eq_of_lt hiq] at h2 h3
      omega
    · rintro ⟨rfl, rfl⟩; rfl
  refine ⟨fun a ha => ?_, fun u i hu hi => ?_⟩
  · rw [Function.update_of_ne (by have := hcell vr _ hvr hiq; omega)]
    exact hfr a ha
  · by_cases hui : u = vr ∧ i = (csr.eI q).val
    · obtain ⟨rfl, rfl⟩ := hui
      refine ⟨fun _ => ⟨q, hq, rfl, by rw [Function.update_self]⟩, fun hn => absurd ?_ hn⟩
      exact ⟨q, hq, Nat.lt_succ_self q, rfl⟩
    · rw [Function.update_of_ne (fun h => hui ((hinj u i hu hi).1 h))]
      have hiff : sr2h2qSeen csr (q + 1) u i ↔ sr2h2qSeen csr q u i := by
        constructor
        · rintro ⟨q', hr, hlt, he⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt | rfl
          · exact ⟨q', hr, hlt, he⟩
          · exact absurd ⟨sr2h2q_inRow_unique csr hu hvr hr hq, he.symm⟩ hui
        · rintro ⟨q', hr, hlt, he⟩; exact ⟨q', hr, by omega, he⟩
      rw [hiff]; exact hc u i hu hi

/-- At the end of the scatter: the `hdense` form. -/
theorem sr2h2q_dInv_done {DENSE : ℕ} {μ' : ℕ → ℤ} (hcard : ∀ v i, (inst.E v i).card ≤ 1)
    (hI : sr2h2qDInv csr DENSE (csr.eOff n) μ') (u i : Fin n) :
    ((inst.E u i).val.map fun z => (z.val : ℤ)) =
      if 0 ≤ μ' (DENSE + u.val * n + i.val) then {μ' (DENSE + u.val * n + i.val)} else 0 := by
  obtain ⟨-, hc⟩ := hI
  obtain ⟨h1, h2⟩ := hc u.val i.val u.isLt i.isLt
  by_cases hs : sr2h2qSeen csr (csr.eOff n) u.val i.val
  · obtain ⟨q, hr, hei, hv⟩ := h1 hs
    have hq : csr.eD q ∈ inst.E u (csr.eI q) := csr.he_sound u q hr.1 hr.2
    have heI : csr.eI q = i := Fin.ext hei
    rw [heI] at hq
    have hE : inst.E u i = {csr.eD q} := by
      obtain ⟨z, hz⟩ := Finset.card_le_one_iff_subset_singleton.1 (hcard u i)
      have := hz hq
      rw [Finset.mem_singleton] at this
      subst this
      exact Finset.Subset.antisymm hz (Finset.singleton_subset_iff.2 hq)
    rw [hv, if_pos (by positivity), hE]
    rfl
  · have hv := h2 hs
    have hE : inst.E u i = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨q, h1q, h2q, h3q, -⟩ := csr.he_complete u i z hz
      have : csr.eOff (u.val + 1) ≤ csr.eOff n := sr2h2q_eOff_le csr u.isLt (le_refl _)
      exact hs ⟨q, ⟨h1q, h2q⟩, by omega, by rw [h3q]⟩
    rw [hv, hE]
    simp

/-- **The scatter.** With `DENSE[0, n²) = −1` beforehand and cells of size `≤ 1`, it writes the
`hdense` table and changes nothing else. -/
theorem sr2h2q_dense_meets {lim : Limits} {P : Program} {pI d : ℕ}
    (hp : P[pI]? = some sr2h2qDenseBody) {DENSE : ℕ}
    (hcard : ∀ v i, (inst.E v i).card ≤ 1) (hnE : csr.eOff n ≤ n * n)
    (hl1 : csr.E_OFF + n + 1 ≤ DENSE) (hl2 : csr.E_I + n * n ≤ DENSE)
    (hl3 : csr.E_D + n * n ≤ DENSE) (hsp : DENSE + n * n ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (h2w : ((2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hinit : ∀ a < n * n, μ0 (DENSE + a) = -1) :
    Meets lim P pI d [(csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (n : ℤ), (DENSE : ℤ)] μ0
      (sr2h2qDenseT n (n * n)) fun _ μ' =>
        (∀ a, (a < DENSE ∨ DENSE + n * n ≤ a) → μ' a = μ0 a) ∧
        ∀ u i : Fin n, ((inst.E u i).val.map fun z => (z.val : ℤ)) =
          if 0 ≤ μ' (DENSE + u.val * n + i.val) then {μ' (DENSE + u.val * n + i.val)} else 0 := by
  refine Meets.of_body hp ?_
  have hnn : n ≤ n * n ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.le_mul_of_pos_left n h)
  have hsw : (n : ℤ) ≤ lim.word := by
    have : n ≤ lim.space := by rcases hnn with h | h <;> omega
    omega
  have hoff : ∀ u ≤ n, csr.eOff u ≤ n * n := fun u hu =>
    le_trans (sr2h2q_eOff_le csr (j := u) (k := n) hu le_rfl) hnE
  have hstart : sr2h2qDInv csr DENSE (csr.eOff 0) μ0 := by
    refine ⟨fun a _ => rfl, fun u i hu hi => ⟨fun ⟨q, hr, hlt, _⟩ => ?_, fun _ => ?_⟩⟩
    · rw [csr.heOff_zero] at hlt; omega
    · have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hu
      rw [Nat.succ_mul] at this
      rw [show DENSE + u * n + i = DENSE + (u * n + i) by omega]
      exact hinit _ (by omega)
  -- the outer loop
  refine sr2h2q_forShapeVar (β := ℤ × ℤ)
    (fun vr s μ' => ⟨frame [(csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (n : ℤ), (DENSE : ℤ),
      (vr : ℤ), s.1, s.2], μ'⟩)
    (fun vr μ' => sr2h2qDInv csr DENSE (csr.eOff vr) μ') n
    (fun vr => 60 * (csr.eOff (vr + 1) - csr.eOff vr) + 70) (0, 0) hstart ?_ ?_ ?_ ?_ ?_ ?_ hsw ?_
  · intro vr s μ' hvr hI
    have hfr := hI.1
    have hrd : ∀ a, a < DENSE → μ' a = μ0 a := fun a ha => hfr a (Or.inl ha)
    have hlo := csr.heOff_mem vr hvr.le
    have hhi := csr.heOff_mem (vr + 1) hvr
    have hlo' : μ' (csr.E_OFF + vr) = (csr.eOff vr : ℤ) := by rw [hrd _ (by omega)]; exact hlo
    have hhi' : μ' (csr.E_OFF + vr + 1) = (csr.eOff (vr + 1) : ℤ) := by
      rw [hrd _ (by omega)]; exact hhi
    have hmono := csr.heOff_mono vr hvr
    have hvn : (vr + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hvr
    rw [Nat.succ_mul] at hvn
    have hhin := hoff (vr + 1) hvr
    have hlen : csr.eOff (vr + 1) ≤ csr.eOff n := sr2h2q_eOff_le csr hvr le_rfl
    light_set ((csr.eOff vr : ℕ) : ℤ) using hlo'
    light_set ((csr.eOff (vr + 1) : ℕ) : ℤ) using hhi', sr2h2q_toNat_add1
    -- the inner loop
    refine Ends.whileConst (fun j σ => ∃ μ'', σ = ⟨frame [(csr.E_OFF : ℤ), (csr.E_I : ℤ),
        (csr.E_D : ℤ), (n : ℤ), (DENSE : ℤ), (vr : ℤ), ((csr.eOff vr + j : ℕ) : ℤ),
        ((csr.eOff (vr + 1) : ℕ) : ℤ)], μ''⟩ ∧ sr2h2qDInv csr DENSE (csr.eOff vr + j) μ'')
      (csr.eOff (vr + 1) - csr.eOff vr) 50 ⟨μ', by simp, by simpa using hI⟩ ?_ ?_ ?_
    · rintro j _ hj ⟨μ'', rfl, hI''⟩
      have hqlt : csr.eOff vr + j < csr.eOff (vr + 1) := by omega
      obtain ⟨q, hqdef⟩ : ∃ q, csr.eOff vr + j = q := ⟨_, rfl⟩
      rw [hqdef] at hqlt hI'' ⊢
      have hqn : q < n * n := by omega
      have hrd' : ∀ a, a < DENSE → μ'' a = μ0 a := fun a ha => hI''.1 a (Or.inl ha)
      have hEI : μ'' (csr.E_I + q) = ((csr.eI q).val : ℤ) := by
        rw [hrd' _ (by omega)]; exact (csr.he_mem q (by omega)).1
      have hED : μ'' (csr.E_D + q) = ((csr.eD q).val : ℤ) := by
        rw [hrd' _ (by omega)]; exact (csr.he_mem q (by omega)).2
      have hiq := (csr.eI q).isLt
      have hdq := (csr.eD q).val_lt
      have hcellq : DENSE + vr * n + (csr.eI q).val < DENSE + n * n := by omega
      refine ⟨⟨trivial, trivial⟩, by simp; omega, ?_⟩
      light_store (DENSE + vr * n + (csr.eI q).val) (((csr.eD q).val : ℕ) : ℤ) using hEI, hED
      light_set ((q + 1 : ℕ) : ℤ)
      refine ⟨_, ?_, show sr2h2qDInv csr DENSE (csr.eOff vr + (j + 1)) _ by
        rw [show csr.eOff vr + (j + 1) = q + 1 by omega]
        exact sr2h2q_dInv_step csr hvr ⟨by omega, hqlt⟩ hI''⟩
      simp only [setLocal]
      rw [show csr.eOff vr + (j + 1) = q + 1 by omega]
    · rintro _ ⟨μ'', rfl, hI''⟩
      refine ⟨⟨trivial, trivial⟩, by simp; omega, ?_⟩
      refine ⟨(((csr.eOff vr + (csr.eOff (vr + 1) - csr.eOff vr) : ℕ) : ℤ),
        ((csr.eOff (vr + 1) : ℕ) : ℤ)), μ'', rfl, ?_⟩
      rwa [show csr.eOff vr + (csr.eOff (vr + 1) - csr.eOff vr) = csr.eOff (vr + 1) by omega]
        at hI''
    · simp only [Cond.cost, Expr.cost]
      omega
  · intro s μ' hI
    exact ⟨hI.1, sr2h2q_dInv_done csr hcard hI⟩
  · rw [update_frame_setLocal]
    simp only [setLocal]
    rw [← sr2h2q_frame_pad, ← sr2h2q_frame_pad]
    rfl
  · intro j s μ' hj _
    simp
  · intro j s μ'; simp
  · intro j s μ'; simp [update_frame_setLocal]
  · -- time
    have htel : ∑ j ∈ Finset.range n, (csr.eOff (j + 1) - csr.eOff j) = csr.eOff n := by
      have key : ∀ m ≤ n, ∑ j ∈ Finset.range m, (csr.eOff (j + 1) - csr.eOff j) = csr.eOff m := by
        intro m
        induction m with
        | zero => intro _; simp [csr.heOff_zero]
        | succ m ih =>
          intro hm
          rw [Finset.sum_range_succ, ih (by omega)]
          have := csr.heOff_mono m (by omega)
          omega
      exact key n le_rfl
    simp only [Expr.cost, sr2h2qDenseT]
    have h1 : ∑ j ∈ Finset.range n, (1 + (60 * (csr.eOff (j + 1) - csr.eOff j) + 70) + 7) =
        60 * csr.eOff n + 78 * n := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, htel]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    rw [h1]
    omega

end Dense

/-! ## 3. `MODT` -/

/-- `MODT[r·q + x] := x mod 2^r` for `r ≤ w`, `x < q`: args `0 MODT, 1 w, 2 q`; locals
`3 r, 4 m = 2^r, 5 x, 6 c = x mod m, 7 MODT + r·q`. -/
def sr2h2qModtBody : Stmt :=
  .set 4 (k 1) ;;
  Stmt.for 3 (v 1 +' k 1)
    (.set 7 (v 0 +' v 3 *' v 2) ;;
     .set 6 (k 0) ;;
     Stmt.for 5 (v 2)
       (.store (v 7 +' v 5) (v 6) ;;
        .set 6 (v 6 +' k 1) ;;
        .ite (v 6 =' v 4) (.set 6 (k 0)) .skip) ;;
     .set 4 (v 4 *' k 2))

/-- Time of `MODT`. -/
def sr2h2qModtT (w q : ℕ) : ℕ := (w + 1) * (40 * q + 60) + 20

theorem sr2h2q_mod_succ (x m : ℕ) (hm : 0 < m) :
    (x % m + 1 = m → (x + 1) % m = 0) ∧ (x % m + 1 ≠ m → (x + 1) % m = x % m + 1) := by
  have hlt := Nat.mod_lt x hm
  have e : x + 1 = (x % m + 1) + m * (x / m) := by have := Nat.mod_add_div x m; omega
  rw [e, Nat.add_mul_mod_self_left]
  refine ⟨fun h => by rw [h, Nat.mod_self], fun h => Nat.mod_eq_of_lt (by omega)⟩

/-- Row-major indices are injective. -/
theorem sr2h2q_lin_inj {q r x r' x' : ℕ} (hx : x < q) (hx' : x' < q)
    (h : r' * q + x' = r * q + x) : r' = r ∧ x' = x := by
  have hq : 0 < q := by omega
  have h2 := congrArg (· / q) h
  have h3 := congrArg (· % q) h
  simp only [Nat.mul_comm r' q, Nat.mul_comm r q, Nat.mul_add_div hq, Nat.mul_add_mod,
    Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hx', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at h2 h3
  omega

/-- The `MODT` cells written before round `(r, x)`. -/
def sr2h2qMInv (MODT q r x : ℕ) (μ0 μ' : ℕ → ℤ) : Prop :=
  (∀ a, (a < MODT ∨ MODT + r * q + x ≤ a) → μ' a = μ0 a) ∧
  ∀ r' x', x' < q → r' * q + x' < r * q + x → μ' (MODT + r' * q + x') = ((x' % 2 ^ r' : ℕ) : ℤ)

theorem sr2h2q_mInv_step {MODT q r x : ℕ} {μ0 μ' : ℕ → ℤ} (hx : x < q)
    (hI : sr2h2qMInv MODT q r x μ0 μ') :
    sr2h2qMInv MODT q r (x + 1) μ0
      (Function.update μ' (MODT + r * q + x) ((x % 2 ^ r : ℕ) : ℤ)) := by
  obtain ⟨h1, h2⟩ := hI
  refine ⟨fun a ha => ?_, fun r' x' hx' hlt => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h1 a (by omega)
  · by_cases he : r' * q + x' = r * q + x
    · obtain ⟨rfl, rfl⟩ := sr2h2q_lin_inj hx hx' he
      rw [Function.update_self]
    · rw [Function.update_of_ne (by omega)]; exact h2 r' x' hx' (by omega)

theorem sr2h2q_mInv_row {MODT q r : ℕ} {μ0 μ' : ℕ → ℤ} (hI : sr2h2qMInv MODT q r q μ0 μ') :
    sr2h2qMInv MODT q (r + 1) 0 μ0 μ' := by
  obtain ⟨h1, h2⟩ := hI
  refine ⟨fun a ha => h1 a (by rw [Nat.succ_mul] at ha; omega), fun r' x' hx' hlt => ?_⟩
  exact h2 r' x' hx' (by rw [Nat.succ_mul] at hlt; omega)

/-- **`MODT`**: `MODT[r·2^w + x] = x mod 2^r` for `r ≤ w`, `x < 2^w`; nothing else changes. -/
theorem sr2h2q_modt_meets {lim : Limits} {P : Program} {pI d : ℕ}
    (hp : P[pI]? = some sr2h2qModtBody) {MODT w : ℕ} {μ0 : ℕ → ℤ}
    (hsp : MODT + (w + 1) * 2 ^ w ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (h2w : ((2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P pI d [(MODT : ℤ), (w : ℤ), ((2 ^ w : ℕ) : ℤ)] μ0 (sr2h2qModtT w (2 ^ w))
      fun _ μ' => (∀ a, (a < MODT ∨ MODT + (w + 1) * 2 ^ w ≤ a) → μ' a = μ0 a) ∧
        ∀ r ≤ w, ∀ x < 2 ^ w, μ' (MODT + r * 2 ^ w + x) = ((x % 2 ^ r : ℕ) : ℤ) := by
  refine Meets.of_body hp ?_
  unfold sr2h2qModtT
  set q := 2 ^ w with hqdef
  have hq0 : 0 < q := by positivity
  have hpow : ∀ r ≤ w + 1, 2 ^ r ≤ 2 ^ (w + 1) := fun r hr => Nat.pow_le_pow_right (by norm_num) hr
  have hwq : w + 1 ≤ 2 ^ (w + 1) := (Nat.lt_two_pow_self).le
  have hrow : ∀ r ≤ w + 1, MODT + r * q ≤ lim.space := fun r hr =>
    le_trans (by have := Nat.mul_le_mul_right q hr; omega) hsp
  light_set (1 : ℤ)
  refine Ends.for (fun r σ => ∃ (x c b : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [(MODT : ℤ), (w : ℤ), (q : ℤ), (r : ℤ), ((2 ^ r : ℕ) : ℤ), x, c, b], μ'⟩ ∧
      sr2h2qMInv MODT q r 0 μ0 μ') (w + 1) (40 * q + 45)
    ⟨0, 0, 0, μ0, ?_, fun a _ => rfl, fun r' x' _ h => by omega⟩ ?_ ?_ ?_ (by omega) ?_
  · show (⟨Function.update (frame (setLocal [(MODT : ℤ), (w : ℤ), (q : ℤ)] 4 1)) 3 0, μ0⟩ : State) = _
    rw [update_frame_setLocal]
    simp only [setLocal]
    rw [← sr2h2q_frame_pad, ← sr2h2q_frame_pad, ← sr2h2q_frame_pad]
    simp
  · rintro r _ hr - ⟨x0, c0, b0, μ', rfl, hI⟩
    have hrq := hrow (r + 1) hr
    rw [Nat.succ_mul] at hrq
    have h2r := hpow r hr.le
    have h2r' := hpow (r + 1) hr
    light_set ((MODT + r * q : ℕ) : ℤ)
    light_set (0 : ℤ)
    refine Ends.next _ (Ends.for (fun x σ => ∃ μ'' : ℕ → ℤ,
        σ = ⟨frame [(MODT : ℤ), (w : ℤ), (q : ℤ), (r : ℤ), ((2 ^ r : ℕ) : ℤ), (x : ℤ),
          ((x % 2 ^ r : ℕ) : ℤ), ((MODT + r * q : ℕ) : ℤ)], μ''⟩ ∧ sr2h2qMInv MODT q r x μ0 μ'')
      q 30 ⟨μ', ?_, hI⟩ ?_ ?_ ?_ (by omega) le_rfl) ?_
    · simp [update_frame_setLocal]
    · rintro x _ hx - ⟨μ'', rfl, hI''⟩
      have hm := Nat.mod_lt x (show 0 < 2 ^ r by positivity)
      have hpZ : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; rfl
      have hmZ : ((x : ℤ) % (2 : ℤ) ^ r) + 1 ≤ (2 : ℤ) ^ r := by
        have := Int.emod_lt_of_pos (x : ℤ) (show (0 : ℤ) < 2 ^ r by positivity); omega
      have hmZ0 : 0 ≤ (x : ℤ) % (2 : ℤ) ^ r :=
        Int.emod_nonneg _ (by positivity)
      have hmZ' : (x : ℤ) % ((2 ^ r : ℕ) : ℤ) = (x : ℤ) % (2 : ℤ) ^ r := by rw [hpZ]
      have hp0 : (0 : ℤ) ≤ (2 : ℤ) ^ r := by positivity
      light_store (MODT + r * q + x) ((x % 2 ^ r : ℕ) : ℤ)
      light_set (((x % 2 ^ r : ℕ) : ℤ) + 1)
      obtain ⟨hs1, hs2⟩ := sr2h2q_mod_succ x (2 ^ r) (by positivity)
      light_if h1 h2 : ((x % 2 ^ r : ℕ) : ℤ) + 1 = ((2 ^ r : ℕ) : ℤ)
      · light_set (0 : ℤ)
        refine ⟨by simp, _, ?_, sr2h2q_mInv_step hx hI''⟩
        rw [update_frame_setLocal]
        have := hs1 (by exact_mod_cast h1)
        simp [this]
      · light_skip
        refine ⟨by simp, _, ?_, sr2h2q_mInv_step hx hI''⟩
        rw [update_frame_setLocal]
        have := hs2 (fun h => h2 (by exact_mod_cast h))
        simp [this]
    · rintro _ - ⟨μ'', rfl, hI''⟩
      have hpZ : ((2 ^ r : ℕ) : ℤ) = (2 : ℤ) ^ r := by push_cast; rfl
      have hp0 : (0 : ℤ) ≤ (2 : ℤ) ^ r := by positivity
      light_set (((2 ^ (r + 1) : ℕ) : ℤ)) using pow_succ
      refine ⟨by simp, (q : ℤ), ((q % 2 ^ r : ℕ) : ℤ), ((MODT + r * q : ℕ) : ℤ), μ'', ?_,
        sr2h2q_mInv_row hI''⟩
      rw [update_frame_setLocal]
      simp
    · rintro x _ hx - ⟨μ'', rfl, -⟩
      light_side
    · light_time
  · rintro _ - ⟨x, c, b, μ', rfl, hI⟩
    refine ⟨fun a ha => hI.1 a (by omega), fun r hr x hx => hI.2 r x hx ?_⟩
    have := Nat.mul_le_mul_right q hr
    rw [Nat.succ_mul]; omega
  · rintro r _ hr - ⟨x, c, b, μ', rfl, -⟩
    light_side
  · simp only [Expr.cost]
    have key : (w + 1) * (1 + 1 + 1 + (40 * q + 45) + 7) + (w + 1) * 5 =
        (w + 1) * (40 * q + 60) := by ring
    omega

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
# Hub redesign planner RAM: the piece loop (`ModSr2Hub2PlanQLoop`)

Prefix `sr2h2q`. The loop of the planner body (L2, `ModSr2Hub2PlanQStubs`) over the merged pieces:
`FREE := max(FREE, mat(CB, PTS[k], FREE, RDESC_BASE + 96k))`. Locals
`[x0 … x7, CB, x9, r, nPc, PTS, FREE, AUX, RDESC]` and counter `16`.

`sr2h2q_loop_ends`: from a memory where the context block and the piece tables hold while the
piece region `[FREE0, PEND)` and the descriptor region are untouched (`hCtx`, `hTab`), the loop
materializes every piece (`Sr2h2qLInv`): descriptors, `InMem` for every memory agreeing on
`[MODT, FREE)`, and the address facts.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The piece loop. -/
def sr2h2qLoop (iMat : ℕ) : Stmt :=
  Stmt.for 16 (v 11)
    (.call iMat [v 8, M (v 12 +' v 16), v 13, v 15 +' v 16 *' k 96] 10 ;;
     .ite (v 13 <' v 10) (.set 13 (v 10)) .skip)

section Loop

variable {E : Sr2PlanEnv} {nPools : ℕ} (p : ℕ → Fin nPools) (G : Sr2hp2Geo E nPools)
  (ta : Fin G.nPc → Sr2h2rTabAd)

/-- Piece sizes indexed by `ℕ`. -/
def sr2h2qSzN (k : ℕ) : ℕ := if h : k < G.nPc then sr2h2qSz G ⟨k, h⟩ (ta ⟨k, h⟩) else 0

/-- Piece times indexed by `ℕ`. -/
def sr2h2qTN (k : ℕ) : ℕ := if h : k < G.nPc then sr2h2qT G ⟨k, h⟩ (ta ⟨k, h⟩) else 0

theorem sr2h2q_szN_sum : ∑ k ∈ Finset.range G.nPc, sr2h2qSzN G ta k = ∑ k, sr2h2qSz G k (ta k) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [sr2h2qSzN, k.isLt]

theorem sr2h2q_tN_sum : ∑ k ∈ Finset.range G.nPc, sr2h2qTN G ta k = ∑ k, sr2h2qT G k (ta k) := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [sr2h2qTN, k.isLt]

/-- A dummy piece address. -/
def sr2h2qPa0 : Sr2hp2PcAddr := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The address facts of a materialized piece. -/
def sr2h2qPaOK (SCR : ℕ) (pc : Fin G.nPc) (pa : Sr2hp2PcAddr) : Prop :=
  pa.SCR = SCR ∧ pa.VR_MAP + (G.pcs pc).rows.length ≤ SCR ∧
  pa.I_MAP + (G.pcs pc).slab.length ≤ SCR ∧ pa.I_INV + E.x.n ≤ SCR ∧
  pa.J_MAP + (G.pcs pc).cols.length ≤ SCR ∧
  pa.MASK_C + (G.pcs pc).cols.length * (G.pcs pc).slab.length ≤ SCR ∧ pa.MOD_TAB + 2 ^ E.w ≤ SCR

/-- **The loop invariant** after `j` pieces (start memory `μs`, current `FREE = F`). -/
def sr2h2qLInv (POOL_IN MODT SCR FREE0 RDESC : ℕ) (μs : ℕ → ℤ) (j F : ℕ)
    (pas : ℕ → Sr2hp2PcAddr) (μ' : ℕ → ℤ) : Prop :=
  FREE0 ≤ F ∧ F ≤ FREE0 + ∑ k ∈ Finset.range j, sr2h2qSzN G ta k ∧
  (∀ x, (x < FREE0 ∨ F ≤ x) → (x < RDESC ∨ RDESC + 96 * j ≤ x) → μ' x = μs x) ∧
  ∀ pc : Fin G.nPc, pc.val < j → sr2h2qPaOK G SCR pc (pas pc.val) ∧
    ∀ Ad : Sr2hp2Addr E G, Ad.pc pc = pas pc.val →
      (∀ jj : Fin srRootDebitFixedDescStride,
        μ' (RDESC + pc.val * 96 + jj.val) = (G.pcRec p Ad pc).desc POOL_IN jj) ∧
      ∀ μ'' : ℕ → ℤ, (∀ x, MODT ≤ x → x < F → μ'' x = μ' x) → (G.pcRec p Ad pc).InMem μ''

/-- The post of one materializer call (the `Sr2h2rPieceW` post, reordered). -/
def sr2h2qMatPost (POOL_IN MODT SCR : ℕ) (pc : Fin G.nPc) (FREE DESC : ℕ) (μ : ℕ → ℤ) (r : ℤ)
    (μ' : ℕ → ℤ) : Prop :=
  ∃ (pa : Sr2hp2PcAddr) (END : ℕ), r = END ∧ sr2h2qPaOK G SCR pc pa ∧
    END ≤ FREE + sr2h2qSz G pc (ta pc) ∧
    (∀ x, (x < FREE ∨ END ≤ x) → (x < DESC ∨ DESC + srRootDebitFixedDescStride ≤ x) →
      μ' x = μ x) ∧
    ∀ Ad : Sr2hp2Addr E G, Ad.pc pc = pa →
      (∀ j : Fin srRootDebitFixedDescStride,
        μ' (DESC + j.val) = (G.pcRec p Ad pc).desc POOL_IN j) ∧
      ∀ μ'' : ℕ → ℤ, (∀ x, MODT ≤ x → x < END → μ'' x = μ' x) → (G.pcRec p Ad pc).InMem μ''

/-- One piece keeps the loop invariant. -/
theorem sr2h2q_linv_step {POOL_IN MODT SCR FREE0 RDESC : ℕ} {μs : ℕ → ℤ} {j F : ℕ}
    {pas : ℕ → Sr2hp2PcAddr} {μ' μn : ℕ → ℤ} (hj : j < G.nPc)
    (hRM : RDESC + 96 * G.nPc ≤ MODT) (hMF : MODT ≤ FREE0)
    (hI : sr2h2qLInv p G ta POOL_IN MODT SCR FREE0 RDESC μs j F pas μ')
    {pa : Sr2hp2PcAddr} {END : ℕ} (hpa : sr2h2qPaOK G SCR ⟨j, hj⟩ pa)
    (hEND : END ≤ F + sr2h2qSz G ⟨j, hj⟩ (ta ⟨j, hj⟩))
    (hfr : ∀ x, (x < F ∨ END ≤ x) →
      (x < RDESC + j * 96 ∨ RDESC + j * 96 + srRootDebitFixedDescStride ≤ x) → μn x = μ' x)
    (hAd : ∀ Ad : Sr2hp2Addr E G, Ad.pc ⟨j, hj⟩ = pa →
      (∀ jj : Fin srRootDebitFixedDescStride,
        μn (RDESC + j * 96 + jj.val) = (G.pcRec p Ad ⟨j, hj⟩).desc POOL_IN jj) ∧
      ∀ μ'' : ℕ → ℤ, (∀ x, MODT ≤ x → x < END → μ'' x = μn x) →
        (G.pcRec p Ad ⟨j, hj⟩).InMem μ'') :
    sr2h2qLInv p G ta POOL_IN MODT SCR FREE0 RDESC μs (j + 1) (max F END)
      (Function.update pas j pa) μn := by
  obtain ⟨hF0, hF1, hfr0, hpc⟩ := hI
  have hstr : srRootDebitFixedDescStride = 96 := rfl
  have hszj : sr2h2qSzN G ta j = sr2h2qSz G ⟨j, hj⟩ (ta ⟨j, hj⟩) := by simp [sr2h2qSzN, hj]
  have hjn : RDESC + j * 96 + 96 ≤ MODT := by nlinarith
  refine ⟨le_trans hF0 (le_max_left _ _), ?_, fun x hx hx' => ?_, fun pc hpc' => ?_⟩
  · rw [Finset.sum_range_succ, hszj]
    rcases le_total F END with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  · rw [hfr x (hx.imp (fun h => by omega) (le_trans (le_max_right _ _))) (by rw [hstr]; omega)]
    exact hfr0 x (hx.imp id (le_trans (le_max_left _ _))) (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hpc' with hlt | heq
    · obtain ⟨hpa0, hAd0⟩ := hpc pc hlt
      rw [Function.update_of_ne (by omega)]
      refine ⟨hpa0, fun Ad hAdpc => ?_⟩
      obtain ⟨hd, hm⟩ := hAd0 Ad hAdpc
      have hdesc : RDESC + pc.val * 96 + 96 ≤ RDESC + j * 96 := by nlinarith
      refine ⟨fun jj => ?_, fun μ'' hμ'' => hm μ'' fun x h1 h2 => ?_⟩
      · have hjj : jj.val < 96 := jj.isLt
        rw [hfr _ (Or.inl (by omega)) (Or.inl (by omega))]
        exact hd jj
      · rw [hμ'' x h1 (lt_of_lt_of_le h2 (le_max_left _ _))]
        exact hfr x (Or.inl h2) (Or.inr (by rw [hstr]; omega))
    · have hpcj : pc = ⟨j, hj⟩ := Fin.ext heq
      subst hpcj
      rw [Function.update_self]
      refine ⟨hpa, fun Ad hAdpc => ?_⟩
      obtain ⟨hd, hm⟩ := hAd Ad hAdpc
      exact ⟨hd, fun μ'' hμ'' => hm μ'' fun x h1 h2 =>
        hμ'' x h1 (lt_of_lt_of_le h2 (le_max_right _ _))⟩

/-- The loop's time. -/
def sr2h2qLoopT : ℕ := ∑ j ∈ Finset.range G.nPc, (sr2h2qTN G ta j + 50) + 10

/-- **The piece loop.** -/
theorem sr2h2q_loop_ends {lim : Limits} {Prog : Program} {dl iMat : ℕ}
    (POOL_IN CB DENSE DON MODT SCR FREE0 PEND PTS RDESC : ℕ) (PT : Fin G.nPc → ℕ) (μs : ℕ → ℤ)
    (x0 x1 x2 x3 x4 x5 x6 x7 x9 r0 x14 : ℤ)
    (hMat : ∀ (μ : ℕ → ℤ) (pc : Fin G.nPc) (FREE DESC : ℕ),
      (∀ μ' : ℕ → ℤ, (∀ x, (x < FREE ∨ FREE + sr2h2qSz G pc (ta pc) ≤ x) → μ' x = μ x) →
        Sr2h2rCtxAt E μ' CB DENSE DON MODT SCR nPools POOL_IN ∧
          Sr2h2rTabAt G pc μ' (PT pc) (ta pc)) →
      Sr2h2rInSp E CB DENSE DON SCR nPools G pc (PT pc) (ta pc) lim →
      FREE + sr2h2qSz G pc (ta pc) ≤ SCR → DESC + srRootDebitFixedDescStride ≤ FREE →
      MODT + (E.w + 1) * 2 ^ E.w ≤ FREE → DESC + srRootDebitFixedDescStride ≤ MODT →
      Meets lim Prog iMat (dl + 1) [(CB : ℤ), (PT pc : ℤ), (FREE : ℤ), (DESC : ℤ)] μ
        (sr2h2qT G pc (ta pc)) (sr2h2qMatPost p G ta POOL_IN MODT SCR pc FREE DESC μ))
    (hCtx : ∀ μ' : ℕ → ℤ, (∀ x, (x < FREE0 ∨ PEND ≤ x) → (x < RDESC ∨ RDESC + 96 * G.nPc ≤ x) →
      μ' x = μs x) → Sr2h2rCtxAt E μ' CB DENSE DON MODT SCR nPools POOL_IN)
    (hTab : ∀ μ' : ℕ → ℤ, (∀ x, (x < FREE0 ∨ PEND ≤ x) → (x < RDESC ∨ RDESC + 96 * G.nPc ≤ x) →
      μ' x = μs x) → ∀ pc, Sr2h2rTabAt G pc μ' (PT pc) (ta pc))
    (hInSp : ∀ pc : Fin G.nPc, Sr2h2rInSp E CB DENSE DON SCR nPools G pc (PT pc) (ta pc) lim)
    (hPT : ∀ pc : Fin G.nPc, μs (PTS + pc.val) = (PT pc : ℤ))
    (hPTS1 : PTS + G.nPc ≤ FREE0) (hPTS2 : RDESC + 96 * G.nPc ≤ PTS)
    (hsz : FREE0 + ∑ k, sr2h2qSz G k (ta k) ≤ PEND) (hPS : PEND ≤ SCR)
    (hMODT : MODT + (E.w + 1) * 2 ^ E.w ≤ FREE0) (hRM : RDESC + 96 * G.nPc ≤ MODT)
    (hspace : SCR ≤ lim.space) (hstd : Std lim) (hdl : dl < lim.depth) :
    Ends lim Prog dl (sr2h2qLoop iMat)
      ⟨frame [x0, x1, x2, x3, x4, x5, x6, x7, (CB : ℤ), x9, r0, (G.nPc : ℤ), (PTS : ℤ),
        (FREE0 : ℤ), x14, (RDESC : ℤ)], μs⟩ (sr2h2qLoopT G ta)
      fun σ => ∃ (r : ℤ) (F : ℕ) (pas : ℕ → Sr2hp2PcAddr) (μ' : ℕ → ℤ),
        σ = ⟨frame [x0, x1, x2, x3, x4, x5, x6, x7, (CB : ℤ), x9, r, (G.nPc : ℤ), (PTS : ℤ),
          (F : ℤ), x14, (RDESC : ℤ), (G.nPc : ℤ)], μ'⟩ ∧
        sr2h2qLInv p G ta POOL_IN MODT SCR FREE0 RDESC μs G.nPc F pas μ' := by
  have hsw := hstd.space_le
  have hstr : srRootDebitFixedDescStride = 96 := rfl
  have hsumle : ∀ j ≤ G.nPc, ∑ k ∈ Finset.range j, sr2h2qSzN G ta k ≤ ∑ k, sr2h2qSz G k (ta k) :=
    fun j hj => (sr2h2q_szN_sum G ta) ▸ Finset.sum_le_sum_of_subset (Finset.range_mono hj)
  have hnw : (G.nPc : ℤ) ≤ lim.word := by
    have : G.nPc ≤ lim.space := by omega
    omega
  refine sr2h2q_forVar (fun j σ => ∃ (r : ℤ) (F : ℕ) (pas : ℕ → Sr2hp2PcAddr) (μ' : ℕ → ℤ),
      σ = ⟨frame [x0, x1, x2, x3, x4, x5, x6, x7, (CB : ℤ), x9, r, (G.nPc : ℤ), (PTS : ℤ),
        (F : ℤ), x14, (RDESC : ℤ), (j : ℤ)], μ'⟩ ∧
      sr2h2qLInv p G ta POOL_IN MODT SCR FREE0 RDESC μs j F pas μ')
    G.nPc (fun j => sr2h2qTN G ta j + 40) ?_ ?_ ?_ ?_ hnw ?_
  · refine ⟨r0, FREE0, fun _ => sr2h2qPa0, μs, ?_, le_rfl, by simp, fun _ _ _ => rfl,
      fun pc h => absurd h (by omega)⟩
    simp [update_frame_setLocal, setLocal]
  · rintro j _ hj - ⟨r, F, pas, μ', rfl, hI⟩
    obtain ⟨hF0, hF1, hfr0, hpcs⟩ := hI
    have hFP : F ≤ PEND := le_trans hF1 (by have := hsumle j hj.le; omega)
    have hkept : ∀ x, (x < FREE0 ∨ PEND ≤ x) → (x < RDESC ∨ RDESC + 96 * G.nPc ≤ x) →
        μ' x = μs x := fun x hx hx' =>
      hfr0 x (hx.imp id (le_trans hFP))
        (hx'.imp id (le_trans (by nlinarith)))
    have hPTj : μ' (PTS + j) = ((PT ⟨j, hj⟩ : ℕ) : ℤ) := by
      rw [hkept _ (Or.inl (by omega)) (Or.inr (by omega))]; exact hPT ⟨j, hj⟩
    have hszj : sr2h2qSz G ⟨j, hj⟩ (ta ⟨j, hj⟩) = sr2h2qSzN G ta j := by simp [sr2h2qSzN, hj]
    have hsumj : ∑ k ∈ Finset.range (j + 1), sr2h2qSzN G ta k ≤ ∑ k, sr2h2qSz G k (ta k) :=
      hsumle (j + 1) hj
    rw [Finset.sum_range_succ] at hsumj
    have hTj : sr2h2qTN G ta j = sr2h2qT G ⟨j, hj⟩ (ta ⟨j, hj⟩) := by simp [sr2h2qTN, hj]
    have hdj : RDESC + j * 96 + 96 ≤ MODT := by nlinarith
    have hstab : ∀ μ'' : ℕ → ℤ,
        (∀ x, (x < F ∨ F + sr2h2qSz G ⟨j, hj⟩ (ta ⟨j, hj⟩) ≤ x) → μ'' x = μ' x) →
        Sr2h2rCtxAt E μ'' CB DENSE DON MODT SCR nPools POOL_IN ∧
          Sr2h2rTabAt G ⟨j, hj⟩ μ'' (PT ⟨j, hj⟩) (ta ⟨j, hj⟩) := by
      intro μ'' h
      have hag : ∀ x, (x < FREE0 ∨ PEND ≤ x) → (x < RDESC ∨ RDESC + 96 * G.nPc ≤ x) →
          μ'' x = μs x := fun x hx hx' => by
        rw [h x (hx.imp (fun h => by omega) (fun h => by rw [hszj]; omega))]
        exact hkept x hx hx'
      exact ⟨hCtx μ'' hag, hTab μ'' hag ⟨j, hj⟩⟩
    have hM := hMat μ' ⟨j, hj⟩ F (RDESC + j * 96) hstab (hInSp _)
      (by rw [hszj]; omega) (by rw [hstr]; omega) (by omega) (by rw [hstr]; omega)
    have hFw : (F : ℤ) ≤ lim.word := by omega
    light_call hM using hPTj, hTj with _ μn ⟨pa, END, rfl, hpa, hEND, hfr, hAd⟩
    have hstep := sr2h2q_linv_step p G ta hj hRM (by omega) ⟨hF0, hF1, hfr0, hpcs⟩ hpa hEND hfr hAd
    light_if h1 h2 : (F : ℤ) < (END : ℤ)
    · light_set (END : ℤ)
      rw [max_eq_right (by omega : F ≤ END)] at hstep
      refine ⟨by simp [setLocal], (END : ℤ), END, _, μn, ?_, hstep⟩
      simp [update_frame_setLocal, setLocal]
    · light_skip
      rw [max_eq_left (by omega : END ≤ F)] at hstep
      refine ⟨by simp [setLocal], (END : ℤ), F, _, μn, ?_, hstep⟩
      simp [update_frame_setLocal, setLocal]
  · rintro σ - ⟨r, F, pas, μ', rfl, hI⟩
    exact ⟨r, F, pas, μ', rfl, hI⟩
  · rintro j σ - - ⟨r, F, pas, μ', rfl, -⟩
    exact ⟨trivial, by simp⟩
  · simp only [sr2h2qLoopT, Expr.cost, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    omega

end Loop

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
# Hub redesign planner RAM: math lemmas for the planner post (`ModSr2Hub2PlanQPost`)

Prefix `sr2h2q`. Address-free facts used to assemble `Sr2h2qPlanPost` (L2):
`sr2h2q_iInv` (the slab inverse of a merged piece), `sr2h2q_polyBound_mono` (polynomial bounds
are monotone in the parameters), size bounds of a merged piece (`sr2h2q_eOut_le`,
`sr2h2q_lOut_le`, `sr2h2q_slab_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)

/-- The slab inverse of a merged piece. -/
theorem sr2h2q_iInv (i : Fin E.x.n) (i' : Fin (G.pcs pc).slab.length) :
    G.pcIInv pc i = some i' ↔ G.pcI pc i' = i := by
  unfold pcIInv pcI
  constructor
  · intro h
    split_ifs at h with hm
    · cases h
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hm)
  · intro h
    have hm : i ∈ (G.pcs pc).slab := h ▸ List.get_mem _ _
    rw [dif_pos hm]
    congr 1
    ext
    simp only
    rw [← h]
    exact (G.pcs pc).hslab.idxOf_getElem _ _

/-- A slab has at most `n` names. -/
theorem sr2h2q_slab_le : (G.pcs pc).slab.length ≤ E.x.n := by
  have := List.Nodup.length_le_card (G.pcs pc).hslab
  simpa using this

/-- The child `L` total is at most `R·I`. -/
theorem sr2h2q_lOut_le : G.pcLOut pc ≤ (G.pcs pc).rows.length * (G.pcs pc).slab.length := by
  unfold pcLOut
  calc _ ≤ ∑ _r' : Fin (G.pcs pc).rows.length, ∑ _i' : Fin (G.pcs pc).slab.length, 1 :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
    _ = _ := by simp

/-- The child `E` total is at most `R·J·2^w`. -/
theorem sr2h2q_eOut_le :
    G.pcEOut pc ≤ (G.pcs pc).rows.length * (G.pcs pc).cols.length * 2 ^ E.w := by
  unfold pcEOut pcRowMass
  calc _ ≤ ∑ _r' : Fin (G.pcs pc).rows.length, ∑ _j' : Fin (G.pcs pc).cols.length, 2 ^ E.w :=
        Finset.sum_le_sum fun r' _ => Finset.sum_le_sum fun j' _ => by
          have := Finset.card_le_univ (G.pcE pc r' j')
          simpa [ZMod.card] using this
    _ = _ := by simp [mul_assoc]

end Sr2hp2Geo

/-- Polynomial bounds are monotone in the parameters. -/
theorem sr2h2q_polyBound_mono (s k : ℕ) {ps qs : List ℕ} (hl : ps.length = qs.length)
    (h : ∀ i (hi : i < ps.length), ps[i] ≤ qs[i]'(hl ▸ hi)) :
    polyBound s k ps ≤ polyBound s k qs := by
  unfold polyBound
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  induction ps generalizing qs with
  | nil => cases qs with
    | nil => exact le_rfl
    | cons _ _ => simp at hl
  | cons a t ih =>
    cases qs with
    | nil => simp at hl
    | cons b u =>
      simp only [List.map_cons, List.prod_cons]
      have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero] at h0
      refine Nat.mul_le_mul (by omega) (ih (by simpa using hl) fun i hi => ?_)
      have := h (i + 1) (by simpa using hi)
      simpa using this

/-- The cell bound of a piece's child need (`Sr2HubPiece2.Ok.hneed`, beyond `SCR`). -/
def sr2h2qCbig (n q : ℕ) : ℕ := 64 * (n * n * n * n * q + 5 * (n * n * n * q) + 4 * q + 1)

theorem sr2h2q_cbig_le {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (hq : E.x.q = 2 ^ E.w) (hRn : (G.pcs pc).rows.length ≤ E.x.n * E.x.n)
    (hJn : (G.pcs pc).cols.length ≤ E.x.n) (hs : (G.pcs pc).s = 1) :
    64 * ((G.pcs pc).rows.length * (G.pcs pc).cols.length +
      (G.pcs pc).rows.length * (G.pcs pc).slab.length +
      (G.pcs pc).cols.length * (G.pcs pc).slab.length + G.pcEOut pc + G.pcLOut pc +
      2 ^ ((G.pcs pc).wRed + (G.pcs pc).s + 1) +
      (G.pcs pc).rows.length * (G.pcs pc).cols.length * (G.pcs pc).slab.length + 1) ≤
      sr2h2qCbig E.x.n E.x.q := by
  unfold sr2h2qCbig
  have hI := G.sr2h2q_slab_le pc
  have hE := G.sr2h2q_eOut_le pc
  have hL := G.sr2h2q_lOut_le pc
  have hw : 2 ^ ((G.pcs pc).wRed + (G.pcs pc).s + 1) ≤ 4 * E.x.q := by
    rw [hs, hq, show (G.pcs pc).wRed + 1 + 1 = (G.pcs pc).wRed + 2 by omega, pow_add]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (G.pcs pc).hwRed
    omega
  have hq1 : 1 ≤ E.x.q := by rw [hq]; exact Nat.one_le_two_pow
  generalize (G.pcs pc).rows.length = R at *
  generalize (G.pcs pc).cols.length = J at *
  generalize (G.pcs pc).slab.length = I at *
  generalize G.pcEOut pc = eO at *
  generalize G.pcLOut pc = lO at *
  generalize 2 ^ ((G.pcs pc).wRed + (G.pcs pc).s + 1) = x at *
  rw [← hq] at hE
  generalize E.x.q = q at *
  generalize E.x.n = n at *
  have h1 : R * J ≤ n * n * n * q := by
    calc R * J ≤ n * n * n * 1 := by rw [mul_one]; exact Nat.mul_le_mul hRn hJn
      _ ≤ _ := Nat.mul_le_mul_left _ hq1
  have h2 : R * I ≤ n * n * n * q := by
    calc R * I ≤ n * n * n * 1 := by rw [mul_one]; exact Nat.mul_le_mul hRn hI
      _ ≤ _ := Nat.mul_le_mul_left _ hq1
  have h3 : J * I ≤ n * n * n * q := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at hJn; subst hJn; simp
    · calc J * I ≤ n * n * 1 * 1 := by simp only [mul_one]; exact Nat.mul_le_mul hJn hI
        _ ≤ n * n * n * q := Nat.mul_le_mul (Nat.mul_le_mul_left _ h0) hq1
  have h4 : eO ≤ n * n * n * q :=
    le_trans hE (Nat.mul_le_mul_right _ (Nat.mul_le_mul hRn hJn))
  have h5 : lO ≤ n * n * n * q := le_trans hL h2
  have h6 : R * J * I ≤ n * n * n * n * q := by
    calc R * J * I ≤ n * n * n * n * 1 := by
          rw [mul_one]; exact Nat.mul_le_mul (Nat.mul_le_mul hRn hJn) hI
      _ ≤ _ := Nat.mul_le_mul_left _ hq1
  omega

section PostOf

variable {rg : Sr2hpRootGeo} {Q : Sr2h2rSelPred rg} {M : ℕ} {need_IP : List ℕ → Need} {N0c : ℕ}
  {needC : List ℕ → Need}

/-- **The planner post** from the facts of a run: the core's output at `μc`, the context block
written (`μs`), the loop's invariant at `μL`, and the final memory `μF` (tallies zeroed,
`NPIECES_CELL`). -/
theorem sr2h2q_post_of {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {d nPools POOL_IN : ℕ} {p : ℕ → Fin nPools}
    {μ : ℕ → ℤ} (hpre : Sr2PlanCallPre E d nPools POOL_IN p μ)
    (S : Sr2hpySel E rg M) (orig : Fin S.nSub → Fin nPools) {G : Sr2hp2Geo E nPools}
    (hG : G = S.geo2 orig S.Fr.ξ) (Ab : Sr2hpAddr E G.base) (FREE0 PEND : ℕ)
    (ta : Fin G.nPc → Sr2h2rTabAd) (BASE CB MODT F : ℕ) (pas : ℕ → Sr2hp2PcAddr)
    (μc μs μL μF : ℕ → ℤ) (rB : ℤ)
    (hQ : Q S orig) (hsub : ∀ j : Fin E.x.n, p j.val = orig (S.sub j))
    (hPOOL : Ab.POOL_IN = POOL_IN) (hrB : rB = (G.base.nOuter : ℤ))
    (hCB0 : E.PLAN_SCR ≤ MODT) (hCB1 : MODT ≤ CB) (hCB2 : CB + 17 ≤ BASE)
    (hBF : BASE ≤ FREE0) (hFP : FREE0 ≤ PEND) (hPA : PEND ≤ Ab.AUX_END)
    (hcfr : ∀ a, a < sr2hbTallyLo E → μc a = μ a)
    (htab : ∀ μ', Sr2h2qAgree E BASE FREE0 PEND Ab.AUX_END μc μ' →
      ∀ b, (G.base.binRec Ab b).InMem μ')
    (hbdesc : ∀ (b : Fin G.base.nOuter) (j : Fin srRootBinDescStride),
      μc (E.ctx.BDESC_BASE + b.val * srRootBinDescStride + j.val) = (G.base.binRec Ab b).desc j)
    (hrowq : ∀ b, (G.base.binRec Ab b).ar.ROW_QUOT = Ab.AUX_END)
    (hbinOk : ∀ b, (G.base.binRec Ab b).Ok need_IP d)
    (hnOuter : G.base.nOuter ≤ E.x.n * E.x.n) (hnPc : G.nPc ≤ E.x.n * E.x.n)
    (hpcOK : ∀ k, Sr2h2qPcOK N0c G k)
    (hwords : ∀ Ad : Sr2hp2Addr E G, Sr2h2qWords (sr2hp2Layout p G Ad))
    (hsc : ∀ a, (a < CB ∨ CB + 17 ≤ a) → μs a = μc a)
    (hLInv : sr2h2qLInv p G ta POOL_IN MODT Ab.AUX_END FREE0 E.ctx.RDESC_BASE μs G.nPc F pas μL)
    (hF : F ≤ PEND)
    (hFL : ∀ a, (a < E.ctx.RAW_OUT ∨ E.ctx.NPIECES_CELL < a) → μF a = μL a)
    (hzero : ∀ a, E.ctx.RAW_OUT ≤ a → a < E.ctx.NPIECES_CELL → μF a = 0)
    (hnp : μF E.ctx.NPIECES_CELL = (G.nPc : ℤ))
    (hdep : d + 7 ≤ E.lim.depth)
    (hwordP : ((2 ^ (E.w + 3) + E.x.n * E.x.n * E.x.n + 1 : ℕ) : ℤ) ≤ E.lim.word)
    (hC : ∀ (N R J I x c : ℕ), N ≤ E.x.n → R ≤ E.x.n * E.x.n → J ≤ E.x.n → I ≤ E.x.n →
      x ≤ 2 * E.x.q → c ≤ sr2h2qCbig E.x.n E.x.q →
      (needC [N, R, J, I, x]).Ok E.lim (Ab.AUX_END + c) (d + 6)) :
    Sr2h2qPlanPost rg Q M need_IP N0c needC E d nPools POOL_IN p μ rB μF := by
  obtain ⟨hF0, -, hLfr, hLpc⟩ := hLInv
  have hl4 := hOk.hl4
  have hl5 := hOk.hl5
  have hl6 := hOk.hl6
  have hl1 := hOk.hl1
  have hl2 := hOk.hl2
  have hl3 := hOk.hl3
  have hl7 := hOk.hl7
  have hlo : sr2hbTallyLo E ≤ E.ctx.RAW_OUT := Nat.sub_le _ _
  have hTL : sr2hbTallyLo E = E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) := rfl
  have hP96 : E.ctx.RDESC_BASE + 96 * G.nPc ≤ E.PLAN_SCR := by
    have := Nat.mul_le_mul_left 96 hnPc; omega
  -- agreement of the final memory with the core's
  have hag1 : ∀ a, a < sr2hbTallyLo E → μF a = μc a := fun a ha => by
    rw [hFL a (Or.inl (by omega)), hLfr a (Or.inl (by omega)) (Or.inl (by omega)),
      hsc a (Or.inl (by omega))]
  have hag2 : ∀ a, E.ctx.BDESC_BASE ≤ a → a < E.ctx.RDESC_BASE → μF a = μc a := fun a h1 h2 => by
    rw [hFL a (Or.inr (by omega)), hLfr a (Or.inl (by omega)) (Or.inl (by omega)),
      hsc a (Or.inl (by omega))]
  have hag3 : ∀ a, BASE ≤ a → a < FREE0 → μF a = μc a := fun a h1 h2 => by
    rw [hFL a (Or.inr (by omega)), hLfr a (Or.inl h2) (Or.inr (by omega)),
      hsc a (Or.inr (by omega))]
  have hag4 : ∀ a, PEND ≤ a → a < Ab.AUX_END → μF a = μc a := fun a h1 h2 => by
    rw [hFL a (Or.inr (by omega)), hLfr a (Or.inr (by omega)) (Or.inr (by omega)),
      hsc a (Or.inr (by omega))]
  -- frozen memories agree with the core's
  have hfz : ∀ μ', sr2hbFrozen E Ab.AUX_END μF μ' →
      Sr2h2qAgree E BASE FREE0 PEND Ab.AUX_END μc μ' := by
    intro μ' hz
    refine ⟨fun a ha => ?_, fun a ha1 ha2 => ?_, fun a ha1 ha2 => ?_, fun a ha1 ha2 => ?_⟩
    · rw [hz a (by omega) (Or.inl (by omega))]; exact hag1 a ha
    · rw [hz a (by omega) (Or.inr (by omega))]; exact hag2 a ha1 ha2
    · rw [hz a (by omega) (Or.inr (by omega))]; exact hag3 a ha1 ha2
    · rw [hz a ha2 (Or.inr (by omega))]; exact hag4 a ha1 ha2
  let Ad : Sr2hp2Addr E G := ⟨{ Ab with img := μF }, fun pc => pas pc.val⟩
  have hpas : ∀ pc : Fin G.nPc, Ad.pc pc = pas pc.val := fun _ => rfl
  have hPl : (sr2hp2Layout p G Ad).Placed := by
    refine ⟨hnOuter, hnPc, by show E.PLAN_SCR ≤ Ab.AUX_END; omega, fun b j => ?_,
      fun pc j => ?_, hnp, hrowq, fun pc => ?_, fun b μ' hz => htab μ' (hfz μ' hz) b,
      fun pc μ' hz => ?_, (hwords Ad).1, (hwords Ad).2.1, (hwords Ad).2.2.1, (hwords Ad).2.2.2⟩
    · show μF _ = _
      have hb : b.val < G.base.nOuter := b.isLt
      have hj : j.val < 56 := j.isLt
      have h56 : srRootBinDescStride = 56 := rfl
      have : (b.val + 1) * 56 ≤ E.x.n * E.x.n * 56 := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      show μF (E.ctx.BDESC_BASE + b.val * 56 + j.val) = _
      rw [hag2 _ (by omega) (by omega)]
      exact hbdesc b j
    · have hj : j.val < 96 := j.isLt
      have hpcl : pc.val < G.nPc := pc.isLt
      have : (pc.val + 1) * 96 ≤ 96 * G.nPc := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hpcl
      rw [Nat.succ_mul] at this
      show μF (E.ctx.RDESC_BASE + pc.val * 96 + j.val) = (G.pcRec p Ad pc).desc Ab.POOL_IN j
      rw [hFL _ (Or.inr (by omega)), ((hLpc pc pc.isLt).2 Ad (hpas pc)).1 j, hPOOL]
    · show Ab.AUX_END ≤ (pas pc.val).SCR
      rw [(hLpc pc pc.isLt).1.1]
    · refine ((hLpc pc pc.isLt).2 Ad (hpas pc)).2 μ' fun x h1 h2 => ?_
      rw [hz x (show x < Ab.AUX_END by omega) (Or.inr (by omega)), ← hFL x (Or.inr (by omega))]
      rfl
  have hPo : ∀ pc, ((sr2hp2Layout p G Ad).pieces pc).Ok N0c needC d := by
    intro pc
    obtain ⟨pa1, pa2, pa3, pa4, pa5, pa6, pa7⟩ := (hLpc pc pc.isLt).1
    have hS : ((sr2hp2Layout p G Ad).pieces pc).SCR = Ab.AUX_END := pa1
    have hk := hpcOK pc
    refine ⟨by omega, by show 1 ≤ (G.pcs pc).s; rw [hk.hs],
      fun i i' => G.sr2h2q_iInv pc i i', hk.hJ_pos, fun _ _ h => h, hk.hchild, ?_, ?_,
      ⟨by rw [hS]; exact pa2, by rw [hS]; exact pa3, by rw [hS]; exact pa4,
        by rw [hS]; exact pa5, by rw [hS]; exact pa6, by rw [hS]; exact pa7⟩,
      hk.hTailJ, hk.hJn⟩
    · rw [hS]
      refine hC _ _ _ _ _ _ hk.hNn hk.hRn hk.hJn (G.sr2h2q_slab_le pc) ?_
        (sr2h2q_cbig_le G pc hOk.hq hk.hRn hk.hJn hk.hs)
      show 2 ^ ((G.pcs pc).wRed + (G.pcs pc).s) ≤ 2 * E.x.q
      rw [hk.hs, hOk.hq, pow_succ]
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (G.pcs pc).hwRed
      omega
    · show (((2 ^ (E.w + (G.pcs pc).s + 2) + E.x.n * E.x.n * E.x.n + 1 : ℕ) : ℤ)) ≤ E.lim.word
      rw [hk.hs]
      exact hwordP
  have hIm : ∀ a, a < sr2hbTallyLo E → (sr2hp2Layout p G Ad).img a = μ a := fun a ha => by
    show μF a = μ a
    rw [hag1 a ha]; exact hcfr a ha
  have hMe : Sr2PlanMem E nPools (sr2hbAux E (sr2hp2Layout p G Ad).AUX_END
      (sr2hp2Layout p G Ad).img) μ 0 0 μF := by
    refine ⟨fun a _ _ => rfl, fun q => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · have hq := q.isLt
      have hRP : E.R * nPools ≤ E.x.n * E.x.n * 2 ^ E.B := Nat.mul_le_mul hOk.hRn hpre.2.2.1
      simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero]
      refine ⟨hzero _ (by omega) (by omega), hzero _ (by omega) (by omega),
        hzero _ (by omega) (by omega), hzero _ (by omega) (by omega)⟩
    · have h1 := (hOk.hstat a).1 ha
      rw [hag1 a (by omega), hcfr a (by omega)]
      exact hpre.2.2.2.1 a ha
    · have h2 : a < sr2hbTallyLo E := by
        by_contra h
        exact ha ((hOk.hout a).2 (by omega))
      rw [hag1 a h2]; exact hcfr a h2
  subst hG
  exact ⟨S, orig, Ad, hQ, hsub, hPOOL, hrB, hPl, fun b => hbinOk b, hPo, hIm, hMe⟩

end PostOf

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign planner RAM: L2, the planner procedure (`ModSr2Hub2PlanQMain`)

Prefix `sr2h2q`. `sr2h2q_lib_of`: the piece materializer (`Sr2h2rPieceW`) and the core
(`Sr2h2qCoreW`) give the planner library `Sr2h2qPlanLib` (see `ModSr2Hub2PlanQStubs`).

Code at `o`: `[sr2h2qMain …, Light.fillBody, sr2h2qDenseBody, sr2h2qDonBody, sr2h2qModtBody] ++ core ++ mat`.
Locals of `sr2h2qMain`: `0 TALLY_CTX, 1 nPools, 2 POOL_IN, 3 n, 4 q, 5 w, 6 DENSE (= PLAN_SCR),
7 MODT, 8 CB, 9 BASE, 10 r, 11 nPc, 12 PTS, 13 FREE, 14 AUX_END, 15 RDESC_BASE, 16 k`.
Layout from `PLAN_SCR`: `DENSE` (`n²`), `DON = DENSE + n²` (`n²`), `MODT = DON + n²`
(`(w+1)·q`), `CB = MODT + (w+1)·q` (17 words), `BASE = CB + 17`.

Sub-lemmas: `sr2h2q_body_ends` (the body's run, `ModSr2Hub2PlanQBody`), `sr2h2q_planNeed_poly`
and `sr2h2q_time_le` (`ModSr2Hub2PlanQBud`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The procedure -/

/-- The 17 words of the materializer's context block (`Sr2h2rCtxAt`). -/
def sr2h2qCB : Stmt :=
  .store (v 8) (v 3) ;; .store (v 8 +' k 1) (v 4) ;;
  .store (v 8 +' k 2) (M (v 0 +' k 16)) ;; .store (v 8 +' k 3) (M (v 0 +' k 17)) ;;
  .store (v 8 +' k 4) (M (v 0 +' k 12)) ;; .store (v 8 +' k 5) (M (v 0 +' k 19)) ;;
  .store (v 8 +' k 6) (v 6) ;; .store (v 8 +' k 7) (v 7) ;;
  .store (v 8 +' k 8) (M (v 0 +' k 23)) ;; .store (v 8 +' k 9) (v 14) ;;
  .store (v 8 +' k 10) (v 1) ;; .store (v 8 +' k 11) (M (v 0 +' k 4)) ;;
  .store (v 8 +' k 12) (M (v 0 +' k 5)) ;; .store (v 8 +' k 13) (v 2) ;;
  .store (v 8 +' k 14) (v 5) ;; .store (v 8 +' k 15) (v 4) ;;
  .store (v 8 +' k 16) (v 6 +' v 3 *' v 3)

/-- **The donor table** (args `L_OFF, L_VAL, n², 2^w, DON`, cells `DON[0, n²)` already `−1`):
`DON[idx] :=` an in-range entry (`0 ≤ x < 2^w`) of the root `L` slice `idx`. -/
def sr2h2qDonBody : Stmt :=
  .for 5 (v 2)
    (.set 6 (M (v 0 +' v 5)) ;; .set 7 (M (v 0 +' v 5 +' k 1)) ;;
     .while (v 6 <' v 7)
       (.set 8 (M (v 1 +' v 6)) ;;
        .ite (v 8 <' k 0) .skip (.ite (v 8 <' v 3) (.store (v 4 +' v 5) (v 8)) .skip) ;;
        .set 6 (v 6 +' k 1)))

/-- Time of the donor table. -/
def sr2h2qDonT (n nL : ℕ) : ℕ := 60 * (n * n) + 40 * nL + 20

/-- **The planner procedure** (callees: fill `iF`, dense `iD`, modt `iMo`, core `iC`,
materializer `iM`). -/
def sr2h2qMain (iF iD iDo iMo iC iM : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 7)) ;; .set 4 (M (v 0 +' k 8)) ;; .set 5 (M (v 0 +' k 9) -' k 1) ;;
  .set 6 (M (v 0 +' k 25)) ;; .set 7 (v 6 +' v 3 *' v 3 +' v 3 *' v 3) ;;
  .set 8 (v 7 +' (v 5 +' k 1) *' v 4) ;; .set 9 (v 8 +' k 17) ;;
  .call iF [v 6, v 3 *' v 3 +' v 3 *' v 3, k 0 -' k 1] 10 ;;
  .call iD [M (v 0 +' k 13), M (v 0 +' k 14), M (v 0 +' k 15), v 3, v 6] 10 ;;
  .call iDo [M (v 0 +' k 16), M (v 0 +' k 17), v 3 *' v 3, v 4, v 6 +' v 3 *' v 3] 10 ;;
  .call iMo [v 7, v 5, v 4] 10 ;;
  .call iC [v 0, v 1, v 2, v 9] 10 ;;
  .set 11 (M (v 9 +' k 1)) ;; .set 12 (M (v 9 +' k 2)) ;; .set 13 (M (v 9 +' k 3)) ;;
  .set 14 (M (v 9 +' k 4)) ;; .set 15 (M (v 0 +' k 2)) ;;
  sr2h2qCB ;;
  sr2h2qLoop iM ;;
  .call iF [M (v 0 +' k 3), M (v 0 +' k 6) -' M (v 0 +' k 3), k 0] 10 ;;
  .store (M (v 0 +' k 6)) (v 11) ;;
  .set 0 (M (v 9))

/-- The planner code placed at `o`. -/
def sr2h2qCode (cCode mCode : ℕ → List Stmt) (cEntry mEntry o : ℕ) : List Stmt :=
  [sr2h2qMain (o + 1) (o + 2) (o + 3) (o + 4) (o + 5 + cEntry)
      (o + 5 + (cCode (o + 5)).length + mEntry), Light.fillBody, sr2h2qDenseBody, sr2h2qDonBody,
    sr2h2qModtBody] ++
    cCode (o + 5) ++ mCode (o + 5 + (cCode (o + 5)).length)

/-! ## 2. Need and time -/

/-- The planner need: tables, core, `AUX_END`, the children of the pieces (at the largest
parameters `[n, n², n, n, 2q]`). -/
def sr2h2qPlanNeed (coreNeed : List ℕ → Need) (aBnd : List ℕ → ℕ) (sC kC : ℕ) (ps : List ℕ) :
    Need :=
  let n := ps.getD 0 0
  let q := ps.getD 1 0
  let PC := polyBound sC kC [n, n * n, n, n, 2 * q]
  { word := 8 * q + n * n * n + 1 + (coreNeed ps).word + PC
    cells := 2 * (n * n) + q * q + 17 + (coreNeed ps).cells + aBnd ps + sr2h2qCbig n q + PC
    depth := 7 + (coreNeed ps).depth + PC }

/-- The planner's time. -/
def sr2h2qBodyT (E : Sr2PlanEnv) (CQ kQ : ℕ) (eQ : ℚ) : ℕ :=
  2 * sr2plBudget CQ kQ eQ E.x.n + 60 * (E.x.n * E.x.n * 2 ^ E.B) + 300 * (E.x.n * E.x.n) +
    60 * (E.x.n * E.x.n * E.x.q) +
    100 * E.x.n + (E.w + 1) * (40 * E.x.q + 60) + 1000

/-! ## 3. The sub-lemmas -/

set_option linter.unusedVariables false in
/-- **Stub (`ModSr2Hub2PlanQBud`)**: the planner need is polynomial. -/
def sr2h2q_planNeed_poly.stmt {coreNeed : List ℕ → Need} {aBnd : List ℕ → ℕ}
    (hc : PolyNeedN coreNeed) (ha : ∃ s k : ℕ, ∀ ps, aBnd ps ≤ polyBound s k ps) (sC kC : ℕ) (_ :
    PolyNeedN (sr2h2qPlanNeed coreNeed aBnd sC kC)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub (`ModSr2Hub2PlanQBud`)**: the planner's time is within the budget. -/
def sr2h2q_time_le.stmt {N0 : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E) (CQ kQ : ℕ) {eQ : ℚ} (heQ : 0 ≤ eQ) (_ :
    sr2h2qBodyT E CQ kQ eQ ≤ sr2plBudget (2 * CQ + 2 ^ 40) kQ (max eQ (27 / 10)) E.x.n) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub (`ModSr2Hub2PlanQBody`)**: the run of the planner body. -/
def sr2h2q_body_ends.stmt {rg : Sr2hpRootGeo} {M : ℕ} {need_IP : List ℕ → Need} {N0c : ℕ}
    {needC : List ℕ → Need} {Prog : Program} {iF iD iDo iMo iC iM : ℕ}
    (hF : Prog[iF]? = some Light.fillBody) (hD : Prog[iD]? = some sr2h2qDenseBody)
    (hDo : Prog[iDo]? = some sr2h2qDonBody) (hMo : Prog[iMo]? = some sr2h2qModtBody)
    {N0 CQ kQ : ℕ} {eQ : ℚ} {coreNeed : List ℕ → Need} {aBnd : List ℕ → ℕ} {sC kC : ℕ}
    (hneedC : ∀ ps, (needC ps).word ≤ polyBound sC kC ps ∧ (needC ps).cells ≤ polyBound sC kC ps ∧
      (needC ps).depth ≤ polyBound sC kC ps)
    {E : Sr2PlanEnv} (hOk : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 (sr2h2qPlanNeed coreNeed aBnd sC kC) E)
    {d nPools POOL_IN : ℕ} {p : ℕ → Fin nPools} {μ : ℕ → ℤ}
    (hpre : Sr2PlanCallPre E d nPools POOL_IN p μ) (hd : d ≤ E.dp)
    (hCore : ∀ (BASE : ℕ) (μ' : ℕ → ℤ), Sr2PlanCallPre E d nPools POOL_IN p μ' →
      E.PLAN_SCR ≤ BASE → (coreNeed [E.x.n, E.x.q, E.x.K]).Ok E.lim BASE (d + 2) →
      Meets E.lim Prog iC (d + 2)
        [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ)] μ'
        (sr2plBudget CQ kQ eQ E.x.n)
        (fun _ μc => Sr2h2qCoreOut rg M need_IP N0c (aBnd [E.x.n, E.x.q, E.x.K])
          (sr2plBudget CQ kQ eQ E.x.n) E d nPools POOL_IN BASE p μ' μc))
    (hMat : ∀ (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc) (μ' : ℕ → ℤ)
      (CB DENSE DON MODT SCR PT FREE DESC : ℕ) (a : Sr2h2rTabAd),
      (∀ μ'' : ℕ → ℤ, (∀ x, (x < FREE ∨ FREE + sr2h2qSz G pc a ≤ x) → μ'' x = μ' x) →
        Sr2h2rCtxAt E μ'' CB DENSE DON MODT SCR nPools POOL_IN ∧ Sr2h2rTabAt G pc μ'' PT a) →
      Sr2h2rInSp E CB DENSE DON SCR nPools G pc PT a E.lim →
      0 < (G.pcs pc).cols.length →
      FREE + sr2h2qSz G pc a ≤ SCR → SCR ≤ E.lim.space →
      DESC + srRootDebitFixedDescStride ≤ FREE → MODT + (E.w + 1) * 2 ^ E.w ≤ FREE →
      DESC + srRootDebitFixedDescStride ≤ MODT →
      Meets E.lim Prog iM (d + 2) [(CB : ℤ), (PT : ℤ), (FREE : ℤ), (DESC : ℤ)] μ'
        (sr2h2qT G pc a) (sr2h2qMatPost p G (fun _ => a) POOL_IN MODT SCR pc FREE DESC μ')) (_ :
    Ends E.lim Prog (d + 1) (sr2h2qMain iF iD iDo iMo iC iM)
      ⟨frame [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ)], μ⟩ (sr2h2qBodyT E CQ kQ eQ)
      (fun σ' => Sr2h2qPlanPost rg (fun S orig => S.OK2 orig) M need_IP N0c needC E d nPools
        POOL_IN p μ (σ'.loc 0) σ'.mem)) :
    Prop := True

/-! ## 4. The planner library -/

/-- `Sr2PlanEnv.Ok` is monotone in `N0`. -/
theorem sr2h2q_ok_N0 {N0 N0' kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (h : Sr2PlanEnv.Ok N0' kT planNeed E) (hN : N0 ≤ N0') : Sr2PlanEnv.Ok N0 kT planNeed E :=
  { h with hN0 := le_trans hN h.hN0 }


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign planner: the time budget (`ModSr2Hub2PlanQTime`)

Prefix `sr2h2qt`. `sr2h2q_time_le_done : type_of% @sr2h2q_time_le`.

With `L = log₂ n` and `D = ⌊2.7·L⌋`: `n ≤ 2^(L+1)`, `2^B ≤ 16K ≤ 2^(⌊0.6807 L⌋ + 4)`,
`q ≤ 2^(⌊0.3193 L⌋ + 4)`, so every non-core term of `sr2h2qBodyT` is at most `c·2^D` with
`Σ c ≤ 35680 < 2^40`, and `2^D ≤ srExpSizeExact n (max eQ 2.7)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qt_pow_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) h

theorem sr2h2qt_exp (L : ℕ) : srDyadicExpExact L (27 / 10) = L * 27 / 10 :=
  srDyadicExpExact_of_num_den L (by norm_num [Rat.num_div_eq_of_coprime])
    (by norm_num [Rat.den_div_eq_of_coprime])

theorem sr2h2qt_pow2 (a b : ℕ) : 2 ^ a * 2 ^ b = 2 ^ (a + b) := (pow_add 2 a b).symm

/-- Exponent arithmetic (`L = log₂ n`). -/
theorem sr2h2qt_terms {n q w B K L : ℕ} (hL : Nat.log2 n = L) (hq : q = 2 ^ w)
    (hqhi : q ≤ 16 * 2 ^ (L * 799647887 / 2500000000)) (hK1 : 1 ≤ K)
    (hK : K ≤ 2 ^ (L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (hB : B = Nat.log2 (8 * K) + 1) :
    n * n * 2 ^ B ≤ 64 * 2 ^ (L * 27 / 10) ∧ n * n ≤ 4 * 2 ^ (L * 27 / 10) ∧
      n * n * q ≤ 64 * 2 ^ (L * 27 / 10) ∧ n ≤ 2 * 2 ^ (L * 27 / 10) ∧
      (w + 1) * (40 * q + 60) ≤ 25600 * 2 ^ (L * 27 / 10) := by
  generalize hD : L * 27 / 10 = D
  generalize hkx : L * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = kx at hK
  generalize hqx : L * 799647887 / 2500000000 = qx at hqhi
  have hkD : 2 * L + kx ≤ D := by omega
  have hqD : 2 * L + qx ≤ D := by omega
  have hqqD : 2 * qx ≤ D := by omega
  have hn : n ≤ 2 ^ (L + 1) := by rw [← hL]; exact Nat.lt_log2_self.le
  have hnn : n * n ≤ 2 ^ (2 * L + 2) := by
    calc n * n ≤ 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_le_mul hn hn
      _ = 2 ^ (2 * L + 2) := by rw [sr2h2qt_pow2]; congr 1; omega
  have h8K : 2 ^ Nat.log2 (8 * K) ≤ 8 * K := Nat.log2_self_le (by omega)
  have h2B : 2 ^ B ≤ 2 ^ (kx + 4) := by
    rw [hB, pow_succ, pow_add]
    have : 8 * K ≤ 8 * 2 ^ kx := by omega
    calc 2 ^ Nat.log2 (8 * K) * 2 ≤ 8 * 2 ^ kx * 2 := Nat.mul_le_mul_right _ (h8K.trans this)
      _ = 2 ^ kx * 2 ^ 4 := by norm_num; ring
  have hqq : q ≤ 2 ^ (qx + 4) := by
    calc q ≤ 16 * 2 ^ qx := hqhi
      _ = 2 ^ (qx + 4) := by rw [pow_add]; norm_num; ring
  have hw : w ≤ qx + 4 := (Nat.pow_le_pow_iff_right (by norm_num)).mp (hq ▸ hqq)
  have hwq : w + 1 ≤ q := by rw [hq]; exact Nat.lt_two_pow_self
  have hq1 : 1 ≤ q := by rw [hq]; exact Nat.one_le_two_pow
  have e6 : 2 ^ (D + 6) = 64 * 2 ^ D := by rw [pow_add]; norm_num; ring
  have e2 : 2 ^ (D + 2) = 4 * 2 ^ D := by rw [pow_add]; norm_num; ring
  have e1 : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_add]; norm_num; ring
  have e8 : 2 ^ (D + 8) = 256 * 2 ^ D := by rw [pow_add]; norm_num; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc n * n * 2 ^ B ≤ 2 ^ (2 * L + 2) * 2 ^ (kx + 4) := Nat.mul_le_mul hnn h2B
      _ = 2 ^ (2 * L + kx + 6) := by rw [sr2h2qt_pow2]; congr 1; omega
      _ ≤ 2 ^ (D + 6) := sr2h2qt_pow_le (by omega)
      _ = 64 * 2 ^ D := e6
  · calc n * n ≤ 2 ^ (2 * L + 2) := hnn
      _ ≤ 2 ^ (D + 2) := sr2h2qt_pow_le (by omega)
      _ = 4 * 2 ^ D := e2
  · calc n * n * q ≤ 2 ^ (2 * L + 2) * 2 ^ (qx + 4) := Nat.mul_le_mul hnn hqq
      _ = 2 ^ (2 * L + qx + 6) := by rw [sr2h2qt_pow2]; congr 1; omega
      _ ≤ 2 ^ (D + 6) := sr2h2qt_pow_le (by omega)
      _ = 64 * 2 ^ D := e6
  · calc n ≤ 2 ^ (L + 1) := hn
      _ ≤ 2 ^ (D + 1) := sr2h2qt_pow_le (by omega)
      _ = 2 * 2 ^ D := e1
  · calc (w + 1) * (40 * q + 60) ≤ q * (100 * q) := Nat.mul_le_mul hwq (by omega)
      _ = 100 * (q * q) := by ring
      _ ≤ 100 * (2 ^ (qx + 4) * 2 ^ (qx + 4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hqq hqq)
      _ = 100 * 2 ^ (2 * qx + 8) := by rw [sr2h2qt_pow2]; congr 2; omega
      _ ≤ 100 * 2 ^ (D + 8) := Nat.mul_le_mul_left _ (sr2h2qt_pow_le (by omega))
      _ = 25600 * 2 ^ D := by rw [e8]; ring

/-- The arithmetic of `sr2h2q_time_le` (`P = (log₂ n + 1)^kQ`, `Xe`/`X`: the exact sizes at `eQ`
and at `max eQ 2.7`). -/
theorem sr2h2qt_arith {n q w B K CQ P Xe X : ℕ} (hXe : Xe ≤ X)
    (hY : 2 ^ (Nat.log2 n * 27 / 10) ≤ X) (hP : 1 ≤ P) (hq : q = 2 ^ w)
    (hqhi : q ≤ 16 * 2 ^ (Nat.log2 n * 799647887 / 2500000000)) (hK1 : 1 ≤ K)
    (hK : K ≤ 2 ^ (Nat.log2 n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (hB : B = Nat.log2 (8 * K) + 1) :
    2 * (CQ * P * Xe) + 60 * (n * n * 2 ^ B) + 300 * (n * n) + 60 * (n * n * q) + 100 * n +
      (w + 1) * (40 * q + 60) + 1000 ≤ (2 * CQ + 2 ^ 40) * P * X := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sr2h2qt_terms rfl hq hqhi hK1 hK hB
  have hY1 : 1 ≤ 2 ^ (Nat.log2 n * 27 / 10) := Nat.one_le_two_pow
  have hYX : 2 ^ (Nat.log2 n * 27 / 10) ≤ P * X := le_trans hY (Nat.le_mul_of_pos_left _ hP)
  have hXe' : CQ * P * Xe ≤ CQ * P * X := Nat.mul_le_mul_left _ hXe
  have hR : (2 * CQ + 2 ^ 40) * P * X = 2 * (CQ * P * X) + 1099511627776 * (P * X) := by ring
  rw [hR]
  generalize 2 ^ (Nat.log2 n * 27 / 10) = Y at *
  generalize P * X = PX at *
  generalize CQ * P * X = A at *
  generalize CQ * P * Xe = A' at *
  generalize n * n * 2 ^ B = t1 at *
  generalize n * n * q = t3 at *
  generalize n * n = t2 at *
  generalize (w + 1) * (40 * q + 60) = t5 at *
  omega

/-- **The planner's time is within the budget.** -/
theorem sr2h2q_time_le_done : stub_pi% @sr2h2q_time_le.stmt := by
  intro N0 planNeed E hOk CQ kQ eQ heQ
  unfold sr2h2qBodyT sr2plBudget
  refine sr2h2qt_arith (srExpSizeExact_mono _ heQ (le_max_left _ _)) ?_
    (Nat.one_le_pow _ _ (by omega)) hOk.hq ?_ hOk.hK1 hOk.hKthr hOk.hB
  · have := srExpSizeExact_mono E.x.n (by norm_num : (0 : ℚ) ≤ 27 / 10) (le_max_right eQ _)
    unfold srExpSizeExact at this
    rwa [sr2h2qt_exp] at this
  · have := hOk.hwinHi
    unfold srQWinLo2 srQWinExp2 at this
    exact this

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
# Hub planner core: the core's post from the stage posts (`ModSr2Hub2PlanQCoreOut`)

Prefix `sr2h2qc`. `sr2h2qc_out`: the context after stage F, stage G's post and the math facts
give `Sr2h2qCoreOut`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qc_out {M : ℕ} {need_IP : List ℕ → Need} {N0c aB Tpc : ℕ} {E : Sr2PlanEnv}
    {d nPools POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μF μc : ℕ → ℤ}
    {TF RA RB RC RD RE RF RG : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}
    {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)}
    {Tb : Sr2h2qcTabD ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ)}
    (hF : Sr2h2qcCtxF M E p BASE μ0 μF TF RA RB RC RD RE RF A φ Fr ξ Tb)
    (hk : ∀ a < RF, ¬ (E.ctx.BDESC_BASE ≤ a ∧ a < E.ctx.RDESC_BASE) →
      ¬ (BASE ≤ a ∧ a < BASE + 5) → μc a = μF a)
    (hBins : Sr2h2qcBinsOut need_IP E d ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ) Tb
      POOL_IN BASE RG μc)
    (hRG : RG ≤ BASE + aB) (hTF : TF ≤ Tpc) (hRD : E.ctx.RDESC_BASE ≤ BASE)
    (hmath : ∀ Ad : Sr2hp2Addr E ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ),
      ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ).base.nOuter ≤ E.x.n * E.x.n ∧
      ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ).nPc ≤ E.x.n * E.x.n ∧
      (∀ k, Sr2h2qPcOK N0c ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ) k) ∧
      Sr2h2qWords (sr2hp2Layout p ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ) Ad)) :
    Sr2h2qCoreOut sr2hrdD.rg M need_IP N0c aB Tpc E d nPools POOL_IN BASE p μ0 μc := by
  obtain ⟨hE, hEF, hT⟩ := hF
  obtain ⟨hB5, hAB, hBC, hCD, hDE⟩ := sr2h2qc_ctxE_le hE
  have hbase : ∀ a < BASE, μF a = μ0 a := hE.1.1.1.1.1
  have hAok : A.OK p := hE.1.1.1.1.2.1
  have hOK := hE.1.1.2.2.1 ξ
  have hph := hE.2.2.1
  obtain ⟨h0, h1, h2, h3, hPTS, hPF, hPT, hstab, hin, hsz, hPE, hTsum⟩ := hT
  obtain ⟨Ab, hPI, b0, b1, b2, b3, b4, hPA, hAR, hInMem, hdesc, hRQ, hOk⟩ := hBins
  obtain ⟨m1, m2, m3, -⟩ := hmath ⟨Ab, fun _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
  have m4 := fun Ad => (hmath Ad).2.2.2
  have hkF : ∀ a, BASE + 5 ≤ a → a < RF → μc a = μF a := fun a h1 h2 =>
    hk a h2 (fun h => by omega) (fun h => by omega)
  refine ⟨A.sel M φ { Fr with ξ := ξ }, A.orig, Ab, Tb.FREE0, Tb.PEND, Tb.PTS, Tb.PT, Tb.ta,
    ⟨hOK, hph⟩, hAok.horig, hPI, b0, b1, b2, b3, b4, by omega, hPF, fun k => ?_, hsz,
    hPA, by omega, fun a ha hbd => ?_, fun μ' hag => ⟨hInMem μ' hag, ?_⟩,
    fun k => sr2h2qc_tabIn_mono (hin k) (by omega), hdesc, hRQ, hOk, m1, m2, m3, m4,
    le_trans hTsum hTF⟩
  · rw [hkF _ (by omega) (lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) (hPF.trans (by omega)))]
    exact hPT k
  · rw [hk a (by omega) hbd (fun h => by omega)]
    exact hbase a ha
  · refine hstab μ' fun a h1 h2 => ?_
    rw [hag.2.2.1 a (by omega) h2]
    exact hkF a (by omega) (by omega)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage D1: point-data placeholder (`ModSr2Hub2PlanQCoreDEdPtStub`)
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
def sr2h2qdpt_hyp.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ X : Sr2lakptExt, Sr2h2qdPtsHyp M X) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

import Submission.M128
import Submission.M142
import Submission.M149
import Submission.M151
import Submission.M4
import Submission.M87
import Submission.M89
import Submission.M90
import Submission.M92
import Submission.M93
import Submission.M94
import Submission.M95
import Submission.M97
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierL2_Build_BKVecRawFillLeafDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf: the packaged procedure `frontierL2WBV_fillLeaf_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def lfLeafLib (_ : ℕ) : Program := [lfLeafBody]

theorem lf_span_nat {live : Set ℤ} {a : ℕ} {n : ℤ} (h : oracleLightDenseSpan live (a : ℤ) n)
    (z : ℕ) (h1 : a ≤ z) (h2 : (z : ℤ) < a+n) : (z : ℤ) ∈ live := by
  have := h ((z : ℤ)-a) (by omega) (by omega)
  simpa using this

theorem lf_poly_ge (pars : List ℕ) : 2^28 ≤ polyBound 28 11 pars := by
  unfold polyBound
  have : 0 < ((pars.map (· + 1)).prod) :=
    List.prod_pos (fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; omega)
  have h1 : 1 ≤ ((pars.map (· + 1)).prod)^11 := Nat.one_le_pow _ _ this
  nlinarith

theorem lf_big (x : OracleInst) (hp : 0 < x.p) :
    4^(mid x hp+outer x hp+1) ≤ polyBound 28 11 (foldedScratchOracleTask.pars x) := by
  have h := l2wbvf_pow_W_le x hp _ rfl
  unfold polyBound at h ⊢
  rw [pow_succ]
  generalize ((foldedScratchOracleTask.pars x).map (· + 1)).prod ^ 11 = Q at h ⊢
  have : 2^28 = 2^24*16 := by norm_num
  rw [this]
  nlinarith

theorem lf_time (W M k nR pairC : ℕ) (hM : M ≤ W) (hk : k ≤ W) (hn : nR ≤ pairC) :
    lfT1 W nR+lfT2 W M k ≤ (300*pairC+2000)*(W+1) := by
  unfold lfT1 lfT2
  have : nR*(100*W+208) ≤ pairC*(100*W+208) := Nat.mul_le_mul_right _ hn
  nlinarith

theorem frontierL2WBV_fillLeaf_done : type_of% @frontierL2WBV_fillLeaf := by
  intro ps
  refine ⟨{ lib := lfLeafLib, entry := 0, C := 300*ps.pairC+2000, depth := 0,
            word := fun pars => polyBound 28 11 pars, word_poly := ⟨28, 11, fun _ => le_rfl⟩, spec := ?_ }⟩
  intro base P hInst lim d x _ hp source plan gh mem live band sc top bt fb gt fg pr fp st w run i j
    mL mR c hLaid hSorted hBand hGate hPrep hState hi hj htop hfb hfg hfp hst hdep hsw hw
  have hb0 : P[base+0]? = some lfLeafBody := by
    rw [hInst 0 (by simp [lfLeafLib])]; simp [lfLeafLib]
  refine IMeets.of_body hb0 ?_
  obtain ⟨hlen, hval, hscB, hscL⟩ := hSorted
  obtain ⟨hbs, hbt0, hbL, hbb, hbtab⟩ := hBand
  obtain ⟨hgs, hgt0, hgL, hgb, hgtab⟩ := hGate
  obtain ⟨p2, pn, po, sv, rg, nR, hseg, hprL, hpr1, hpr2, hpr3, hpr4, hpr5, hp2L, hpnL, hpoL, hsvL,
    hrgL, hP2, hpnT, hpoT, hpnB, hsvT, hreg, hrow⟩ := hPrep
  obtain ⟨hstL, hdig, hNa, hOa, hbits, hstB⟩ := hState
  have hnR : nR ≤ ps.pairC := by
    have := hLaid.1.2.2.1.2.2.2.2.2.1
    rw [hrow.1] at this
    simpa using this
  have hbigW := lf_big x hp
  have hge := lf_poly_ge (foldedScratchOracleTask.pars x)
  have hgeZ : (((2^28 : ℕ)) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hge) hw
  have hbigZ : (((4^(mid x hp+outer x hp+1) : ℕ)) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hbigW) hw
  have hspS : p2+(mid x hp+outer x hp+1) ≤ fp := by omega
  have hsp : ∀ {a n : ℕ}, oracleLightDenseSpan live (a : ℤ) (n : ℤ) →
      ∀ z : ℕ, a ≤ z → z < a+n → (z : ℤ) ∈ live := fun h z h1 h2 => lf_span_nat h z h1 (by omega)
  have e44 : 2^(outer x hp)*2^(outer x hp)*(2^(mid x hp)*2^(mid x hp)) = 4^(outer x hp)*4^(mid x hp) := by
    rw [← lf_pow4, ← lf_pow4]
  have hpair := (hseg 0 (by simp))
  have hpair1 := (hseg 1 (by simp))
  have hpair3 := (hseg 3 (by simp))
  have hpair4 := (hseg 4 (by simp))
  have hpair5 := (hseg 5 (by simp))
  simp at hpair hpair1 hpair3 hpair4 hpair5
  have hF : LfFacts lim mem live (mid x hp) (outer x hp) (mid x hp+outer x hp) sc (pcB x hp) bt gt pr st
      p2 sv rg nR := by
    refine ⟨rfl, hsw, ?hw64, ?hbig, ⟨pn, ?hpn, hpair, hpair1, hpair3, hpair4, hpair5⟩,
      ?hlpr, ?hspr, ?hP2, ?hlP2, ?hsP2, ?hlSt, ?hsSt, ?hNa, ?hbits, ?hsvb, ?hlSv, ?hsSv, ?hlR, ?hsR, ?hlS, ?hsS, ?hBlt, ?hmono, ?hGl, ?hGs, ?hGb, ?hBl, ?hBs, ?hBb⟩
    case hw64 => norm_num at hgeZ; linarith
    case hbig => exact hbigZ
    case hpn => 
      have : (pn : ℤ) ≤ lim.space := by exact_mod_cast (by omega : pn ≤ lim.space)
      linarith
    case hlpr => exact fun z h1 h2 => hsp hprL z h1 (by omega)
    case hspr => omega
    case hP2 => exact hpnT
    case hlP2 => exact fun z h1 h2 => hsp hpnL z h1 (by push_cast; omega)
    case hsP2 => omega
    case hlSt => exact fun z h1 h2 => hsp hstL z h1 (by unfold l2wbvStateSize; omega)
    case hsSt => unfold l2wbvStateSize at hst; omega
    case hNa => exact hNa
    case hbits => exact hbits
    case hsvb =>
      intro q hq
      have a1 := (hreg ⟨q, hq⟩).1
      have a2 := (hreg ⟨q, hq⟩).2
      have b1 := ZMod.val_lt (plan.shiftsL.getD i 0 ⟨q, hq⟩)
      have b2 := ZMod.val_lt (plan.shiftsR.getD j 0 ⟨q, hq⟩)
      simp only at a1 a2
      constructor
      · rw [a1]; omega
      · rw [a2]; omega
    case hlSv => exact fun z h1 h2 => hsp hrgL z h1 (by push_cast; omega)
    case hsSv => omega
    case hlR => exact fun z h1 h2 => hsp hP2 z h1 (by push_cast; exact_mod_cast h2)
    case hsR => omega
    case hlS => exact fun j hj => hsp hscL (sc+j) (by omega) (by omega)
    case hsS => omega
    case hBlt =>
      have := lf_pcB_le x hp
      calc pcB x hp ≤ 2^(mid x hp+outer x hp) := this
        _ < 2^(mid x hp+outer x hp+1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    case hmono => exact lf_sorted_mono x hp mem sc hlen hval
    case hGl => exact fun c hc => hsp hgL (gt+1+c) (by omega) (by push_cast; exact_mod_cast (by omega : gt+1+c < gt+(1+pcB x hp*2^mid x hp)))
    case hGs => omega
    case hGb => exact hgb
    case hBl => 
      intro c hc
      rw [e44] at hc
      exact hsp hbL (bt+1+c) (by omega) (by unfold l2wbvBandSize; push_cast; exact_mod_cast (by omega))
    case hBs => rw [e44]; unfold l2wbvBandSize at hbs; omega
    case hBb => 
      intro c hc
      rw [e44] at hc
      exact hbb c hc
  have R := lfRun (P := P) (d := d) (σ := ⟨frame [(gh.lay : ℤ), (mid x hp : ℤ), (outer x hp : ℤ), (sc : ℤ),
    (pcB x hp : ℤ), (bt : ℤ), (gt : ℤ), w, (run : ℤ), (i : ℤ), (j : ℤ), (pr : ℤ), (st : ℤ)], mem⟩)
    (r := live) (w := w) (run := run) hF (by simp [frame]) (by simp [frame]) (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
    (by simp [frame]) (by simp [frame])
  refine R.mono ?_ ?_
  · exact lf_time _ _ _ _ _ (by omega) (by omega) hnR
  rintro σ' r' ⟨hm, hr, hb, hacc, hrej⟩
  refine ⟨hm, hr, hb, ?_⟩
  intro blockL blockR hmL hmR
  have hb' := hstB blockL blockR hmL hmR
  dsimp only at hb'
  obtain ⟨hNO, hGO, hXi⟩ := hb'
  simp only [decide_eq_true_eq] at hNO hGO hXi
  have e3 : (if decide (w = 1) = true then j else i) = (if w = 1 then j else i) := by simp
  have hrows := hrow.2
  refine lf_leaf_math x hp plan band w (decide (w = 1)) rfl run i j _ _ mem st sc gt bt rg nR sv
    (fun t => (hNO t).1) (fun t => (hNO t).2) (fun q => (hGO q).1) (fun q => (hGO q).2)
    (fun q => by simpa [add_assoc, two_mul] using hXi q)
    (fun q => (hreg q).1.trans (by simp)) (fun q => (hreg q).2.trans (by simp)) hrow.1
    (fun r hr t => (hrows r hr).1 t) (fun r hr => (hrows r hr).2.1) (fun r hr => (hrows r hr).2.2)
    hlen hval ?_ hbtab _ ?_ ?_
  · intro Q hQ ρ hρ hρQ h
    rw [e3]; exact hgtab Q hQ ρ hρ hρQ h
  · exact hacc
  · exact hrej

#print axioms frontierL2WBV_fillLeaf_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillStepDig` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # F4 math: digits of `c+1`, and the state depends on the digits only -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wf4_dig_succ (c p : ℕ) :
    l2wbvDig (c+1) p = if p < l2wbvCarry c then 0 else if p = l2wbvCarry c then l2wbvDig c p+1
      else l2wbvDig c p := by
  induction p generalizing c with
  | zero =>
    rw [l2wbvCarry_eq]
    unfold l2wbvDig
    by_cases h : c%12 = 11
    · simp [h]; omega
    · simp [h]; omega
  | succ p ih =>
    rw [l2wbvCarry_eq]
    unfold l2wbvDig at ih ⊢
    by_cases h : c%12 = 11
    · have e1 : (c+1)/12 = c/12+1 := by omega
      have := ih (c/12)
      simp only [h, ite_true]
      have e2 : (c+1)/12^(p+1) = (c/12+1)/12^p := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, e1]
      have e3 : c/12^(p+1) = (c/12)/12^p := by rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [e2, e3]
      rw [this]
      by_cases hp : p < l2wbvCarry (c/12)
      · simp [hp] <;> omega
      · by_cases hp2 : p = l2wbvCarry (c/12)
        · simp [hp2]
        · simp [hp, hp2] <;> omega
    · have e1 : (c+1)/12 = c/12 := by omega
      have e2 : (c+1)/12^(p+1) = (c/12)/12^p := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, e1]
      have e3 : c/12^(p+1) = (c/12)/12^p := by rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [e2, e3]; simp only [h, ite_false, Nat.not_lt_zero, Nat.succ_ne_zero]

theorem l2wf4_dig_lt (c p : ℕ) : l2wbvDig c p < 12 := by unfold l2wbvDig; omega

theorem l2wf4_carry_dig (c : ℕ) : ∀ p < l2wbvCarry c, l2wbvDig c p = 11 := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro p hp
    rw [l2wbvCarry_eq] at hp
    by_cases h : c%12 = 11
    · simp only [h, ite_true] at hp
      cases p with
      | zero => unfold l2wbvDig; simpa using h
      | succ p =>
        have := ih (c/12) (by omega) p (by omega)
        unfold l2wbvDig at this ⊢
        rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact this
    · simp [h] at hp

theorem l2wf4_carry_ne (c : ℕ) : l2wbvDig c (l2wbvCarry c) ≠ 11 := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rw [l2wbvCarry_eq]
    by_cases h : c%12 = 11
    · simp only [h, ite_true]
      have := ih (c/12) (by omega)
      unfold l2wbvDig at this ⊢
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact this
    · simp only [h]; unfold l2wbvDig; simpa using h

theorem l2wf4_carry_lt (W c : ℕ) (h : c+1 < 12^W) : l2wbvCarry c < W := by
  by_contra hc
  push Not at hc
  have h1 := l2wbvDig_sum c W
  have h2 : ∀ i ∈ Finset.range W, l2wbvDig c i = 11 := fun i hi =>
    l2wf4_carry_dig c i (by have := Finset.mem_range.mp hi; omega)
  have h3 : ∑ i ∈ Finset.range W, l2wbvDig c i*12^i = ∑ i ∈ Finset.range W, 11*12^i :=
    Finset.sum_congr rfl fun i hi => by rw [h2 i hi]
  have h4 : ∀ n, ∑ i ∈ Finset.range n, 11*12^i + 1 = 12^n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have h5 := h4 W
  rw [h3] at h1
  have h6 : c % 12^W ≤ c := Nat.mod_le _ _
  have : c % 12^W = c := by
    have : c < 12^W := by omega
    exact Nat.mod_eq_of_lt this
  omega

/-- The state depends on the digits below `W` only. -/
theorem l2wf4_state_congr {x : OracleInst} {hp : 0 < x.p} {side : Bool} {mL mR c c' : ℕ}
    {mem : ℕ → ℤ} {live : Set ℤ} {st : ℕ}
    (hd : ∀ p < mid x hp+outer x hp, l2wbvDig c p = l2wbvDig c' p)
    (h : L2WBVFillStateAt x hp side mL mR c mem live st) :
    L2WBVFillStateAt x hp side mL mR c' mem live st := by
  have hL : ∀ b : WalshBandBlock (mid x hp) (outer x hp), ∀ t,
      l2wbvLetN c b t = l2wbvLetN c' b t ∧ l2wbvLetO c b t = l2wbvLetO c' b t := by
    intro b t
    have hlt := (finSumFinEquiv (m := mid x hp) (n := outer x hp)
      ((binaryLocatorIndex (mid x hp) (outer x hp) b).symm t)).isLt
    have := hd _ hlt
    constructor <;> apply Fin.ext <;> simp [l2wbvLetN, l2wbvLetO, l2wbvRawOf, this]
  obtain ⟨hsp,hdg,hn,ho,hb,hex⟩ := h
  refine ⟨hsp, fun p hp' => by rw [← hd p hp']; exact hdg p hp', hn, ho, hb, fun bL bR h1 h2 => ?_⟩
  obtain ⟨e1,e2,e3⟩ := hex bL bR h1 h2
  have k1 : ∀ t, (l2wbvLetN c (if side then bR else bL) t) = l2wbvLetN c' (if side then bR else bL) t :=
    fun t => (hL _ t).1
  have k2 : ∀ t, (l2wbvLetO c (if side then bL else bR) t) = l2wbvLetO c' (if side then bL else bR) t :=
    fun t => (hL _ t).2
  have kN : l2wbvLetN c (if side then bR else bL) = l2wbvLetN c' (if side then bR else bL) :=
    funext k1
  have kO : l2wbvLetO c (if side then bL else bR) = l2wbvLetO c' (if side then bL else bR) :=
    funext k2
  simp only [kN, kO] at e1 e2 e3
  exact ⟨e1, e2, e3⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillStepBit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # F4 math: toggling one letter xors a column of `Γ` into the address vector -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Matrix

noncomputable section

/-- Xor of `u` with `f·g` on `0/1` integers. -/
def l2wf4Xor (u g f : ℤ) : ℤ := u+f*g-2*u*(f*g)

theorem l2wf4_zmod_val (a b : ZMod 2) : ((a+b).val : ℤ) = a.val+b.val-2*a.val*b.val := by
  fin_cases a <;> fin_cases b <;> decide

theorem l2wf4_bit_val {d : ℕ} (v : Fin d → ZMod 2) (q : Fin d) :
    l2wbvBit ((walshVectorEquiv d).symm v q) = ((v q).val : ℤ) := by
  have h : (walshVectorEquiv d).symm v q = decide (v q = 1) := rfl
  rw [h]
  unfold l2wbvBit
  generalize v q = z
  fin_cases z <;> decide

theorem l2wf4_mul_val (a b : ZMod 2) : ((a*b).val : ℤ) = a.val*b.val := by
  fin_cases a <;> fin_cases b <;> decide

theorem l2wf4_bit_toggle {M k d l : ℕ} (Γ : Matrix (Fin d) (Fin (M+k)) (ZMod 2))
    (N N' : Fin (M+k) → Fin l) (a : Fin l) (t : Fin (M+k)) (hN : ∀ t', t' ≠ t → N' t' = N t')
    (q : Fin d) :
    l2wbvBit (walshRawAddress Γ N' a q) = l2wf4Xor (l2wbvBit (walshRawAddress Γ N a q))
      ((Γ q t).val : ℤ) (if decide (N t = a) = decide (N' t = a) then 0 else 1) := by
  unfold walshRawAddress
  rw [l2wf4_bit_val, l2wf4_bit_val]
  set ind : Fin (M+k) → ZMod 2 := fun i => walshBitEquiv (decide (N i = a)) with hind
  set ind' : Fin (M+k) → ZMod 2 := fun i => walshBitEquiv (decide (N' i = a)) with hind'
  have e : ind' = ind + Pi.single t (ind' t - ind t) := by
    funext i
    by_cases hi : i = t
    · subst hi; simp
    · simp [Pi.single_apply, hi, hind, hind', hN i hi]
  have key : (Γ *ᵥ ind') q = (Γ *ᵥ ind) q + Γ q t * (ind' t - ind t) := by
    conv_lhs => rw [e]
    rw [Matrix.mulVec_add]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [key, l2wf4_zmod_val, l2wf4_mul_val]
  unfold l2wf4Xor
  have hf : ((ind' t - ind t).val : ℤ) = if decide (N t = a) = decide (N' t = a) then 0 else 1 := by
    simp only [hind, hind', walshBitEquiv, Equiv.coe_fn_mk]
    by_cases h1 : N t = a <;> by_cases h2 : N' t = a <;> simp [h1, h2] <;> decide
  rw [hf]
  ring

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillStepMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # F4 math: the state after one digit step -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Matrix

noncomputable section

/-- The digit after the step. -/
def l2wf4Nd (d : ℕ) : ℕ := if d = 11 then 0 else d+1

theorem l2wf4_Nd_lt {d : ℕ} (h : d < 12) : l2wf4Nd d < 12 := by unfold l2wf4Nd; split_ifs <;> omega

/-- Letters of the new index agree with the old ones except at the block's image of `p`. -/
theorem l2wf4_letters {M k c c' p dn : ℕ} (b : WalshBandBlock M k) (hpW : p < M+k)
    (hdig : ∀ p' < M+k, l2wbvDig c' p' = if p' = p then dn else l2wbvDig c p') (hdn : dn < 12) :
    (∀ t, t ≠ binaryLocatorIndex M k b (finSumFinEquiv.symm ⟨p,hpW⟩) →
      l2wbvLetN c' b t = l2wbvLetN c b t ∧ l2wbvLetO c' b t = l2wbvLetO c b t) ∧
    (l2wbvLetN c' b (binaryLocatorIndex M k b (finSumFinEquiv.symm ⟨p,hpW⟩))).val = dn/3 ∧
    (l2wbvLetO c' b (binaryLocatorIndex M k b (finSumFinEquiv.symm ⟨p,hpW⟩))).val = dn%3 ∧
    (l2wbvLetN c b (binaryLocatorIndex M k b (finSumFinEquiv.symm ⟨p,hpW⟩))).val = l2wbvDig c p/3 ∧
    (l2wbvLetO c b (binaryLocatorIndex M k b (finSumFinEquiv.symm ⟨p,hpW⟩))).val = l2wbvDig c p%3 := by
  refine ⟨fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · have hne : (finSumFinEquiv ((binaryLocatorIndex M k b).symm t)).val ≠ p := by
      intro h
      apply ht
      have : (binaryLocatorIndex M k b).symm t = finSumFinEquiv.symm ⟨p,hpW⟩ := by
        apply finSumFinEquiv.injective; simp; exact Fin.ext h
      rw [← this]; simp
    have hlt := (finSumFinEquiv ((binaryLocatorIndex M k b).symm t)).isLt
    have := hdig _ hlt
    rw [if_neg hne] at this
    constructor <;> apply Fin.ext <;> simp [l2wbvLetN, l2wbvLetO, l2wbvRawOf, this]
  · have := hdig p hpW
    simp [l2wbvLetN, l2wbvRawOf, this]
  · have := hdig p hpW
    simp [l2wbvLetO, l2wbvRawOf, this]
  · simp [l2wbvLetN, l2wbvRawOf]
  · simp [l2wbvLetO, l2wbvRawOf]

theorem l2wf4_xor01 {u g f : ℤ} (hu : u = 0 ∨ u = 1) (hg : g = 0 ∨ g = 1) (hf : f = 0 ∨ f = 1) :
    l2wf4Xor u g f = 0 ∨ l2wf4Xor u g f = 1 := by
  unfold l2wf4Xor; rcases hu with rfl|rfl <;> rcases hg with rfl|rfl <;> rcases hf with rfl|rfl <;> simp

theorem l2wf4_zmod01 (z : ZMod 2) : (z.val : ℤ) = 0 ∨ (z.val : ℤ) = 1 := by
  fin_cases z <;> decide

theorem l2wf4_fN (d dn : ℕ) (hd : d < 12) (h : dn = if d = 11 then 0 else d+1) :
    (if d = 8 ∨ d = 11 then (1:ℤ) else 0) = if decide (d/3 = 3) = decide (dn/3 = 3) then 0 else 1 := by
  subst h; interval_cases d <;> decide

theorem l2wf4_fO2 (d dn : ℕ) (hd : d < 12) (h : dn = if d = 11 then 0 else d+1) :
    (if d%3 ≠ 0 then (1:ℤ) else 0) = if decide (d%3 = 2) = decide (dn%3 = 2) then 0 else 1 := by
  subst h; interval_cases d <;> decide

theorem l2wf4_fO1 (d dn : ℕ) (hd : d < 12) (h : dn = if d = 11 then 0 else d+1) :
    (if d%3 ≠ 2 then (1:ℤ) else 0) = if decide (d%3 = 1) = decide (dn%3 = 1) then 0 else 1 := by
  subst h; interval_cases d <;> decide

/-- The state after one digit step. -/
theorem l2wf4_step_state {x : OracleInst} {hp : 0 < x.p} {side : Bool} {mL mR c c' : ℕ}
    {mem mem' : ℕ → ℤ} {live : Set ℤ} {st g1 g2 top pn po p T S : ℕ}
    (hG1 : L2WGamma1At x hp mem live g1 top) (hG2 : L2WGammaAt x hp mem live g2 top)
    (hSt : L2WBVFillStateAt x hp side mL mR c mem live st)
    (hpW : p < mid x hp+outer x hp)
    (hT : mem (pn+p) = (T : ℤ)) (hTW : T < mid x hp+outer x hp)
    (hS : mem (po+p) = (S : ℤ)) (hSW : S < mid x hp+outer x hp)
    (hex : ∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
      siteMask blockL.val = mL → siteMask blockR.val = mR → ∀ p : Fin (mid x hp+outer x hp),
        mem (pn+p.val) =
          ((binaryLocatorIndex (mid x hp) (outer x hp) (if side then blockR else blockL)
            (finSumFinEquiv.symm p)).val : ℤ) ∧
        mem (po+p.val) =
          ((binaryLocatorIndex (mid x hp) (outer x hp) (if side then blockL else blockR)
            (finSumFinEquiv.symm p)).val : ℤ))
    (hdig : ∀ p' < mid x hp+outer x hp,
      l2wbvDig c' p' = if p' = p then l2wf4Nd (l2wbvDig c p) else l2wbvDig c p')
    (w1 : mem' (st+p) = ((l2wf4Nd (l2wbvDig c p) : ℕ) : ℤ))
    (w2 : mem' (st+(mid x hp+outer x hp)+T) = ((l2wf4Nd (l2wbvDig c p)/3 : ℕ) : ℤ))
    (w3 : mem' (st+2*(mid x hp+outer x hp)+S) = ((l2wf4Nd (l2wbvDig c p)%3 : ℕ) : ℤ))
    (w4 : ∀ q < mid x hp, mem' (st+3*(mid x hp+outer x hp)+q) =
      l2wf4Xor (mem (st+3*(mid x hp+outer x hp)+q))
        (mem (g1+q*(mid x hp+outer x hp)+T))
        (if l2wbvDig c p = 8 ∨ l2wbvDig c p = 11 then 1 else 0))
    (w5 : ∀ q < mid x hp, mem' (st+3*(mid x hp+outer x hp)+mid x hp+q) =
      l2wf4Xor (mem (st+3*(mid x hp+outer x hp)+mid x hp+q))
        (mem (g1+q*(mid x hp+outer x hp)+S))
        (if l2wbvDig c p%3 ≠ 0 then 1 else 0))
    (w6 : ∀ q < outer x hp, mem' (st+3*(mid x hp+outer x hp)+2*mid x hp+q) =
      l2wf4Xor (mem (st+3*(mid x hp+outer x hp)+2*mid x hp+q))
        (mem (g2+q*(mid x hp+outer x hp)+S))
        (if l2wbvDig c p%3 ≠ 2 then 1 else 0))
    (w7 : ∀ z, z < st+3*(mid x hp+outer x hp) → z ≠ st+p → z ≠ st+(mid x hp+outer x hp)+T →
      z ≠ st+2*(mid x hp+outer x hp)+S → mem' z = mem z)
    (w8 : ∀ z, st+4*(mid x hp+outer x hp)+mid x hp ≤ z → mem' z = mem z) :
    L2WBVFillStateAt x hp side mL mR c' mem' live st := by
  obtain ⟨hsp,hdg,hn,ho,hb,hex0⟩ := hSt
  obtain ⟨hG1a,-,-⟩ := hG1
  obtain ⟨hG2a,-,-⟩ := hG2
  set W := mid x hp+outer x hp with hWd
  have hWdef : pcW x hp = mid x hp+outer x hp := rfl
  have hdlt : l2wbvDig c p < 12 := l2wf4_dig_lt c p
  have hnd := l2wf4_Nd_lt hdlt
  generalize hdd : l2wbvDig c p = d at *
  generalize hnn : l2wf4Nd d = dn at *
  have hg1 : ∀ q < mid x hp, ∀ t < W, mem (g1+q*W+t) = 0 ∨ mem (g1+q*W+t) = 1 := by
    intro q hq t ht
    have := hG1a ⟨q,hq⟩ ⟨t,by omega⟩
    simp only [hWdef] at this
    rw [this]; exact l2wf4_zmod01 _
  have hg2 : ∀ q < outer x hp, ∀ t < W, mem (g2+q*W+t) = 0 ∨ mem (g2+q*W+t) = 1 := by
    intro q hq t ht
    have := hG2a ⟨q,hq⟩ ⟨t,by omega⟩
    simp only [hWdef] at this
    rw [this]; exact l2wf4_zmod01 _
  refine ⟨hsp, fun p' hp' => ?_, fun t ht => ?_, fun t ht => ?_, fun q hq => ?_, fun bL bR h1 h2 => ?_⟩
  · have := hdig p' hp'
    by_cases hpp : p' = p
    · subst hpp; rw [w1, this]; simp
    · rw [w7 _ (by omega) (by omega) (by omega) (by omega), hdg p' hp', this]; simp [hpp]
  · by_cases htT : t = T
    · subst htT; rw [w2]; exact ⟨dn/3, by omega, by simp⟩
    · rw [w7 _ (by omega) (by omega) (by omega) (by omega)]; exact hn t ht
  · by_cases htT : t = S
    · subst htT; rw [w3]; exact ⟨dn%3, by omega, by simp⟩
    · rw [w7 _ (by omega) (by omega) (by omega) (by omega)]; exact ho t ht
  · have hbq := hb q hq
    by_cases h1 : q < mid x hp
    · have e : st+3*W+q = st+3*W+q := rfl
      rw [w4 q h1]
      exact l2wf4_xor01 hbq (hg1 q h1 T hTW) (by split_ifs <;> simp)
    · by_cases h2 : q < 2*mid x hp
      · have e : st+3*W+q = st+3*W+mid x hp+(q-mid x hp) := by omega
        rw [e, w5 (q-mid x hp) (by omega)]
        rw [← e]
        exact l2wf4_xor01 hbq (hg1 _ (by omega) S hSW) (by split_ifs <;> simp)
      · have e : st+3*W+q = st+3*W+2*mid x hp+(q-2*mid x hp) := by omega
        rw [e, w6 (q-2*mid x hp) (by omega)]
        rw [← e]
        exact l2wf4_xor01 hbq (hg2 _ (by omega) S hSW) (by split_ifs <;> simp)
  · obtain ⟨e1,e2,e3⟩ := hex0 bL bR h1 h2
    have hpf : p < W := hpW
    obtain ⟨hpn,-⟩ := hex bL bR h1 h2 ⟨p,hpf⟩
    obtain ⟨-,hpo⟩ := hex bL bR h1 h2 ⟨p,hpf⟩
    rw [hT] at hpn; rw [hS] at hpo
    have hTf : T = (binaryLocatorIndex (mid x hp) (outer x hp) (if side then bR else bL)
        (finSumFinEquiv.symm ⟨p,hpf⟩)).val := by exact_mod_cast hpn
    have hSf : S = (binaryLocatorIndex (mid x hp) (outer x hp) (if side then bL else bR)
        (finSumFinEquiv.symm ⟨p,hpf⟩)).val := by exact_mod_cast hpo
    obtain ⟨La,Lb,Lc,Ld,Le⟩ := l2wf4_letters (if side then bR else bL) hpf hdig hnd
    obtain ⟨Ma,Mb,Mc,Md,Me⟩ := l2wf4_letters (if side then bL else bR) hpf hdig hnd
    subst hTf hSf
    generalize hTfd : binaryLocatorIndex (mid x hp) (outer x hp) (if side then bR else bL)
        (finSumFinEquiv.symm ⟨p,hpf⟩) = Tf at *
    generalize hSfd : binaryLocatorIndex (mid x hp) (outer x hp) (if side then bL else bR)
        (finSumFinEquiv.symm ⟨p,hpf⟩) = Sf at *
    rw [hdd] at Ld Le Md Me
    have hNd : dn = if d = 11 then 0 else d+1 := by rw [← hnn]; rfl
    have fN : (if d = 8 ∨ d = 11 then (1:ℤ) else 0) = if decide (l2wbvLetN c (if side then bR else bL) Tf = 3) = decide (l2wbvLetN c' (if side then bR else bL) Tf = 3) then 0 else 1 := by
      rw [l2wf4_fN d dn hdlt hNd]
      have i1 : l2wbvLetN c (if side then bR else bL) Tf = 3 ↔ d/3 = 3 := by
        rw [Fin.ext_iff, Ld]; exact Iff.rfl
      have i2 : l2wbvLetN c' (if side then bR else bL) Tf = 3 ↔ dn/3 = 3 := by
        rw [Fin.ext_iff, Lb]; exact Iff.rfl
      simp only [decide_eq_decide.mpr i1, decide_eq_decide.mpr i2]
    have fO2 : (if d%3 ≠ 0 then (1:ℤ) else 0) = if decide (l2wbvLetO c (if side then bL else bR) Sf = 2) = decide (l2wbvLetO c' (if side then bL else bR) Sf = 2) then 0 else 1 := by
      rw [l2wf4_fO2 d dn hdlt hNd]
      have i1 : l2wbvLetO c (if side then bL else bR) Sf = 2 ↔ d%3 = 2 := by
        rw [Fin.ext_iff, Me]; exact Iff.rfl
      have i2 : l2wbvLetO c' (if side then bL else bR) Sf = 2 ↔ dn%3 = 2 := by
        rw [Fin.ext_iff, Mc]; exact Iff.rfl
      simp only [decide_eq_decide.mpr i1, decide_eq_decide.mpr i2]
    have fO1 : (if d%3 ≠ 2 then (1:ℤ) else 0) = if decide (l2wbvLetO c (if side then bL else bR) Sf = 1) = decide (l2wbvLetO c' (if side then bL else bR) Sf = 1) then 0 else 1 := by
      rw [l2wf4_fO1 d dn hdlt hNd]
      have i1 : l2wbvLetO c (if side then bL else bR) Sf = 1 ↔ d%3 = 1 := by
        rw [Fin.ext_iff, Me]; exact Iff.rfl
      have i2 : l2wbvLetO c' (if side then bL else bR) Sf = 1 ↔ dn%3 = 1 := by
        rw [Fin.ext_iff, Mc]; exact Iff.rfl
      simp only [decide_eq_decide.mpr i1, decide_eq_decide.mpr i2]
    refine ⟨fun t => ?_, fun q => ?_, fun q => ?_⟩
    · have htl := t.isLt
      refine ⟨?_, ?_⟩
      · by_cases ht : t = Tf
        · subst ht; rw [w2, Lb]
        · have hne : st+W+t.val ≠ st+W+Tf.val := fun h => ht (Fin.ext (by omega))
          rw [w7 _ (by omega) (by omega) hne (by omega), (e1 t).1, (La t ht).1]
      · by_cases ht : t = Sf
        · subst ht; rw [w3, Mc]
        · have hne : st+2*W+t.val ≠ st+2*W+Sf.val := fun h => ht (Fin.ext (by omega))
          rw [w7 _ (by omega) (by omega) (by omega) hne, (e1 t).2, (Ma t ht).2]
    · have hq' := q.isLt
      refine ⟨?_, ?_⟩
      · rw [w4 q hq', (e2 q).1]
        have hg : mem (g1+q.val*W+Tf.val) = (((pcΓ x hp).1 q Tf).val : ℤ) := hG1a q ⟨Tf.val,hTW⟩
        rw [hg, fN]
        exact (l2wf4_bit_toggle (pcΓ x hp).1 _ _ 3 Tf (fun t' h => (La t' h).1) q).symm
      · rw [w5 q hq', (e2 q).2]
        have hg : mem (g1+q.val*W+Sf.val) = (((pcΓ x hp).1 q Sf).val : ℤ) := hG1a q ⟨Sf.val,hSW⟩
        rw [hg, fO2]
        exact (l2wf4_bit_toggle (pcΓ x hp).1 _ _ 2 Sf (fun t' h => (Ma t' h).2) q).symm
    · have hq' := q.isLt
      rw [w6 q hq', e3 q]
      have hg : mem (g2+q.val*W+Sf.val) = (((pcΓ x hp).2 q Sf).val : ℤ) := hG2a q ⟨Sf.val,hSW⟩
      rw [hg, fO1]
      exact (l2wf4_bit_toggle (pcΓ x hp).2 _ _ 1 Sf (fun t' h => (Ma t' h).2) q).symm

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillStepXl` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F4 native: the xor loop and small tools

`l2wf4Xl`: for `q < n`, `M(vec+q) := M(vec+q) xor (f·M(g+q·W+t))`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.l2wf4Set {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (he : e.Safe lim σ) (hev : e.val σ = z)
    (hre : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z, σ.mem⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.set (Q := fun σ' r' => σ' = ⟨Function.update σ.loc x z, σ.mem⟩ ∧ r' = r)
    he hre le_rfl ⟨by rw [hev], rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

theorem IEnds.l2wf4Store {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (z : ℤ)
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hav : a.val σ = A) (hev : e.val σ = z)
    (hA : A < lim.space) (hra : OracleNativeExpressionReads σ r a)
    (hre : OracleNativeExpressionReads σ r e) (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨σ.loc, Function.update σ.mem A z⟩ (insert (A : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.store (Q := fun σ' r' => σ' = ⟨σ.loc, Function.update σ.mem A z⟩ ∧
      r' = insert (A : ℤ) r) ha he (by rw [hav]; exact ⟨by omega, by exact_mod_cast hA⟩) hra hre
    le_rfl ⟨by rw [hav, hev, Int.toNat_natCast], by rw [hav]⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

theorem IEnds.l2wf4Load {σ : State} {r : Set ℤ} {T x : ℕ} {a : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hav : a.val σ = A) (hsafe : a.Safe lim σ)
    (hA : A < lim.space) (hra : OracleNativeExpressionReads σ r a) (hl : (A : ℤ) ∈ r)
    (hT : a.cost+1+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x (σ.mem A), σ.mem⟩ r (T-(a.cost+1+1)) Q) :
    IEnds lim P d (.set x (.load a) ;; s) σ r T Q :=
  IEnds.l2wf4Set (σ.mem A) ⟨hsafe, by rw [hav]; exact ⟨by positivity, by exact_mod_cast hA⟩⟩
    (by simp [Expr.val, hav]) ⟨hra, by rw [hav]; exact hl⟩ hT h

end

/-! ## The xor loop -/

def l2wf4Xl (vec gb wr tr fr nr : ℕ) : Stmt :=
  .for 22 (.var nr)
    (.set 23 (.op .mul (.var fr) (.load (.op .add (.op .add (.var gb) (.op .mul (.var 22) (.var wr))) (.var tr)))) ;;
     .store (.op .add (.var vec) (.var 22))
       (.op .sub (.op .add (.load (.op .add (.var vec) (.var 22))) (.var 23))
         (.op .mul (.op .mul (.const 2) (.load (.op .add (.var vec) (.var 22)))) (.var 23))))

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1600000 in
theorem l2wf4Xl_iends {σ : State} {r : Set ℤ} {vec gb wr tr fr nr n vecA gA W t f : ℕ}
    (hreg : vec < 22 ∧ gb < 22 ∧ wr < 22 ∧ tr < 22 ∧ fr < 22 ∧ nr < 22)
    (lvec : σ.loc vec = vecA) (lgb : σ.loc gb = gA) (lwr : σ.loc wr = W) (ltr : σ.loc tr = t)
    (lfr : σ.loc fr = f) (lnr : σ.loc nr = n) (hf : f ≤ 1)
    (hspace : vecA+n ≤ lim.space) (hgl : ∀ q < n, gA+q*W+t < vecA)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h3 : 3 ≤ lim.word)
    (hlive : ∀ q < n, ((vecA+q : ℕ) : ℤ) ∈ r ∧ ((gA+q*W+t : ℕ) : ℤ) ∈ r)
    (hbits : ∀ q < n, (σ.mem (vecA+q) = 0 ∨ σ.mem (vecA+q) = 1) ∧
      (σ.mem (gA+q*W+t) = 0 ∨ σ.mem (gA+q*W+t) = 1)) :
    IEnds lim P d (l2wf4Xl vec gb wr tr fr nr) σ r (n*80+20) fun σ' r' =>
      r' = r ∧ (∀ y, y ≠ 22 → y ≠ 23 → σ'.loc y = σ.loc y) ∧
      (∀ q < n, σ'.mem (vecA+q) = l2wf4Xor (σ.mem (vecA+q)) (σ.mem (gA+q*W+t)) (f : ℤ)) ∧
      ∀ z, (z < vecA ∨ vecA+n ≤ z) → σ'.mem z = σ.mem z := by
  obtain ⟨h1,h2,h3',h4,h5,h6⟩ := hreg
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : n ≤ lim.space)) hsw
  unfold l2wf4Xl
  refine IEnds.for (hi := .var nr) (i := 22)
    (fun j σj rj => rj = r ∧ (∀ y, y ≠ 22 → y ≠ 23 → σj.loc y = σ.loc y) ∧
      (∀ q < j, σj.mem (vecA+q) = l2wf4Xor (σ.mem (vecA+q)) (σ.mem (gA+q*W+t)) (f : ℤ)) ∧
      ∀ z, (z < vecA ∨ vecA+j ≤ z) → σj.mem z = σ.mem z) n 72 ?_ ?_ ?_ ?_ hnw (by simp [Expr.cost])
  · refine ⟨rfl, fun y hy1 hy2 => by simp [Function.update_apply, hy1], fun q hq => absurd hq (by omega),
      fun z _ => rfl⟩
  · rintro j σj rj hj hl22 ⟨rfl, hloc, hdone, hrest⟩
    have rvec : σj.loc vec = vecA := by rw [hloc vec (by omega) (by omega), lvec]
    have rgb : σj.loc gb = gA := by rw [hloc gb (by omega) (by omega), lgb]
    have rwr : σj.loc wr = W := by rw [hloc wr (by omega) (by omega), lwr]
    have rtr : σj.loc tr = t := by rw [hloc tr (by omega) (by omega), ltr]
    have rfr : σj.loc fr = f := by rw [hloc fr (by omega) (by omega), lfr]
    have hA1 := hgl j hj
    have hlj := hlive j hj
    have hbj := hbits j hj
    have hG : σj.mem (gA+j*W+t) = σ.mem (gA+j*W+t) := hrest _ (Or.inl hA1)
    have hU : σj.mem (vecA+j) = σ.mem (vecA+j) := hrest _ (Or.inr (le_refl _))
    have hfz : (f : ℤ) = 0 ∨ (f : ℤ) = 1 := by omega
    have hjn : j < n := hj
    clear hlive hbits hgl
    generalize hJW : j*W = JW at *
    have hJw : (JW : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : JW ≤ lim.space)) hsw
    have hspz : (vecA : ℤ)+n ≤ lim.space := by exact_mod_cast hspace
    have hAz : (gA : ℤ)+JW+t < vecA := by exact_mod_cast hA1
    have hJWz : (j:ℤ)*(W:ℤ) = JW := by exact_mod_cast hJW
    have hAd : (gA : ℤ)+JW+t = ((gA+JW+t : ℕ) : ℤ) := by push_cast; ring
    have hbG := hbj.2
    have hbU := hbj.1
    refine IEnds.l2wf4Set ((f:ℤ)*σ.mem (gA+JW+t)) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, rfr, rgb, rwr, rtr, hl22, hJWz, hAd, Int.toNat_natCast, hG, Limits.Addr, abs_le]
      have hbz : (σ.mem (gA+JW+t) = 0 ∨ σ.mem (gA+JW+t) = 1) := hbG
      have hLw : (vecA : ℤ) ≤ lim.space := by exact_mod_cast (by omega : vecA ≤ lim.space)
      have hn0 : (0:ℤ) ≤ gA+JW+t := by positivity
      rcases hbz with h|h <;> rw [h] <;> and_intros <;> first | trivial | (push_cast; omega)
    · simp only [Expr.val, Op.eval, rfr, rgb, rwr, rtr, hl22, hJWz, hAd, Int.toNat_natCast, hG]
    · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, rgb, rwr, rtr, hl22, hJWz, hAd, true_and]
      exact hlj.2
    · set z0 : ℤ := (f:ℤ)*σ.mem (gA+JW+t) with hz0
      have hz01 : z0 = 0 ∨ z0 = 1 := by
        rcases hfz with h|h <;> rcases hbG with h'|h' <;> simp [hz0, h, h']
      have l22 : (Function.update σj.loc 23 z0) 22 = j := by simp [hl22]
      have l23 : (Function.update σj.loc 23 z0) 23 = z0 := by simp
      have lvec' : (Function.update σj.loc 23 z0) vec = vecA := by
        rw [Function.update_of_ne (by omega)]; exact rvec
      have hSv : (vecA : ℤ)+j < lim.space := by exact_mod_cast (by omega : vecA+j < lim.space)
      have hAv : (vecA : ℤ)+j = ((vecA+j : ℕ) : ℤ) := by push_cast; ring
      have hev : (Expr.op .sub (.op .add (.load (.op .add (.var vec) (.var 22))) (.var 23))
         (.op .mul (.op .mul (.const 2) (.load (.op .add (.var vec) (.var 22)))) (.var 23))).val
          ⟨Function.update σj.loc 23 z0, σj.mem⟩ = l2wf4Xor (σ.mem (vecA+j)) (σ.mem (gA+JW+t)) (f:ℤ) := by
        simp only [Expr.val, Op.eval, lvec', l22, l23, hAv, Int.toNat_natCast, hU]
        unfold l2wf4Xor; rw [hz0]; ring
      have haval : (Expr.op .add (.var vec) (.var 22)).val ⟨Function.update σj.loc 23 z0, σj.mem⟩ = ((vecA+j : ℕ) : ℤ) := by
        simp only [Expr.val, Op.eval, lvec', l22, hAv]
      refine IEnds.store (a := .op .add (.var vec) (.var 22)) ?_ ?_ ?_ ?_ ?_ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, lvec', l22, abs_le]
        and_intros <;> first | trivial | (push_cast; omega)
      · simp only [Expr.Safe, Expr.val, Op.eval, lvec', l22, l23, hAv, Int.toNat_natCast, hU, abs_le, Limits.Addr]
        rcases hbU with h|h <;> rcases hz01 with h'|h' <;> rw [h, h'] <;> and_intros <;>
          first | trivial | (push_cast; omega)
      · rw [haval]; exact ⟨by omega, by exact_mod_cast (by omega : vecA+j < lim.space)⟩
      · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, lvec', l22, true_and]
      · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, lvec', l22, hAv, true_and]
        exact ⟨⟨hlj.1, trivial⟩, hlj.1, trivial⟩
      · rw [haval, hev]
        simp only [Int.toNat_natCast]
        refine ⟨by simp [hl22], Set.insert_eq_of_mem hlj.1, fun y h1 h2 => ?_, fun q hq => ?_, fun z hz => ?_⟩
        · simp [Function.update_apply, h1, h2, hloc y h1 h2]
        · by_cases hqj : q = j
          · subst hqj; rw [hJW]; simp
          · have hq' : q < j := by omega
            simp [Function.update_apply, hqj, hdone q hq']
        · have : z ≠ vecA+j := by omega
          simp [Function.update_apply, hrest z (by omega)]
          intro h; omega
  · rintro σj rj hl22 ⟨rfl, hloc, hdone, hrest⟩
    exact ⟨rfl, hloc, hdone, fun z hz => hrest z hz⟩
  · rintro j σj rj hj hl22 ⟨rfl, hloc, hdone, hrest⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, hloc nr (by omega) (by omega), lnr]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillStepChain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F4 native: the decode chain

`l2wf4Chain 0` reads the digit `d` in register 9 and sets `dn`, `dn/3`, `dn%3`, the three toggle
flags and the carry flag in registers 16, 17, 18, 19, 20, 21, 8.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def l2wf4F1 (d : ℕ) : ℕ := if d = 8 ∨ d = 11 then 1 else 0
def l2wf4F2 (d : ℕ) : ℕ := if d%3 ≠ 0 then 1 else 0
def l2wf4F3 (d : ℕ) : ℕ := if d%3 ≠ 2 then 1 else 0
def l2wf4Cont (d : ℕ) : ℕ := if d = 11 then 1 else 0

def l2wf4Dec (d : ℕ) : Stmt :=
  .set 16 (.const (l2wf4Nd d)) ;; .set 17 (.const (l2wf4Nd d/3)) ;;
  .set 18 (.const (l2wf4Nd d%3)) ;; .set 19 (.const (l2wf4F1 d)) ;;
  .set 20 (.const (l2wf4F2 d)) ;; .set 21 (.const (l2wf4F3 d)) ;; .set 8 (.const (l2wf4Cont d))

def l2wf4Chain : ℕ → Stmt
  | m => if m < 11 then .ite (.eq (.var 9) (.const m)) (l2wf4Dec m) (l2wf4Chain (m+1)) else l2wf4Dec 11
termination_by m => 11 - m

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wf4Dec_iends {σ : State} {r : Set ℤ} {T e : ℕ} (he : e < 12)
    (hw : 12 ≤ lim.word) (hT : 14 ≤ T) :
    IEnds lim P d (l2wf4Dec e) σ r T fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 16 = (l2wf4Nd e : ℕ) ∧ σ'.loc 17 = (l2wf4Nd e/3 : ℕ) ∧
      σ'.loc 18 = (l2wf4Nd e%3 : ℕ) ∧ σ'.loc 19 = (l2wf4F1 e : ℕ) ∧ σ'.loc 20 = (l2wf4F2 e : ℕ) ∧
      σ'.loc 21 = (l2wf4F3 e : ℕ) ∧ σ'.loc 8 = (l2wf4Cont e : ℕ) ∧
      ∀ y, y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 8 → σ'.loc y = σ.loc y := by
  have hnd := l2wf4_Nd_lt he
  have b1 : l2wf4F1 e ≤ 1 := by unfold l2wf4F1; split_ifs <;> omega
  have b2 : l2wf4F2 e ≤ 1 := by unfold l2wf4F2; split_ifs <;> omega
  have b3 : l2wf4F3 e ≤ 1 := by unfold l2wf4F3; split_ifs <;> omega
  have b4 : l2wf4Cont e ≤ 1 := by unfold l2wf4Cont; split_ifs <;> omega
  have hd3 : l2wf4Nd e/3 < 12 := by omega
  have hd4 : l2wf4Nd e%3 < 12 := by omega
  unfold l2wf4Dec
  have hs : ∀ (n : ℕ), n < 12 → ((n : ℕ) : ℤ) ≤ lim.word := fun n hn => by
    have : (n : ℤ) ≤ 12 := by exact_mod_cast hn.le
    omega
  refine IEnds.l2wf4Set (((l2wf4Nd e : ℕ) : ℤ)) (by simp [Expr.Safe]; exact hs _ hnd) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.l2wf4Set (((l2wf4Nd e/3 : ℕ) : ℤ)) (by simp [Expr.Safe]; exact hs _ hd3) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.l2wf4Set (((l2wf4Nd e%3 : ℕ) : ℤ)) (by simp [Expr.Safe]; exact hs _ hd4) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.l2wf4Set (((l2wf4F1 e : ℕ) : ℤ)) (by simp [Expr.Safe]; exact hs _ (by omega)) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.l2wf4Set (((l2wf4F2 e : ℕ) : ℤ)) (by simp [Expr.Safe]; exact hs _ (by omega)) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.l2wf4Set (((l2wf4F3 e : ℕ) : ℤ)) (by simp [Expr.Safe]; exact hs _ (by omega)) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.set (by simp [Expr.Safe]; exact hs _ (by omega)) trivial (by simp [Expr.cost]; omega) ?_
  refine ⟨rfl, rfl, ?_⟩
  simp [Function.update_apply]
  intro y h1 h2 h3 h4 h5 h6 h7
  simp [h1, h2, h3, h4, h5, h6, h7]

theorem l2wf4Chain_iends {σ : State} {r : Set ℤ} {e : ℕ} (he : e < 12)
    (hw : 12 ≤ lim.word) (l9 : σ.loc 9 = e) :
    ∀ n m T : ℕ, 11 - m = n → m ≤ e → 14+4*n ≤ T →
    IEnds lim P d (l2wf4Chain m) σ r T fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 16 = (l2wf4Nd e : ℕ) ∧ σ'.loc 17 = (l2wf4Nd e/3 : ℕ) ∧
      σ'.loc 18 = (l2wf4Nd e%3 : ℕ) ∧ σ'.loc 19 = (l2wf4F1 e : ℕ) ∧ σ'.loc 20 = (l2wf4F2 e : ℕ) ∧
      σ'.loc 21 = (l2wf4F3 e : ℕ) ∧ σ'.loc 8 = (l2wf4Cont e : ℕ) ∧
      ∀ y, y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 8 → σ'.loc y = σ.loc y := by
  intro n
  induction n with
  | zero =>
    intro m T hm hme hT
    have : m = 11 := by omega
    subst this
    have : e = 11 := by omega
    subst this
    rw [l2wf4Chain]; simp only [lt_irrefl, if_false]
    exact l2wf4Dec_iends he hw (by omega)
  | succ n ih =>
    intro m T hm hme hT
    have hm11 : m < 11 := by omega
    rw [l2wf4Chain]; simp only [hm11, if_true]
    have hmw : ((m : ℕ) : ℤ) ≤ lim.word := by
      have : (m : ℤ) ≤ 12 := by exact_mod_cast (by omega : m ≤ 12)
      omega
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; exact hmw) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost]; omega)
    · intro hc
      have : e = m := by simpa [Cond.Holds, Expr.val, l9] using hc
      subst this
      exact l2wf4Dec_iends he hw (by simp [Cond.cost]; omega)
    · intro hc
      have : e ≠ m := fun h => hc (by simp [Cond.Holds, Expr.val, l9, h])
      exact (ih (m+1) _ (by omega) (by omega) (by simp only [Cond.cost, Expr.cost]; omega)).mono le_rfl (fun _ _ h => h)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillStepVec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F4 native: the vector part of a round

Three xor loops and the position increment.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def l2wf4Vec : Stmt :=
  .set 10 (.op .add (.var 5) (.op .mul (.const 3) (.var 6))) ;;
  l2wf4Xl 10 2 6 14 19 0 ;;
  .set 10 (.op .add (.var 10) (.var 0)) ;;
  l2wf4Xl 10 2 6 15 20 0 ;;
  .set 10 (.op .add (.var 10) (.var 0)) ;;
  l2wf4Xl 10 3 6 15 21 1 ;;
  .set 7 (.op .add (.var 7) (.const 1))

theorem l2wf4_gt {q M W T : ℕ} (hq : q < M) (hT : T < W) : q*W+T < M*W := by
  have : (q+1)*W ≤ M*W := Nat.mul_le_mul_right _ hq
  nlinarith

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wf4Vec_iends {σ : State} {r : Set ℤ} {M k g1 g2 st p T S F1 F2 F3 : ℕ}
    (l0 : σ.loc 0 = M) (l1 : σ.loc 1 = k) (l2 : σ.loc 2 = g1) (l3 : σ.loc 3 = g2)
    (l5 : σ.loc 5 = st) (l6 : σ.loc 6 = ((M+k : ℕ) : ℤ)) (l7 : σ.loc 7 = p)
    (l14 : σ.loc 14 = T) (l15 : σ.loc 15 = S) (l19 : σ.loc 19 = F1) (l20 : σ.loc 20 = F2)
    (l21 : σ.loc 21 = F3) (f1 : F1 ≤ 1) (f2 : F2 ≤ 1) (f3 : F3 ≤ 1)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h3 : 3 ≤ lim.word) (hpw : ((p+1 : ℕ) : ℤ) ≤ lim.word)
    (hspace : st+4*(M+k)+M ≤ lim.space)
    (hg1 : g1+M*(M+k) ≤ st) (hg2 : g2+k*(M+k) ≤ st) (hT : T < M+k) (hS : S < M+k)
    (vec : ∀ q < M+k+M, ((st+3*(M+k)+q : ℕ) : ℤ) ∈ r ∧
      (σ.mem (st+3*(M+k)+q) = 0 ∨ σ.mem (st+3*(M+k)+q) = 1))
    (gT : ∀ q < M, ((g1+q*(M+k)+T : ℕ) : ℤ) ∈ r ∧ (σ.mem (g1+q*(M+k)+T) = 0 ∨ σ.mem (g1+q*(M+k)+T) = 1))
    (gS : ∀ q < M, ((g1+q*(M+k)+S : ℕ) : ℤ) ∈ r ∧ (σ.mem (g1+q*(M+k)+S) = 0 ∨ σ.mem (g1+q*(M+k)+S) = 1))
    (gS2 : ∀ q < k, ((g2+q*(M+k)+S : ℕ) : ℤ) ∈ r ∧ (σ.mem (g2+q*(M+k)+S) = 0 ∨ σ.mem (g2+q*(M+k)+S) = 1)) :
    IEnds lim P d l2wf4Vec σ r (160*(M+k)+250) fun σ' r' =>
      r' = r ∧ (∀ y, y ≠ 7 → y ≠ 10 → y ≠ 22 → y ≠ 23 → σ'.loc y = σ.loc y) ∧ σ'.loc 7 = ((p+1 : ℕ) : ℤ) ∧
      (∀ q < M, σ'.mem (st+3*(M+k)+q) =
        l2wf4Xor (σ.mem (st+3*(M+k)+q)) (σ.mem (g1+q*(M+k)+T)) (F1 : ℤ)) ∧
      (∀ q < M, σ'.mem (st+3*(M+k)+M+q) =
        l2wf4Xor (σ.mem (st+3*(M+k)+M+q)) (σ.mem (g1+q*(M+k)+S)) (F2 : ℤ)) ∧
      (∀ q < k, σ'.mem (st+3*(M+k)+2*M+q) =
        l2wf4Xor (σ.mem (st+3*(M+k)+2*M+q)) (σ.mem (g2+q*(M+k)+S)) (F3 : ℤ)) ∧
      (∀ z, z < st+3*(M+k) → σ'.mem z = σ.mem z) ∧
      (∀ z, st+4*(M+k)+M ≤ z → σ'.mem z = σ.mem z) := by
  have hgt : ∀ q t, q < M → t < M+k → g1+q*(M+k)+t < st := fun q t hq ht => by
    have := l2wf4_gt hq ht; omega
  have hgt2 : ∀ q t, q < k → t < M+k → g2+q*(M+k)+t < st := fun q t hq ht => by
    have := l2wf4_gt hq ht; omega
  have hvz : (st+3*(M+k) : ℕ) ≤ lim.space := by omega
  have hvz' : (((st+3*(M+k) : ℕ) : ℤ)) ≤ lim.space := by exact_mod_cast hvz
  have hfz : ∀ F : ℕ, F ≤ 1 → (F : ℤ) ≤ 1 := fun F h => by exact_mod_cast h
  unfold l2wf4Vec
  -- set 10 := st+3W
  refine IEnds.l2wf4Set (((st+3*(M+k) : ℕ) : ℤ)) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l5, l6, abs_le]
    push_cast at hvz'
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, l5, l6]; push_cast; ring
  -- first xor loop
  have hvecm : ∀ q, q < M+k+M → ((st+3*(M+k)+q : ℕ) : ℤ) ∈ r := fun q hq => (vec q hq).1
  have hX1 := l2wf4Xl_iends (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update σ.loc 10 (((st+3*(M+k) : ℕ) : ℤ)), σ.mem⟩) (r := r)
    (vec := 10) (gb := 2) (wr := 6) (tr := 14) (fr := 19) (nr := 0) (n := M)
    (vecA := st+3*(M+k)) (gA := g1) (W := M+k) (t := T) (f := F1)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    (by simp) (by simp [l2]) (by simp [l6]) (by simp [l14]) (by simp [l20, l19]) (by simp [l0]) f1
    (by omega) (fun q hq => by have := hgt q T hq hT; omega) hsw h3
    (fun q hq => ⟨hvecm q (by omega), (gT q hq).1⟩)
    (fun q hq => ⟨(vec q (by omega)).2, (gT q hq).2⟩)
  refine IEnds.seq (M*80+20) hX1 ?_ (by simp only [Expr.cost]; omega)
  rintro σa ra ⟨hra, hla, hxa, hza⟩
  subst hra
  have ha' : ∀ y, y ≠ 10 → y ≠ 22 → y ≠ 23 → σa.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [hla y h2 h3]; simp [Function.update_apply, h1]
  have a10 : σa.loc 10 = ((st+3*(M+k) : ℕ) : ℤ) := by rw [hla 10 (by decide) (by decide)]; simp
  have hvz2 : (((st+3*(M+k)+M : ℕ) : ℤ)) ≤ lim.space := by
    have : st+3*(M+k)+M ≤ lim.space := by omega
    exact_mod_cast this
  push_cast at hvz2
  refine IEnds.l2wf4Set (((st+3*(M+k)+M : ℕ) : ℤ)) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, a10, ha' 0 (by decide) (by decide) (by decide), l0, abs_le]
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, a10, ha' 0 (by decide) (by decide) (by decide), l0]; push_cast; ring
  have hX2 := l2wf4Xl_iends (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update σa.loc 10 (((st+3*(M+k)+M : ℕ) : ℤ)), σa.mem⟩) (r := ra)
    (vec := 10) (gb := 2) (wr := 6) (tr := 15) (fr := 20) (nr := 0) (n := M)
    (vecA := st+3*(M+k)+M) (gA := g1) (W := M+k) (t := S) (f := F2)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    (by simp) (by simp [ha' 2 (by decide) (by decide) (by decide), l2])
    (by simp [ha' 6 (by decide) (by decide) (by decide), l6])
    (by simp [ha' 15 (by decide) (by decide) (by decide), l15])
    (by simp [ha' 20 (by decide) (by decide) (by decide), l20])
    (by simp [ha' 0 (by decide) (by decide) (by decide), l0]) f2
    (by omega) (fun q hq => by have := hgt q S hq hS; omega) hsw h3
    (fun q hq => ⟨hvecm (M+q) (by omega) |> fun h => by
        have e : st+3*(M+k)+M+q = st+3*(M+k)+(M+q) := by ring
        rw [e]; exact h, (gS q hq).1⟩)
    (fun q hq => ⟨by
        rw [hza _ (Or.inr (by omega))]
        have e : st+3*(M+k)+M+q = st+3*(M+k)+(M+q) := by ring
        rw [e]; exact (vec (M+q) (by omega)).2, by
        rw [hza _ (Or.inl (by have := hgt q S hq hS; omega))]; exact (gS q hq).2⟩)
  refine IEnds.seq (M*80+20) hX2 ?_ (by simp only [Expr.cost]; omega)
  rintro σb rb ⟨hrb, hlb, hxb, hzb⟩
  subst hrb
  have hb' : ∀ y, y ≠ 10 → y ≠ 22 → y ≠ 23 → σb.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [hlb y h2 h3]; simp [Function.update_apply, h1, ha' y h1 h2 h3]
  have b10 : σb.loc 10 = ((st+3*(M+k)+M : ℕ) : ℤ) := by rw [hlb 10 (by decide) (by decide)]; simp
  have hvz3 : (((st+3*(M+k)+2*M : ℕ) : ℤ)) ≤ lim.space := by
    have : st+3*(M+k)+2*M ≤ lim.space := by omega
    exact_mod_cast this
  push_cast at hvz3
  refine IEnds.l2wf4Set (((st+3*(M+k)+2*M : ℕ) : ℤ)) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, b10, hb' 0 (by decide) (by decide) (by decide), l0, abs_le]
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, b10, hb' 0 (by decide) (by decide) (by decide), l0]; push_cast; ring
  have hX3 := l2wf4Xl_iends (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update σb.loc 10 (((st+3*(M+k)+2*M : ℕ) : ℤ)), σb.mem⟩) (r := rb)
    (vec := 10) (gb := 3) (wr := 6) (tr := 15) (fr := 21) (nr := 1) (n := k)
    (vecA := st+3*(M+k)+2*M) (gA := g2) (W := M+k) (t := S) (f := F3)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    (by simp) (by simp [hb' 3 (by decide) (by decide) (by decide), l3])
    (by simp [hb' 6 (by decide) (by decide) (by decide), l6])
    (by simp [hb' 15 (by decide) (by decide) (by decide), l15])
    (by simp [hb' 21 (by decide) (by decide) (by decide), l21])
    (by simp [hb' 1 (by decide) (by decide) (by decide), l1]) f3
    (by omega) (fun q hq => by have := hgt2 q S hq hS; omega) hsw h3
    (fun q hq => ⟨by
        have e : st+3*(M+k)+2*M+q = st+3*(M+k)+(2*M+q) := by ring
        rw [e]; exact (vec (2*M+q) (by omega)).1, (gS2 q hq).1⟩)
    (fun q hq => ⟨by
        rw [hzb _ (Or.inr (by omega)), hza _ (Or.inr (by omega))]
        have e : st+3*(M+k)+2*M+q = st+3*(M+k)+(2*M+q) := by ring
        rw [e]; exact (vec (2*M+q) (by omega)).2, by
        rw [hzb _ (Or.inl (by have := hgt2 q S hq hS; omega)), hza _ (Or.inl (by have := hgt2 q S hq hS; omega))]
        exact (gS2 q hq).2⟩)
  refine IEnds.seq (k*80+20) hX3 ?_ (by simp only [Expr.cost]; omega)
  rintro σc rc ⟨hrc, hlc, hxc, hzc⟩
  subst hrc
  have hc' : ∀ y, y ≠ 10 → y ≠ 22 → y ≠ 23 → σc.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [hlc y h2 h3]; simp [Function.update_apply, h1, hb' y h1 h2 h3]
  have c7 : σc.loc 7 = p := by rw [hc' 7 (by decide) (by decide) (by decide), l7]
  have hv3 : ∀ z, z < st+3*(M+k) → σc.mem z = σ.mem z := fun z hz => by
    rw [hzc z (Or.inl (by omega)), hzb z (Or.inl (by omega))]; exact hza z (Or.inl hz)
  have hv4 : ∀ z, st+4*(M+k)+M ≤ z → σc.mem z = σ.mem z := fun z hz => by
    rw [hzc z (Or.inr (by omega)), hzb z (Or.inr (by omega))]; exact hza z (Or.inr (by omega))
  refine IEnds.set ?_ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, c7, abs_le]
    and_intros <;> first | trivial | (push_cast at hpw ⊢; omega)
  refine ⟨rfl, fun y h7 h10 h22 h23 => ?_, by simp [Expr.val, Op.eval, c7], fun q hq => ?_,
    fun q hq => ?_, fun q hq => ?_, hv3, hv4⟩
  · simp [Function.update_apply, h7, hc' y h10 h22 h23]
  · show σc.mem (st+3*(M+k)+q) = _
    rw [hzc _ (Or.inl (by omega)), hzb _ (Or.inl (by omega))]
    exact hxa q hq
  · show σc.mem (st+3*(M+k)+M+q) = _
    rw [hzc _ (Or.inl (by omega)), hxb q hq, hza _ (Or.inr (by omega)),
      hza _ (Or.inl (by have := hgt q S hq hS; omega))]
  · show σc.mem (st+3*(M+k)+2*M+q) = _
    rw [hxc q hq, hzb _ (Or.inr (by omega)), hza _ (Or.inr (by omega)),
      hzb _ (Or.inl (by have := hgt2 q S hq hS; omega)),
      hza _ (Or.inl (by have := hgt2 q S hq hS; omega))]
end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillStepRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F4 native: one digit round

`l2wf4Round` handles the digit at position `p` (register 7): it reads `d`, decodes, writes the new
digit and letters, and xors the three vectors.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- Registers: `0 M, 1 k, 2 g1, 3 g2, 4 pr, 5 st, 6 W, 7 p, 8 cont, 9 d, 10 vec, 12 pn, 13 po,
14 T, 15 S, 16.. decode`. -/
def l2wf4Round : Stmt :=
  .set 9 (.load (.op .add (.var 5) (.var 7))) ;;
  l2wf4Chain 0 ;;
  .store (.op .add (.var 5) (.var 7)) (.var 16) ;;
  .set 14 (.load (.op .add (.var 12) (.var 7))) ;;
  .set 15 (.load (.op .add (.var 13) (.var 7))) ;;
  .store (.op .add (.op .add (.var 5) (.var 6)) (.var 14)) (.var 17) ;;
  .store (.op .add (.op .add (.var 5) (.op .mul (.const 2) (.var 6))) (.var 15)) (.var 18) ;;
  l2wf4Vec

/-- The facts about memory and live set that a round needs. -/
structure L2f4Env (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (M k g1 g2 pr st p pn po T S d : ℕ) : Prop where
  hsw : (lim.space : ℤ) ≤ lim.word
  h16 : 16 ≤ lim.word
  hp : p < M+k
  hspace : st+4*(M+k)+M ≤ lim.space
  hg1 : g1+M*(M+k) ≤ st
  hg2 : g2+k*(M+k) ≤ st
  hpr : pr+3 ≤ lim.space
  lpn : μ (pr+1) = pn
  lpo : μ (pr+2) = po
  rpn : ((pr+1 : ℕ) : ℤ) ∈ r
  rpo : ((pr+2 : ℕ) : ℤ) ∈ r
  hpns : pn+(M+k) ≤ st
  hpos : po+(M+k) ≤ st
  rpnp : ((pn+p : ℕ) : ℤ) ∈ r
  rpop : ((po+p : ℕ) : ℤ) ∈ r
  lT : μ (pn+p) = T
  lS : μ (po+p) = S
  hT : T < M+k
  hS : S < M+k
  ld : μ (st+p) = d
  hd : d < 12
  rd : ((st+p : ℕ) : ℤ) ∈ r
  rN : ((st+(M+k)+T : ℕ) : ℤ) ∈ r
  rO : ((st+2*(M+k)+S : ℕ) : ℤ) ∈ r
  vec : ∀ q < M+k+M, ((st+3*(M+k)+q : ℕ) : ℤ) ∈ r ∧
    (μ (st+3*(M+k)+q) = 0 ∨ μ (st+3*(M+k)+q) = 1)
  gT : ∀ q < M, ((g1+q*(M+k)+T : ℕ) : ℤ) ∈ r ∧ (μ (g1+q*(M+k)+T) = 0 ∨ μ (g1+q*(M+k)+T) = 1)
  gS : ∀ q < M, ((g1+q*(M+k)+S : ℕ) : ℤ) ∈ r ∧ (μ (g1+q*(M+k)+S) = 0 ∨ μ (g1+q*(M+k)+S) = 1)
  gS2 : ∀ q < k, ((g2+q*(M+k)+S : ℕ) : ℤ) ∈ r ∧ (μ (g2+q*(M+k)+S) = 0 ∨ μ (g2+q*(M+k)+S) = 1)

/-- The persistent registers of a round. -/
def L2f4Regs (loc : ℕ → ℤ) (M k g1 g2 pr st p pn po : ℕ) : Prop :=
  loc 0 = M ∧ loc 1 = k ∧ loc 2 = g1 ∧ loc 3 = g2 ∧ loc 4 = pr ∧ loc 5 = st ∧ loc 6 = ((M+k : ℕ) : ℤ) ∧
  loc 7 = p ∧ loc 12 = pn ∧ loc 13 = po

theorem L2f4Regs.upd {loc : ℕ → ℤ} {M k g1 g2 pr st p pn po x : ℕ} {z : ℤ}
    (h : L2f4Regs loc M k g1 g2 pr st p pn po) (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) (h3 : x ≠ 3)
    (h4 : x ≠ 4) (h5 : x ≠ 5) (h6 : x ≠ 6) (h7 : x ≠ 7) (h12 : x ≠ 12) (h13 : x ≠ 13) :
    L2f4Regs (Function.update loc x z) M k g1 g2 pr st p pn po := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a12,a13⟩ := h
  simp only [L2f4Regs, Function.update_apply, if_neg (Ne.symm h0), if_neg (Ne.symm h1),
    if_neg (Ne.symm h2), if_neg (Ne.symm h3), if_neg (Ne.symm h4), if_neg (Ne.symm h5),
    if_neg (Ne.symm h6), if_neg (Ne.symm h7), if_neg (Ne.symm h12), if_neg (Ne.symm h13)]
  exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,a12,a13⟩

theorem L2f4Regs.same {loc loc' : ℕ → ℤ} {M k g1 g2 pr st p pn po : ℕ}
    (h : L2f4Regs loc M k g1 g2 pr st p pn po)
    (hl : ∀ y, y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 8 → loc' y = loc y) :
    L2f4Regs loc' M k g1 g2 pr st p pn po := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a12,a13⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [hl _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)] <;> assumption

/-- What a round writes. -/
def L2f4Writes (μ μ' : ℕ → ℤ) (M k g1 g2 st p T S dg : ℕ) : Prop :=
  μ' (st+p) = ((l2wf4Nd dg : ℕ) : ℤ) ∧
  μ' (st+(M+k)+T) = ((l2wf4Nd dg/3 : ℕ) : ℤ) ∧
  μ' (st+2*(M+k)+S) = ((l2wf4Nd dg%3 : ℕ) : ℤ) ∧
  (∀ q < M, μ' (st+3*(M+k)+q) =
    l2wf4Xor (μ (st+3*(M+k)+q)) (μ (g1+q*(M+k)+T)) ((l2wf4F1 dg : ℕ) : ℤ)) ∧
  (∀ q < M, μ' (st+3*(M+k)+M+q) =
    l2wf4Xor (μ (st+3*(M+k)+M+q)) (μ (g1+q*(M+k)+S)) ((l2wf4F2 dg : ℕ) : ℤ)) ∧
  (∀ q < k, μ' (st+3*(M+k)+2*M+q) =
    l2wf4Xor (μ (st+3*(M+k)+2*M+q)) (μ (g2+q*(M+k)+S)) ((l2wf4F3 dg : ℕ) : ℤ)) ∧
  (∀ z, z < st+3*(M+k) → z ≠ st+p → z ≠ st+(M+k)+T → z ≠ st+2*(M+k)+S → μ' z = μ z) ∧
  (∀ z, st+4*(M+k)+M ≤ z → μ' z = μ z)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wf4Round_iends {σ : State} {r : Set ℤ} {M k g1 g2 pr st p pn po T S dg : ℕ}
    (E : L2f4Env lim σ.mem r M k g1 g2 pr st p pn po T S dg)
    (R : L2f4Regs σ.loc M k g1 g2 pr st p pn po) :
    IEnds lim P d l2wf4Round σ r (160*(M+k)+400) fun σ' r' =>
      r' = r ∧ L2f4Regs σ'.loc M k g1 g2 pr st (p+1) pn po ∧ σ'.loc 8 = ((l2wf4Cont dg : ℕ) : ℤ) ∧
      L2f4Writes σ.mem σ'.mem M k g1 g2 st p T S dg := by
  obtain ⟨l0,l1,l2,l3,l4,l5,l6,l7,l12,l13⟩ := R
  have hsw := E.hsw
  have h16 := E.h16
  have hspace := E.hspace
  unfold l2wf4Round
  -- step 1: d := M(st+p)
  have hstp : st+p < lim.space := by have := E.hp; omega
  have hvA : (σ.loc 5 + σ.loc 7 : ℤ) = ((st+p : ℕ) : ℤ) := by rw [l5, l7]; push_cast; ring
  refine IEnds.l2wf4Load (st+p) (by simp [Expr.val, Op.eval, l5, l7]) ?_ hstp ?_ E.rd ?_ ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l5, l7, abs_le]
    have : ((st+p : ℕ) : ℤ) < lim.space := by exact_mod_cast hstp
    push_cast at this
    and_intros <;> first | trivial | omega
  · simp [OracleNativeExpressionReads]
  · simp [Expr.cost]
  have hpn_lt : pn+p < st := by have := E.hp; have := E.hpns; omega
  have hpo_lt : po+p < st := by have := E.hp; have := E.hpos; omega
  have hW12 : 12 ≤ lim.word := by omega
  have hdl := E.hd
  have hnd := l2wf4_Nd_lt hdl
  have hch := l2wf4Chain_iends (lim := lim) (P := P) (d := d) (r := r)
    (σ := ⟨Function.update σ.loc 9 (σ.mem (st+p)), σ.mem⟩) (e := dg) hdl hW12
    (by simp [E.ld]) 11 0 58 rfl (by omega) (by omega)
  refine IEnds.seq 58 hch ?_ (by simp only [Expr.cost]; omega)
  rintro σ2 r2 ⟨hm2, hr2, a16, a17, a18, a19, a20, a21, a8, hoth⟩
  subst hr2
  have hmem2 : σ2.mem = σ.mem := hm2
  have R1 : L2f4Regs (Function.update σ.loc 9 (σ.mem (st+p))) M k g1 g2 pr st p pn po :=
    L2f4Regs.upd ⟨l0,l1,l2,l3,l4,l5,l6,l7,l12,l13⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have R2 : L2f4Regs σ2.loc M k g1 g2 pr st p pn po := R1.same hoth
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m12,m13⟩ := R2
  have hWp : (M+k : ℕ) ≤ lim.space := by omega
  -- store the digit
  have hspz : ((st+p : ℕ) : ℤ) < lim.space := by exact_mod_cast hstp
  refine IEnds.l2wf4Store (st+p) ((l2wf4Nd dg : ℕ) : ℤ) ?_ (by simp [Expr.Safe]) ?_ (by simp [Expr.val, a16]) hstp
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, m5, m7, abs_le]
    push_cast at hspz
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, m5, m7]; push_cast; ring
  rw [Set.insert_eq_of_mem E.rd]
  have hTc : (T : ℤ) = ((T : ℕ) : ℤ) := rfl
  -- T := M(pn+p)
  have hpnz : ((pn+p : ℕ) : ℤ) < lim.space := by
    have : pn+p < lim.space := by omega
    exact_mod_cast this
  push_cast at hpnz
  refine IEnds.l2wf4Set (T : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, m12, m7, abs_le, Limits.Addr]
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, m12, m7]
    have e1 : ((pn : ℤ)+(p : ℤ)).toNat = pn+p := by omega
    rw [e1, Function.update_of_ne (by omega), hmem2, E.lT]
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, m12, m7, true_and]
    have e1 : ((pn : ℤ)+(p : ℤ)) = ((pn+p : ℕ) : ℤ) := by push_cast; ring
    rw [e1]; exact E.rpnp
  have hpoz : ((po+p : ℕ) : ℤ) < lim.space := by
    have : po+p < lim.space := by omega
    exact_mod_cast this
  push_cast at hpoz
  have n13 : (Function.update σ2.loc 14 (T:ℤ)) 13 = po := by simp [m13]
  have n7 : (Function.update σ2.loc 14 (T:ℤ)) 7 = p := by simp [m7]
  refine IEnds.l2wf4Set (S : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, n13, n7, abs_le, Limits.Addr]
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, n13, n7]
    have e1 : ((po : ℤ)+(p : ℤ)).toNat = po+p := by omega
    rw [e1, Function.update_of_ne (by omega), hmem2, E.lS]
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, n13, n7, true_and]
    have e1 : ((po : ℤ)+(p : ℤ)) = ((po+p : ℕ) : ℤ) := by push_cast; ring
    rw [e1]; exact E.rpop
  have k5 : (Function.update (Function.update σ2.loc 14 (T:ℤ)) 15 (S:ℤ)) 5 = st := by simp [m5]
  have k6 : (Function.update (Function.update σ2.loc 14 (T:ℤ)) 15 (S:ℤ)) 6 = ((M+k : ℕ) : ℤ) := by simp [m6]
  have k14 : (Function.update (Function.update σ2.loc 14 (T:ℤ)) 15 (S:ℤ)) 14 = T := by simp
  have k15 : (Function.update (Function.update σ2.loc 14 (T:ℤ)) 15 (S:ℤ)) 15 = S := by simp
  have k17 : (Function.update (Function.update σ2.loc 14 (T:ℤ)) 15 (S:ℤ)) 17 = ((l2wf4Nd dg/3 : ℕ) : ℤ) := by
    simp [a17]
  have k18 : (Function.update (Function.update σ2.loc 14 (T:ℤ)) 15 (S:ℤ)) 18 = ((l2wf4Nd dg%3 : ℕ) : ℤ) := by
    simp [a18]
  have hT := E.hT
  have hS := E.hS
  have hNz : ((st+(M+k)+T : ℕ) : ℤ) < lim.space := by
    have : st+(M+k)+T < lim.space := by omega
    exact_mod_cast this
  have hOz : ((st+2*(M+k)+S : ℕ) : ℤ) < lim.space := by
    have : st+2*(M+k)+S < lim.space := by omega
    exact_mod_cast this
  push_cast at hNz hOz
  refine IEnds.l2wf4Store (st+(M+k)+T) ((l2wf4Nd dg/3 : ℕ) : ℤ) ?_ (by simp [Expr.Safe]) ?_ ?_ (by omega)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, k5, k6, k14, abs_le]
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, k5, k6, k14]; push_cast; ring
  · simp only [Expr.val, k17]
  rw [Set.insert_eq_of_mem E.rN]
  refine IEnds.l2wf4Store (st+2*(M+k)+S) ((l2wf4Nd dg%3 : ℕ) : ℤ) ?_ (by simp [Expr.Safe]) ?_ ?_ (by omega)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, k5, k6, k15, abs_le]
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, k5, k6, k15]; push_cast; ring
  · simp only [Expr.val, k18]
  rw [Set.insert_eq_of_mem E.rO]
  have hpW := E.hp
  set μ4 : ℕ → ℤ := Function.update (Function.update (Function.update σ2.mem (st+p) ((l2wf4Nd dg : ℕ) : ℤ))
    (st+(M+k)+T) ((l2wf4Nd dg/3 : ℕ) : ℤ)) (st+2*(M+k)+S) ((l2wf4Nd dg%3 : ℕ) : ℤ) with hμ4
  have hμo : ∀ z, z ≠ st+p → z ≠ st+(M+k)+T → z ≠ st+2*(M+k)+S → μ4 z = σ.mem z := by
    intro z h1 h2 h3
    simp [hμ4, Function.update_apply, h1, h2, h3, hmem2]
  have hμ1 : μ4 (st+p) = ((l2wf4Nd dg : ℕ) : ℤ) := by
    have : st+p ≠ st+(M+k)+T := by omega
    have : st+p ≠ st+2*(M+k)+S := by omega
    simp [hμ4, Function.update_apply, *]
  have hμ2 : μ4 (st+(M+k)+T) = ((l2wf4Nd dg/3 : ℕ) : ℤ) := by
    have : st+(M+k)+T ≠ st+2*(M+k)+S := by omega
    simp [hμ4, Function.update_apply, *]
  have hμ3 : μ4 (st+2*(M+k)+S) = ((l2wf4Nd dg%3 : ℕ) : ℤ) := by simp [hμ4]
  have hg1T : ∀ q < M, g1+q*(M+k)+T < st := fun q hq => by have := l2wf4_gt hq hT; have := E.hg1; omega
  have hg1S : ∀ q < M, g1+q*(M+k)+S < st := fun q hq => by have := l2wf4_gt hq hS; have := E.hg1; omega
  have hg2S : ∀ q < k, g2+q*(M+k)+S < st := fun q hq => by have := l2wf4_gt hq hS; have := E.hg2; omega
  have hμg1T : ∀ q < M, μ4 (g1+q*(M+k)+T) = σ.mem (g1+q*(M+k)+T) := fun q hq =>
    hμo _ (by have := hg1T q hq; omega) (by have := hg1T q hq; omega) (by have := hg1T q hq; omega)
  have hμg1S : ∀ q < M, μ4 (g1+q*(M+k)+S) = σ.mem (g1+q*(M+k)+S) := fun q hq =>
    hμo _ (by have := hg1S q hq; omega) (by have := hg1S q hq; omega) (by have := hg1S q hq; omega)
  have hμg2S : ∀ q < k, μ4 (g2+q*(M+k)+S) = σ.mem (g2+q*(M+k)+S) := fun q hq =>
    hμo _ (by have := hg2S q hq; omega) (by have := hg2S q hq; omega) (by have := hg2S q hq; omega)
  have hμv : ∀ q, μ4 (st+3*(M+k)+q) = σ.mem (st+3*(M+k)+q) := fun q =>
    hμo _ (by omega) (by omega) (by omega)
  have hF1 : l2wf4F1 dg ≤ 1 := by unfold l2wf4F1; split_ifs <;> omega
  have hF2 : l2wf4F2 dg ≤ 1 := by unfold l2wf4F2; split_ifs <;> omega
  have hF3 : l2wf4F3 dg ≤ 1 := by unfold l2wf4F3; split_ifs <;> omega
  have hp1 : ((p+1 : ℕ) : ℤ) ≤ lim.word := by
    have : ((p+1 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by have := E.hp; omega : p+1 ≤ lim.space)
    omega
  have loc4 : ∀ y, y ≠ 14 → y ≠ 15 → (Function.update (Function.update σ2.loc 14 (T:ℤ)) 15 (S:ℤ)) y = σ2.loc y :=
    fun y h1 h2 => by simp [Function.update_apply, h1, h2]
  refine IEnds.mono (l2wf4Vec_iends (lim := lim) (P := P) (d := d) (M := M) (k := k) (g1 := g1) (g2 := g2)
    (st := st) (p := p) (T := T) (S := S) (F1 := l2wf4F1 dg) (F2 := l2wf4F2 dg) (F3 := l2wf4F3 dg)
    (r := r2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hF1 hF2 hF3 hsw (by omega) hp1 hspace E.hg1 E.hg2 hT hS
    ?_ ?_ ?_ ?_) (by simp [Expr.cost]) ?_
  · simp [loc4 0 (by decide) (by decide), m0]
  · simp [loc4 1 (by decide) (by decide), m1]
  · simp [loc4 2 (by decide) (by decide), m2]
  · simp [loc4 3 (by decide) (by decide), m3]
  · simp [loc4 5 (by decide) (by decide), m5]
  · simp [loc4 6 (by decide) (by decide), m6]
  · simp [loc4 7 (by decide) (by decide), m7]
  · simp
  · simp
  · simp [loc4 19 (by decide) (by decide), a19]
  · simp [loc4 20 (by decide) (by decide), a20]
  · simp [loc4 21 (by decide) (by decide), a21]
  · intro q hq
    refine ⟨(E.vec q hq).1, ?_⟩
    show μ4 (st+3*(M+k)+q) = 0 ∨ μ4 (st+3*(M+k)+q) = 1
    rw [hμv]; exact (E.vec q hq).2
  · intro q hq
    refine ⟨(E.gT q hq).1, ?_⟩
    show μ4 (g1+q*(M+k)+T) = 0 ∨ μ4 (g1+q*(M+k)+T) = 1
    rw [hμg1T q hq]; exact (E.gT q hq).2
  · intro q hq
    refine ⟨(E.gS q hq).1, ?_⟩
    show μ4 (g1+q*(M+k)+S) = 0 ∨ μ4 (g1+q*(M+k)+S) = 1
    rw [hμg1S q hq]; exact (E.gS q hq).2
  · intro q hq
    refine ⟨(E.gS2 q hq).1, ?_⟩
    show μ4 (g2+q*(M+k)+S) = 0 ∨ μ4 (g2+q*(M+k)+S) = 1
    rw [hμg2S q hq]; exact (E.gS2 q hq).2
  rintro σ' r' ⟨hr, hl, h7, v4, v5, v6, vlow, vhigh⟩
  dsimp only at v4 v5 v6 vlow vhigh
  have hl' : ∀ y, y ≠ 7 → y ≠ 10 → y ≠ 14 → y ≠ 15 → y ≠ 22 → y ≠ 23 → σ'.loc y = σ2.loc y :=
    fun y h1 h2 h3 h4 h5 h6 => by
      rw [hl y h1 h2 h5 h6]
      simp [Function.update_apply, h3, h4]
  refine ⟨hr, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h7, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m0]
  · rw [hl' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m1]
  · rw [hl' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m2]
  · rw [hl' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m3]
  · rw [hl' 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m4]
  · rw [hl' 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m5]
  · rw [hl' 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m6]
  · rw [hl' 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m12]
  · rw [hl' 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m13]
  · rw [hl' 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a8]
  · rw [vlow _ (by omega)]; exact hμ1
  · rw [vlow _ (by omega)]; exact hμ2
  · rw [vlow _ (by omega)]; exact hμ3
  · intro q hq
    rw [v4 q hq, hμv, hμg1T q hq]
  · intro q hq
    have e : st+3*(M+k)+M+q = st+3*(M+k)+(M+q) := by ring
    rw [v5 q hq, e, hμv, ← e, hμg1S q hq]
  · intro q hq
    have e : st+3*(M+k)+2*M+q = st+3*(M+k)+(2*M+q) := by ring
    rw [v6 q hq, e, hμv, ← e, hμg2S q hq]
  · intro z h1 h2 h3 h4
    rw [vlow z h1]; exact hμo z h2 h3 h4
  · intro z hz
    rw [vhigh z hz]; exact hμo z (by omega) (by omega) (by omega)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillStepGlue` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F4: the loop invariant and the round's math
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wf4_trunc_dig (c j p : ℕ) :
    l2wbvDig (c/12^j*12^j) p = if p < j then 0 else l2wbvDig c p := by
  unfold l2wbvDig
  obtain ⟨q, hq⟩ : ∃ q, q = c/12^j := ⟨_, rfl⟩
  rw [← hq]
  by_cases h : p < j
  · rw [if_pos h]
    obtain ⟨e, he⟩ : ∃ e, j = p+e+1 := ⟨j-p-1, by omega⟩
    subst he
    have h1 : q*12^(p+e+1)/12^p = q*12^(e+1) := by
      rw [show 12^(p+e+1) = 12^p*12^(e+1) by ring, mul_comm (12^p) (12^(e+1)), ← mul_assoc,
        Nat.mul_div_cancel _ (by positivity)]
    rw [h1, pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_mod_left _ _
  · rw [if_neg h]
    obtain ⟨e, he⟩ : ∃ e, p = j+e := ⟨p-j, by omega⟩
    subst he
    have h1 : q*12^j/12^(j+e) = c/12^(j+e) := by
      rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel _ (pow_pos (by norm_num) j), hq]
    rw [h1]

theorem l2wf4_span {live : Set ℤ} {b n j : ℕ} (h : oracleLightDenseSpan live (b:ℤ) (n:ℤ)) (hj : j < n) :
    ((b+j : ℕ) : ℤ) ∈ live := by
  have := h j (by positivity) (by exact_mod_cast hj)
  push_cast; exact this

theorem l2wf4_F1 (d : ℕ) : ((l2wf4F1 d : ℕ) : ℤ) = if d = 8 ∨ d = 11 then 1 else 0 := by
  unfold l2wf4F1; split_ifs <;> simp
theorem l2wf4_F2 (d : ℕ) : ((l2wf4F2 d : ℕ) : ℤ) = if d%3 ≠ 0 then 1 else 0 := by
  unfold l2wf4F2; split_ifs <;> simp
theorem l2wf4_F3 (d : ℕ) : ((l2wf4F3 d : ℕ) : ℤ) = if d%3 ≠ 2 then 1 else 0 := by
  unfold l2wf4F3; split_ifs <;> simp

theorem l2wf4_round_math {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    {side : Bool} {si sj mL mR : ℕ} {μ : ℕ → ℤ} {live : Set ℤ} {pr fp st g1 g2 top c ci pn po n : ℕ}
    (hG1 : L2WGamma1At x hp μ live g1 top) (hG2 : L2WGammaAt x hp μ live g2 top)
    (hPr : L2WBVFillPrepAt x hp plan side si sj mL mR μ live pr fp)
    (hSt : L2WBVFillStateAt x hp side mL mR ci μ live st)
    (htop : top ≤ st) (hfp : fp ≤ st) (hsp : st+l2wbvStateSize x hp ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h16 : 16 ≤ lim.word)
    (hpn1 : μ (pr+1) = pn) (hpo1 : μ (pr+2) = po)
    (hn : n < mid x hp+outer x hp)
    (hdigs : ∀ p' < mid x hp+outer x hp, l2wbvDig ci p' = if p' < n then 0 else l2wbvDig c p') :
    ∃ T S, L2f4Env lim μ live (mid x hp) (outer x hp) g1 g2 pr st n pn po T S (l2wbvDig c n) ∧
      ∀ μ', L2f4Writes μ μ' (mid x hp) (outer x hp) g1 g2 st n T S (l2wbvDig c n) →
        ∀ ci', (∀ p' < mid x hp+outer x hp,
          l2wbvDig ci' p' = if p' = n then l2wf4Nd (l2wbvDig c n) else l2wbvDig ci p') →
        L2WBVFillStateAt x hp side mL mR ci' μ' live st := by
  have hWdef : pcW x hp = mid x hp+outer x hp := rfl
  obtain ⟨p2,pn',po',sv,rg,nR,hSeg,hSp,o1,o2,o3,o4,o5,o6,s1,s2,s3,s4,s5,h2,hpnT,hpoT,hex,hsv,hreg,hrow⟩ := hPr
  have e1 : μ (pr+1) = (pn' : ℤ) := by have := hSeg 1 (by simp); simpa using this
  have e2 : μ (pr+2) = (po' : ℤ) := by have := hSeg 2 (by simp); simpa using this
  have hpn' : pn' = pn := by rw [hpn1] at e1; exact_mod_cast e1.symm
  have hpo' : po' = po := by rw [hpo1] at e2; exact_mod_cast e2.symm
  subst hpn' hpo'
  obtain ⟨T, hTW, hT⟩ := hpnT n hn
  obtain ⟨S, hSW, hS⟩ := hpoT n hn
  have hSt0 := hSt
  obtain ⟨hsp0,hdg,hN4,hO3,hbit,hex0⟩ := hSt
  have hdn := hdigs n hn
  rw [if_neg (lt_irrefl n)] at hdn
  have hzn := Nat.zero_le (nR*(mid x hp+outer x hp+2))
  have hsz : l2wbvStateSize x hp = 4*(mid x hp+outer x hp)+mid x hp := rfl
  have hspan : ∀ j, j < 4*(mid x hp+outer x hp)+mid x hp → ((st+j : ℕ) : ℤ) ∈ live := fun j hj =>
    l2wf4_span (by rw [hsz] at hsp0; exact_mod_cast hsp0) hj
  have hg1 := hG1.2.1
  have hg2 := hG2.2.1
  rw [hWdef] at hg1 hg2
  have hsp' : st+4*(mid x hp+outer x hp)+mid x hp ≤ lim.space := by rw [hsz] at hsp; omega
  have hgc1 : ∀ q t, q < mid x hp → t < mid x hp+outer x hp →
      ((g1+q*(mid x hp+outer x hp)+t : ℕ) : ℤ) ∈ live ∧
      (μ (g1+q*(mid x hp+outer x hp)+t) = 0 ∨ μ (g1+q*(mid x hp+outer x hp)+t) = 1) := by
    intro q t hq ht
    have hv := hG1.1 ⟨q,hq⟩ ⟨t,ht⟩
    simp only [hWdef] at hv
    refine ⟨?_, by rw [hv]; exact l2wf4_zmod01 _⟩
    have := l2wf4_span (live := live) (b := g1) (n := mid x hp*(mid x hp+outer x hp)) (j := q*(mid x hp+outer x hp)+t)
      (by have := hG1.2.2; rw [hWdef] at this; exact_mod_cast this) (l2wf4_gt hq ht)
    rwa [← Nat.add_assoc] at this
  have hgc2 : ∀ q t, q < outer x hp → t < mid x hp+outer x hp →
      ((g2+q*(mid x hp+outer x hp)+t : ℕ) : ℤ) ∈ live ∧
      (μ (g2+q*(mid x hp+outer x hp)+t) = 0 ∨ μ (g2+q*(mid x hp+outer x hp)+t) = 1) := by
    intro q t hq ht
    have hv := hG2.1 ⟨q,hq⟩ ⟨t,ht⟩
    simp only [hWdef] at hv
    refine ⟨?_, by rw [hv]; exact l2wf4_zmod01 _⟩
    have := l2wf4_span (live := live) (b := g2) (n := outer x hp*(mid x hp+outer x hp)) (j := q*(mid x hp+outer x hp)+t)
      (by have := hG2.2.2; rw [hWdef] at this; exact_mod_cast this) (l2wf4_gt hq ht)
    rwa [← Nat.add_assoc] at this
  refine ⟨T, S, ?_, ?_⟩
  · exact ⟨hsw, h16, hn, hsp', (by omega), (by omega), (by omega), hpn1, hpo1,
      l2wf4_span (b := pr) (n := 6) (j := 1) (by exact_mod_cast hSp) (by norm_num),
      l2wf4_span (b := pr) (n := 6) (j := 2) (by exact_mod_cast hSp) (by norm_num),
      (by omega), (by omega),
      l2wf4_span (b := pn') (n := mid x hp+outer x hp) (j := n) (by exact_mod_cast s2) hn,
      l2wf4_span (b := po') (n := mid x hp+outer x hp) (j := n) (by exact_mod_cast s3) hn,
      hT, hS, hTW, hSW,
      (by rw [hdg n hn, hdn]),
      l2wf4_dig_lt c n,
      hspan n (by omega),
      (by have := hspan ((mid x hp+outer x hp)+T) (by omega); rwa [← Nat.add_assoc] at this),
      (by have := hspan (2*(mid x hp+outer x hp)+S) (by omega); rwa [← Nat.add_assoc] at this),
      fun q hq => ⟨by have := hspan (3*(mid x hp+outer x hp)+q) (by omega); rwa [← Nat.add_assoc] at this,
        hbit q (by omega)⟩,
      fun q hq => hgc1 q T hq hTW, fun q hq => hgc1 q S hq hSW, fun q hq => hgc2 q S hq hSW⟩
  · intro μ' hW ci' hrel
    obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8⟩ := hW
    refine l2wf4_step_state (c := ci) (c' := ci') (pn := pn') (po := po') (p := n) (T := T) (S := S)
      hG1 hG2 hSt0 hn hT hTW hS hSW hex (fun p' hp' => by rw [hrel p' hp', hdn])
      (by rw [hdn]; exact w1) (by rw [hdn]; exact w2) (by rw [hdn]; exact w3)
      (fun q hq => by rw [hdn]; have := w4 q hq; rwa [l2wf4_F1] at this)
      (fun q hq => by rw [hdn]; have := w5 q hq; rwa [l2wf4_F2] at this)
      (fun q hq => by rw [hdn]; have := w6 q hq; rwa [l2wf4_F3] at this) w7 w8
end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillStepLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F4: the carry loop invariant and one iteration
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The loop invariant after `n` rounds. -/
def L2f4Inv (x : OracleInst) (hp : 0 < x.p) (side : Bool) (mL mR c : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (st g1 g2 pr pn po n : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  r = live ∧ L2f4Regs σ.loc (mid x hp) (outer x hp) g1 g2 pr st n pn po ∧
  σ.loc 8 = (if n ≤ l2wbvCarry c then 1 else 0) ∧
  (∀ z, (z < st ∨ st+l2wbvStateSize x hp ≤ z) → σ.mem z = mem z) ∧
  ∃ ci, (∀ p' < mid x hp+outer x hp, l2wbvDig ci p' =
      if n ≤ l2wbvCarry c then (if p' < n then 0 else l2wbvDig c p') else l2wbvDig (c+1) p') ∧
    L2WBVFillStateAt x hp side mL mR ci σ.mem live st

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wf4_loop_step {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} {side : Bool}
    {si sj mL mR : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {pr fp st g1 g2 top c pn po n : ℕ} {σ : State} {r : Set ℤ}
    (hG1 : L2WGamma1At x hp mem live g1 top) (hG2 : L2WGammaAt x hp mem live g2 top)
    (hPr : L2WBVFillPrepAt x hp plan side si sj mL mR mem live pr fp)
    (htop : top ≤ st) (hfp : fp ≤ st) (hsp : st+l2wbvStateSize x hp ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h16 : 16 ≤ lim.word)
    (hpn1 : mem (pr+1) = pn) (hpo1 : mem (pr+2) = po)
    (hc : c+1 < 12^(mid x hp+outer x hp))
    (hn : n ≤ l2wbvCarry c)
    (hI : L2f4Inv x hp side mL mR c mem live st g1 g2 pr pn po n σ r) :
    IEnds lim P d l2wf4Round σ r (160*(mid x hp+outer x hp)+400)
      (L2f4Inv x hp side mL mR c mem live st g1 g2 pr pn po (n+1)) := by
  obtain ⟨hr, hreg, hl8, hout, ci, hdigs, hSt⟩ := hI
  subst hr
  have hcl := l2wf4_carry_lt _ c hc
  have hnW : n < mid x hp+outer x hp := by omega
  have hdig' : ∀ p' < mid x hp+outer x hp, l2wbvDig ci p' = if p' < n then 0 else l2wbvDig c p' := by
    intro p' hp'; rw [hdigs p' hp']; simp [hn]
  have hlow : ∀ z, z < st → σ.mem z = mem z := fun z hz => hout z (Or.inl hz)
  have hG1' := l2wbvG1_mono hG1 (fun z hz => hlow z (by omega)) (Set.Subset.refl r)
  have hG2' := l2wbvG2_mono hG2 (fun z hz => hlow z (by omega)) (Set.Subset.refl r)
  have hPr' := l2wbvPrep_mono hPr (fun z hz => hlow z (by omega)) (Set.Subset.refl r)
  have hpn1' : σ.mem (pr+1) = pn := by
    rw [hlow _ (by obtain ⟨p2,pn',po',sv,rg,nR,-,-,o1,o2,o3,o4,o5,o6,-⟩ := hPr; have := Nat.zero_le (nR*(mid x hp+outer x hp+2)); omega)]
    exact hpn1
  have hpo1' : σ.mem (pr+2) = po := by
    rw [hlow _ (by obtain ⟨p2,pn',po',sv,rg,nR,-,-,o1,o2,o3,o4,o5,o6,-⟩ := hPr; have := Nat.zero_le (nR*(mid x hp+outer x hp+2)); omega)]
    exact hpo1
  obtain ⟨T, S, E, hpost⟩ := l2wf4_round_math (lim := lim) (c := c) (ci := ci) (n := n) (pn := pn) (po := po)
    hG1' hG2' hPr' hSt htop hfp hsp hsw h16 hpn1' hpo1' hnW hdig'
  refine (l2wf4Round_iends (lim := lim) (P := P) (d := d) E hreg).mono le_rfl ?_
  rintro σ' r' ⟨hr', hreg', hl8', hW⟩
  have hcont : ((l2wf4Cont (l2wbvDig c n) : ℕ) : ℤ) = if n+1 ≤ l2wbvCarry c then 1 else 0 := by
    unfold l2wf4Cont
    by_cases h : n < l2wbvCarry c
    · rw [l2wf4_carry_dig c n h]; simp <;> omega
    · have : n = l2wbvCarry c := by omega
      have h2 := l2wf4_carry_ne c
      rw [this]; simp [h2] <;> omega
  refine ⟨hr'.symm ▸ rfl, hreg', by rw [hl8', hcont], ?_, ?_⟩
  · intro z hz
    have hw := hW
    obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8⟩ := hw
    have hsz : l2wbvStateSize x hp = 4*(mid x hp+outer x hp)+mid x hp := rfl
    rcases hz with h | h
    · rw [w7 z (by omega) (by omega) (by omega) (by omega)]; exact hlow z h
    · rw [hsz] at h
      rw [w8 z (by omega)]; exact hout z (Or.inr (by rw [hsz]; exact h))
  · by_cases hlt : n < l2wbvCarry c
    · refine ⟨c/12^(n+1)*12^(n+1), fun p' hp' => ?_, hpost σ'.mem hW _ (fun p' hp' => ?_)⟩
      · rw [l2wf4_trunc_dig]; simp [show n+1 ≤ l2wbvCarry c by omega]
      · rw [l2wf4_trunc_dig, hdig' p' hp', l2wf4_carry_dig c n hlt]
        by_cases h1 : p' = n
        · subst h1; simp [l2wf4Nd]
        · by_cases h2 : p' < n
          · simp [h1, h2, show p' < n+1 by omega]
          · simp [h1, h2, show ¬ p' < n+1 by omega]
    · have hne : n = l2wbvCarry c := by omega
      refine ⟨c+1, fun p' hp' => ?_, hpost σ'.mem hW _ (fun p' hp' => ?_)⟩
      · simp [show ¬ n+1 ≤ l2wbvCarry c by omega]
      · rw [l2wf4_dig_succ, hdig' p' hp', ← hne]
        have h3 := l2wf4_carry_ne c
        rw [← hne] at h3
        by_cases h1 : p' = n
        · subst h1; simp [l2wf4Nd, h3]
        · by_cases h2 : p' < n
          · simp [h1, h2]
          · simp [h1, h2, show ¬ p' = n from h1]

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillStepDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F4: the fill step, native part

`frontierL2WBV_fillStep_done`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def l2wf4Body : Stmt :=
  .set 6 (.op .add (.var 0) (.var 1)) ;; .set 7 (.const 0) ;; .set 8 (.const 1) ;;
  .set 12 (.load (.op .add (.var 4) (.const 1))) ;; .set 13 (.load (.op .add (.var 4) (.const 2))) ;;
  .while (.eq (.var 8) (.const 1)) l2wf4Round ;; .set 0 (.const 0)

def l2wf4Lib (_ : ℕ) : Program := [l2wf4Body]

theorem frontierL2WBV_fillStep_done : type_of% @frontierL2WBV_fillStep := by
  refine fun ps => ⟨{ lib := l2wf4Lib, entry := 0, C := 600, depth := 0, word := (fun _ => 16), word_poly := ?_, spec := ?_ }⟩
  · exact ⟨4, 0, fun pars => by simp [polyBound]⟩
  intro base P hInst lim d x _ hp plan mem live g1 g2 top pr fp st side si sj mL mR c hG1 hG2 hPr hSt hc
    htop hfp htops hfps hsts hdep hsw hword
  have hb0 : P[base+0]? = some l2wf4Body := by
    rw [hInst 0 (by simp [l2wf4Lib])]; simp [l2wf4Lib]
  refine IMeets.of_body hb0 ?_
  unfold l2wf4Body
  have hPr0 := hPr
  obtain ⟨p2,pn,po,sv,rg,nR,hSeg,hSp,o1,o2,o3,o4,o5,o6,-⟩ := hPr
  have hzn := Nat.zero_le (nR*(mid x hp+outer x hp+2))
  have hpn1 : mem (pr+1) = (pn : ℤ) := by have := hSeg 1 (by simp); simpa using this
  have hpo1 : mem (pr+2) = (po : ℤ) := by have := hSeg 2 (by simp); simpa using this
  have rpn : ((pr+1 : ℕ) : ℤ) ∈ live := l2wf4_span (b := pr) (n := 6) (j := 1) (by exact_mod_cast hSp) (by norm_num)
  have rpo : ((pr+2 : ℕ) : ℤ) ∈ live := l2wf4_span (b := pr) (n := 6) (j := 2) (by exact_mod_cast hSp) (by norm_num)
  have hsz : l2wbvStateSize x hp = 4*(mid x hp+outer x hp)+mid x hp := rfl
  have h16 : (16 : ℤ) ≤ lim.word := by exact_mod_cast hword
  have hcl := l2wf4_carry_lt _ c hc
  have hsp' : st+4*(mid x hp+outer x hp)+mid x hp ≤ lim.space := by rw [hsz] at hsts; omega
  have hprst : pr+6 ≤ st := by omega
  have hMk : mid x hp+outer x hp ≤ lim.space := by omega
  have hMkz : ((mid x hp+outer x hp : ℕ) : ℤ) ≤ lim.word := by
    have : ((mid x hp+outer x hp : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hMk
    omega
  have hsw1 : (1 : ℤ) ≤ lim.word := by omega
  have hsw0 : (0 : ℤ) ≤ lim.word := by omega
  have hTt : 600 ≤ 600*(mid x hp+outer x hp+1)*(l2wbvCarry c+1) := by
    have := Nat.zero_le ((mid x hp+outer x hp)*l2wbvCarry c)
    nlinarith
  have hTt2 : (l2wbvCarry c+1)*(160*(mid x hp+outer x hp)+404)+24 ≤
      600*(mid x hp+outer x hp+1)*(l2wbvCarry c+1) := by
    have := Nat.zero_le ((mid x hp+outer x hp)*l2wbvCarry c)
    nlinarith
  show IEnds lim P d _ _ _ (600*(mid x hp+outer x hp+1)*(l2wbvCarry c+1)) _
  generalize 600*(mid x hp+outer x hp+1)*(l2wbvCarry c+1) = Ttot at hTt hTt2 ⊢
  -- W, p, cont
  refine IEnds.l2wf4Set (((mid x hp+outer x hp : ℕ) : ℤ)) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le]
    push_cast at hMkz
    and_intros <;> omega
  · simp [Expr.val, Op.eval, frame]
  refine IEnds.l2wf4Set (0 : ℤ) (by simp [Expr.Safe]; omega) (by simp [Expr.val]) trivial (by simp [Expr.cost]; omega) ?_
  refine IEnds.l2wf4Set (1 : ℤ) (by simp [Expr.Safe]; omega) (by simp [Expr.val]) trivial (by simp [Expr.cost]; omega) ?_
  have hpr1 : pr+1 < lim.space := by omega
  have hpr2 : pr+2 < lim.space := by omega
  have hpr1z : ((pr+1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hpr1
  have hpr2z : ((pr+2 : ℕ) : ℤ) < lim.space := by exact_mod_cast hpr2
  push_cast at hpr1z hpr2z
  have e1 : ((pr : ℤ)+1).toNat = pr+1 := by omega
  have e2 : ((pr : ℤ)+2).toNat = pr+2 := by omega
  refine IEnds.l2wf4Set (pn : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le, Limits.Addr, Function.update_apply]
    and_intros <;> first | trivial | omega
  · simp [Expr.val, Op.eval, frame, Function.update_apply, e1, hpn1]
  · simp [OracleNativeExpressionReads, Expr.val, Op.eval, frame, Function.update_apply]
    have : ((pr : ℤ)+1) = ((pr+1 : ℕ) : ℤ) := by push_cast; ring
    rw [this]; exact rpn
  refine IEnds.l2wf4Set (po : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le, Limits.Addr, Function.update_apply]
    and_intros <;> first | trivial | omega
  · simp [Expr.val, Op.eval, frame, Function.update_apply, e2, hpo1]
  · simp [OracleNativeExpressionReads, Expr.val, Op.eval, frame, Function.update_apply]
    have : ((pr : ℤ)+2) = ((pr+2 : ℕ) : ℤ) := by push_cast; ring
    rw [this]; exact rpo
  have hI0 : ∀ σ : State, σ.mem = mem → L2f4Regs σ.loc (mid x hp) (outer x hp) g1 g2 pr st 0 pn po →
      σ.loc 8 = 1 → L2f4Inv x hp side mL mR c mem live st g1 g2 pr pn po 0 σ live := by
    intro σ hm hreg h8
    refine ⟨rfl, hreg, by simp [h8], fun z _ => by rw [hm], c, fun p' hp' => by simp, ?_⟩
    rw [hm]; exact hSt
  have hword' : 16 ≤ lim.word := h16
  have hcc : (Cond.eq (.var 8) (.const 1)).cost = 3 := rfl
  refine IEnds.seq (Q₁ := fun σ r => L2f4Inv x hp side mL mR c mem live st g1 g2 pr pn po (l2wbvCarry c+1) σ r)
      ((l2wbvCarry c+1)*((Cond.eq (.var 8) (.const 1)).cost+1+(160*(mid x hp+outer x hp)+400))
      +((Cond.eq (.var 8) (.const 1)).cost+1)) ?_ ?_
    (by rw [hcc, show (l2wbvCarry c+1)*(3+1+(160*(mid x hp+outer x hp)+400))+(3+1) =
          (l2wbvCarry c+1)*(160*(mid x hp+outer x hp)+404)+4 by ring]
        simp only [Expr.cost]
        generalize (l2wbvCarry c+1)*(160*(mid x hp+outer x hp)+404) = Z at hTt2 ⊢
        omega)
  · refine IEnds.while (c := Cond.eq (.var 8) (.const 1)) (s := l2wf4Round)
      (Q := fun σ r => L2f4Inv x hp side mL mR c mem live st g1 g2 pr pn po (l2wbvCarry c+1) σ r)
      (fun n σ r => L2f4Inv x hp side mL mR c mem live st g1 g2 pr pn po n σ r)
      (l2wbvCarry c+1) (160*(mid x hp+outer x hp)+400) ?_ ?_ ?_
    · refine hI0 _ rfl ?_ ?_
      · simp [L2f4Regs, frame, Function.update_apply]
      · simp [frame, Function.update_apply]
    · intro n σ r hn hInv
      have hle : n ≤ l2wbvCarry c := by omega
      have h8 := hInv.2.2.1
      rw [if_pos hle] at h8
      refine ⟨⟨trivial, by simp [Expr.Safe]; omega⟩, by simp [Cond.Holds, Expr.val, h8],
        ⟨reads_reg rfl, reads_reg rfl⟩, ?_⟩
      exact l2wf4_loop_step hG1 hG2 hPr0 htop hfp hsts hsw h16 hpn1 hpo1 hc hle hInv
    · intro σ r hInv
      have h8 := hInv.2.2.1
      rw [if_neg (by omega)] at h8
      refine ⟨⟨trivial, by simp [Expr.Safe]; omega⟩, by simp [Cond.Holds, Expr.val, h8],
        ⟨reads_reg rfl, reads_reg rfl⟩, hInv⟩
  · rintro σ r hInv
    obtain ⟨hr, hreg, hl8, hout, ci, hdigs, hSt'⟩ := hInv
    subst hr
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by
      rw [hcc, show (l2wbvCarry c+1)*(3+1+(160*(mid x hp+outer x hp)+400))+(3+1) =
          (l2wbvCarry c+1)*(160*(mid x hp+outer x hp)+404)+4 by ring]
      simp only [Expr.cost]
      generalize (l2wbvCarry c+1)*(160*(mid x hp+outer x hp)+404) = Z at hTt2 ⊢
      omega) ?_
    refine ⟨rfl, hout, ?_⟩
    refine l2wf4_state_congr (c := ci) (fun p' hp' => ?_) hSt'
    rw [hdigs p' hp', if_neg (by omega)]

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBV_fillStep_done

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillPrepRows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the region rows `rows`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The rows `[0, j)` of the region table are written. -/
def L2f2RowsAt (μ μ' : ℕ → ℤ) (r r' : Set ℤ) (rg W j : ℕ) (mask cN cO : ℕ → ℕ) : Prop :=
  (∀ z, (z < rg ∨ rg+j*(W+2) ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
  ∀ q < j, (∀ t < W, μ' (rg+q*(W+2)+t) = ((l2gBit (mask q) t : ℕ) : ℤ) ∧ ((rg+q*(W+2)+t : ℕ) : ℤ) ∈ r') ∧
    (μ' (rg+q*(W+2)+W) = ((cN q : ℕ) : ℤ) ∧ ((rg+q*(W+2)+W : ℕ) : ℤ) ∈ r') ∧
    (μ' (rg+q*(W+2)+W+1) = ((cO q : ℕ) : ℤ) ∧ ((rg+q*(W+2)+W+1 : ℕ) : ℤ) ∈ r')

theorem l2f2_rows_step {μ μ2 μ1 μ3 μ4 : ℕ → ℤ} {r r2 r1 : Set ℤ} {rg W j : ℕ} {mask cN cO : ℕ → ℕ}
    (hRow : L2f2RowsAt μ μ2 r r2 rg W j mask cN cO)
    (hR : GWr μ2 μ1 r2 r1 (rg+j*(W+2)) W (fun t => ((l2gBit (mask j) t : ℕ) : ℤ)))
    (h3 : μ3 (rg+j*(W+2)+W) = ((cN j : ℕ) : ℤ)) (o3 : ∀ y, y ≠ rg+j*(W+2)+W → μ3 y = μ1 y)
    (h4 : μ4 (rg+j*(W+2)+W+1) = ((cO j : ℕ) : ℤ)) (o4 : ∀ y, y ≠ rg+j*(W+2)+W+1 → μ4 y = μ3 y) :
    L2f2RowsAt μ μ4 r (insert ((rg+j*(W+2)+W+1 : ℕ) : ℤ) (insert ((rg+j*(W+2)+W : ℕ) : ℤ) r1)) rg W (j+1)
      mask cN cO := by
  obtain ⟨a1,a2,a3⟩ := hRow
  obtain ⟨b1,b2,b3,b4⟩ := hR
  have hsub : r ⊆ insert ((rg+j*(W+2)+W+1 : ℕ) : ℤ) (insert ((rg+j*(W+2)+W : ℕ) : ℤ) r1) :=
    (a2.trans b3).trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
  have hmono : ∀ x : ℤ, x ∈ r1 → x ∈ insert ((rg+j*(W+2)+W+1 : ℕ) : ℤ) (insert ((rg+j*(W+2)+W : ℕ) : ℤ) r1) :=
    fun x hx => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)
  have hmono2 : ∀ x : ℤ, x ∈ r2 → x ∈ insert ((rg+j*(W+2)+W+1 : ℕ) : ℤ) (insert ((rg+j*(W+2)+W : ℕ) : ℤ) r1) :=
    fun x hx => hmono x (b3 hx)
  have hj1 : (j+1)*(W+2) = j*(W+2)+(W+2) := by ring
  refine ⟨fun z hz => ?_, hsub, fun q hq => ?_⟩
  · rw [hj1] at hz
    rw [o4 z (by omega), o3 z (by omega), b2 z (by omega)]
    exact a1 z (by omega)
  · by_cases hqj : q = j
    · subst hqj
      refine ⟨fun t ht => ⟨?_,hmono _ (b4 t ht)⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
      · rw [o4 _ (by omega), o3 _ (by omega)]; exact b1 t ht
      · rw [o4 _ (by omega)]; exact h3
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact h4
      · exact Set.mem_insert _ _
    · have hqj' : q < j := by omega
      obtain ⟨c1,c2,c3⟩ := a3 q hqj'
      have e1 : (q+1)*(W+2) ≤ j*(W+2) := Nat.mul_le_mul_right _ hqj'
      have e2 : (q+1)*(W+2) = q*(W+2)+(W+2) := by ring
      refine ⟨fun t ht => ?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
      · obtain ⟨d1,d2⟩ := c1 t ht
        refine ⟨?_,hmono2 _ d2⟩
        rw [o4 _ (by omega), o3 _ (by omega), b2 _ (by omega)]; exact d1
      · rw [o4 _ (by omega), o3 _ (by omega), b2 _ (by omega)]; exact c2.1
      · exact hmono2 _ c2.2
      · rw [o4 _ (by omega), o3 _ (by omega), b2 _ (by omega)]; exact c3.1
      · exact hmono2 _ c3.2

set_option maxHeartbeats 8000000 in
theorem l2f2Rows_imeets {lim : Limits} {P : Program} {d p pB : ℕ} (hP : P[p]? = some (l2f2RowsBody pB))
    (hB : P[pB]? = some l2gBitsBody) (hd : d < lim.depth)
    {μ : ℕ → ℤ} {r : Set ℤ} {rp rc rg W pw cn co : ℕ} {mask cN cO : ℕ → ℕ}
    (hmask : ∀ q < rc, μ (rp+3*q) = ((mask q : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ r)
    (hmask2 : ∀ q, mask q < 2^W)
    (hcN : ∀ q < rc, μ (rp+3*q+cn) = ((cN q : ℕ) : ℤ) ∧ ((rp+3*q+cn : ℕ) : ℤ) ∈ r)
    (hcO : ∀ q < rc, μ (rp+3*q+co) = ((cO q : ℕ) : ℤ) ∧ ((rp+3*q+co : ℕ) : ℤ) ∈ r)
    (hcn : cn ≤ 2) (hco : co ≤ 2)
    (hpw : GRd μ r pw W (fun t => ((2^t : ℕ) : ℤ)))
    (hpwd : pw+W ≤ rg ∨ rg+rc*(W+2) ≤ pw) (hpws : pw+W ≤ lim.space) (l1 : rp+3*rc+2 ≤ rg) (l3 : rg+rc*(W+2) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^W : ℕ) : ℤ) ≤ lim.word) (h3 : (3 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(rp : ℤ),(rc : ℤ),(rg : ℤ),(W : ℤ),(pw : ℤ),(cn : ℤ),(co : ℤ)] μ r
      (rc*(32*W+100)+20)
      fun _ μ' r' => L2f2RowsAt μ μ' r r' rg W rc mask cN cO := by
  refine IMeets.of_body hP ?_
  unfold l2f2RowsBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have h3' : ((3 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast h3
  have h2' : ((2 : ℕ) : ℤ) ≤ lim.word := by have : (2:ℤ) ≤ 3 := by norm_num
                                            exact_mod_cast this.trans h3
  have h1' : ((1 : ℕ) : ℤ) ≤ lim.word := by have : (1:ℤ) ≤ 3 := by norm_num
                                            exact_mod_cast this.trans h3
  set σ0 : State := ⟨frame [(rp : ℤ),(rc : ℤ),(rg : ℤ),(W : ℤ),(pw : ℤ),(cn : ℤ),(co : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = rp := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = rc := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = rg := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = W := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = pw := by simp [hσ0,frame]
  have f5 : σ0.loc 5 = cn := by simp [hσ0,frame]
  have f6 : σ0.loc 6 = co := by simp [hσ0,frame]
  refine IEnds.l2vsSeq (T₁ := rc*(32*W+100)+10) (Q₁ := fun σ' r' => L2f2RowsAt μ σ'.mem r r' rg W rc mask cN cO)
    ?_ ?_ (by omega)
  · refine IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = rp ∧ σ'.loc 1 = rc ∧ σ'.loc 2 = rg ∧ σ'.loc 3 = W ∧
        σ'.loc 4 = pw ∧ σ'.loc 5 = cn ∧ σ'.loc 6 = co ∧ L2f2RowsAt μ σ'.mem r r' rg W j mask cN cO) rc
      (fun _ => 32*W+90) ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨by simpa [Function.update_apply] using f0,by simpa [Function.update_apply] using f1,
        by simpa [Function.update_apply] using f2,by simpa [Function.update_apply] using f3,
        by simpa [Function.update_apply] using f4,by simpa [Function.update_apply] using f5,
        by simpa [Function.update_apply] using f6,fun z _ => rfl,subset_rfl,fun q hq => absurd hq (by omega)⟩
    · rintro j σ2 r2 hj h7 ⟨i0,i1,i2,i3,i4,i5,i6,hRow⟩
      have hjW : (j+1)*(W+2) ≤ rc*(W+2) := Nat.mul_le_mul_right _ (by omega)
      have hj1 : (j+1)*(W+2) = j*(W+2)+(W+2) := by ring
      obtain ⟨hr1,hr2,hr3⟩ := hRow
      refine IEnds.setG (x := 8) (z := ((rg+j*(W+2) : ℕ) : ℤ))
        (ESR.addN (ESR.var i2) (ESR.mulN (ESR.var h7) (ESR.addN (ESR.var i3) (ESR.const (n := 2) h2')
          (hW _ (by omega))) (hW _ (by omega))) (hW _ (by omega))) (by simp only [Expr.cost]; omega)
        fun σ3 h8 hl3 hm3 => ?_
      have m0 : σ3.loc 0 = rp := by rw [hl3 0 (by omega)]; exact i0
      have m2 : σ3.loc 2 = rg := by rw [hl3 2 (by omega)]; exact i2
      have m3 : σ3.loc 3 = W := by rw [hl3 3 (by omega)]; exact i3
      have m4 : σ3.loc 4 = pw := by rw [hl3 4 (by omega)]; exact i4
      have m5 : σ3.loc 5 = cn := by rw [hl3 5 (by omega)]; exact i5
      have m6 : σ3.loc 6 = co := by rw [hl3 6 (by omega)]; exact i6
      have m7 : σ3.loc 7 = j := by rw [hl3 7 (by omega)]; exact h7
      have hm3' : σ3.mem = σ2.mem := hm3
      have hlow : ∀ z, z < rg → σ2.mem z = μ z := fun z hz => hr1 z (Or.inl hz)
      have hmj := hmask j hj
      have hmem9 : σ3.mem (rp+3*j) = ((mask j : ℕ) : ℤ) := by rw [hm3', hlow _ (by omega)]; exact hmj.1
      have hlive9 : ((rp+3*j : ℕ) : ℤ) ∈ r2 := hr2 hmj.2
      refine IEnds.setG (x := 9) (z := ((mask j : ℕ) : ℤ))
        (ESR.load (ESR.addN (ESR.var m0) (ESR.mulN (ESR.const (n := 3) h3') (ESR.var m7) (hW _ (by omega)))
          (hW _ (by omega))) (by omega) hmem9 hlive9) (by simp only [Expr.cost]; omega)
        fun σ4 h9 hl4 hm4 => ?_
      have n0 : σ4.loc 0 = rp := by rw [hl4 0 (by omega)]; exact m0
      have n2 : σ4.loc 2 = rg := by rw [hl4 2 (by omega)]; exact m2
      have n3 : σ4.loc 3 = W := by rw [hl4 3 (by omega)]; exact m3
      have n4 : σ4.loc 4 = pw := by rw [hl4 4 (by omega)]; exact m4
      have n5 : σ4.loc 5 = cn := by rw [hl4 5 (by omega)]; exact m5
      have n6 : σ4.loc 6 = co := by rw [hl4 6 (by omega)]; exact m6
      have n7 : σ4.loc 7 = j := by rw [hl4 7 (by omega)]; exact m7
      have n8 : σ4.loc 8 = ((rg+j*(W+2) : ℕ) : ℤ) := by rw [hl4 8 (by omega)]; exact h8
      have hm4' : σ4.mem = σ2.mem := hm4.trans hm3'
      have hpw2 : GRd σ4.mem r2 pw W (fun t => ((2^t : ℕ) : ℤ)) := by
        intro t ht
        have := hpw t ht
        rw [hm4']
        have hz : pw+t < rg ∨ rg+rc*(W+2) ≤ pw+t := by omega
        refine ⟨?_,hr2 this.2⟩
        rw [hr1 _ (by omega)]; exact this.1
      have hA : ESR lim σ4 r2 (v 9) ((mask j : ℕ) : ℤ) := ESR.var h9
      have hrow : ((rg+j*(W+2) : ℕ) : ℤ) = ((rg+j*(W+2) : ℕ) : ℤ) := rfl
      refine IEnds.l2gCallS (x := 10) (vals := [((mask j : ℕ) : ℤ),(pw : ℤ),((rg+j*(W+2) : ℕ) : ℤ),(W : ℤ)])
        (T' := 32*W+6) (R := fun _ μ' r' => GWr σ4.mem μ' r2 r' (rg+j*(W+2)) W
          (fun t => ((l2gBit (mask j) t : ℕ) : ℤ)))
        (l2gBits_imeets hB (hmask2 j) hpw2 (by omega) (by omega) (by omega) hsw hw)
        (.cons hA (.cons (ESR.var n4) (.cons (ESR.var n8) (.cons (ESR.var n3) .nil)))) hd
        (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
      rintro ret μ1 r1 hR
      have q0 : (Function.update σ4.loc 10 ret) 0 = rp := by simp [Function.update_apply, n0]
      have i1' : σ4.loc 1 = rc := by rw [hl4 1 (by omega), hl3 1 (by omega)]; exact i1
      have q2 : (Function.update σ4.loc 10 ret) 2 = rg := by simp [Function.update_apply, n2]
      have q3 : (Function.update σ4.loc 10 ret) 3 = W := by simp [Function.update_apply, n3]
      have q4 : (Function.update σ4.loc 10 ret) 4 = pw := by simp [Function.update_apply, n4]
      have q5 : (Function.update σ4.loc 10 ret) 5 = cn := by simp [Function.update_apply, n5]
      have q6 : (Function.update σ4.loc 10 ret) 6 = co := by simp [Function.update_apply, n6]
      have q7 : (Function.update σ4.loc 10 ret) 7 = j := by simp [Function.update_apply, n7]
      have q8 : (Function.update σ4.loc 10 ret) 8 = ((rg+j*(W+2) : ℕ) : ℤ) := by
        simp [Function.update_apply, n8]
      have hRn : GWr σ2.mem μ1 r2 r1 (rg+j*(W+2)) W (fun t => ((l2gBit (mask j) t : ℕ) : ℤ)) := by
        rw [← hm4']; exact hR
      have hcn' := hcN j hj
      have hco' := hcO j hj
      have e1 : μ1 (rp+3*j+cn) = ((cN j : ℕ) : ℤ) := by
        rw [hRn.2.1 _ (Or.inl (by omega)), hlow _ (by omega)]; exact hcn'.1
      have e2 : μ1 (rp+3*j+co) = ((cO j : ℕ) : ℤ) := by
        rw [hRn.2.1 _ (Or.inl (by omega)), hlow _ (by omega)]; exact hco'.1
      have l1' : ((rp+3*j+cn : ℕ) : ℤ) ∈ r1 := hRn.2.2.1 (hr2 hcn'.2)
      have l2' : ((rp+3*j+co : ℕ) : ℤ) ∈ r1 := hRn.2.2.1 (hr2 hco'.2)
      refine IEnds.storeG (b := rg+j*(W+2)+W)
        (ESR.addN (za := rg+j*(W+2)) (zb := W) (ESR.var q8) (ESR.var q3) (hW _ (by omega)))
        (ESR.load (ESR.addN (za := rp+3*j) (zb := cn)
          (ESR.addN (za := rp) (zb := 3*j) (ESR.var q0)
            (ESR.mulN (za := 3) (zb := j) (ESR.const (n := 3) h3') (ESR.var q7) (hW _ (by omega)))
            (hW _ (by omega))) (ESR.var q5) (hW _ (by omega))) (by omega) e1 l1')
        (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ6 hl6 hm6 ho6 => ?_
      refine IEnds.l2vsStoreL (b := rg+j*(W+2)+W+1)
        (ESR.addN (za := rg+j*(W+2)+W) (zb := 1)
          (ESR.addN (za := rg+j*(W+2)) (zb := W) (ESR.var (by rw [hl6]; exact q8)) (ESR.var (by rw [hl6]; exact q3))
            (hW _ (by omega))) (ESR.const (n := 1) h1') (hW _ (by omega)))
        (ESR.load (ESR.addN (za := rp+3*j) (zb := co)
          (ESR.addN (za := rp) (zb := 3*j) (ESR.var (by rw [hl6]; exact q0))
            (ESR.mulN (za := 3) (zb := j) (ESR.const (n := 3) h3') (ESR.var (by rw [hl6]; exact q7))
              (hW _ (by omega))) (hW _ (by omega))) (ESR.var (by rw [hl6]; exact q6)) (hW _ (by omega)))
          (by omega) (show σ6.mem (rp+3*j+co) = ((cO j : ℕ) : ℤ) by rw [ho6 _ (by omega)]; exact e2) (Set.mem_insert_of_mem _ l2'))
        (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ7 hl7 hm7 ho7 => ?_
      refine ⟨by rw [hl7, hl6]; exact q7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show (Function.update σ7.loc 7 ((j : ℤ)+1)) 0 = _
        rw [Function.update_of_ne (by omega), hl7, hl6]; exact q0
      · show (Function.update σ7.loc 7 ((j : ℤ)+1)) 1 = _
        rw [Function.update_of_ne (by omega), hl7, hl6]; simp [Function.update_apply, i1']
      · show (Function.update σ7.loc 7 ((j : ℤ)+1)) 2 = _
        rw [Function.update_of_ne (by omega), hl7, hl6]; exact q2
      · show (Function.update σ7.loc 7 ((j : ℤ)+1)) 3 = _
        rw [Function.update_of_ne (by omega), hl7, hl6]; exact q3
      · show (Function.update σ7.loc 7 ((j : ℤ)+1)) 4 = _
        rw [Function.update_of_ne (by omega), hl7, hl6]; exact q4
      · show (Function.update σ7.loc 7 ((j : ℤ)+1)) 5 = _
        rw [Function.update_of_ne (by omega), hl7, hl6]; exact q5
      · show (Function.update σ7.loc 7 ((j : ℤ)+1)) 6 = _
        rw [Function.update_of_ne (by omega), hl7, hl6]; exact q6
      · show L2f2RowsAt μ σ7.mem r _ rg W (j+1) mask cN cO
        exact l2f2_rows_step (μ2 := σ2.mem) (μ1 := μ1) (μ3 := σ6.mem) (μ4 := σ7.mem) ⟨hr1,hr2,hr3⟩ hRn hm6
          (fun y hy => ho6 y hy) hm7 (fun y hy => ho7 y hy)
    · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i5,i6,hRow⟩
      exact hRow
    · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,i4,i5,i6,hRow⟩
      exact ⟨trivial,by simpa using i1,trivial⟩
    · exact hW _ (by omega)
    · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have := Nat.mul_le_mul_left rc (show 1+(32*W+90)+7 ≤ 32*W+100 by omega)
      omega
  · rintro σ' r' hq
    refine IEnds.l2vsSetL (x := 0) (z := 0) (ESR.const (n := 0) (by omega)) (by simp only [Expr.cost]; omega) ?_
    intro σ'' h0 hl hm'
    rw [hm']; exact hq

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillPrepMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the prep tables, math facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem l2wf2_bit_eq (nv c : ℕ) : l2gBit nv c = if nv.testBit c then 1 else 0 := by
  unfold l2gBit
  have h : nv.testBit c = decide (nv / 2^c % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  have h1 : nv / 2^c % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases hb : nv.testBit c = true
  · rw [hb] at h ⊢
    have : nv / 2^c % 2 = 1 := by simpa using h.symm
    simp [this]
  · have hb' : nv.testBit c = false := by simpa using hb
    rw [hb'] at h ⊢
    have : ¬ nv / 2^c % 2 = 1 := by simpa using h.symm
    simp; omega

/-- The set bits of `nv` below `W`, descending. -/
def l2wf2Ones (nv W : ℕ) : List ℕ := (List.range W).reverse.filter fun c => nv.testBit c
/-- The clear bits of `nv` below `W`, descending. -/
def l2wf2Zeros (nv W : ℕ) : List ℕ := (List.range W).reverse.filter fun c => !nv.testBit c

theorem l2wf2_ones {M k : ℕ} (Q : WalshBandBlock M k) :
    l2wf2Ones (siteMask Q.val) (M+k) = (retainedIndices Q.val).map Fin.val := by
  unfold l2wf2Ones retainedIndices
  rw [List.map_reverse,List.filter_reverse,← List.map_coe_finRange_eq_range,List.filter_map]
  congr 2
  refine List.filter_congr fun j _ => ?_
  simp only [Function.comp,l2wpm_testBit]
  by_cases h : j ∈ Q.val <;> simp [h]

theorem l2wf2_zeros {M k : ℕ} (Q : WalshBandBlock M k) :
    l2wf2Zeros (siteMask Q.val) (M+k) = (retainedIndices Q.valᶜ).map Fin.val := by
  unfold l2wf2Zeros retainedIndices
  rw [List.map_reverse,List.filter_reverse,← List.map_coe_finRange_eq_range,List.filter_map]
  congr 2
  refine List.filter_congr fun j _ => ?_
  simp only [Function.comp,l2wpm_testBit,Finset.mem_compl]
  by_cases h : j ∈ Q.val <;> simp [h]

theorem l2wf2_ones_length {M k : ℕ} (Q : WalshBandBlock M k) :
    (l2wf2Ones (siteMask Q.val) (M+k)).length = M := by
  rw [l2wf2_ones, List.length_map, retainedIndices_length, Q.property]

theorem l2wf2_zeros_length {M k : ℕ} (Q : WalshBandBlock M k) :
    (l2wf2Zeros (siteMask Q.val) (M+k)).length = k := by
  rw [l2wf2_zeros, List.length_map, retainedIndices_length, Finset.card_compl, Fintype.card_fin, Q.property]
  omega

theorem l2wf2_loc_inl {M k : ℕ} (Q : WalshBandBlock M k) (j : Fin M) :
    (binaryLocatorIndex M k Q (.inl j)).val = (l2wf2Ones (siteMask Q.val) (M+k)).getD j.val 0 := by
  have hl : j.val < (retainedIndices Q.val).length := by
    rw [retainedIndices_length, Q.property]; exact j.2
  rw [l2wf2_ones, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl]
  rfl

theorem l2wf2_loc_inr {M k : ℕ} (Q : WalshBandBlock M k) (j : Fin k) :
    (binaryLocatorIndex M k Q (.inr j)).val = (l2wf2Zeros (siteMask Q.val) (M+k)).getD j.val 0 := by
  have hl : j.val < (retainedIndices Q.valᶜ).length := by
    rw [retainedIndices_length, Finset.card_compl, Fintype.card_fin, Q.property]; have := j.2; omega
  rw [l2wf2_zeros, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl]
  rfl

theorem l2wf2_siteMask_wwi {N : ℕ} (s : Finset (Fin N)) :
    siteMask s = (walshWordIndex N (fun i => decide (i ∈ s))).val := by
  rw [l2wpm_siteMask_eq]
  simp only [walshWordIndex,Equiv.trans_apply,Equiv.arrowCongr_apply,finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> simp [h] <;> rfl

theorem l2wf2_siteBit {N : ℕ} (s : Finset (Fin N)) (t : Fin N) :
    l2gBit (siteMask s) t.val = if t ∈ s then 1 else 0 := by
  rw [l2wf2_bit_eq, l2wf2_siteMask_wwi, walshWordIndex_testBit]
  by_cases h : t ∈ s <;> simp [h]

theorem l2wf2_shiftBit {M : ℕ} (v : Fin M → ZMod 2) (q : Fin M) :
    l2gBit (shiftRank M v) q.val = (v q).val := by
  unfold shiftRank
  rw [l2wf2_bit_eq, walshWordIndex_testBit]
  have hv : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hv (v q) with h | h
  · simp [h, walshBitEquiv]
  · simp [h, walshBitEquiv]; rfl

theorem l2wf2_shiftRank_lt {M : ℕ} (v : Fin M → ZMod 2) : shiftRank M v < 2^M :=
  (walshWordIndex M _).isLt

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillPrepList` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the prefix lists of the compaction scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

/-- The first `j` positions of the descending scan. -/
def l2f2Scan (W j : ℕ) : List ℕ := (List.range W).reverse.take j

theorem l2f2Scan_succ (W j : ℕ) (hj : j < W) : l2f2Scan W (j+1) = l2f2Scan W j ++ [W-1-j] := by
  unfold l2f2Scan
  rw [List.take_add_one]
  have : (List.range W).reverse[j]? = some (W-1-j) := by
    rw [List.getElem?_reverse (by simpa using hj)]
    simp [List.getElem?_range, show W-1-j < W by omega]
  rw [this]; rfl

theorem l2f2Scan_length (W j : ℕ) (hj : j ≤ W) : (l2f2Scan W j).length = j := by
  unfold l2f2Scan; simp; omega

theorem l2f2Scan_full (W : ℕ) : l2f2Scan W W = (List.range W).reverse := by
  unfold l2f2Scan; exact List.take_of_length_le (by simp)

/-- The set bits among the first `j` scanned. -/
def l2f2P1 (bt : ℕ → Bool) (W j : ℕ) : List ℕ := (l2f2Scan W j).filter fun c => bt c
def l2f2P0 (bt : ℕ → Bool) (W j : ℕ) : List ℕ := (l2f2Scan W j).filter fun c => !bt c

theorem l2f2P1_succ (bt : ℕ → Bool) (W j : ℕ) (hj : j < W) :
    l2f2P1 bt W (j+1) = l2f2P1 bt W j ++ (if bt (W-1-j) then [W-1-j] else []) := by
  unfold l2f2P1; rw [l2f2Scan_succ W j hj, List.filter_append]
  by_cases h : bt (W-1-j) <;> simp [h]

theorem l2f2P0_succ (bt : ℕ → Bool) (W j : ℕ) (hj : j < W) :
    l2f2P0 bt W (j+1) = l2f2P0 bt W j ++ (if bt (W-1-j) then [] else [W-1-j]) := by
  unfold l2f2P0; rw [l2f2Scan_succ W j hj, List.filter_append]
  by_cases h : bt (W-1-j) <;> simp [h]

theorem l2f2P1_full (bt : ℕ → Bool) (W : ℕ) :
    l2f2P1 bt W W = (List.range W).reverse.filter fun c => bt c := by
  unfold l2f2P1; rw [l2f2Scan_full]

theorem l2f2P0_full (bt : ℕ → Bool) (W : ℕ) :
    l2f2P0 bt W W = (List.range W).reverse.filter fun c => !bt c := by
  unfold l2f2P0; rw [l2f2Scan_full]

theorem l2f2P1_nv (nv W : ℕ) (bt : ℕ → Bool) (h : ∀ c < W, bt c = nv.testBit c) :
    l2f2P1 bt W W = l2wf2Ones nv W := by
  rw [l2f2P1_full]; unfold l2wf2Ones
  exact List.filter_congr fun c hc => by simpa using h c (by simpa using hc)

theorem l2f2P0_nv (nv W : ℕ) (bt : ℕ → Bool) (h : ∀ c < W, bt c = nv.testBit c) :
    l2f2P0 bt W W = l2wf2Zeros nv W := by
  rw [l2f2P0_full]; unfold l2wf2Zeros
  exact List.filter_congr fun c hc => by simp [h c (by simpa using hc)]

theorem l2f2P_length (bt : ℕ → Bool) (W j : ℕ) (hj : j ≤ W) : (l2f2P1 bt W j).length + (l2f2P0 bt W j).length = j := by
  induction j with
  | zero => simp [l2f2P1, l2f2P0, l2f2Scan]
  | succ j ih =>
    rw [l2f2P1_succ bt W j (by omega), l2f2P0_succ bt W j (by omega)]
    have := ih (by omega)
    by_cases h : bt (W-1-j) <;> simp [h] <;> omega

theorem l2f2P_lt (bt : ℕ → Bool) (W j : ℕ) (hj : j ≤ W) : ∀ c ∈ l2f2P1 bt W j, c < W := by
  intro c hc
  unfold l2f2P1 l2f2Scan at hc
  have := (List.mem_filter.mp hc).1
  have := List.mem_of_mem_take this
  simpa using this

theorem l2f2P0_lt (bt : ℕ → Bool) (W j : ℕ) (hj : j ≤ W) : ∀ c ∈ l2f2P0 bt W j, c < W := by
  intro c hc
  unfold l2f2P0 l2f2Scan at hc
  have := (List.mem_filter.mp hc).1
  have := List.mem_of_mem_take this
  simpa using this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillPrepCmpInv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the invariant of the compaction scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

/-- After `j` scan steps: counters `a` (ones) and `s` (zeros slot), and the content `S`. -/
def L2f2I (bt : ℕ → Bool) (W M j a s : ℕ) (S : ℕ → ℕ) : Prop :=
  a = min (l2f2P1 bt W j).length M ∧ s = min (M + (l2f2P0 bt W j).length) W ∧
  (∀ t < W, S t < W) ∧ (∀ t < a, S t = (l2f2P1 bt W j).getD t 0) ∧
  (∀ t, M+t < s → S (M+t) = (l2f2P0 bt W j).getD t 0)

theorem l2f2I_init (bt : ℕ → Bool) (W M : ℕ) (hM : M ≤ W) : L2f2I bt W M 0 0 M (fun _ => 0) := by
  refine ⟨?_,?_,fun t ht => by show 0 < W; omega,fun t ht => by omega,fun t ht => by omega⟩
  · simp [l2f2P1, l2f2Scan]
  · simp [l2f2P0, l2f2Scan]; omega

theorem l2f2I_0w {bt : ℕ → Bool} {W M j a s ii : ℕ} {S : ℕ → ℕ} (hM : M ≤ W) (hj : j < W) (h : L2f2I bt W M j a s S)
    (hii : ii = W-1-j) (hb : bt (W-1-j) = false) (hs : s < W) :
    L2f2I bt W M (j+1) a (s+1) (fun t => if t = s then ii else S t) := by
  subst hii
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have e1 : l2f2P1 bt W (j+1) = l2f2P1 bt W j := by rw [l2f2P1_succ bt W j hj]; simp [hb]
  have e0 : l2f2P0 bt W (j+1) = l2f2P0 bt W j ++ [W-1-j] := by rw [l2f2P0_succ bt W j hj]; simp [hb]
  have hsM : M + (l2f2P0 bt W j).length = s := by omega
  unfold L2f2I
  rw [e1, e0]
  refine ⟨h1,?_,fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · simp; omega
  · by_cases h : t = s <;> simp [h] <;> first | omega | exact h3 t ht
  · have : t ≠ s := by omega
    simp [this]; exact h4 t ht
  · by_cases h : M+t = s
    · have ht' : t = (l2f2P0 bt W j).length := by omega
      subst ht'
      simp only [if_pos h]
      simp [List.getD_eq_getElem?_getD]
    · have hlt : M+t < s := by omega
      simp only [if_neg h]
      rw [h5 t hlt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by
          have : t < (l2f2P0 bt W j).length := by omega
          exact this)]

theorem l2f2I_0n {bt : ℕ → Bool} {W M j a s : ℕ} {S : ℕ → ℕ} (hM : M ≤ W) (hj : j < W) (h : L2f2I bt W M j a s S)
    (hb : bt (W-1-j) = false) (hs : ¬ s < W) :
    L2f2I bt W M (j+1) a s S := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have e1 : l2f2P1 bt W (j+1) = l2f2P1 bt W j := by rw [l2f2P1_succ bt W j hj]; simp [hb]
  have e0 : l2f2P0 bt W (j+1) = l2f2P0 bt W j ++ [W-1-j] := by rw [l2f2P0_succ bt W j hj]; simp [hb]
  unfold L2f2I
  rw [e1, e0]
  refine ⟨h1,?_,h3,h4,fun t ht => ?_⟩
  · simp; omega
  · rw [h5 t ht, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]

theorem l2f2I_1w {bt : ℕ → Bool} {W M j a s ii : ℕ} {S : ℕ → ℕ} (hM : M ≤ W) (hj : j < W) (h : L2f2I bt W M j a s S)
    (hii : ii = W-1-j) (hb : bt (W-1-j) = true) (ha : a < M) :
    L2f2I bt W M (j+1) (a+1) s (fun t => if t = a then ii else S t) := by
  subst hii
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have e1 : l2f2P1 bt W (j+1) = l2f2P1 bt W j ++ [W-1-j] := by rw [l2f2P1_succ bt W j hj]; simp [hb]
  have e0 : l2f2P0 bt W (j+1) = l2f2P0 bt W j := by rw [l2f2P0_succ bt W j hj]; simp [hb]
  have haM : (l2f2P1 bt W j).length = a := by omega
  unfold L2f2I
  rw [e1, e0]
  refine ⟨?_,h2,fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · simp; omega
  · by_cases h : t = a <;> simp [h] <;> first | omega | exact h3 t ht
  · by_cases h : t = a
    · subst h; simp [List.getD_eq_getElem?_getD, haM]
    · have hlt : t < a := by omega
      simp only [if_neg h]
      rw [h4 t hlt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
  · have : M+t ≠ a := by omega
    simp only [if_neg this]
    exact h5 t ht

theorem l2f2I_1n {bt : ℕ → Bool} {W M j a s : ℕ} {S : ℕ → ℕ} (hM : M ≤ W) (hj : j < W) (h : L2f2I bt W M j a s S)
    (hb : bt (W-1-j) = true) (ha : ¬ a < M) :
    L2f2I bt W M (j+1) a s S := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have e1 : l2f2P1 bt W (j+1) = l2f2P1 bt W j ++ [W-1-j] := by rw [l2f2P1_succ bt W j hj]; simp [hb]
  have e0 : l2f2P0 bt W (j+1) = l2f2P0 bt W j := by rw [l2f2P0_succ bt W j hj]; simp [hb]
  unfold L2f2I
  rw [e1, e0]
  refine ⟨?_,h2,h3,fun t ht => ?_,h5⟩
  · simp; omega
  · rw [h4 t ht, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]

/-- The final state: exact content when the counts match. -/
theorem l2f2I_final {bt : ℕ → Bool} {W M a s : ℕ} {S : ℕ → ℕ} (h : L2f2I bt W M W a s S)
    (hM : (l2f2P1 bt W W).length = M) (hW : M ≤ W) :
    (∀ t < W, S t < W) ∧ (∀ t < M, S t = (l2f2P1 bt W W).getD t 0) ∧
      ∀ t, M+t < W → S (M+t) = (l2f2P0 bt W W).getD t 0 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have hl := l2f2P_length bt W W le_rfl
  refine ⟨h3,fun t ht => h4 t (by omega),fun t ht => h5 t (by omega)⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillPrepCmpU` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the running remainder of the compaction scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

/-- The register `0` before scan step `j`. -/
def l2f2U (nv W : ℕ) : ℕ → ℕ
  | 0 => nv
  | j+1 => if l2f2U nv W j < 2^(W-1-j) then l2f2U nv W j else l2f2U nv W j - 2^(W-1-j)

/-- The bit tested at position `c`. -/
def l2f2Bt (nv W : ℕ) (c : ℕ) : Bool := !decide (l2f2U nv W (W-1-c) < 2^c)

theorem l2f2U_mod (nv W : ℕ) (hv : nv < 2^W) : ∀ j ≤ W, l2f2U nv W j = nv % 2^(W-j) := by
  intro j
  induction j with
  | zero => intro _; simp [l2f2U, Nat.mod_eq_of_lt hv]
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    obtain ⟨ii, hii⟩ : ∃ ii, ii = W-1-j := ⟨_, rfl⟩
    have e1 : W-j = ii+1 := by omega
    have e2 : W-(j+1) = ii := by omega
    obtain ⟨b1,b2,b3⟩ := l2g_bit_step nv ii
    simp only [l2f2U, h, e1, e2, ← hii]
    by_cases hlt : nv % 2^(ii+1) < 2^ii
    · rw [if_pos hlt]; exact b2 (b1.mp hlt)
    · rw [if_neg hlt]
      have h2 : nv / 2^ii % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have : nv / 2^ii % 2 = 1 := by
        have := (not_congr b1).mp hlt; omega
      exact b3 this

theorem l2f2Bt_eq (nv W : ℕ) (hv : nv < 2^W) : ∀ c < W, l2f2Bt nv W c = nv.testBit c := by
  intro c hc
  unfold l2f2Bt
  rw [l2f2U_mod nv W hv _ (by omega), show W-(W-1-c) = c+1 by omega]
  obtain ⟨b1,-,-⟩ := l2g_bit_step nv c
  have h : nv.testBit c = decide (nv / 2^c % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  rw [h]
  have h2 : nv / 2^c % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h3 : nv % 2^(c+1) < 2^c
  · have := b1.mp h3; simp [h3, this]
  · have : ¬ nv / 2^c % 2 = 0 := fun h4 => h3 (b1.mpr h4)
    simp [h3]; omega

theorem l2f2U_le (nv W : ℕ) : ∀ j, l2f2U nv W j ≤ nv := by
  intro j
  induction j with
  | zero => simp [l2f2U]
  | succ j ih =>
    simp only [l2f2U]
    split_ifs
    · exact ih
    · exact (Nat.sub_le _ _).trans ih

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillPrepCmp` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the compaction procedure `cmp`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem l2f2_gwr_snoc {μ μ2 μ3 : ℕ → ℤ} {r r2 : Set ℤ} {p m : ℕ} {f : ℕ → ℤ}
    (h : GWr μ μ2 r r2 p m f) (hb : μ3 (p+m) = f m) (ho : ∀ z, z ≠ p+m → μ3 z = μ2 z) :
    GWr μ μ3 r (insert ((p+m : ℕ) : ℤ) r2) p (m+1) f := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨fun t ht => ?_,fun z hz => ?_,h3.trans (Set.subset_insert _ _),fun t ht => ?_⟩
  · by_cases htm : t = m
    · subst htm; exact hb
    · rw [ho _ (by omega)]; exact h1 t (by omega)
  · rw [ho z (by omega)]; exact h2 z (by omega)
  · by_cases htm : t = m
    · subst htm; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (h4 t (by omega))

theorem l2f2_gwr_upd {μ μ2 μ3 : ℕ → ℤ} {r r2 : Set ℤ} {p W : ℕ} {S : ℕ → ℕ} {t0 z : ℕ}
    (h : GWr μ μ2 r r2 p W (fun t => ((S t : ℕ) : ℤ))) (ht0 : t0 < W) (hb : μ3 (p+t0) = (z : ℤ))
    (ho : ∀ y, y ≠ p+t0 → μ3 y = μ2 y) :
    GWr μ μ3 r (insert ((p+t0 : ℕ) : ℤ) r2) p W (fun t => (((if t = t0 then z else S t : ℕ) : ℕ) : ℤ)) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨fun t ht => ?_,fun y hy => ?_,h3.trans (Set.subset_insert _ _),fun t ht => ?_⟩
  · by_cases htm : t = t0
    · subst htm; simpa using hb
    · simp only [if_neg htm]; rw [ho _ (by omega)]; exact h1 t ht
  · rw [ho y (by omega)]; exact h2 y hy
  · exact Set.mem_insert_of_mem _ (h4 t ht)

/-- The invariant of the scan loop. -/
def L2f2CmpI (μ : ℕ → ℤ) (r : Set ℤ) (nv pw dst W M j : ℕ) (σ : State) (r' : Set ℤ) : Prop :=
  σ.loc 0 = ((l2f2U nv W j : ℕ) : ℤ) ∧ σ.loc 1 = pw ∧ σ.loc 2 = dst ∧ σ.loc 3 = W ∧ σ.loc 4 = M ∧
  ∃ (a s : ℕ) (S : ℕ → ℕ), σ.loc 5 = a ∧ σ.loc 6 = s ∧ L2f2I (l2f2Bt nv W) W M j a s S ∧
    GWr μ σ.mem r r' dst W (fun t => ((S t : ℕ) : ℤ))

theorem l2f2Cmp_fin {μ : ℕ → ℤ} {r : Set ℤ} {nv pw dst W M j : ℕ} {σf : State} {rf : Set ℤ}
    {S' : ℕ → ℕ} {a s : ℕ} (hf0 : σf.loc 0 = ((l2f2U nv W (j+1) : ℕ) : ℤ))
    (hf1 : σf.loc 1 = pw) (hf2 : σf.loc 2 = dst) (hf3 : σf.loc 3 = W) (hf4 : σf.loc 4 = M)
    (hf5 : σf.loc 5 = a) (hf6 : σf.loc 6 = s) (hf7 : σf.loc 7 = j)
    (hI : L2f2I (l2f2Bt nv W) W M (j+1) a s S') (hG : GWr μ σf.mem r rf dst W (fun t => ((S' t : ℕ) : ℤ))) :
    σf.loc 7 = j ∧ L2f2CmpI μ r nv pw dst W M (j+1) { σf with loc := Function.update σf.loc 7 ((j : ℤ)+1) } rf := by
  refine ⟨hf7, ?_, ?_, ?_, ?_, ?_, a, s, S', ?_, ?_, hI, hG⟩ <;>
    simp [Function.update_apply, hf0, hf1, hf2, hf3, hf4, hf5, hf6]

theorem l2f2Cmp_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2f2CmpBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {nv pw dst W M : ℕ} (hM : M ≤ W)
    (hpw : GRd μ r pw (W+1) (fun t => ((2^t : ℕ) : ℤ))) (hdst : dst+W ≤ lim.space)
    (hdis : dst+W ≤ pw ∨ pw+(W+1) ≤ dst) (hpwS : pw+W < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(nv : ℤ),(pw : ℤ),(dst : ℤ),(W : ℤ),(M : ℤ)] μ r (120*W+60)
      fun _ μ' r' => ∃ S : ℕ → ℕ, GWr μ μ' r r' dst W (fun t => ((S t : ℕ) : ℤ)) ∧ (∀ t < W, S t < W) ∧
        (nv < 2^W → (l2wf2Ones nv W).length = M →
          (∀ t < M, S t = (l2wf2Ones nv W).getD t 0) ∧
          ∀ t, M+t < W → S (M+t) = (l2wf2Zeros nv W).getD t 0) := by
  refine IMeets.of_body hP ?_
  unfold l2f2CmpBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hWn : ∀ z : ℕ, z ≤ 2^(W+1) → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hW2 : W < 2^(W+1) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  set σ0 : State := ⟨frame [(nv : ℤ),(pw : ℤ),(dst : ℤ),(W : ℤ),(M : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = nv := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = pw := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = dst := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = W := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = M := by simp [hσ0,frame]
  -- phase 1: zero fill
  refine IEnds.l2vsSeq (T₁ := 20*W+6) (Q₁ := fun σ' r' => σ'.loc 0 = nv ∧ σ'.loc 1 = pw ∧ σ'.loc 2 = dst ∧
      σ'.loc 3 = W ∧ σ'.loc 4 = M ∧ GWr μ σ'.mem r r' dst W (fun _ => 0)) ?_ ?_ (by omega)
  · refine IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = nv ∧ σ'.loc 1 = pw ∧ σ'.loc 2 = dst ∧ σ'.loc 3 = W ∧
        σ'.loc 4 = M ∧ GWr μ σ'.mem r r' dst j (fun _ => 0)) W (fun _ => 12) ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨by simpa using f0,by simpa using f1,by simpa using f2,by simpa using f3,by simpa using f4,
        fun t ht => absurd ht (by omega),fun z _ => rfl,subset_rfl,fun t ht => absurd ht (by omega)⟩
    · rintro j σ2 r2 hj h7 ⟨i0,i1,i2,i3,i4,i5⟩
      refine IEnds.l2vsStoreL (b := dst+j) (ESR.addN (ESR.var i2) (ESR.var h7) (hW _ (by omega)))
        (ESR.const (n := 0) (by omega)) (by omega) (by simp only [Expr.cost]; omega) ?_
      intro σ3 hl3 hm3 ho3
      refine ⟨by rw [hl3]; exact h7,by rw [hl3]; exact i0,by rw [hl3]; exact i1,by rw [hl3]; exact i2,
        by rw [hl3]; exact i3,by rw [hl3]; exact i4,?_⟩
      exact l2f2_gwr_snoc (m := j) i5 (by simpa using hm3) (fun z hz => ho3 z hz)
    · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i5⟩
      exact ⟨i0,i1,i2,i3,i4,i5⟩
    · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,i4,i5⟩
      exact ⟨trivial,by simpa using i3,trivial⟩
    · exact hW _ (by omega)
    · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  rintro σ1 r1 ⟨g0,g1,g2,g3,g4,hz⟩
  refine IEnds.setG (x := 5) (z := 0) (ESR.const (n := 0) (by omega)) (by simp only [Expr.cost]; omega)
    fun σ2 h5 hl2 hm2 => ?_
  have j0 : σ2.loc 0 = nv := by rw [hl2 0 (by omega)]; exact g0
  have j1 : σ2.loc 1 = pw := by rw [hl2 1 (by omega)]; exact g1
  have j2 : σ2.loc 2 = dst := by rw [hl2 2 (by omega)]; exact g2
  have j3 : σ2.loc 3 = W := by rw [hl2 3 (by omega)]; exact g3
  have j4 : σ2.loc 4 = M := by rw [hl2 4 (by omega)]; exact g4
  refine IEnds.setG (x := 6) (z := M) (ESR.var j4) (by simp only [Expr.cost]; omega) fun σ3 h6 hl3 hm3 => ?_
  have k0 : σ3.loc 0 = nv := by rw [hl3 0 (by omega)]; exact j0
  have k1 : σ3.loc 1 = pw := by rw [hl3 1 (by omega)]; exact j1
  have k2 : σ3.loc 2 = dst := by rw [hl3 2 (by omega)]; exact j2
  have k3 : σ3.loc 3 = W := by rw [hl3 3 (by omega)]; exact j3
  have k4 : σ3.loc 4 = M := by rw [hl3 4 (by omega)]; exact j4
  have k5 : σ3.loc 5 = 0 := by rw [hl3 5 (by omega)]; exact h5
  have hm : σ3.mem = σ1.mem := by rw [hm3, hm2]
  have hz3 : GWr μ σ3.mem r r1 dst W (fun _ => 0) := by rw [hm]; exact hz
  have hpwW : GRd σ3.mem r1 pw (W+1) (fun t => ((2^t : ℕ) : ℤ)) := by
    rw [hm]; exact GRd.of_wr hpw hz hdis.symm
  refine IEnds.l2vsSeq (T₁ := 90*W+30) (Q₁ := fun σ' r' => ∃ S : ℕ → ℕ,
      GWr μ σ'.mem r r' dst W (fun t => ((S t : ℕ) : ℤ)) ∧ (∀ t < W, S t < W) ∧
        (nv < 2^W → (l2wf2Ones nv W).length = M →
          (∀ t < M, S t = (l2wf2Ones nv W).getD t 0) ∧
          ∀ t, M+t < W → S (M+t) = (l2wf2Zeros nv W).getD t 0)) ?_ ?_ (by simp only [Expr.cost]; omega)
  · have hpwl : σ3.mem (pw+W) = ((2^W : ℕ) : ℤ) ∧ ((pw+W : ℕ) : ℤ) ∈ r1 := hpwW W (by omega)
    refine IEnds.l2vsIteLt (ESR.var k0) (ESR.load (ESR.addN (ESR.var k1) (ESR.var k3) (hW _ (by omega)))
      hpwS hpwl.1 (by simpa using hpwl.2)) (fun hlt => ?_) (fun hge => ?_) (by simp only [Expr.cost]; omega)
    · have hnv : nv < 2^W := by exact_mod_cast hlt
      have hUle : ∀ j, ((l2f2U nv W j : ℕ) : ℤ) ≤ lim.word := fun j =>
        le_trans (by exact_mod_cast (l2f2U_le nv W j).trans (le_of_lt (lt_of_lt_of_le hnv
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ W))))) hw
      refine IEnds.forVar (I := fun j σ' r' => L2f2CmpI μ r nv pw dst W M j σ' r') W (fun _ => 60)
        ?_ ?_ ?_ ?_ ?_ ?_
      · refine ⟨by simpa [l2f2U, Function.update_apply] using k0, by simpa [Function.update_apply] using k1,
          by simpa [Function.update_apply] using k2, by simpa [Function.update_apply] using k3,
          by simpa [Function.update_apply] using k4, 0, M, fun _ => 0,
          by simpa [Function.update_apply] using k5, by simpa [Function.update_apply] using h6,
          l2f2I_init _ W M hM, by simpa using hz3⟩
      · rintro j σ2 r2 hj h7 ⟨i0,i1,i2,i3,i4,a,s,S,i5,i6,hI,hG⟩
        obtain ⟨ii,hii⟩ : ∃ ii, ii = W-j-1 := ⟨_,rfl⟩
        have hii' : W-1-j = ii := by omega
        have hnj : W-j = ii+1 := by omega
        refine IEnds.setG (x := 8) (z := (ii : ℤ)) ?_ (by simp only [Expr.cost]; omega) fun σ4 h8 hl4 hm4 => ?_
        · rw [hii]
          exact ESR.subN (ESR.subN (ESR.var i3) (ESR.var h7) (by omega) (hW _ (by omega)))
            (ESR.const (n := 1) (hWn 1 Nat.one_le_two_pow)) (by omega) (hW _ (by omega))
        have m0 : σ4.loc 0 = ((l2f2U nv W j : ℕ) : ℤ) := by rw [hl4 0 (by omega)]; exact i0
        have m1 : σ4.loc 1 = pw := by rw [hl4 1 (by omega)]; exact i1
        have m2 : σ4.loc 2 = dst := by rw [hl4 2 (by omega)]; exact i2
        have m3 : σ4.loc 3 = W := by rw [hl4 3 (by omega)]; exact i3
        have m4 : σ4.loc 4 = M := by rw [hl4 4 (by omega)]; exact i4
        have m5 : σ4.loc 5 = a := by rw [hl4 5 (by omega)]; exact i5
        have m6 : σ4.loc 6 = s := by rw [hl4 6 (by omega)]; exact i6
        have m7 : σ4.loc 7 = j := by rw [hl4 7 (by omega)]; exact h7
        have hm4' : σ4.mem = σ2.mem := hm4
        have hpw2 := GRd.of_wr hpw hG hdis.symm
        have hp8 := hpw2 ii (by omega)
        refine IEnds.setG (x := 9) (z := ((2^ii : ℕ) : ℤ))
          (ESR.load (ESR.addN (ESR.var m1) (ESR.var h8) (hW _ (by omega))) (by omega)
            (by rw [hm4']; exact hp8.1) (by simpa using hp8.2)) (by simp only [Expr.cost]; omega)
          fun σ5 h9 hl5 hm5 => ?_
        have n0 : σ5.loc 0 = ((l2f2U nv W j : ℕ) : ℤ) := by rw [hl5 0 (by omega)]; exact m0
        have n1 : σ5.loc 1 = pw := by rw [hl5 1 (by omega)]; exact m1
        have n2 : σ5.loc 2 = dst := by rw [hl5 2 (by omega)]; exact m2
        have n3 : σ5.loc 3 = W := by rw [hl5 3 (by omega)]; exact m3
        have n4 : σ5.loc 4 = M := by rw [hl5 4 (by omega)]; exact m4
        have n5 : σ5.loc 5 = a := by rw [hl5 5 (by omega)]; exact m5
        have n6 : σ5.loc 6 = s := by rw [hl5 6 (by omega)]; exact m6
        have n7 : σ5.loc 7 = j := by rw [hl5 7 (by omega)]; exact m7
        have n8 : σ5.loc 8 = ii := by rw [hl5 8 (by omega)]; exact h8
        have hm5' : σ5.mem = σ2.mem := hm5.trans hm4'
        refine IEnds.l2vsIteLt (ESR.var n0) (ESR.var h9) (fun hlt => ?_) (fun hge => ?_)
          (by simp only [Expr.cost]; omega)
        · have hlt' : l2f2U nv W j < 2^ii := by exact_mod_cast hlt
          have hb : l2f2Bt nv W ii = false := by
            unfold l2f2Bt; rw [show W-1-ii = j by omega]; simp [hlt']
          have hU1 : l2f2U nv W (j+1) = l2f2U nv W j := by simp [l2f2U, hii', hlt']
          refine IEnds.l2vsIteLt (ESR.var n6) (ESR.var n3) (fun hs => ?_) (fun hs => ?_)
            (by simp only [Expr.cost]; omega)
          · have hs' : s < W := by exact_mod_cast hs
            refine IEnds.storeG (b := dst+s) (ESR.addN (ESR.var n2) (ESR.var n6) (hW _ (by omega)))
              (ESR.var n8) (by omega) (by simp only [Expr.cost]; omega) fun σ6 hl6 hm6 ho6 => ?_
            refine IEnds.l2vsSetL (x := 6) (z := ((s+1 : ℕ) : ℤ))
              (ESR.addN (za := s) (zb := 1) (ESR.var (by rw [hl6]; exact n6))
                (ESR.const (n := 1) (hWn 1 Nat.one_le_two_pow)) (hW _ (by omega)))
              (by simp only [Expr.cost]; omega) fun σ7 h6' hl7 hm7 => ?_
            refine l2f2Cmp_fin (S' := fun t => if t = s then ii else S t) (a := a) (s := s+1)
              (by rw [hl7 0 (by omega), hl6, n0, hU1]) (by rw [hl7 1 (by omega), hl6]; exact n1)
              (by rw [hl7 2 (by omega), hl6]; exact n2) (by rw [hl7 3 (by omega), hl6]; exact n3)
              (by rw [hl7 4 (by omega), hl6]; exact n4) (by rw [hl7 5 (by omega), hl6]; exact n5)
              h6' (by rw [hl7 7 (by omega), hl6]; exact n7) (l2f2I_0w hM hj hI (by omega) (by rw [hii']; exact hb) hs') ?_
            exact l2f2_gwr_upd hG hs' (by rw [hm7]; exact hm6) (fun y hy => by rw [hm7, ho6 y hy, hm5'])
          · have hs' : ¬ s < W := by intro h; apply hs; exact_mod_cast h
            refine IEnds.skip (l2f2Cmp_fin (S' := S) (a := a) (s := s) (by rw [n0, hU1]) n1 n2 n3 n4 n5 n6 n7
              (l2f2I_0n hM hj hI (by rw [hii']; exact hb) hs') (by rw [hm5']; exact hG))
        · have hge' : 2^ii ≤ l2f2U nv W j := by
            have : ¬ ((l2f2U nv W j : ℕ) : ℤ) < ((2^ii : ℕ) : ℤ) := hge
            omega
          have hb : l2f2Bt nv W ii = true := by
            unfold l2f2Bt; rw [show W-1-ii = j by omega]; simp; omega
          have hU1 : l2f2U nv W (j+1) = l2f2U nv W j - 2^ii := by
            simp [l2f2U, hii', show ¬ l2f2U nv W j < 2^ii by omega]
          refine IEnds.setG (x := 0) (z := ((l2f2U nv W j - 2^ii : ℕ) : ℤ))
            (ESR.subN (ESR.var n0) (ESR.var h9) hge' (hUle j)) (by simp only [Expr.cost]; omega)
            fun σ6 h0' hl6 hm6 => ?_
          have p1 : σ6.loc 1 = pw := by rw [hl6 1 (by omega)]; exact n1
          have p2 : σ6.loc 2 = dst := by rw [hl6 2 (by omega)]; exact n2
          have p3 : σ6.loc 3 = W := by rw [hl6 3 (by omega)]; exact n3
          have p4 : σ6.loc 4 = M := by rw [hl6 4 (by omega)]; exact n4
          have p5 : σ6.loc 5 = a := by rw [hl6 5 (by omega)]; exact n5
          have p6 : σ6.loc 6 = s := by rw [hl6 6 (by omega)]; exact n6
          have p7 : σ6.loc 7 = j := by rw [hl6 7 (by omega)]; exact n7
          have p8 : σ6.loc 8 = ii := by rw [hl6 8 (by omega)]; exact n8
          have hm6' : σ6.mem = σ2.mem := hm6.trans hm5'
          refine IEnds.l2vsIteLt (ESR.var p5) (ESR.var p4) (fun ha => ?_) (fun ha => ?_)
            (by simp only [Expr.cost]; omega)
          · have ha' : a < M := by exact_mod_cast ha
            refine IEnds.storeG (b := dst+a) (ESR.addN (ESR.var p2) (ESR.var p5) (hW _ (by omega)))
              (ESR.var p8) (by omega) (by simp only [Expr.cost]; omega) fun σ7 hl7 hm7 ho7 => ?_
            refine IEnds.l2vsSetL (x := 5) (z := ((a+1 : ℕ) : ℤ))
              (ESR.addN (za := a) (zb := 1) (ESR.var (by rw [hl7]; exact p5))
                (ESR.const (n := 1) (hWn 1 Nat.one_le_two_pow)) (hW _ (by omega)))
              (by simp only [Expr.cost]; omega) fun σ8 h5' hl8 hm8 => ?_
            refine l2f2Cmp_fin (S' := fun t => if t = a then ii else S t) (a := a+1) (s := s)
              (by rw [hl8 0 (by omega), hl7, h0', hU1]) (by rw [hl8 1 (by omega), hl7]; exact p1)
              (by rw [hl8 2 (by omega), hl7]; exact p2) (by rw [hl8 3 (by omega), hl7]; exact p3)
              (by rw [hl8 4 (by omega), hl7]; exact p4) h5'
              (by rw [hl8 6 (by omega), hl7]; exact p6) (by rw [hl8 7 (by omega), hl7]; exact p7)
              (l2f2I_1w hM hj hI (by omega) (by rw [hii']; exact hb) ha') ?_
            exact l2f2_gwr_upd hG (by omega) (by rw [hm8]; exact hm7)
              (fun y hy => by rw [hm8, ho7 y hy, hm6'])
          · have ha' : ¬ a < M := by intro h; apply ha; exact_mod_cast h
            refine IEnds.skip (l2f2Cmp_fin (S' := S) (a := a) (s := s) (by rw [h0', hU1]) p1 p2 p3 p4 p5 p6 p7
              (l2f2I_1n hM hj hI (by rw [hii']; exact hb) ha') (by rw [hm6']; exact hG))
      · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,a,s,S,i5,i6,hI,hG⟩
        refine ⟨S, hG, hI.2.2.1, fun hv hlen => ?_⟩
        have hbt := l2f2Bt_eq nv W hv
        have := l2f2I_final hI (by rw [l2f2P1_nv nv W _ hbt]; exact hlen) hM
        rw [l2f2P1_nv nv W _ hbt, l2f2P0_nv nv W _ hbt] at this
        exact ⟨this.2.1, this.2.2⟩
      · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,i4,a,s,S,i5,i6,hI,hG⟩
        exact ⟨trivial,by simpa using i3,trivial⟩
      · exact hW _ (by omega)
      · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
    · refine IEnds.skip ⟨fun _ => 0, ?_, fun t ht => by show 0 < W; omega, fun h => absurd h (by
        have : ¬ nv < 2^W := by
          intro hh; apply hge; exact_mod_cast hh
        exact this)⟩
      simpa using hz3
  · rintro σ' r' hq
    refine IEnds.l2vsSetL (x := 0) (z := 0) (ESR.const (n := 0) (by omega)) (by simp only [Expr.cost]; omega) ?_
    intro σ'' h0 hl hm'
    obtain ⟨S, hS1, hS2, hS3⟩ := hq
    exact ⟨S, by rw [hm']; exact hS1, hS2, hS3⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillPrepPost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the memory facts left by `main`, and the explicit-state store rules
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The compaction table of a mask at `pn`. -/
def L2f2Tab (μ' : ℕ → ℤ) (r' : Set ℤ) (pn W M mN : ℕ) : Prop :=
  ∃ S : ℕ → ℕ, (∀ p < W, μ' (pn+p) = ((S p : ℕ) : ℤ) ∧ ((pn+p : ℕ) : ℤ) ∈ r') ∧ (∀ p < W, S p < W) ∧
    (mN < 2^W → (l2wf2Ones mN W).length = M →
      (∀ p < M, S p = (l2wf2Ones mN W).getD p 0) ∧
      ∀ p, M+p < W → S (M+p) = (l2wf2Zeros mN W).getD p 0)

/-- What `main` leaves behind. -/
def L2f2Post (μ μ' : ℕ → ℤ) (r r' : Set ℤ) (g M W rc mN mO sL sR : ℕ) (mask cN cO : ℕ → ℕ) : Prop :=
  (∀ z, (z < g ∨ g+6+(W+1)+W+W+2*M+rc*(W+2) ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
  (μ' g = ((g+6 : ℕ) : ℤ) ∧ ((g : ℕ) : ℤ) ∈ r') ∧
  (μ' (g+1) = ((g+6+(W+1) : ℕ) : ℤ) ∧ ((g+1 : ℕ) : ℤ) ∈ r') ∧
  (μ' (g+2) = ((g+6+(W+1)+W : ℕ) : ℤ) ∧ ((g+2 : ℕ) : ℤ) ∈ r') ∧
  (μ' (g+3) = ((g+6+(W+1)+W+W : ℕ) : ℤ) ∧ ((g+3 : ℕ) : ℤ) ∈ r') ∧
  (μ' (g+4) = ((g+6+(W+1)+W+W+2*M : ℕ) : ℤ) ∧ ((g+4 : ℕ) : ℤ) ∈ r') ∧
  (μ' (g+5) = (rc : ℤ) ∧ ((g+5 : ℕ) : ℤ) ∈ r') ∧
  (∀ t ≤ W, μ' (g+6+t) = ((2^t : ℕ) : ℤ) ∧ ((g+6+t : ℕ) : ℤ) ∈ r') ∧
  L2f2Tab μ' r' (g+6+(W+1)) W M mN ∧ L2f2Tab μ' r' (g+6+(W+1)+W) W M mO ∧
  (∀ q < M, μ' (g+6+(W+1)+W+W+q) = ((l2gBit sL q : ℕ) : ℤ) ∧ ((g+6+(W+1)+W+W+q : ℕ) : ℤ) ∈ r') ∧
  (∀ q < M, μ' (g+6+(W+1)+W+W+M+q) = ((l2gBit sR q : ℕ) : ℤ) ∧ ((g+6+(W+1)+W+W+M+q : ℕ) : ℤ) ∈ r') ∧
  (∀ q < rc, (∀ t < W, μ' (g+6+(W+1)+W+W+2*M+q*(W+2)+t) = ((l2gBit (mask q) t : ℕ) : ℤ) ∧
        ((g+6+(W+1)+W+W+2*M+q*(W+2)+t : ℕ) : ℤ) ∈ r') ∧
      (μ' (g+6+(W+1)+W+W+2*M+q*(W+2)+W) = ((cN q : ℕ) : ℤ) ∧
        ((g+6+(W+1)+W+W+2*M+q*(W+2)+W : ℕ) : ℤ) ∈ r') ∧
      (μ' (g+6+(W+1)+W+W+2*M+q*(W+2)+W+1) = ((cO q : ℕ) : ℤ) ∧
        ((g+6+(W+1)+W+W+2*M+q*(W+2)+W+1 : ℕ) : ℤ) ∈ r'))

theorem l2f2_state_ext {σ' σ : State} {b : ℕ} {z : ℤ} (hl : σ'.loc = σ.loc) (hm : σ'.mem b = z)
    (ho : ∀ y, y ≠ b → σ'.mem y = σ.mem y) : σ' = ⟨σ.loc, Function.update σ.mem b z⟩ := by
  cases σ' with
  | mk l m =>
    simp only at hl hm ho
    subst hl
    congr 1
    funext y
    by_cases hy : y = b
    · subst hy; simpa using hm
    · rw [Function.update_of_ne hy]; exact ho y hy

theorem IEnds.l2f2StoreS {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr}
    {s : Stmt} {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : ESR lim σ r a (b : ℤ)) (he : ESR lim σ r e z)
    (hb : b < lim.space) (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨σ.loc, Function.update σ.mem b z⟩ (insert (b : ℤ) r) (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.storeG ha he hb hT fun σ' hl hm ho => by rw [l2f2_state_ext hl hm ho]; exact h

theorem IEnds.l2f2StoreL {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr}
    {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : ESR lim σ r a (b : ℤ)) (he : ESR lim σ r e z)
    (hb : b < lim.space) (hT : a.cost+e.cost+1 ≤ T)
    (h : Q ⟨σ.loc, Function.update σ.mem b z⟩ (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q :=
  IEnds.l2vsStoreL ha he hb hT fun σ' hl hm ho => by rw [l2f2_state_ext hl hm ho]; exact h

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillPrepAsm` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: assembling the memory facts after the header stores
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The memory after the six header stores. -/
def l2f2Hdr (m : ℕ → ℤ) (g : ℕ) (a b c d e f : ℤ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update m (g+0) a) (g+1) b) (g+2) c) (g+3) d) (g+4) e) (g+5) f

/-- The live set after the six header stores. -/
def l2f2HdrR (r : Set ℤ) (g : ℕ) : Set ℤ :=
  insert ((g+5 : ℕ) : ℤ) (insert ((g+4 : ℕ) : ℤ) (insert ((g+3 : ℕ) : ℤ) (insert ((g+2 : ℕ) : ℤ)
    (insert ((g+1 : ℕ) : ℤ) (insert ((g+0 : ℕ) : ℤ) r)))))

theorem l2f2Hdr_out (m : ℕ → ℤ) (g : ℕ) (a b c d e f : ℤ) (z : ℕ) (hz : z < g ∨ g+6 ≤ z) :
    l2f2Hdr m g a b c d e f z = m z := by
  unfold l2f2Hdr
  simp only [Function.update_apply]
  rcases hz with h | h
  all_goals
    repeat rw [if_neg (by omega)]

theorem l2f2Hdr_cell (m : ℕ → ℤ) (g : ℕ) (a b c d e f : ℤ) :
    l2f2Hdr m g a b c d e f g = a ∧ l2f2Hdr m g a b c d e f (g+1) = b ∧ l2f2Hdr m g a b c d e f (g+2) = c ∧
    l2f2Hdr m g a b c d e f (g+3) = d ∧ l2f2Hdr m g a b c d e f (g+4) = e ∧ l2f2Hdr m g a b c d e f (g+5) = f := by
  unfold l2f2Hdr
  simp only [Function.update_apply]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp

theorem l2f2HdrR_mono (r : Set ℤ) (g : ℕ) : r ⊆ l2f2HdrR r g := fun x hx => by
  unfold l2f2HdrR; simp [hx]

theorem l2f2HdrR_cell (r : Set ℤ) (g t : ℕ) (ht : t < 6) : ((g+t : ℕ) : ℤ) ∈ l2f2HdrR r g := by
  unfold l2f2HdrR
  interval_cases t <;> simp

theorem l2f2_post_of {μ μ6 : ℕ → ℤ} {r r6 : Set ℤ} {g M W rc pn po sv rg mN mO sL sR : ℕ}
    {mask cN cO SN SO : ℕ → ℕ}
    (hpn : pn = g+6+(W+1)) (hpo : po = pn+W) (hsv : sv = po+W) (hrg : rg = sv+2*M)
    (hb6 : ∀ z, (z < g ∨ g+6+(W+1)+W+W+2*M+rc*(W+2) ≤ z) → μ6 z = μ z) (hs6 : r ⊆ r6)
    (hpw6 : GRd μ6 r6 (g+6) (W+1) (fun t => ((2^t : ℕ) : ℤ)))
    (hSN6 : GRd μ6 r6 pn W (fun t => ((SN t : ℕ) : ℤ))) (hSNr : ∀ t < W, SN t < W)
    (hSNe : mN < 2^W → (l2wf2Ones mN W).length = M →
      (∀ t < M, SN t = (l2wf2Ones mN W).getD t 0) ∧
      ∀ t, M+t < W → SN (M+t) = (l2wf2Zeros mN W).getD t 0)
    (hSO6 : GRd μ6 r6 po W (fun t => ((SO t : ℕ) : ℤ))) (hSOr : ∀ t < W, SO t < W)
    (hSOe : mO < 2^W → (l2wf2Ones mO W).length = M →
      (∀ t < M, SO t = (l2wf2Ones mO W).getD t 0) ∧
      ∀ t, M+t < W → SO (M+t) = (l2wf2Zeros mO W).getD t 0)
    (hSL6 : GRd μ6 r6 sv M (fun t => ((l2gBit sL t : ℕ) : ℤ)))
    (hSR6 : GRd μ6 r6 (sv+M) M (fun t => ((l2gBit sR t : ℕ) : ℤ)))
    (hrows : ∀ q < rc, (∀ t < W, μ6 (rg+q*(W+2)+t) = ((l2gBit (mask q) t : ℕ) : ℤ) ∧
        ((rg+q*(W+2)+t : ℕ) : ℤ) ∈ r6) ∧
      (μ6 (rg+q*(W+2)+W) = ((cN q : ℕ) : ℤ) ∧ ((rg+q*(W+2)+W : ℕ) : ℤ) ∈ r6) ∧
      (μ6 (rg+q*(W+2)+W+1) = ((cO q : ℕ) : ℤ) ∧ ((rg+q*(W+2)+W+1 : ℕ) : ℤ) ∈ r6)) :
    L2f2Post μ (l2f2Hdr μ6 g ((g+6 : ℕ) : ℤ) (pn : ℤ) (po : ℤ) (sv : ℤ) (rg : ℤ) (rc : ℤ)) r
      (l2f2HdrR r6 g) g M W rc mN mO sL sR mask cN cO := by
  have hm := l2f2HdrR_mono r6 g
  have hc := l2f2Hdr_cell μ6 g ((g+6 : ℕ) : ℤ) (pn : ℤ) (po : ℤ) (sv : ℤ) (rg : ℤ) (rc : ℤ)
  have hout := l2f2Hdr_out μ6 g ((g+6 : ℕ) : ℤ) (pn : ℤ) (po : ℤ) (sv : ℤ) (rg : ℤ) (rc : ℤ)
  obtain ⟨c0,c1,c2,c3,c4,c5⟩ := hc
  subst hrg hsv hpo hpn
  refine ⟨fun z hz => ?_, hs6.trans hm, ⟨c0, by simpa using l2f2HdrR_cell r6 g 0 (by norm_num)⟩,
    ⟨c1, l2f2HdrR_cell r6 g 1 (by norm_num)⟩, ⟨c2, l2f2HdrR_cell r6 g 2 (by norm_num)⟩,
    ⟨c3, l2f2HdrR_cell r6 g 3 (by norm_num)⟩, ⟨c4, l2f2HdrR_cell r6 g 4 (by norm_num)⟩,
    ⟨c5, l2f2HdrR_cell r6 g 5 (by norm_num)⟩, fun t ht => ?_, ⟨SN, fun p hp => ?_, hSNr, hSNe⟩,
    ⟨SO, fun p hp => ?_, hSOr, hSOe⟩, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rw [hout z (by omega)]; exact hb6 z hz
  · have := hpw6 t (by omega)
    exact ⟨by rw [hout _ (by omega)]; exact this.1, hm this.2⟩
  · have := hSN6 p hp
    exact ⟨by rw [hout _ (by omega)]; exact this.1, hm this.2⟩
  · have := hSO6 p hp
    exact ⟨by rw [hout _ (by omega)]; exact this.1, hm this.2⟩
  · have := hSL6 q hq
    exact ⟨by rw [hout _ (by omega)]; exact this.1, hm this.2⟩
  · have := hSR6 q hq
    refine ⟨by rw [show g+6+(W+1)+W+W+M+q = g+6+(W+1)+W+W+M+q from rfl, hout _ (by omega)]; exact this.1, hm this.2⟩
  · obtain ⟨a1,a2,a3⟩ := hrows q hq
    refine ⟨fun t ht => ?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · have := a1 t ht
      exact ⟨by rw [hout _ (by omega)]; exact this.1, hm this.2⟩
    · rw [hout _ (by omega)]; exact a2.1
    · exact hm a2.2
    · rw [hout _ (by omega)]; exact a3.1
    · exact hm a3.2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillPrepMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the main procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The time of `main`. -/
def l2f2MainTime (W rc : ℕ) : ℕ := rc*(32*W+100)+400*W+1000

macro "l2f2tm" : tactic => `(tactic| (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,l2f2MainTime]; omega))

/-- The side selection of `main`. -/
theorem IEnds.l2f2Sel {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} {w : ℤ} {mL mR mN mO cn co : ℕ}
    (h3 : σ.loc 3 = w) (h6 : σ.loc 6 = mL) (h7 : σ.loc 7 = mR)
    (hsel : (w = 1 ∧ mN = mR ∧ mO = mL ∧ cn = 2 ∧ co = 1) ∨ (w ≠ 1 ∧ mN = mL ∧ mO = mR ∧ cn = 1 ∧ co = 2))
    (hk : (2 : ℤ) ≤ lim.word) (hT : 40 ≤ T)
    (h : IEnds lim P d s ⟨Function.update (Function.update (Function.update (Function.update σ.loc 21 mN) 22 mO)
      23 cn) 24 co,σ.mem⟩ r (T-40) Q) :
    IEnds lim P d (.ite (v 3 =' k 1)
      (.set 21 (v 7) ;; .set 22 (v 6) ;; .set 23 (k 2) ;; .set 24 (k 1))
      (.set 21 (v 6) ;; .set 22 (v 7) ;; .set 23 (k 1) ;; .set 24 (k 2)) ;; s) σ r T Q := by
  have hk1 : (1 : ℤ) ≤ lim.word := by linarith
  have hk2 : ((2 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast hk
  have hk1' : ((1 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast hk1
  refine IEnds.l2vsSeq (T₁ := 40) (Q₁ := fun σ' r' => σ' = ⟨Function.update (Function.update (Function.update
    (Function.update σ.loc 21 mN) 22 mO) 23 cn) 24 co,σ.mem⟩ ∧ r' = r) ?_ ?_ hT
  · refine IEnds.l2vsIteEq (ESR.var h3) (ESR.const (n := 1) hk1') (fun heq => ?_) (fun hne => ?_)
      (by l2f2tm)
    · have heq' : w = 1 := by simpa using heq
      rcases hsel with ⟨_,e1,e2,e3,e4⟩ | ⟨hne,_⟩
      · subst e1 e2 e3 e4
        refine IEnds.l2gSetS (z := (mN : ℤ)) (ESR.var h7) (by l2f2tm) ?_
        refine IEnds.l2gSetS (z := (mO : ℤ)) (ESR.var (by simpa [Function.update_apply] using h6))
          (by l2f2tm) ?_
        refine IEnds.l2gSetS (z := ((2 : ℕ) : ℤ)) (ESR.const (n := 2) hk2) (by l2f2tm) ?_
        refine IEnds.l2gSetL (z := ((1 : ℕ) : ℤ)) (ESR.const (n := 1) hk1') (by l2f2tm) ?_
        exact ⟨rfl,rfl⟩
      · exact absurd heq' hne
    · have hne' : w ≠ 1 := by
        intro h1; apply hne; rw [h1]; rfl
      rcases hsel with ⟨h1,_⟩ | ⟨_,e1,e2,e3,e4⟩
      · exact absurd h1 hne'
      · subst e1 e2 e3 e4
        refine IEnds.l2gSetS (z := (mN : ℤ)) (ESR.var h6) (by l2f2tm) ?_
        refine IEnds.l2gSetS (z := (mO : ℤ)) (ESR.var (by simpa [Function.update_apply] using h7))
          (by l2f2tm) ?_
        refine IEnds.l2gSetS (z := ((1 : ℕ) : ℤ)) (ESR.const (n := 1) hk1') (by l2f2tm) ?_
        refine IEnds.l2gSetL (z := ((2 : ℕ) : ℤ)) (ESR.const (n := 2) hk2) (by l2f2tm) ?_
        exact ⟨rfl,rfl⟩
  · rintro σ' r' ⟨rfl,rfl⟩
    exact h

theorem ESR.l2f2To {lim : Limits} {σ : State} {r : Set ℤ} {e : Expr} {z z' : ℤ} (h : ESR lim σ r e z)
    (hz : z = z') : ESR lim σ r e z' := hz ▸ h

set_option maxHeartbeats 16000000 in
theorem l2f2Main_imeets {lim : Limits} {P : Program} {d p pPw pB pC pR : ℕ}
    (hP : P[p]? = some (l2f2MainBody pPw pB pC pR)) (hPw : P[pPw]? = some l2gPwBody)
    (hB : P[pB]? = some l2gBitsBody) (hC : P[pC]? = some l2f2CmpBody)
    (hR : P[pR]? = some (l2f2RowsBody pB)) (hd : d+1 < lim.depth)
    {μ : ℕ → ℤ} {r : Set ℤ} {lay M k i j mL mR g : ℕ} {w : ℤ}
    {W stop fb lp rpp rc rp sL sR mN mO cn co : ℕ} {mask cN cO : ℕ → ℕ}
    (hWdef : W = M+k)
    (hstop : μ (lay+10) = stop ∧ ((lay+10 : ℕ) : ℤ) ∈ r) (hfb : μ (stop+12) = fb ∧ ((stop+12 : ℕ) : ℤ) ∈ r)
    (hlp : μ (fb+2) = lp ∧ ((fb+2 : ℕ) : ℤ) ∈ r) (hrpp : μ (fb+3) = rpp ∧ ((fb+3 : ℕ) : ℤ) ∈ r)
    (hrc : μ (fb+4) = rc ∧ ((fb+4 : ℕ) : ℤ) ∈ r) (hrp : μ (fb+5) = rp ∧ ((fb+5 : ℕ) : ℤ) ∈ r)
    (hsL : μ (lp+i) = sL ∧ ((lp+i : ℕ) : ℤ) ∈ r) (hsR : μ (rpp+j) = sR ∧ ((rpp+j : ℕ) : ℤ) ∈ r)
    (hsL2 : sL < 2^M) (hsR2 : sR < 2^M)
    (hmask : ∀ q < rc, μ (rp+3*q) = ((mask q : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ r) (hmask2 : ∀ q, mask q < 2^W)
    (hcN : ∀ q < rc, μ (rp+3*q+cn) = ((cN q : ℕ) : ℤ) ∧ ((rp+3*q+cn : ℕ) : ℤ) ∈ r)
    (hcO : ∀ q < rc, μ (rp+3*q+co) = ((cO q : ℕ) : ℤ) ∧ ((rp+3*q+co : ℕ) : ℤ) ∈ r)
    (hsel : (w = 1 ∧ mN = mR ∧ mO = mL ∧ cn = 2 ∧ co = 1) ∨ (w ≠ 1 ∧ mN = mL ∧ mO = mR ∧ cn = 1 ∧ co = 2))
    (l1 : lay+10 < g) (l2 : stop+12 < g) (l3 : fb+5 < g) (l4 : lp+i < g) (l5 : rpp+j < g)
    (l6 : rp+3*rc+2 ≤ g)
    (hspace : g+6+(W+1)+W+W+2*M+rc*(W+2) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) (h16 : (16 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(lay : ℤ),(M : ℤ),(k : ℤ),w,(i : ℤ),(j : ℤ),(mL : ℤ),(mR : ℤ),(g : ℤ)] μ r
      (l2f2MainTime W rc)
      fun ret μ' r' => ret = (g : ℤ) ∧ L2f2Post μ μ' r r' g M W rc mN mO sL sR mask cN cO := by
  refine IMeets.of_body hP ?_
  unfold l2f2MainBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hk : ∀ n : ℕ, n ≤ 16 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) h16
  have hd0 : d < lim.depth := by omega
  have hWg : W+1 ≤ lim.space := by omega
  have hMW : M ≤ W := by omega
  set σ0 : State := ⟨frame [(lay : ℤ),(M : ℤ),(k : ℤ),w,(i : ℤ),(j : ℤ),(mL : ℤ),(mR : ℤ),(g : ℤ)],μ⟩ with hσ0
  obtain ⟨pn,hpn⟩ : ∃ pn, pn = g+6+(W+1) := ⟨_,rfl⟩
  obtain ⟨po,hpo⟩ : ∃ po, po = pn+W := ⟨_,rfl⟩
  obtain ⟨sv,hsv⟩ : ∃ sv, sv = po+W := ⟨_,rfl⟩
  obtain ⟨rg,hrg⟩ : ∃ rg, rg = sv+2*M := ⟨_,rfl⟩
  have hmax : rg+rc*(W+2) ≤ lim.space := by omega
  refine IEnds.l2gSetS (z := (W : ℤ)) (ESR.l2f2To (ESR.addN (za := M) (zb := k) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hWdef])) (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (stop : ℤ)) (ESR.load (ESR.addN (za := lay) (zb := 10) (ESR.var (by simp [hσ0,frame]))
    (ESR.const (n := 10) (hk 10 (by omega))) (hW _ (by omega))) (by omega) hstop.1 hstop.2)
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (fb : ℤ)) (ESR.load (ESR.addN (za := stop) (zb := 12) (ESR.var (by simp [hσ0,frame]))
    (ESR.const (n := 12) (hk 12 (by omega))) (hW _ (by omega))) (by omega) hfb.1 hfb.2)
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (lp : ℤ)) (ESR.load (ESR.addN (za := fb) (zb := 2) (ESR.var (by simp [hσ0,frame]))
    (ESR.const (n := 2) (hk 2 (by omega))) (hW _ (by omega))) (by omega) hlp.1 hlp.2)
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (rpp : ℤ)) (ESR.load (ESR.addN (za := fb) (zb := 3) (ESR.var (by simp [hσ0,frame]))
    (ESR.const (n := 3) (hk 3 (by omega))) (hW _ (by omega))) (by omega) hrpp.1 hrpp.2)
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (rc : ℤ)) (ESR.load (ESR.addN (za := fb) (zb := 4) (ESR.var (by simp [hσ0,frame]))
    (ESR.const (n := 4) (hk 4 (by omega))) (hW _ (by omega))) (by omega) hrc.1 hrc.2)
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (rp : ℤ)) (ESR.load (ESR.addN (za := fb) (zb := 5) (ESR.var (by simp [hσ0,frame]))
    (ESR.const (n := 5) (hk 5 (by omega))) (hW _ (by omega))) (by omega) hrp.1 hrp.2)
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := ((g+6 : ℕ) : ℤ)) (ESR.addN (za := g) (zb := 6) (ESR.var (by simp [hσ0,frame]))
    (ESR.const (n := 6) (hk 6 (by omega))) (hW _ (by omega))) (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (pn : ℤ)) (ESR.l2f2To (ESR.addN (za := g+6+W) (zb := 1)
    (ESR.addN (za := g+6) (zb := W) (ESR.var (by simp [hσ0,frame])) (ESR.var (by simp [hσ0,frame])) (hW _ (by omega)))
    (ESR.const (n := 1) (hk 1 (by omega))) (hW _ (by omega))) (by rw [hpn]; push_cast; ring))
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (po : ℤ)) (ESR.l2f2To (ESR.addN (za := pn) (zb := W) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hpo]))
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (sv : ℤ)) (ESR.l2f2To (ESR.addN (za := po) (zb := W) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hsv]))
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (rg : ℤ)) (ESR.l2f2To (ESR.addN (za := sv+M) (zb := M)
    (ESR.addN (za := sv) (zb := M) (ESR.var (by simp [hσ0,frame])) (ESR.var (by simp [hσ0,frame])) (hW _ (by omega)))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hrg]; push_cast; ring))
    (by l2f2tm) ?_
  refine IEnds.l2gCallS (x := 30) (T' := 23*W+9) (vals := [((g+6 : ℕ) : ℤ),(W : ℤ)])
    (R := fun _ μ' r' => GWr μ μ' r r' (g+6) (W+1) (fun t => ((2^t : ℕ) : ℤ))) ?hp ?hargs hd0 ?hT ?cont
  case hp => exact l2gPw_imeets hPw (by omega) hw hsw
  case hargs => exact .cons (ESR.var (by simp [hσ0,frame])) (.cons (ESR.var (by simp [hσ0,frame])) .nil)
  case hT => simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,l2f2MainTime]; omega
  case cont =>
  rintro ret μ1 r1 hR1
  have hb1 : ∀ z, (z < g ∨ rg+rc*(W+2) ≤ z) → μ1 z = μ z := fun z hz => hR1.2.1 z (by omega)
  have hs1 : r ⊆ r1 := hR1.2.2.1
  have hpw1 : GRd μ1 r1 (g+6) (W+1) (fun t => ((2^t : ℕ) : ℤ)) := hR1.rd
  refine IEnds.l2f2Sel (w := w) (mL := mL) (mR := mR) (mN := mN) (mO := mO) (cn := cn) (co := co)
    (by simp [hσ0,frame,Function.update_apply]) (by simp [hσ0,frame,Function.update_apply])
    (by simp [hσ0,frame,Function.update_apply]) hsel (hk 2 (by omega)) (by l2f2tm) ?_
  refine IEnds.l2gCallS (x := 30) (T' := 120*W+60) (vals := [(mN : ℤ),((g+6 : ℕ) : ℤ),(pn : ℤ),(W : ℤ),(M : ℤ)])
    (R := fun _ μ' r' => ∃ S : ℕ → ℕ, GWr μ1 μ' r1 r' pn W (fun t => ((S t : ℕ) : ℤ)) ∧ (∀ t < W, S t < W) ∧
        (mN < 2^W → (l2wf2Ones mN W).length = M →
          (∀ t < M, S t = (l2wf2Ones mN W).getD t 0) ∧
          ∀ t, M+t < W → S (M+t) = (l2wf2Zeros mN W).getD t 0)) ?hp ?hargs hd0 ?hT ?cont
  case hp =>
    exact l2f2Cmp_imeets hC hMW (by simpa [hpn] using hpw1) (by omega) (Or.inr (by omega)) (by omega) hsw hw
  case hargs =>
    exact .cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) .nil))))
  case hT => l2f2tm
  case cont =>
  rintro ret2 μ2 r2 ⟨SN,hRN,hSN1,hSN2⟩
  have hb2 : ∀ z, (z < g ∨ rg+rc*(W+2) ≤ z) → μ2 z = μ z := fun z hz => by rw [hRN.2.1 z (by omega), hb1 z hz]
  have hs2 : r ⊆ r2 := hs1.trans hRN.2.2.1
  have hpw2 : GRd μ2 r2 (g+6) (W+1) (fun t => ((2^t : ℕ) : ℤ)) := GRd.of_wr hpw1 hRN (Or.inl (by omega))
  have hSNr : GRd μ2 r2 pn W (fun t => ((SN t : ℕ) : ℤ)) := hRN.rd
  refine IEnds.l2gCallS (x := 30) (T' := 120*W+60) (vals := [(mO : ℤ),((g+6 : ℕ) : ℤ),(po : ℤ),(W : ℤ),(M : ℤ)])
    (R := fun _ μ' r' => ∃ S : ℕ → ℕ, GWr μ2 μ' r2 r' po W (fun t => ((S t : ℕ) : ℤ)) ∧ (∀ t < W, S t < W) ∧
        (mO < 2^W → (l2wf2Ones mO W).length = M →
          (∀ t < M, S t = (l2wf2Ones mO W).getD t 0) ∧
          ∀ t, M+t < W → S (M+t) = (l2wf2Zeros mO W).getD t 0)) ?hp ?hargs hd0 ?hT ?cont
  case hp =>
    exact l2f2Cmp_imeets hC hMW hpw2 (by omega) (Or.inr (by omega)) (by omega) hsw hw
  case hargs =>
    exact .cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) .nil))))
  case hT => l2f2tm
  case cont =>
  rintro ret3 μ3 r3 ⟨SO,hRO,hSO1,hSO2⟩
  have hb3 : ∀ z, (z < g ∨ rg+rc*(W+2) ≤ z) → μ3 z = μ z := fun z hz => by rw [hRO.2.1 z (by omega), hb2 z hz]
  have hs3 : r ⊆ r3 := hs2.trans hRO.2.2.1
  have hpw3 : GRd μ3 r3 (g+6) (W+1) (fun t => ((2^t : ℕ) : ℤ)) := GRd.of_wr hpw2 hRO (Or.inl (by omega))
  have hSN3 : GRd μ3 r3 pn W (fun t => ((SN t : ℕ) : ℤ)) := GRd.of_wr hSNr hRO (Or.inl (by omega))
  have hSOr : GRd μ3 r3 po W (fun t => ((SO t : ℕ) : ℤ)) := hRO.rd
  have h2M : 2^M ≤ 2^(W+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2W : 2^W ≤ 2^(W+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwM : ((2^M : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2M) hw
  have hwW : ((2^W : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2W) hw
  have hLp : μ3 (lp+i) = (sL : ℤ) := by rw [hb3 _ (Or.inl l4)]; exact hsL.1
  have hRp : μ3 (rpp+j) = (sR : ℤ) := by rw [hb3 _ (Or.inl l5)]; exact hsR.1
  refine IEnds.l2gCallS (x := 30) (T' := 32*M+6) (vals := [(sL : ℤ),((g+6 : ℕ) : ℤ),(sv : ℤ),(M : ℤ)])
    (R := fun _ μ' r' => GWr μ3 μ' r3 r' sv M (fun t => ((l2gBit sL t : ℕ) : ℤ))) ?hp ?hargs hd0 ?hT ?cont
  case hp =>
    exact l2gBits_imeets hB hsL2 (hpw3.mono subset_rfl (by omega)) (by omega) (by omega) (Or.inr (by omega)) hsw hwM
  case hargs =>
    exact .cons (ESR.load (ESR.addN (za := lp) (zb := i) (ESR.var (by simp [hσ0,frame,Function.update_apply]))
        (ESR.var (by simp [hσ0,frame,Function.update_apply])) (hW _ (by omega))) (by omega) hLp (hs3 hsL.2))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) .nil)))
  case hT => l2f2tm
  case cont =>
  rintro ret4 μ4 r4 hRL
  have hb4 : ∀ z, (z < g ∨ rg+rc*(W+2) ≤ z) → μ4 z = μ z := fun z hz => by rw [hRL.2.1 z (by omega), hb3 z hz]
  have hs4 : r ⊆ r4 := hs3.trans hRL.2.2.1
  have hpw4 : GRd μ4 r4 (g+6) (W+1) (fun t => ((2^t : ℕ) : ℤ)) := GRd.of_wr hpw3 hRL (Or.inl (by omega))
  have hSN4 : GRd μ4 r4 pn W (fun t => ((SN t : ℕ) : ℤ)) := GRd.of_wr hSN3 hRL (Or.inl (by omega))
  have hSO4 : GRd μ4 r4 po W (fun t => ((SO t : ℕ) : ℤ)) := GRd.of_wr hSOr hRL (Or.inl (by omega))
  have hRp4 : μ4 (rpp+j) = (sR : ℤ) := by rw [hb4 _ (Or.inl l5)]; exact hsR.1
  refine IEnds.l2gCallS (x := 30) (T' := 32*M+6) (vals := [(sR : ℤ),((g+6 : ℕ) : ℤ),((sv+M : ℕ) : ℤ),(M : ℤ)])
    (R := fun _ μ' r' => GWr μ4 μ' r4 r' (sv+M) M (fun t => ((l2gBit sR t : ℕ) : ℤ))) ?hp ?hargs hd0 ?hT ?cont
  case hp =>
    exact l2gBits_imeets hB hsR2 (hpw4.mono subset_rfl (by omega)) (by omega) (by omega) (Or.inr (by omega)) hsw hwM
  case hargs =>
    exact .cons (ESR.load (ESR.addN (za := rpp) (zb := j) (ESR.var (by simp [hσ0,frame,Function.update_apply]))
        (ESR.var (by simp [hσ0,frame,Function.update_apply])) (hW _ (by omega))) (by omega) hRp4 (hs4 hsR.2))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.addN (za := sv) (zb := M)
        (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.var (by simp [hσ0,frame,Function.update_apply]))
        (hW _ (by omega)))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) .nil)))
  case hT => l2f2tm
  case cont =>
  rintro ret5 μ5 r5 hRR
  have hb5 : ∀ z, (z < g ∨ rg+rc*(W+2) ≤ z) → μ5 z = μ z := fun z hz => by rw [hRR.2.1 z (by omega), hb4 z hz]
  have hs5 : r ⊆ r5 := hs4.trans hRR.2.2.1
  have hpw5 : GRd μ5 r5 (g+6) (W+1) (fun t => ((2^t : ℕ) : ℤ)) := GRd.of_wr hpw4 hRR (Or.inl (by omega))
  have hSN5 : GRd μ5 r5 pn W (fun t => ((SN t : ℕ) : ℤ)) := GRd.of_wr hSN4 hRR (Or.inl (by omega))
  have hSO5 : GRd μ5 r5 po W (fun t => ((SO t : ℕ) : ℤ)) := GRd.of_wr hSO4 hRR (Or.inl (by omega))
  have hSL5 : GRd μ5 r5 sv M (fun t => ((l2gBit sL t : ℕ) : ℤ)) :=
    GRd.of_wr (GWr.rd hRL) hRR (Or.inl (by omega))
  have hSR5 : GRd μ5 r5 (sv+M) M (fun t => ((l2gBit sR t : ℕ) : ℤ)) := hRR.rd
  have hmask5 : ∀ q < rc, μ5 (rp+3*q) = ((mask q : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ r5 := fun q hq =>
    ⟨by rw [hb5 _ (Or.inl (by omega))]; exact (hmask q hq).1, hs5 (hmask q hq).2⟩
  have hcN5 : ∀ q < rc, μ5 (rp+3*q+cn) = ((cN q : ℕ) : ℤ) ∧ ((rp+3*q+cn : ℕ) : ℤ) ∈ r5 := fun q hq =>
    ⟨by rw [hb5 _ (Or.inl (by rcases hsel with ⟨_,_,_,e,_⟩ | ⟨_,_,_,e,_⟩ <;> omega))]; exact (hcN q hq).1, hs5 (hcN q hq).2⟩
  have hcO5 : ∀ q < rc, μ5 (rp+3*q+co) = ((cO q : ℕ) : ℤ) ∧ ((rp+3*q+co : ℕ) : ℤ) ∈ r5 := fun q hq =>
    ⟨by rw [hb5 _ (Or.inl (by rcases hsel with ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ <;> omega))]; exact (hcO q hq).1, hs5 (hcO q hq).2⟩
  have hcn2 : cn ≤ 2 := by rcases hsel with ⟨_,_,_,e,_⟩ | ⟨_,_,_,e,_⟩ <;> omega
  have hco2 : co ≤ 2 := by rcases hsel with ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ <;> omega
  have h3w : (3 : ℤ) ≤ lim.word := by have := hk 3 (by omega); exact_mod_cast this
  refine IEnds.l2gCallS (x := 30) (T' := rc*(32*W+100)+20)
    (vals := [(rp : ℤ),(rc : ℤ),(rg : ℤ),(W : ℤ),((g+6 : ℕ) : ℤ),(cn : ℤ),(co : ℤ)])
    (R := fun _ μ' r' => L2f2RowsAt μ5 μ' r5 r' rg W rc mask cN cO) ?hp ?hargs hd0 ?hT ?cont
  case hp =>
    exact l2f2Rows_imeets hR hB (by omega) hmask5 hmask2 hcN5 hcO5 hcn2 hco2 (hpw5.mono subset_rfl (by omega))
      (Or.inl (by omega)) (by omega) (by omega) (by omega) hsw hwW h3w
  case hargs =>
    exact .cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) .nil))))))
  case hT => l2f2tm
  case cont =>
  rintro ret6 μ6 r6 hRW
  have hb6 : ∀ z, (z < g ∨ rg+rc*(W+2) ≤ z) → μ6 z = μ z := fun z hz => by rw [hRW.1 z (by omega), hb5 z hz]
  have hs6 : r ⊆ r6 := hs5.trans hRW.2.1
  have tr6 : ∀ (q m : ℕ) (f : ℕ → ℤ), GRd μ5 r5 q m f → q+m ≤ rg → GRd μ6 r6 q m f := fun q m f h hq t ht =>
    ⟨by rw [hRW.1 _ (Or.inl (by omega))]; exact (h t ht).1, hRW.2.1 (h t ht).2⟩
  have hpw6 := tr6 _ _ _ hpw5 (by omega)
  have hSN6 := tr6 _ _ _ hSN5 (by omega)
  have hSO6 := tr6 _ _ _ hSO5 (by omega)
  have hSL6 := tr6 _ _ _ hSL5 (by omega)
  have hSR6 := tr6 _ _ _ hSR5 (by omega)
  refine IEnds.l2f2StoreS (b := g+0) (z := ((g+6 : ℕ) : ℤ)) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega) (by l2f2tm) ?_
  refine IEnds.l2f2StoreS (b := g+1) (z := (pn : ℤ)) (ESR.addN (za := g) (zb := 1) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 1) (hk 1 (by omega))) (hW _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega) (by l2f2tm) ?_
  refine IEnds.l2f2StoreS (b := g+2) (z := (po : ℤ)) (ESR.addN (za := g) (zb := 2) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 2) (hk 2 (by omega))) (hW _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega) (by l2f2tm) ?_
  refine IEnds.l2f2StoreS (b := g+3) (z := (sv : ℤ)) (ESR.addN (za := g) (zb := 3) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 3) (hk 3 (by omega))) (hW _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega) (by l2f2tm) ?_
  refine IEnds.l2f2StoreS (b := g+4) (z := (rg : ℤ)) (ESR.addN (za := g) (zb := 4) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 4) (hk 4 (by omega))) (hW _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega) (by l2f2tm) ?_
  refine IEnds.l2f2StoreS (b := g+5) (z := (rc : ℤ)) (ESR.addN (za := g) (zb := 5) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 5) (hk 5 (by omega))) (hW _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega) (by l2f2tm) ?_
  refine IEnds.l2gSetL (z := (g : ℤ)) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by l2f2tm) ?_
  dsimp only
  refine ⟨by simp, ?_⟩
  exact l2f2_post_of (mN := mN) (mO := mO) (SN := SN) (SO := SO) hpn hpo hsv hrg (fun z hz => hb6 z (by omega)) hs6 hpw6 hSN6 hSN1 hSN2
    hSO6 hSO1 hSO2 hSL6 hSR6 hRW.2.2

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillPrepAt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: from the memory facts to `L2WBVFillPrepAt`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem l2f2_span {r : Set ℤ} {a n : ℕ} (h : ∀ t < n, ((a+t : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (a : ℤ) (n : ℤ) := by
  intro i h0 h1
  lift i to ℕ using h0
  have := h i (by exact_mod_cast h1)
  simpa using this

theorem l2f2_tab_loc {M k : ℕ} (Q : WalshBandBlock M k) {S : ℕ → ℕ}
    (hex : (∀ t < M, S t = (l2wf2Ones (siteMask Q.val) (M+k)).getD t 0) ∧
      ∀ t, M+t < M+k → S (M+t) = (l2wf2Zeros (siteMask Q.val) (M+k)).getD t 0) (p : Fin (M+k)) :
    (S p.val : ℤ) = ((binaryLocatorIndex M k Q (finSumFinEquiv.symm p)).val : ℤ) := by
  by_cases hpM : p.val < M
  · have e : finSumFinEquiv.symm p = Sum.inl ⟨p.val, hpM⟩ := by
      conv_lhs => rw [show p = Fin.castAdd k ⟨p.val, hpM⟩ from by ext; simp]
      exact finSumFinEquiv_symm_apply_castAdd _
    rw [e]
    rw [l2wf2_loc_inl, hex.1 _ hpM]
  · have hk : p.val - M < k := by have := p.2; omega
    have e : finSumFinEquiv.symm p = Sum.inr ⟨p.val - M, hk⟩ := by
      conv_lhs => rw [show p = Fin.natAdd M ⟨p.val - M, hk⟩ from by ext; simp; omega]
      exact finSumFinEquiv_symm_apply_natAdd _
    rw [e, l2wf2_loc_inr]
    have := hex.2 (p.val - M) (by have := p.2; omega)
    rw [show M + (p.val - M) = p.val by omega] at this
    simp [this]

theorem l2f2_prepAt_of {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} {side : Bool}
    {i j mL mR : ℕ} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {g rc mN mO sL sR : ℕ} {mask cN cO : ℕ → ℕ}
    (hreg : plan.regions = Finset.range rc)
    (hsL : sL = shiftRank (mid x hp) (plan.shiftsL.getD i 0))
    (hsR : sR = shiftRank (mid x hp) (plan.shiftsR.getD j 0))
    (hmN : mN = if side then mR else mL) (hmO : mO = if side then mL else mR)
    (hcN : ∀ q, cN q = if side then plan.capR q else plan.capL q)
    (hcO : ∀ q, cO q = if side then plan.capL q else plan.capR q)
    (hmask : ∀ q, mask q = siteMask (plan.sites q))
    (hP : L2f2Post μ μ' r r' g (mid x hp) (mid x hp+outer x hp) rc mN mO sL sR mask cN cO) :
    L2WBVFillPrepAt x hp plan side i j mL mR μ' r' g
      (g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp)+(mid x hp+outer x hp)+2*mid x hp+
        rc*(mid x hp+outer x hp+2)) := by
  obtain ⟨hout,hsub,h0,h1,h2,h3,h4,h5,hp2,hTN,hTO,hsvL,hsvR,hrows⟩ := hP
  dsimp only [L2WBVFillPrepAt]
  refine ⟨g+6, g+6+(mid x hp+outer x hp+1), g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp),
    g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp)+(mid x hp+outer x hp),
    g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp)+(mid x hp+outer x hp)+2*mid x hp, rc, ?_, ?_, by omega,
    by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [List.length_cons, List.length_nil] at ht
    interval_cases t
    · exact h0.1
    · exact h1.1
    · exact h2.1
    · exact h3.1
    · exact h4.1
    · exact h5.1
  · apply l2f2_span
    intro t ht
    simp only [] at ht
    interval_cases t
    · exact h0.2
    · exact h1.2
    · exact h2.2
    · exact h3.2
    · exact h4.2
    · exact h5.2
  · apply l2f2_span; intro t ht; exact (hp2 t (Nat.lt_succ_iff.mp ht)).2
  · obtain ⟨SN,hc,-,-⟩ := hTN
    apply l2f2_span; intro t ht; exact (hc t ht).2
  · obtain ⟨SO,hc,-,-⟩ := hTO
    apply l2f2_span; intro t ht; exact (hc t ht).2
  · apply l2f2_span; intro t ht
    by_cases htM : t < mid x hp
    · exact (hsvL t htM).2
    · have := (hsvR (t-mid x hp) (Nat.sub_lt_left_of_lt_add (not_lt.mp htM) (by rw [← two_mul]; exact ht))).2
      rwa [show g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp)+(mid x hp+outer x hp)+mid x hp+(t-mid x hp) =
        g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp)+(mid x hp+outer x hp)+t by omega] at this
  · apply l2f2_span; intro t ht
    have hW2 : 0 < mid x hp+outer x hp+2 := by omega
    have hq : t/(mid x hp+outer x hp+2) < rc := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht)
    have hc : t%(mid x hp+outer x hp+2) < mid x hp+outer x hp+2 := Nat.mod_lt _ hW2
    have ht' : t = t/(mid x hp+outer x hp+2)*(mid x hp+outer x hp+2)+t%(mid x hp+outer x hp+2) := by
      rw [Nat.div_add_mod' ]
    obtain ⟨a1,a2,a3⟩ := hrows _ hq
    generalize t/(mid x hp+outer x hp+2) = q at *
    generalize t%(mid x hp+outer x hp+2) = c at *
    subst ht'
    by_cases hcW : c < mid x hp+outer x hp
    · have := (a1 c hcW).2; (convert this using 2; push_cast; ring)
    · by_cases hcW2 : c = mid x hp+outer x hp
      · subst hcW2; have := a2.2; (convert this using 2; push_cast; ring)
      · have e : c = mid x hp+outer x hp+1 := by omega
        subst e; have := a3.2; (convert this using 2; push_cast; ring)
  · intro t ht; exact (hp2 t ht).1
  · obtain ⟨SN,hc,hr,-⟩ := hTN
    intro p hp'; exact ⟨SN p, hr p hp', (hc p hp').1⟩
  · obtain ⟨SO,hc,hr,-⟩ := hTO
    intro p hp'; exact ⟨SO p, hr p hp', (hc p hp').1⟩
  · intro blockL blockR hL hR p
    have key : ∀ (Q : WalshBandBlock (mid x hp) (outer x hp)) (m : ℕ) (S : ℕ → ℕ) (b : ℕ),
        siteMask Q.val = m →
        (∀ t < mid x hp+outer x hp, μ' (b+t) = ((S t : ℕ) : ℤ)) →
        (m < 2^(mid x hp+outer x hp) → (l2wf2Ones m (mid x hp+outer x hp)).length = mid x hp →
          (∀ t < mid x hp, S t = (l2wf2Ones m (mid x hp+outer x hp)).getD t 0) ∧
          ∀ t, mid x hp+t < mid x hp+outer x hp → S (mid x hp+t) = (l2wf2Zeros m (mid x hp+outer x hp)).getD t 0) →
        μ' (b+p.val) = ((binaryLocatorIndex (mid x hp) (outer x hp) Q (finSumFinEquiv.symm p)).val : ℤ) := by
      intro Q m S b hQ hc hex
      subst hQ
      rw [hc p.val p.2]
      exact l2f2_tab_loc Q (hex (siteMask_lt' _) (l2wf2_ones_length Q)) p
    obtain ⟨SN,hcN',-,hexN⟩ := hTN
    obtain ⟨SO,hcO',-,hexO⟩ := hTO
    cases side
    · simp only [Bool.false_eq_true, if_false] at hmN hmO ⊢
      exact ⟨key blockL mN SN _ (by rw [hmN]; exact hL) (fun t ht => (hcN' t ht).1) hexN,
        key blockR mO SO _ (by rw [hmO]; exact hR) (fun t ht => (hcO' t ht).1) hexO⟩
    · simp only [if_true] at hmN hmO ⊢
      exact ⟨key blockR mN SN _ (by rw [hmN]; exact hR) (fun t ht => (hcN' t ht).1) hexN,
        key blockL mO SO _ (by rw [hmO]; exact hL) (fun t ht => (hcO' t ht).1) hexO⟩
  · intro q
    refine ⟨?_, ?_⟩
    · have := (hsvL q.val q.2).1
      rw [this, hsL, l2wf2_shiftBit]
    · have := (hsvR q.val q.2).1
      rw [show g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp)+(mid x hp+outer x hp)+mid x hp+q.val =
        g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp)+(mid x hp+outer x hp)+mid x hp+q.val from rfl]
      rw [this, hsR, l2wf2_shiftBit]
  · exact hreg
  · intro q hq
    obtain ⟨a1,a2,a3⟩ := hrows q hq
    refine ⟨fun t => ?_, ?_, ?_⟩
    · have := (a1 t.val t.2).1
      rw [this, hmask, l2wf2_siteBit]
      by_cases h : t ∈ plan.sites q <;> simp [h]
    · rw [a2.1, hcN]
    · rw [a3.1, hcO]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillPrepDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the fill preparation, native part

`frontierL2WBV_fillPrep_done`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem l2f2_clock (W rc c0 : ℕ) (hrc : rc ≤ c0) :
    l2f2MainTime W rc ≤ 1100*(1+c0)*(12^W*(2*W+1)) := by
  unfold l2f2MainTime
  have h1 : 1 ≤ 12^W := Nat.one_le_pow _ _ (by norm_num)
  have h2 : rc*(32*W+100) ≤ c0*(100*(2*W+1)) := Nat.mul_le_mul hrc (by omega)
  have h3 : 100*(2*W+1)*c0 ≤ 100*(2*W+1)*c0*12^W := Nat.le_mul_of_pos_right _ h1
  have h4 : (400*W+1000)*1 ≤ (400*W+1000)*12^W := Nat.mul_le_mul_left _ h1
  have h5 : 1100*(1+c0)*(12^W*(2*W+1)) = 1100*(2*W+1)*12^W + 1100*(2*W+1)*c0*12^W := by ring
  nlinarith

set_option maxHeartbeats 1600000 in
theorem frontierL2WBV_fillPrep_done : type_of% @frontierL2WBV_fillPrep := by
  intro ps
  obtain ⟨s0,k0,hpoly⟩ := frontierL2WBV_rawPoly_done
  refine ⟨⟨l2f2Lib, 0, 1100*(1+ps.pairC), 2,
    fun pars => polyBound (2*ps.pairC+20) 0 pars*polyBound s0 k0 pars,
    ⟨(2*ps.pairC+20)+s0,0+k0,fun pars => by rw [l2wbv_polyBound_mul]⟩,
    fun pars => polyBound 5 0 pars*polyBound s0 k0 pars,
    ⟨5+s0,0+k0,fun pars => by rw [l2wbv_polyBound_mul]⟩,?_⟩⟩
  intro base P hI lim d x _ hp source plan gh mem live g w i j mL mR hLaid hg hi hj hdep hsp hsw hword
  obtain ⟨Ly⟩ := l2gLay_of_laid hLaid
  have hq : 16^(mid x hp+outer x hp) ≤ polyBound s0 k0 (foldedScratchOracleTask.pars x) := hpoly x hp
  have e0 : ∀ s pars, polyBound s 0 pars = 2^s := fun s pars => by unfold polyBound; simp
  simp only [e0] at hsp hword ⊢
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = polyBound s0 k0 (foldedScratchOracleTask.pars x) := ⟨_,rfl⟩
  rw [← hZ] at hq hsp hword ⊢
  obtain ⟨W,hW⟩ : ∃ W, W = mid x hp+outer x hp := ⟨_,rfl⟩
  obtain ⟨q,hqd⟩ : ∃ q, q = 16^W := ⟨_,rfl⟩
  rw [← hW] at hq
  rw [← hqd] at hq
  have hqW : W < q := by
    rw [hqd]
    calc W < 2^W := Nat.lt_two_pow_self
      _ ≤ 16^W := Nat.pow_le_pow_left (by norm_num) _
  have hMW : mid x hp ≤ W := by omega
  have hrcC := Ly.hrcC
  have hS : 2*ps.pairC+20 ≤ 2^(2*ps.pairC+20) := Nat.lt_two_pow_self.le
  have h1 : (2*ps.pairC+20)*q ≤ 2^(2*ps.pairC+20)*Z := Nat.mul_le_mul hS hq
  have hfsz : 6+(W+1)+W+W+2*mid x hp+Ly.rc*(W+2) ≤ 2^(2*ps.pairC+20)*Z := by
    have h2 : Ly.rc*(W+2) ≤ ps.pairC*(q+1) := Nat.mul_le_mul hrcC (by omega)
    have h3 : (2*ps.pairC+20)*q = 2*ps.pairC*q+20*q := by ring
    have h4 : ps.pairC*(q+1) ≤ 2*ps.pairC*q := by nlinarith [Nat.zero_le ps.pairC]
    omega
  have hsp' : g+(6+(W+1)+W+W+2*mid x hp+Ly.rc*(W+2)) ≤ lim.space := by omega
  have h2W : 2^(W+1) ≤ 2^5*Z := by
    have h' : 2^W ≤ q := by rw [hqd]; exact Nat.pow_le_pow_left (by norm_num) _
    have : 2^(W+1) ≤ 2*q := by rw [pow_succ]; omega
    nlinarith
  have hqpos : 1 ≤ q := by omega
  have hw : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2W) hword
  have h16 : (16 : ℤ) ≤ lim.word := le_trans (by
    have : 16 ≤ 2^5*Z := by nlinarith
    exact_mod_cast this) hword
  have hI0 : P[base+0]? = some (l2f2MainBody (base+1) (base+2) (base+3) (base+4)) := by
    rw [hI 0 (by simp [l2f2Lib])]; simp [l2f2Lib]
  have hPw : P[base+1]? = some l2gPwBody := by rw [hI 1 (by simp [l2f2Lib])]; simp [l2f2Lib]
  have hB : P[base+2]? = some l2gBitsBody := by rw [hI 2 (by simp [l2f2Lib])]; simp [l2f2Lib]
  have hC : P[base+3]? = some l2f2CmpBody := by rw [hI 3 (by simp [l2f2Lib])]; simp [l2f2Lib]
  have hR : P[base+4]? = some (l2f2RowsBody (base+2)) := by rw [hI 4 (by simp [l2f2Lib])]; simp [l2f2Lib]
  have hspace : g+6+(W+1)+W+W+2*mid x hp+Ly.rc*(W+2) ≤ lim.space := by omega
  have hspace' : g+6+(W+1)+W+W+2*(mid x hp)+Ly.rc*(W+2) ≤ lim.space := hspace
  have hclk := l2f2_clock W Ly.rc ps.pairC hrcC
  have hclk' : l2f2MainTime W Ly.rc ≤ 1100*(1+ps.pairC)*l2wbvRootLine x hp := by
    unfold l2wbvRootLine; rw [← hW]; exact hclk
  have hsel : ∀ c1 c2 : ℕ, ∀ hs : (w = 1 ∧ (if decide (w=1) then mR else mL) = mR ∧
        (if decide (w=1) then mL else mR) = mL ∧ c1 = 2 ∧ c2 = 1) ∨
      (w ≠ 1 ∧ (if decide (w=1) then mR else mL) = mL ∧ (if decide (w=1) then mL else mR) = mR ∧ c1 = 1 ∧ c2 = 2),
      (∀ q < Ly.rc, mem (Ly.rp+3*q+c1) = (((if decide (w=1) then plan.capR q else plan.capL q : ℕ)) : ℤ) ∧
        ((Ly.rp+3*q+c1 : ℕ) : ℤ) ∈ live) →
      (∀ q < Ly.rc, mem (Ly.rp+3*q+c2) = (((if decide (w=1) then plan.capL q else plan.capR q : ℕ)) : ℤ) ∧
        ((Ly.rp+3*q+c2 : ℕ) : ℤ) ∈ live) →
      IMeets lim P (base+0) d [(gh.lay : ℤ),(mid x hp : ℤ),(outer x hp : ℤ),w,(i : ℤ),(j : ℤ),(mL : ℤ),(mR : ℤ),(g : ℤ)]
        mem live (1100*(1+ps.pairC)*l2wbvRootLine x hp)
        fun ret μ' live' => ∃ pr f : ℕ, ret = (pr : ℤ) ∧ g ≤ pr ∧ pr ≤ f ∧
          f ≤ g+2^(2*ps.pairC+20)*Z ∧ live ⊆ live' ∧
          (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
          L2WBVFillPrepAt x hp plan (decide (w = 1)) i j mL mR μ' live' pr f := by
    intro c1 c2 hs hc1 hc2
    have hM := l2f2Main_imeets (P := P) (p := base+0) (pPw := base+1) (pB := base+2) (pC := base+3) (pR := base+4)
      hI0 hPw hB hC hR (by omega : d+1 < lim.depth) (lay := gh.lay) (M := mid x hp) (k := outer x hp) (i := i) (j := j) (mL := mL) (mR := mR)
      (g := g) (w := w) (W := W) (stop := Ly.stop) (fb := Ly.fb) (lp := Ly.lp) (rpp := Ly.rpp) (rc := Ly.rc) (rp := Ly.rp)
      (sL := shiftRank (mid x hp) (plan.shiftsL.getD i 0)) (sR := shiftRank (mid x hp) (plan.shiftsR.getD j 0))
      (mN := if decide (w=1) then mR else mL) (mO := if decide (w=1) then mL else mR) (cn := c1) (co := c2)
      (mask := fun q => siteMask (plan.sites q))
      (cN := fun q => if decide (w=1) then plan.capR q else plan.capL q)
      (cO := fun q => if decide (w=1) then plan.capL q else plan.capR q)
      hW Ly.hstop Ly.hfb Ly.hlp Ly.hrpp Ly.hrc Ly.hrp
      ⟨(Ly.hSL i hi).1, (Ly.hSL i hi).2⟩ ⟨(Ly.hSR j hj).1, (Ly.hSR j hj).2⟩
      (l2wf2_shiftRank_lt _) (l2wf2_shiftRank_lt _) Ly.hmask (fun q => by rw [hW]; exact siteMask_lt' _)
      hc1 hc2 (by
        rcases hs with ⟨a,b,c,d',e⟩ | ⟨a,b,c,d',e⟩
        · exact Or.inl ⟨a,by simpa [a] using b, by simpa [a] using c,d',e⟩
        · exact Or.inr ⟨a,by simpa [a] using b, by simpa [a] using c,d',e⟩)
      (by have := Ly.b1; omega) (by have := Ly.b1; have := Ly.b3; omega) (by have := Ly.b1; have := Ly.b3; omega)
      (by have := Ly.b4; have := Ly.b1; omega) (by have := Ly.b5; have := Ly.b1; omega)
      (by have := Ly.b6; have := Ly.b1; omega) hspace
      hsw hw h16
    refine hM.mono hclk' ?_
    rintro ret μ' r' ⟨hret, hPost⟩
    have hAt := l2f2_prepAt_of (side := decide (w=1)) (i := i) (j := j) (mL := mL) (mR := mR)
      (mN := if decide (w=1) then mR else mL) (mO := if decide (w=1) then mL else mR)
      (sL := shiftRank (mid x hp) (plan.shiftsL.getD i 0)) (sR := shiftRank (mid x hp) (plan.shiftsR.getD j 0))
      (mask := fun q => siteMask (plan.sites q))
      (cN := fun q => if decide (w=1) then plan.capR q else plan.capL q)
      (cO := fun q => if decide (w=1) then plan.capL q else plan.capR q)
      Ly.hreg rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by rw [hW] at hPost; exact hPost)
    exact ⟨g, g+6+(W+1)+W+W+2*mid x hp+Ly.rc*(W+2), hret, le_refl _, by omega, by omega,
      hPost.2.1, hPost.1, by rw [hW] at hPost ⊢; exact hAt⟩
  by_cases hw1 : w = 1
  · exact hsel 2 1 (Or.inl ⟨hw1, by simp [hw1], by simp [hw1], rfl, rfl⟩)
      (fun q hq => by simpa [hw1] using Ly.hcR q hq) (fun q hq => by simpa [hw1] using Ly.hcL q hq)
  · exact hsel 1 2 (Or.inr ⟨hw1, by simp [hw1], by simp [hw1], rfl, rfl⟩)
      (fun q hq => by simpa [hw1] using Ly.hcL q hq) (fun q hq => by simpa [hw1] using Ly.hcR q hq)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBV_fillPrep_done

end

/-! ### merged from `FrontierL2_Build_BKVecRawFillFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The raw fill, assembled from the three native parts
-/

namespace APSPResearch
namespace Frontier

theorem frontierL2WBV_rawFill_final : type_of% @frontierL2WBV_rawFill := fun ps =>
  frontierL2WBV_rawFill_of ps (frontierL2WBV_fillPrep_done ps) (frontierL2WBV_fillLeaf_done ps)
    (frontierL2WBV_fillStep_done ps)

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBV_rawFill_final

end

/-! ### merged from `FrontierL2_Build_BKVecRawFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

/-- The low vec raw stage, from the proved parts. -/
theorem frontierL2WBV_raw_final : type_of% @frontierL2WBV_raw := fun ps =>
  frontierL2WBV_raw_of ps (frontierL2WBV_rawBands_done ps) (frontierL2WBV_rawGates_done ps)
    (frontierL2WBV_rawFill_final ps) frontierL2WBV_rawPoly_done frontierL2WBV_rawKey_done

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBV_raw_final

end

/-! ### merged from `FrontierL2_Build_BKVecRootsMathPf` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial

noncomputable section

theorem l2wbr_prog_eq_pf (right α β : Bool) (x x' : ℕ → ℤ) (g : ℕ) :
    (∑ d : Fin 12, (l2wbrC0 right α β d*x d.val+
      if 1 ≤ g then l2wbrC1 right α β d*x' d.val else 0)) =
    l2wbrProg right α β x
      (if 1 ≤ g then x' (6+(if (if right then α else β) then 2 else 0)) else 0) := by
  by_cases hg : 1 ≤ g <;>
  cases right <;> cases α <;> cases β <;>
  simp [hg, Fin.sum_univ_succ, l2wbrC0, l2wbrC1, l2wbrF, l2wbrN, l2wbrO, alignedChannelNormal, alignedChannelOpposite,
    alignedChannelForms, alignedNormalForm, alignedOppositeForm, l2wbrProg, finProdFinEquiv, Fin.divNat, Fin.modNat, Polynomial.coeff_one] <;> ring

theorem l2wbrF_eq (right α β : Bool) (d : Fin 12) :
    l2wbrF right α β d = C (l2wbrC0 right α β d) + X * C (l2wbrC1 right α β d) := by
  cases right <;> cases α <;> cases β <;> fin_cases d <;>
  (ext n; rcases n with _ | _ | n <;>
  simp [l2wbrC0, l2wbrC1, l2wbrF, l2wbrN, l2wbrO, alignedChannelNormal, alignedChannelOpposite,
    alignedChannelForms, alignedNormalForm, alignedOppositeForm, finProdFinEquiv, Fin.divNat, Fin.modNat, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul])

theorem l2wbrF_coeff (right α β : Bool) (d : Fin 12) (T : ℤ[X]) (g : ℕ) :
    (l2wbrF right α β d * T).coeff g =
      l2wbrC0 right α β d * T.coeff g + if 1 ≤ g then l2wbrC1 right α β d * T.coeff (g-1) else 0 := by
  rw [l2wbrF_eq]
  rcases g with _ | g
  · simp [add_mul, coeff_C_mul]
  · simp [add_mul, coeff_C_mul, mul_assoc, coeff_X_mul]

theorem l2wbrT_congr (right : Bool) (rawN : ℕ → ℤ) (A B A' B' : ℕ → Bool) (t : ℕ)
    (hA : ∀ s < t, A s = A' s) (hB : ∀ s < t, B s = B' s) (h : ℕ) :
    l2wbrT right rawN A B t h = l2wbrT right rawN A' B' t h := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [l2wbrT]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hA t (by omega), hB t (by omega), ih (fun s hs => hA s (by omega)) (fun s hs => hB s (by omega))]

theorem testBit_lt_two_pow_succ (a t : ℕ) (ha : a < 2^(t+1)) : Nat.testBit a t = decide (2^t ≤ a) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [pow_succ] at ha
  have hp : 0 < 2^t := by positivity
  generalize 2^t = p at *
  have h1 : a / p < 2 := by rw [Nat.div_lt_iff_lt_mul hp]; omega
  have h2 := (by omega : ∀ q : ℕ, q < 2 → q = 1 ∨ q = 0) _ h1
  rcases h2 with h | h
  · have : p ≤ a := by have := Nat.div_pos_iff.1 (by omega : 0 < a / p); exact this.2
    simp [h, this]
  · have : ¬ p ≤ a := fun hh => by have := Nat.div_pos hh hp; omega
    simp [h, this]


theorem l2wbrV_T_pf (right : Bool) (rawN : ℕ → ℤ) (D t h b a g : ℕ) (hb : b < 2^t) (ha : a < 2^t)
    (hg : g < D) :
    l2wbrV right rawN D t (l2wbrEnc (2^t) D h b a g) =
      (l2wbrT right rawN (Nat.testBit a) (Nat.testBit b) t h).coeff g := by
  induction t generalizing h b a g with
  | zero =>
    have hb0 : b = 0 := by simpa using hb
    have ha0 : a = 0 := by simpa using ha
    subst hb0 ha0
    have h1 : (h*D+g) % D = g := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
    have h2 : (h*D+g) / D = h := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hg]; simp
    simp only [l2wbrV, l2wbrEnc, l2wbrT, coeff_C, pow_zero, mul_one, add_zero, h1, h2]
  | succ t ih =>
    have hP : 0 < 2^t := by positivity
    rw [pow_succ'] at hb ha ⊢
    generalize hPdef : 2^t = P at *
    have hD : 0 < D := by omega
    have e1 : l2wbrEnc (2*P) D h b a g % D = g := by
      unfold l2wbrEnc; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
    have e2 : l2wbrEnc (2*P) D h b a g / D = (h*(2*P)+b)*(2*P)+a := by
      unfold l2wbrEnc; rw [Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt hg]; simp
    have e3 : ((h*(2*P)+b)*(2*P)+a) % (2*P) = a := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    have e4 : ((h*(2*P)+b)*(2*P)+a) / (2*P) = h*(2*P)+b := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha]; simp
    have e5 : (h*(2*P)+b) % (2*P) = b := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    have e6 : (h*(2*P)+b) / (2*P) = h := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb]; simp
    have hbp : b % P < P := Nat.mod_lt _ hP
    have hap : a % P < P := Nat.mod_lt _ hP
    have tA : decide (P ≤ a) = Nat.testBit a t := by rw [← hPdef, testBit_lt_two_pow_succ a t (by rw [pow_succ', hPdef]; exact ha)]
    have tB : decide (P ≤ b) = Nat.testBit b t := by rw [← hPdef, testBit_lt_two_pow_succ b t (by rw [pow_succ', hPdef]; exact hb)]
    simp only [l2wbrV, l2wbrStep, hPdef, e1, e2, e3, e4, e5, e6, tA, tB]
    simp only [l2wbrT]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [l2wbrF_coeff, ih _ _ _ _ hbp hap hg]
    have hg' : 1 ≤ g → g - 1 < D := fun _ => by omega
    have hcA : ∀ s < t, Nat.testBit (a % P) s = Nat.testBit a s := fun s hs => by
      rw [← hPdef, Nat.testBit_mod_two_pow]; simp [hs]
    have hcB : ∀ s < t, Nat.testBit (b % P) s = Nat.testBit b s := fun s hs => by
      rw [← hPdef, Nat.testBit_mod_two_pow]; simp [hs]
    rw [l2wbrT_congr right rawN _ _ _ _ t hcA hcB]
    by_cases h1 : 1 ≤ g
    · rw [if_pos h1, if_pos h1, ih _ _ _ _ hbp hap (hg' h1), l2wbrT_congr right rawN _ _ _ _ t hcA hcB]
    · rw [if_neg h1, if_neg h1]

theorem l2wbr_sizes_pf (K M D : ℕ) :
    2*∑ t ∈ Finset.range M, l2wbrSize K M D (t+1) ≤ l2wbrSize K M D 0 := by
  have key : ∀ M : ℕ, 2*(∑ t ∈ Finset.range M, 12^(M-(t+1))*4^(t+1)) + 4^M = 12^M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have : ∑ t ∈ Finset.range M, 12^(M+1-(t+1))*4^(t+1) =
          12*∑ t ∈ Finset.range M, 12^(M-(t+1))*4^(t+1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have := Finset.mem_range.1 ht
        have e : M+1-(t+1) = (M-(t+1))+1 := by omega
        rw [e, pow_succ]; ring
      rw [this]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_succ] at ih ⊢
      omega
  have e : ∑ t ∈ Finset.range M, l2wbrSize K M D (t+1) =
      K*D*∑ t ∈ Finset.range M, 12^(M-(t+1))*4^(t+1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold l2wbrSize; ring
  rw [e]
  have := key M
  unfold l2wbrSize
  simp only [Nat.sub_zero, pow_zero, mul_one]
  calc 2*(K*D*∑ t ∈ Finset.range M, 12^(M-(t+1))*4^(t+1))
      = K*D*(2*∑ t ∈ Finset.range M, 12^(M-(t+1))*4^(t+1)) := by ring
    _ ≤ K*D*12^M := Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ _) (key M).le)
    _ = K*12^M*D := by ring

theorem abs_prog_le (right α β : Bool) (x x' : ℕ → ℤ) (g : ℕ) (B : ℤ) (hB : 0 ≤ B)
    (hx : ∀ j < 12, |x j| ≤ B) (hx' : ∀ j < 12, |x' j| ≤ B) :
    |l2wbrProg right α β x
      (if 1 ≤ g then x' (6+(if (if right then α else β) then 2 else 0)) else 0)| ≤ 8*B := by
  have hy : |(if 1 ≤ g then x' (6+(if (if right then α else β) then 2 else 0)) else 0)| ≤ B := by
    by_cases hg1 : 1 ≤ g
    · rw [if_pos hg1]
      refine hx' _ ?_
      have : (if (if right then α else β) then 2 else 0) ≤ 2 := by split_ifs <;> norm_num
      omega
    · rw [if_neg hg1]; simpa using hB
  generalize (if 1 ≤ g then x' (6+(if (if right then α else β) then 2 else 0)) else 0) = y at hy
  have h0 := abs_le.1 (hx 0 (by norm_num))
  have h2 := abs_le.1 (hx 2 (by norm_num))
  have h3 := abs_le.1 (hx 3 (by norm_num))
  have h5 := abs_le.1 (hx 5 (by norm_num))
  have h6 := abs_le.1 (hx 6 (by norm_num))
  have h8 := abs_le.1 (hx 8 (by norm_num))
  have h9 := abs_le.1 (hx 9 (by norm_num))
  have h11 := abs_le.1 (hx 11 (by norm_num))
  have hy' := abs_le.1 hy
  unfold l2wbrProg
  simp only []
  split_ifs <;> (rw [abs_le]; constructor <;> linarith)

theorem enc_lt (P D H h b a g : ℕ) (hh : h < H) (hb : b < P) (ha : a < P) (hg : g < D) :
    l2wbrEnc P D h b a g < H*P*P*D := by
  have s : ∀ x Y c : ℕ, x < Y → c < P → x*P+c < Y*P := fun x Y c hx hc => by
    calc x*P+c < x*P+P := by omega
      _ = (x+1)*P := by ring
      _ ≤ Y*P := Nat.mul_le_mul_right _ hx
  have h1 := s h H b hh hb
  have h2 := s _ _ a h1 ha
  unfold l2wbrEnc
  have h3 : ((h*P+b)*P+a)*D+g < (H*P*P)*D := by
    calc ((h*P+b)*P+a)*D+g < ((h*P+b)*P+a)*D+D := by omega
      _ = (((h*P+b)*P+a)+1)*D := by ring
      _ ≤ (H*P*P)*D := Nat.mul_le_mul_right _ h2
  exact h3

theorem l2wbrV_bound_pf (right : Bool) (rawN : ℕ → ℤ) (K M D B : ℕ)
    (hB : ∀ c < K*12^M, |rawN c| ≤ (B : ℤ)) (t : ℕ) (ht : t ≤ M) (i : ℕ) (hi : i < l2wbrSize K M D t) :
    |l2wbrV right rawN D t i| ≤ ((8^t*B : ℕ) : ℤ) := by
  induction t generalizing i with
  | zero =>
    have hD : 0 < D := by
      rcases Nat.eq_zero_or_pos D with h | h
      · subst h; simp [l2wbrSize] at hi
      · exact h
    simp only [l2wbrV]
    split_ifs
    · have : i / D < K*12^M := by
        rw [Nat.div_lt_iff_lt_mul hD]; unfold l2wbrSize at hi; simpa [mul_comm, mul_assoc, mul_left_comm] using hi
      simpa using hB _ this
    · simp
  | succ t ih =>
    have hD : 0 < D := by
      rcases Nat.eq_zero_or_pos D with h | h
      · subst h; simp [l2wbrSize] at hi
      · exact h
    have hP : 0 < 2^t := by positivity
    have iht := ih (by omega)
    have hlt : t < M := by omega
    have h4 : (4:ℕ)^t = 2^t*2^t := by rw [← mul_pow]; norm_num
    simp only [l2wbrV, l2wbrStep]
    generalize hPdef : 2^t = P at *
    have hq : i / D < K*12^(M-(t+1))*(2*P)*(2*P) := by
      rw [Nat.div_lt_iff_lt_mul hD]
      have : l2wbrSize K M D (t+1) = K*12^(M-(t+1))*(2*P)*(2*P)*D := by
        unfold l2wbrSize
        rw [pow_succ, h4]
        ring
      rw [← this]; exact hi
    have hh : i / D / (2*P) / (2*P) < K*12^(M-(t+1)) := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.div_lt_iff_lt_mul (by omega)]
      exact hq
    have hg : i % D < D := Nat.mod_lt _ hD
    have hbp : i / D / (2*P) % (2*P) % P < P := Nat.mod_lt _ hP
    have hap : i / D % (2*P) % P < P := Nat.mod_lt _ hP
    have valid : ∀ j g', j < 12 → g' < D →
        l2wbrEnc P D (12*(i / D / (2*P) / (2*P))+j) (i / D / (2*P) % (2*P) % P) (i / D % (2*P) % P) g'
          < l2wbrSize K M D t := by
      intro j g' hj hg'
      have e12 : 12*(i / D / (2*P) / (2*P))+j < K*12^(M-t) := by
        have : 12^(M-t) = 12*12^(M-(t+1)) := by
          rw [show M-t = (M-(t+1))+1 by omega, pow_succ]; ring
        rw [this]; nlinarith
      have := enc_lt P D _ _ _ _ _ e12 hbp hap hg'
      have e : l2wbrSize K M D t = K*12^(M-t)*P*P*D := by
        unfold l2wbrSize
        rw [h4]; ring
      rw [e]; exact this
    have hB' : (0:ℤ) ≤ ((8^t*B : ℕ) : ℤ) := by positivity
    let Xf : ℕ → ℕ → ℤ := fun g' j => l2wbrV right rawN D t (l2wbrEnc P D (12*(i / D / (2*P) / (2*P))+j) (i / D / (2*P) % (2*P) % P) (i / D % (2*P) % P) g')
    have hx : ∀ j < 12, |Xf (i % D) j| ≤ ((8^t*B : ℕ) : ℤ) := fun j hj => iht _ (valid j _ hj hg)
    have hx' : ∀ j < 12, |Xf (i % D - 1) j| ≤ ((8^t*B : ℕ) : ℤ) := fun j hj => iht _ (valid j _ hj (by omega))
    rw [l2wbr_prog_eq_pf right _ _ (Xf (i % D)) (Xf (i % D - 1)) (i % D)]
    have := abs_prog_le right (decide (P ≤ i / D % (2*P))) (decide (P ≤ i / D / (2*P) % (2*P))) (Xf (i % D)) (Xf (i % D - 1)) (i % D) _ hB' hx hx'
    refine this.trans ?_
    push_cast
    rw [pow_succ]; push_cast; linarith

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRootsMathPf2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial

noncomputable section

theorem l2wbrT_expand (right : Bool) (rawN : ℕ → ℤ) (A B : ℕ → Bool) (t h : ℕ) :
    l2wbrT right rawN A B t h =
      ∑ dd : Fin t → Fin 12, (∏ s : Fin t, l2wbrF right (A s) (B s) (dd s)) *
        C (rawN (h*12^t + ∑ s : Fin t, (dd s).val*12^s.val)) := by
  induction t generalizing h with
  | zero => simp [l2wbrT]
  | succ t ih =>
    simp only [l2wbrT, ih]
    refine Eq.trans ?_ (Equiv.sum_comp (Fin.snocEquiv fun _ => Fin 12) _)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun dd _ => ?_
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc]
    have : h*12^(t+1) + (∑ s : Fin t, (dd s).val*12^s.val + d.val*12^t) = (12*h+d.val)*12^t + ∑ s : Fin t, (dd s).val*12^s.val := by ring
    simp only [Fin.val_last]
    rw [this]; ring

theorem bits_exists (M : ℕ) (f : Fin M → Bool) :
    (∑ j : Fin M, if f j then 2^j.val else 0) < 2^M ∧
      ∀ j : Fin M, Nat.testBit (∑ j : Fin M, if f j then 2^j.val else 0) j.val = f j := by
  induction M with
  | zero => simp
  | succ M ih =>
    obtain ⟨h1, h2⟩ := ih (fun j => f j.succ)
    set a' := ∑ j : Fin M, if f j.succ then 2^j.val else 0 with ha'
    have hs : (∑ j : Fin (M+1), if f j then 2^j.val else 0) = (if f 0 then 1 else 0) + 2*a' := by
      rw [Fin.sum_univ_succ, ha', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ, pow_succ]
      split_ifs <;> ring
    rw [hs]
    have hc : (if f 0 then 1 else 0) < 2 := by split_ifs <;> norm_num
    refine ⟨by rw [pow_succ]; omega, fun j => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.val_zero, Nat.testBit_zero]
      cases f 0 <;> simp
    · simp only [Fin.val_succ, Nat.testBit_succ]
      have : ((if f 0 then 1 else 0) + 2*a') / 2 = a' := by split_ifs <;> omega
      rw [this]; exact h2 j

theorem l2wbvChMask_split {M : ℕ} (ch : Finset (LowRunSite M)) :
    l2wbvChMask ch = (∑ j : Fin M, if decide (Sum.inl j ∈ ch) then 2^j.val else 0) +
      2^M*(∑ j : Fin M, if decide (Sum.inr j ∈ ch) then 2^j.val else 0) := by
  unfold l2wbvChMask
  have : ∑ i ∈ ch, 2^l2wbvSiteBit i = ∑ i : LowRunSite M, if i ∈ ch then 2^l2wbvSiteBit i else 0 := by
    rw [← Finset.sum_filter]; congr 1; ext i; simp
  rw [this, Fintype.sum_sum_type, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : Sum.inl j ∈ ch <;> simp [l2wbvSiteBit, hj]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : Sum.inr j ∈ ch <;> simp [l2wbvSiteBit, hj, pow_add]

theorem l2wbvRawIdx_split {M k : ℕ} (w : AlignedRawHalf M k) :
    l2wbvRawIdx w = (∑ j : Fin M, (3*(w.1 (.inl j)).val+(w.2 (.inl j)).val)*12^j.val) +
      12^M*∑ j : Fin k, (3*(w.1 (.inr j)).val+(w.2 (.inr j)).val)*12^j.val := by
  unfold l2wbvRawIdx
  rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [finSumFinEquiv_symm_apply_castAdd]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [finSumFinEquiv_symm_apply_natAdd, pow_add]; ring

theorem l2wbr_root_pf {M k : ℕ} (right : Bool) (raw : AlignedRawHalf M k → ℤ) (rawN : ℕ → ℤ)
    (hraw : ∀ w, rawN (l2wbvRawIdx w) = raw w) (ch : Finset (LowRunSite M)) (o : LowRunOuterLetters k) :
    ∃ a b : ℕ, a < 2^M ∧ b < 2^M ∧ l2wbvChMask ch = a+2^M*b ∧
      l2wbrT right rawN (Nat.testBit a) (Nat.testBit b) M (l2wbvOuterIdx o) =
        lowRunChannelRoot right raw ch o := by
  obtain ⟨ha, hta⟩ := bits_exists M (fun j => decide (Sum.inl j ∈ ch))
  obtain ⟨hb, htb⟩ := bits_exists M (fun j => decide (Sum.inr j ∈ ch))
  refine ⟨_, _, ha, hb, l2wbvChMask_split ch, ?_⟩
  rw [l2wbrT_expand]
  unfold lowRunChannelRoot
  let e : (Fin M → Fin 4) × (Fin M → Fin 3) ≃ (Fin M → Fin 12) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.piCongrRight fun _ => finProdFinEquiv)
  symm
  refine Fintype.sum_equiv e _ _ fun inner => ?_
  have hidx : l2wbvOuterIdx o*12^M + ∑ s : Fin M, (e inner s).val*12^s.val =
      l2wbvRawIdx (lowRunJoinOuter inner o) := by
    rw [l2wbvRawIdx_split]
    unfold l2wbvOuterIdx
    have : ∀ s : Fin M, (e inner s).val = (3*(inner.1 s).val+(inner.2 s).val) := by
      intro s
      simp [e, finProdFinEquiv]; ring
    simp only [this]
    dsimp only [lowRunJoinOuter, Sum.elim]
    ring
  rw [hidx, hraw]
  rw [mul_comm]
  congr 1
  rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hta j, htb j]
  show _ = l2wbrF right _ _ (finProdFinEquiv (inner.1 j, inner.2 j))
  simp only [l2wbrF, Equiv.symm_apply_apply]
  cases right <;> rfl

theorem l2wbr_prog_eq_done : type_of% @l2wbr_prog_eq := @l2wbr_prog_eq_pf
theorem l2wbrV_T_done : type_of% @l2wbrV_T := @l2wbrV_T_pf
theorem l2wbr_root_done : type_of% @l2wbr_root := @l2wbr_root_pf
theorem l2wbrV_bound_done : type_of% @l2wbrV_bound := @l2wbrV_bound_pf
theorem l2wbr_sizes_done : type_of% @l2wbr_sizes := @l2wbr_sizes_pf

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2wbr_prog_eq_done
#print axioms APSPResearch.Frontier.l2wbrV_T_done
#print axioms APSPResearch.Frontier.l2wbr_root_done
#print axioms APSPResearch.Frontier.l2wbrV_bound_done
#print axioms APSPResearch.Frontier.l2wbr_sizes_done

end

/-! ### merged from `FrontierL2_Build_BKVecRootsStageCopy` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots: the copy procedure (stage `0`)

Body (frame `[src, out, N, D]`):
```
v4 := N·D ; for v5 < v4: M(out+v5) := 0 ; for v5 < N: M(out+v5·D) := M(src+v5) ; v0 := 0
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def l2wbrCopyZero : Stmt := Stmt.for 5 (v 4) (.store (v 1 +' v 5) (k 0))

def l2wbrCopyPut : Stmt := Stmt.for 5 (v 2) (.store (v 1 +' v 5 *' v 3) (M (v 0 +' v 5)))

def l2wbrCopyBody : Stmt :=
  .set 4 (v 2 *' v 3) ;; l2wbrCopyZero ;; l2wbrCopyPut ;; .set 0 (k 0)

def l2wbrCopyLib (_ : ℕ) : Program := [l2wbrCopyBody]

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The zero loop. -/
theorem l2wbrCopyZero_iends {σ : State} {r0 : Set ℤ} {src out M : ℕ}
    (h0 : σ.loc 0 = src) (h1 : σ.loc 1 = out) (h4 : σ.loc 4 = (M : ℤ))
    (hS : out+M ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d l2wbrCopyZero σ r0 (16*M+6) fun σ' r' =>
      (∀ y, y ≠ 5 → σ'.loc y = σ.loc y) ∧
      (∀ z, σ'.mem z = if out ≤ z ∧ z < out+M then 0 else σ.mem z) ∧ r0 ⊆ r' ∧
      ∀ i < M, ((out+i : ℕ) : ℤ) ∈ r' := by
  have hW : (M : ℤ) ≤ lim.word := by
    have : (M : ℤ) ≤ lim.space := by exact_mod_cast (by omega : M ≤ lim.space)
    omega
  have hS' : (out : ℤ)+M ≤ lim.space := by exact_mod_cast hS
  refine IEnds.for (i := 5) (hi := v 4)
    (fun j σ' r' => (∀ y, y ≠ 5 → σ'.loc y = σ.loc y) ∧
      (∀ z, σ'.mem z = if out ≤ z ∧ z < out+j then 0 else σ.mem z) ∧ r0 ⊆ r' ∧
      ∀ i < j, ((out+i : ℕ) : ℤ) ∈ r') M 5 ?_ ?_ (fun _ _ _ h => h) ?_ hW (by simp [Expr.cost]; omega)
  · refine ⟨fun y hy => by simp [Function.update_apply, hy], fun z => ?_, le_rfl,
      fun i hi => absurd hi (by omega)⟩
    simp
  · rintro j σ' r' hj hc ⟨gl, gM, gK, gL⟩
    have g1 : σ'.loc 1 = out := by rw [gl 1 (by omega), h1]
    have ea : (v 1 +' v 5).val σ' = ((out+j : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, g1, hc]; push_cast; ring
    refine IEnds.store ?_ ?_ ?_ (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, g1, hc, abs_le, true_and]; push_cast; omega
    · simp only [Expr.Safe]; omega
    · rw [ea]; simp only [Limits.Addr]; push_cast; omega
    rw [ea, Int.toNat_natCast]
    refine ⟨by simp [hc], fun y hy => ?_, fun z => ?_, ?_, fun i hi => ?_⟩
    · simp [Function.update_apply, hy, gl y hy]
    · simp only [Expr.val]
      by_cases hz : z = out+j
      · subst hz; simp
      · rw [Function.update_of_ne hz, gM z]
        by_cases h : out ≤ z ∧ z < out+j
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
    · exact gK.trans (by intro x hx; exact Set.mem_insert_of_mem _ hx)
    · by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (gL i (by omega))
  · rintro j σ' r' hj hc ⟨gl, -⟩
    exact ⟨trivial, by simp [Expr.val, gl 4 (by omega), h4], reads_reg rfl⟩

/-- The put loop. -/
theorem l2wbrCopyPut_iends {σ : State} {r0 : Set ℤ} {src out N D : ℕ}
    (h0 : σ.loc 0 = src) (h1 : σ.loc 1 = out) (h2 : σ.loc 2 = N) (h3 : σ.loc 3 = D)
    (hD : 1 ≤ D) (hsrc : src+N ≤ out) (hS : out+N*D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hl : ∀ i < N, ((src+i : ℕ) : ℤ) ∈ r0) :
    IEnds lim P d l2wbrCopyPut σ r0 (30*N+6) fun σ' r' =>
      (∀ i < N, σ'.mem (out+i*D) = σ.mem (src+i)) ∧
      (∀ z, (∀ i < N, z ≠ out+i*D) → σ'.mem z = σ.mem z) ∧ r0 ⊆ r' ∧
      ∀ i < N, ((out+i*D : ℕ) : ℤ) ∈ r' := by
  have hND : N ≤ N*D := Nat.le_mul_of_pos_right N hD
  have hW : (N : ℤ) ≤ lim.word := by
    have : (N : ℤ) ≤ lim.space := by exact_mod_cast (by omega : N ≤ lim.space)
    omega
  have hjD : ∀ j < N, j*D+D ≤ N*D := fun j hj => by
    have := Nat.mul_le_mul_right D (show j+1 ≤ N by omega)
    rw [Nat.succ_mul] at this; exact this
  refine IEnds.for (i := 5) (hi := v 2)
    (fun j σ' r' => σ'.loc 0 = src ∧ σ'.loc 1 = out ∧ σ'.loc 2 = N ∧ σ'.loc 3 = D ∧
      (∀ i < j, σ'.mem (out+i*D) = σ.mem (src+i)) ∧
      (∀ z, (∀ i < j, z ≠ out+i*D) → σ'.mem z = σ.mem z) ∧ r0 ⊆ r' ∧
      ∀ i < j, ((out+i*D : ℕ) : ℤ) ∈ r') N 20 ?_ ?_ (fun _ _ _ h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩) ?_ hW
    (by simp [Expr.cost]; omega)
  · exact ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3,
      fun i hi => absurd hi (by omega), fun z _ => rfl, le_rfl, fun i hi => absurd hi (by omega)⟩
  · rintro j σ' r' hj hc ⟨g0, g1, g2, g3, gA, gM, gK, gL⟩
    have hjd := hjD j hj
    have ea : (v 1 +' v 5 *' v 3).val σ' = ((out+j*D : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, g1, g3, hc]; push_cast; ring
    have hSz : (out : ℤ)+(N : ℤ)*(D : ℤ) ≤ lim.space := by exact_mod_cast hS
    have hjDz : (j : ℤ)*(D : ℤ)+(D : ℤ) ≤ (N : ℤ)*(D : ℤ) := by exact_mod_cast hjd
    have hsrcz : (src : ℤ)+(N : ℤ) ≤ out := by exact_mod_cast hsrc
    have hne : ∀ i < j, src+j ≠ out+i*D := fun i hi => by
      have : i*D ≥ 0 := Nat.zero_le _
      omega
    have hmv : σ'.mem (src+j) = σ.mem (src+j) := gM _ (fun i hi => hne i hi)
    have ee : (M (v 0 +' v 5)).val σ' = σ.mem (src+j) := by
      simp only [Expr.val, Op.eval, g0, hc]
      rw [show ((src : ℤ)+(j : ℤ)).toNat = src+j by omega, hmv]
    have hd0 : (0 : ℤ) ≤ D := by positivity
    refine IEnds.store ?_ ?_ ?_ (reads_reg rfl) ⟨reads_reg rfl, ?_⟩ (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, g1, g3, hc, abs_le, true_and]
      have : (0 : ℤ) ≤ (j : ℤ)*(D : ℤ) := by positivity
      refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, g0, hc, abs_le, true_and, Limits.Addr]
      refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · rw [ea]; simp only [Limits.Addr]; push_cast; omega
    · simp only [Expr.val, Op.eval, g0, hc]
      have := hl j hj
      push_cast at this ⊢; exact gK this
    rw [ea, ee, Int.toNat_natCast]
    refine ⟨by simp [hc], ?_, ?_, ?_, ?_, ?_, fun z hz => ?_, ?_, fun i hi => ?_⟩
    · simp [g0]
    · simp [g1]
    · simp [g2]
    · simp [g3]
    · intro i hi
      simp only
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne (by
          intro h
          have h2 : i*D = j*D := by omega
          have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < D) h2
          omega)]
        rw [gA i (by omega)]
    · simp only
      rw [Function.update_of_ne (hz j (by omega))]
      exact gM z (fun i hi => hz i (by omega))
    · exact gK.trans (by intro x hx; exact Set.mem_insert_of_mem _ hx)
    · by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (gL i (by omega))
  · rintro j σ' r' hj hc ⟨g0, g1, g2, -⟩
    exact ⟨trivial, by simp [Expr.val, g2], reads_reg rfl⟩

theorem frontierL2WBR_copy_done : type_of% @frontierL2WBR_copy := by
  refine ⟨{ lib := l2wbrCopyLib, entry := 0, C := 60, depth := 0, spec := ?_ }⟩
  intro base P hInst lim d mem live src out N D hlive hsrc hout hD hdep hsw hw
  have hb0 : P[base+0]? = some l2wbrCopyBody := by
    rw [hInst 0 (by simp [l2wbrCopyLib])]; simp [l2wbrCopyLib]
  refine IMeets.of_body hb0 ?_
  unfold l2wbrCopyBody
  have hND : N ≤ N*D := Nat.le_mul_of_pos_right N hD
  have hSz : ((N*D : ℕ) : ℤ) ≤ lim.space := by
    have : N*D ≤ lim.space := by omega
    exact_mod_cast this
  have hset : (v 2 *' v 3).Safe lim ⟨frame [(src : ℤ),(out : ℤ),(N : ℤ),(D : ℤ)], mem⟩ := by
    simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_succ, List.getD_cons_zero,
      abs_le, true_and]
    push_cast at hSz
    refine ⟨?_, ?_⟩ <;> nlinarith [Int.natCast_nonneg N, Int.natCast_nonneg D]
  refine IEnds.seq 4 (IEnds.set (Q := fun σ' r' => σ' = ⟨Function.update
      (frame [(src : ℤ),(out : ℤ),(N : ℤ),(D : ℤ)]) 4 ((N*D : ℕ) : ℤ), mem⟩ ∧ r' = live)
      hset (reads_reg rfl) (by simp [Expr.cost]) ⟨?_, rfl⟩) ?_ (by omega)
  · simp only [Expr.val, Op.eval, frame]; simp
  rintro σ1 r1 ⟨rfl, rfl⟩
  have z1 := l2wbrCopyZero_iends (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update (frame [(src : ℤ),(out : ℤ),(N : ℤ),(D : ℤ)]) 4 ((N*D : ℕ) : ℤ), mem⟩)
    (r0 := r1) (src := src) (out := out) (M := N*D) (by simp [frame]) (by simp [frame])
    (by simp) (by omega) hsw
  refine IEnds.seq (16*(N*D)+6) z1 ?_ (by omega)
  rintro σ2 r2 ⟨aloc, aM, aK, aL⟩
  have hl2 : ∀ i < N, ((src+i : ℕ) : ℤ) ∈ r2 := fun i hi => by
    apply aK; have := hlive i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have z2 := l2wbrCopyPut_iends (lim := lim) (P := P) (d := d) (σ := σ2) (r0 := r2)
    (src := src) (out := out) (N := N) (D := D) (by rw [aloc 0 (by omega)]; simp [frame])
    (by rw [aloc 1 (by omega)]; simp [frame]) (by rw [aloc 2 (by omega)]; simp [frame])
    (by rw [aloc 3 (by omega)]; simp [frame]) hD hsrc (by omega) hsw hl2
  refine IEnds.seq (30*N+6) z2 ?_ (by omega)
  rintro σ3 r3 ⟨pA, pM, pK, pL⟩
  refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]; omega) ?_
  have hsub : ∀ i < N, i*D+D ≤ N*D := fun i hi => by
    have := Nat.mul_le_mul_right D (show i+1 ≤ N by omega)
    rw [Nat.succ_mul] at this; exact this
  have hmem2 : ∀ z, σ2.mem z = if out ≤ z ∧ z < out+N*D then 0 else mem z := fun z => aM z
  refine ⟨aK.trans pK, fun z hz => ?_, fun i h0 hi => ?_, fun j hj => ?_⟩
  · show σ3.mem z = mem z
    rw [pM z (fun i hi => by have := hsub i hi; omega), hmem2 z, if_neg (by omega)]
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = (t : ℤ) := ⟨i.toNat, by omega⟩
    have ht : t < N*D := by exact_mod_cast hi
    have := pK (aL t ht)
    push_cast at this ⊢; exact this
  · show σ3.mem (out+j) = if j % D = 0 then mem (src+j/D) else 0
    by_cases hj0 : j % D = 0
    · rw [if_pos hj0]
      have hjq : j = (j/D)*D := by
        have := Nat.div_add_mod j D; rw [hj0, Nat.mul_comm D] at this; omega
      have hq : j/D < N := by
        by_contra h
        have : N*D ≤ (j/D)*D := Nat.mul_le_mul_right D (by omega)
        omega
      have := pA (j/D) hq
      rw [← hjq] at this
      rw [this, hmem2, if_neg (by omega)]
    · rw [if_neg hj0, pM _ (fun i hi h => hj0 (by
        have : j = i*D := by omega
        rw [this]; exact Nat.mul_mod_left i D)), hmem2, if_pos (by omega)]

end

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBR_copy_done

end

/-! ### merged from `FrontierL2_Build_BKVecRootsStageA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots, stage: the `a` loop

One round of the `a'` loop (`v10`): split `a'`, set `nb, ob, wo`, the input and output bases and
`oo·S`, then run the `g` loop.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def l2wbrABody : Stmt :=
  l2wbrFlag 10 14 15 ;;
  .set 16 (v 5 *' v 12 +' (k 1 -' v 5) *' v 14) ;;
  .set 17 (v 5 *' v 14 +' (k 1 -' v 5) *' v 12) ;;
  .set 19 (k 2 -' v 17) ;;
  .set 25 (v 23 +' v 15 *' v 4) ;;
  .set 26 (v 24 +' v 10 *' v 4) ;;
  .set 27 (k 2 *' v 17 *' v 6) ;;
  l2wbrGLoop

def l2wbrALoop : Stmt := Stmt.for 10 (v 7) l2wbrABody

def l2wbrKeepA (y : ℕ) : Prop :=
  y < 11 ∨ y = 12 ∨ y = 13 ∨ (20 ≤ y ∧ y ≤ 24) ∨ (28 ≤ y ∧ y ≤ 31)

/-- The global facts of one stage. -/
structure L2StEnv (lim : Limits) (t H D inB outB : ℕ) (W μ0 : ℕ → ℤ) : Prop where
  hD : 1 ≤ D
  hH : 1 ≤ H
  hW : ∀ j < 12*H*(2^t*2^t*D), μ0 (inB+j) = W j
  hbd : ∀ j < 12*H*(2^t*2^t*D), 8*|W j| ≤ lim.word
  hin : inB + 12*H*(2^t*2^t*D) ≤ outB
  hout : outB + H*(2*2^t)*(2*2^t)*D ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hw64 : 64 ≤ lim.word

theorem l2wbr_two_le (t H D : ℕ) (hD : 1 ≤ D) (hH : 1 ≤ H) :
    2*2^t ≤ 12*H*(2^t*2^t*D) := by
  have h1 : 1 ≤ 2^t := Nat.one_le_two_pow
  have h2 : 2^t ≤ 2^t*2^t := Nat.le_mul_of_pos_right _ h1
  have h3 : 2^t*2^t ≤ 2^t*2^t*D := Nat.le_mul_of_pos_right _ hD
  have h4 : 2^t*2^t*D ≤ H*(2^t*2^t*D) := Nat.le_mul_of_pos_left _ hH
  calc 2*2^t ≤ 12*(H*(2^t*2^t*D)) := by omega
    _ = 12*H*(2^t*2^t*D) := by ring

theorem l2wbr_nb (right α β : Bool) :
    (if right then (1 : ℤ) else 0) * (if β then 1 else 0) +
      (1 - (if right then (1 : ℤ) else 0)) * (if α then 1 else 0) =
      if (if right then β else α) then 1 else 0 := by
  cases right <;> cases α <;> cases β <;> simp

theorem l2wbr_wo (ob : Bool) : (2 : ℤ) - (if ob then 1 else 0) = if ob then 1 else 2 := by
  cases ob <;> simp

theorem l2wbr_oo (ob : Bool) (S : ℕ) :
    (2 : ℤ) * (if ob then 1 else 0) * (S : ℤ) = (((if ob then 2 else 0) * S : ℕ) : ℤ) := by
  cases ob <;> simp

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem l2wbrABody_iends {σ : State} {r : Set ℤ} {right : Bool} {t H D inB outB h b a : ℕ}
    {W μ0 : ℕ → ℤ} (E : L2StEnv lim t H D inB outB W μ0) (hh : h < H) (hb : b < 2*2^t)
    (ha : a < 2*2^t)
    (l3 : σ.loc 3 = ((2^t : ℕ) : ℤ)) (l4 : σ.loc 4 = D)
    (l5 : σ.loc 5 = if right then 1 else 0)
    (l6 : σ.loc 6 = ((2^t*2^t*D : ℕ) : ℤ)) (l10 : σ.loc 10 = a)
    (l12 : σ.loc 12 = if decide (2^t ≤ b) then 1 else 0)
    (l23 : σ.loc 23 = ((inB+12*h*(2^t*2^t*D)+(b%2^t)*2^t*D : ℕ) : ℤ))
    (l24 : σ.loc 24 = ((outB+(h*(2*2^t)+b)*(2*2^t)*D : ℕ) : ℤ))
    (l29 : σ.loc 29 = ((3*(2^t*2^t*D) : ℕ) : ℤ)) (l30 : σ.loc 30 = ((6*(2^t*2^t*D) : ℕ) : ℤ))
    (l31 : σ.loc 31 = ((9*(2^t*2^t*D) : ℕ) : ℤ))
    (hμ : ∀ z < outB, σ.mem z = μ0 z)
    (hlive : ∀ z, inB ≤ z → z < inB+12*H*(2^t*2^t*D) → (z : ℤ) ∈ r) :
    IEnds lim P d l2wbrABody σ r (80*D+70) fun σ' r' =>
      WrR outB (l2wbrStep right D t W) ((h*(2*2^t)+b)*(2*2^t)*D+a*D) D σ.mem σ'.mem r r' ∧
      ∀ y, l2wbrKeepA y → σ'.loc y = σ.loc y := by
  have hD := E.hD
  have hH := E.hH
  have hPpos : 0 < 2^t := Nat.two_pow_pos t
  obtain ⟨S, hSd⟩ : ∃ S, S = 2^t*2^t*D := ⟨_, rfl⟩
  rw [← hSd] at l6 l23 l29 l30 l31 hlive
  have hW := E.hW
  have hbd := E.hbd
  have hin := E.hin
  have hout := E.hout
  rw [← hSd] at hW hbd hin
  have hPS : 2^t ≤ S := by rw [hSd]; nlinarith
  have hS2 : 2*S ≤ 12*H*S := by nlinarith
  have houtS : outB ≤ lim.space := by
    have : 0 ≤ H*(2*2^t)*(2*2^t)*D := Nat.zero_le _
    omega
  have hSw : ((12*H*S : ℕ) : ℤ) ≤ lim.word := by
    have : 12*H*S ≤ lim.space := by omega
    have : ((12*H*S : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    have := E.hsw; omega
  have hw64 := E.hw64
  have hPw : ((2^t : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : 2^t ≤ 12*H*S)) hSw
  obtain ⟨αb, hαb⟩ : ∃ αb, decide (2^t ≤ a) = αb := ⟨_, rfl⟩
  obtain ⟨βb, hβb⟩ : ∃ βb, decide (2^t ≤ b) = βb := ⟨_, rfl⟩
  rw [hβb] at l12
  unfold l2wbrABody
  refine IEnds.seq 20 (l2wbrFlag_iends (vi := 10) (fl := 14) (lo := 15) (a := a) (Pn := 2^t) l3 l10 ha hPw
    (by omega) (by omega) (by omega) (by omega) (by omega)) ?_ (by omega)
  rintro σ1 r1 ⟨f14, f15, hm1, rfl, hl1⟩
  have hf14 : σ1.loc 14 = if αb then 1 else 0 := by rw [f14, ← hαb]; simp
  have hk : ∀ y, y ≠ 14 → y ≠ 15 → σ1.loc y = σ.loc y := hl1
  have e5 : σ1.loc 5 = if right then 1 else 0 := by rw [hk 5 (by omega) (by omega), l5]
  have e12 : σ1.loc 12 = if βb then 1 else 0 := by rw [hk 12 (by omega) (by omega), l12]
  have e3 : σ1.loc 3 = ((2^t : ℕ) : ℤ) := by rw [hk 3 (by omega) (by omega), l3]
  have e4 : σ1.loc 4 = D := by rw [hk 4 (by omega) (by omega), l4]
  have e6 : σ1.loc 6 = (S : ℤ) := by rw [hk 6 (by omega) (by omega), l6]
  have e10 : σ1.loc 10 = a := by rw [hk 10 (by omega) (by omega), l10]
  have e23 : σ1.loc 23 = ((inB+12*h*S+(b%2^t)*2^t*D : ℕ) : ℤ) := by
    rw [hk 23 (by omega) (by omega), l23]
  have e24 : σ1.loc 24 = ((outB+(h*(2*2^t)+b)*(2*2^t)*D : ℕ) : ℤ) := by
    rw [hk 24 (by omega) (by omega), l24]
  have e15 : σ1.loc 15 = (((a%2^t) : ℕ) : ℤ) := f15
  refine IEnds.setAtThen' (if (if right then βb else αb) then 1 else 0) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, e5, e12, hf14]
    cases right <;> cases αb <;> cases βb <;> simp <;> omega
  · simp only [Expr.val, Op.eval, e5, e12, hf14]; exact l2wbr_nb right αb βb
  refine IEnds.setAtThen' (if (if right then αb else βb) then 1 else 0) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, e5, e12, hf14]
    cases right <;> cases αb <;> cases βb <;> simp <;> omega
  · simp only [Expr.val, Op.eval, Function.update_apply, e5, e12, hf14]
    cases right <;> cases αb <;> cases βb <;> simp
  refine IEnds.setAtThen' (if (if right then αb else βb) then 1 else 2) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply]
    cases right <;> cases αb <;> cases βb <;> simp <;> omega
  · simp only [Expr.val, Op.eval, Function.update_apply]
    cases right <;> cases αb <;> cases βb <;> simp
  obtain ⟨ib, hib⟩ : ∃ ib, ib = inB+12*h*S+(b%2^t)*2^t*D+(a%2^t)*D := ⟨_, rfl⟩
  have hbl : b % 2^t < 2^t := Nat.mod_lt _ hPpos
  have hal : a % 2^t < 2^t := Nat.mod_lt _ hPpos
  have haddr := fun g δ (hg : g < D) (hδ : δ < 12) =>
    l2wbr_addr_lt (P := 2^t) (D := D) (H := H) (h := h) (bl := b%2^t) (al := a%2^t) (g := g)
      (δ := δ) hh hbl hal hg hδ
  rw [← hSd] at haddr
  have hib0 := haddr 0 0 hD (by norm_num)
  simp only [Nat.zero_mul, Nat.add_zero] at hib0
  generalize hblE : b%2^t = bl at *
  generalize halE : a%2^t = al at *
  have hibz : (ib : ℤ) = ((inB+12*h*S+bl*2^t*D : ℕ) : ℤ) + ((al*D : ℕ) : ℤ) := by
    rw [hib]; push_cast; ring
  have hinz : (inB : ℤ) + 12*(H:ℤ)*(S:ℤ) ≤ outB := by exact_mod_cast hin
  have hib0z : (12:ℤ)*(h:ℤ)*(S:ℤ) + (bl:ℤ)*2^t*(D:ℤ) + (al:ℤ)*(D:ℤ) < 12*(H:ℤ)*(S:ℤ) := by
    exact_mod_cast hib0
  have hSwz : (12:ℤ)*(H:ℤ)*(S:ℤ) ≤ lim.word := by exact_mod_cast hSw
  have hoz : (outB : ℤ) ≤ lim.space := by exact_mod_cast houtS
  have hsw' := E.hsw
  have p1 : (0:ℤ) ≤ (al:ℤ)*(D:ℤ) := by positivity
  have p2 : (0:ℤ) ≤ (bl:ℤ)*2^t*(D:ℤ) := by positivity
  have p3 : (0:ℤ) ≤ 12*(h:ℤ)*(S:ℤ) := by positivity
  refine IEnds.setAtThen' (ib : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, e23, e15, e4, abs_le]
    refine ⟨by linarith, by linarith, by linarith⟩
  · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, e23, e15, e4]
    rw [hib]; push_cast; ring
  have houtle := l2wbr_out_le (m := 2*2^t) (D := D) (H := H) (h := h) (b := b) (a := a) hh hb ha
  obtain ⟨Ob, hOb⟩ : ∃ Ob, Ob = (h*(2*2^t)+b)*(2*2^t)*D := ⟨_, rfl⟩
  obtain ⟨OH, hOH⟩ : ∃ OH, OH = H*(2*2^t)*(2*2^t)*D := ⟨_, rfl⟩
  obtain ⟨aD, haD⟩ : ∃ aD, aD = a*D := ⟨_, rfl⟩
  rw [← hOb, ← haD, ← hOH] at houtle
  rw [← hOH] at hout
  rw [← hOb] at e24 l24
  have haDz : (a : ℤ) * (D : ℤ) = (aD : ℤ) := by rw [haD]; push_cast; ring
  refine IEnds.setAtThen' ((outB+(Ob+aD) : ℕ) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, e24, e10, e4, haDz, abs_le]
    omega
  · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, e24, e10, e4, haDz]
    ring
  refine IEnds.setAtThen' ((((if (if right then αb else βb) then 2 else 0)*S : ℕ)) : ℤ) ?_ ?_
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply]
    cases right <;> cases αb <;> cases βb <;> simp [e6] <;> omega
  · simp only [Expr.val, Op.eval, Function.update_apply]
    cases right <;> cases αb <;> cases βb <;> simp [e6]
  have hyi : l2wbrYi right αb βb < 12 := by
    unfold l2wbrYi
    have : (if (if right then αb else βb) = true then 2 else 0) ≤ 2 := by
      cases right <;> cases αb <;> cases βb <;> simp
    omega
  have hSpace : outB+(Ob+aD)+D ≤ lim.space := by omega
  refine (l2wbrGLoop_iends (P := P) (d := d) (outB := outB) (ob := Ob+aD) (ib := ib) (S := S)
    (lo := inB) (hi := inB+12*H*S) (D := D) (oo := if (if right then αb else βb) then 2 else 0)
    (μ0 := μ0) (right := right) (α := αb) (β := βb) (F := l2wbrStep right D t W) rfl
    (by simp [Function.update_apply, e4]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply, hk 29 (by omega) (by omega), l29])
    (by simp [Function.update_apply, hk 30 (by omega) (by omega), l30])
    (by simp [Function.update_apply, hk 31 (by omega) (by omega), l31])
    (fun z hz => by show σ1.mem z = _; rw [hm1]; exact hμ z hz)
    (fun j hj => ?_) (fun z h1 h2 => ?_) (fun j hj δ hδ => ?_) (fun j hj hj1 => ?_) hin
    hlive hSpace E.hsw E.hw64).mono ?_ ?_
  · have := l2wbr_step_cell right D t H inB W μ0 hD (by rw [hSd] at hW; exact hW) h b a j hh hb ha hj
    rw [hαb, hβb, ← hSd, hblE, halE, ← hib] at this
    rw [show Ob+aD+j = ((h*(2*2^t)+b)*(2*2^t)+a)*D+j by rw [hOb, haD]; ring]
    exact this
  · have e := hW (z-inB) (by omega)
    rw [show inB+(z-inB) = z by omega] at e
    rw [e]; exact hbd _ (by omega)
  · have := haddr j δ hj hδ
    rw [hib]; omega
  · have := haddr (j-1) (l2wbrYi right αb βb) (by omega) hyi
    rw [hib]; omega
  · simp [Expr.cost]
  · rintro σ' r' ⟨gl, gW⟩
    refine ⟨?_, fun y hy => ?_⟩
    · have gW' := gW
      simp only [] at gW'
      rw [hm1] at gW'
      rw [← haD, ← hOb] at *
      exact gW'
    · have hy' : y ≠ 14 ∧ y ≠ 15 ∧ y ≠ 16 ∧ y ≠ 17 ∧ y ≠ 19 ∧ y ≠ 25 ∧ y ≠ 26 ∧ y ≠ 27 ∧
          y ≠ 11 ∧ (y < 32 ∨ 38 ≤ y) := by unfold l2wbrKeepA at hy; omega
      rw [gl y hy'.2.2.2.2.2.2.2.2.2 hy'.2.2.2.2.2.2.2.2.1]
      simp [Function.update_apply, hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2.1, hy'.2.2.2.2.1,
        hy'.2.2.2.2.2.1, hy'.2.2.2.2.2.2.1, hy'.2.2.2.2.2.2.2.1, hk y hy'.1 hy'.2.1]

def l2wbrKeepB (y : ℕ) : Prop :=
  y < 10 ∨ y = 12 ∨ y = 13 ∨ (20 ≤ y ∧ y ≤ 24) ∨ (28 ≤ y ∧ y ≤ 31)

set_option maxHeartbeats 4000000 in
theorem l2wbrALoop_iends {σ : State} {r : Set ℤ} {right : Bool} {t H D inB outB h b : ℕ}
    {W μ0 : ℕ → ℤ} (E : L2StEnv lim t H D inB outB W μ0) (hh : h < H) (hb : b < 2*2^t)
    (l3 : σ.loc 3 = ((2^t : ℕ) : ℤ)) (l4 : σ.loc 4 = D)
    (l5 : σ.loc 5 = if right then 1 else 0)
    (l6 : σ.loc 6 = ((2^t*2^t*D : ℕ) : ℤ)) (l7 : σ.loc 7 = ((2*2^t : ℕ) : ℤ))
    (l12 : σ.loc 12 = if decide (2^t ≤ b) then 1 else 0)
    (l23 : σ.loc 23 = ((inB+12*h*(2^t*2^t*D)+(b%2^t)*2^t*D : ℕ) : ℤ))
    (l24 : σ.loc 24 = ((outB+(h*(2*2^t)+b)*(2*2^t)*D : ℕ) : ℤ))
    (l29 : σ.loc 29 = ((3*(2^t*2^t*D) : ℕ) : ℤ)) (l30 : σ.loc 30 = ((6*(2^t*2^t*D) : ℕ) : ℤ))
    (l31 : σ.loc 31 = ((9*(2^t*2^t*D) : ℕ) : ℤ))
    (hμ : ∀ z < outB, σ.mem z = μ0 z)
    (hlive : ∀ z, inB ≤ z → z < inB+12*H*(2^t*2^t*D) → (z : ℤ) ∈ r) :
    IEnds lim P d l2wbrALoop σ r ((2*2^t)*(80*D+78)+6) fun σ' r' =>
      WrR outB (l2wbrStep right D t W) ((h*(2*2^t)+b)*(2*2^t)*D) ((2*2^t)*D) σ.mem σ'.mem r r' ∧
      ∀ y, l2wbrKeepB y → σ'.loc y = σ.loc y := by
  have hw64 := E.hw64
  have hPw : ((2*2^t : ℕ) : ℤ) ≤ lim.word := by
    have hD := E.hD
    have hH := E.hH
    have h1 := l2wbr_two_le t H D hD hH
    have h2 : 12*H*(2^t*2^t*D) ≤ lim.space := by
      have := E.hin; have := E.hout; omega
    have : ((2*2^t : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : 2*2^t ≤ lim.space)
    have := E.hsw; omega
  refine (l2wbrLoopWr (σ := σ) (r := r) (i := 10) (k := 7) (outB := outB)
    (ob := (h*(2*2^t)+b)*(2*2^t)*D) (n := 2*2^t) (len := D) (Tb := 80*D+70) (T := (2*2^t)*(80*D+78)+6)
    (F := l2wbrStep right D t W) l2wbrKeepA (by omega) (Or.inl (by omega)) l7 hPw ?_ (le_of_eq (by ring))).mono
    le_rfl ?_
  · intro j hj σ' r' hc gl gm hr
    have kA : ∀ y, y ≠ 10 → (y < 11 ∨ y = 12 ∨ y = 13 ∨ (20 ≤ y ∧ y ≤ 24) ∨ (28 ≤ y ∧ y ≤ 31)) →
        σ'.loc y = σ.loc y := fun y h10 hy => gl y hy h10
    have key := l2wbrABody_iends (P := P) (d := d) (σ := σ') (r := r') (right := right) (t := t)
      (H := H) (D := D) (inB := inB) (outB := outB) (h := h) (b := b) (a := j) (W := W) (μ0 := μ0)
      E hh hb hj (by rw [kA 3 (by omega) (by omega), l3]) (by rw [kA 4 (by omega) (by omega), l4])
      (by rw [kA 5 (by omega) (by omega), l5]) (by rw [kA 6 (by omega) (by omega), l6]) hc
      (by rw [kA 12 (by omega) (by omega), l12]) (by rw [kA 23 (by omega) (by omega), l23])
      (by rw [kA 24 (by omega) (by omega), l24]) (by rw [kA 29 (by omega) (by omega), l29])
      (by rw [kA 30 (by omega) (by omega), l30]) (by rw [kA 31 (by omega) (by omega), l31])
      (fun z hz => by rw [gm z (Or.inl (by omega)), hμ z hz])
      (fun z h1 h2 => hr (hlive z h1 h2))
    refine key.mono le_rfl ?_
    rintro σ'' r'' ⟨hw, hl⟩
    exact ⟨hw, hl 10 (by unfold l2wbrKeepA; omega), fun y hy _ => hl y hy⟩
  · rintro σ' r' ⟨gl, gW⟩
    refine ⟨?_, fun y hy => gl y ?_ ?_⟩
    · simpa using gW
    · unfold l2wbrKeepB at hy; unfold l2wbrKeepA; omega
    · unfold l2wbrKeepB at hy; omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRootsStageB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots, stage: the `b` loop

One round of the `b'` loop (`v9`): split `b'`, set the input base `v23` and the output base `v24`,
then run the `a'` loop.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def l2wbrBBody : Stmt :=
  l2wbrFlag 9 12 13 ;;
  .set 23 (v 20 +' v 13 *' v 3 *' v 4) ;;
  .set 24 (v 1 +' (v 8 *' v 7 +' v 9) *' v 7 *' v 4) ;;
  l2wbrALoop

def l2wbrBLoop : Stmt := Stmt.for 9 (v 7) l2wbrBBody

def l2wbrKeepC (y : ℕ) : Prop := y < 10 ∨ (20 ≤ y ∧ y ≤ 22) ∨ (28 ≤ y ∧ y ≤ 31)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem l2wbrBBody_iends {σ : State} {r : Set ℤ} {right : Bool} {t H D inB outB h b : ℕ}
    {W μ0 : ℕ → ℤ} (E : L2StEnv lim t H D inB outB W μ0) (hh : h < H) (hb : b < 2*2^t)
    (l3 : σ.loc 3 = ((2^t : ℕ) : ℤ)) (l4 : σ.loc 4 = D)
    (l5 : σ.loc 5 = if right then 1 else 0)
    (l6 : σ.loc 6 = ((2^t*2^t*D : ℕ) : ℤ)) (l7 : σ.loc 7 = ((2*2^t : ℕ) : ℤ))
    (l1 : σ.loc 1 = outB) (l8 : σ.loc 8 = h) (l9 : σ.loc 9 = b)
    (l20 : σ.loc 20 = ((inB+12*h*(2^t*2^t*D) : ℕ) : ℤ))
    (l29 : σ.loc 29 = ((3*(2^t*2^t*D) : ℕ) : ℤ)) (l30 : σ.loc 30 = ((6*(2^t*2^t*D) : ℕ) : ℤ))
    (l31 : σ.loc 31 = ((9*(2^t*2^t*D) : ℕ) : ℤ))
    (hμ : ∀ z < outB, σ.mem z = μ0 z)
    (hlive : ∀ z, inB ≤ z → z < inB+12*H*(2^t*2^t*D) → (z : ℤ) ∈ r) :
    IEnds lim P d l2wbrBBody σ r ((2*2^t)*(80*D+78)+60) fun σ' r' =>
      WrR outB (l2wbrStep right D t W) ((h*(2*2^t)+b)*(2*2^t)*D) ((2*2^t)*D) σ.mem σ'.mem r r' ∧
      ∀ y, l2wbrKeepC y → σ'.loc y = σ.loc y := by
  have hD := E.hD
  have hH := E.hH
  have hPpos : 0 < 2^t := Nat.two_pow_pos t
  obtain ⟨S, hSd⟩ : ∃ S, S = 2^t*2^t*D := ⟨_, rfl⟩
  rw [← hSd] at l6 l20 l29 l30 l31 hlive
  have hW := E.hW
  have hbd := E.hbd
  have hin := E.hin
  have hout := E.hout
  rw [← hSd] at hW hbd hin
  obtain ⟨m, hm⟩ : ∃ m, m = 2*2^t := ⟨_, rfl⟩
  rw [← hm] at l7 hb
  have hmpos : 0 < m := by omega
  have hPS : 2^t ≤ S := by rw [hSd]; nlinarith
  have hS2 : 2*S ≤ 12*H*S := by nlinarith
  have houtS : outB ≤ lim.space := by
    have : 0 ≤ H*(2*2^t)*(2*2^t)*D := Nat.zero_le _
    omega
  have hSw : ((12*H*S : ℕ) : ℤ) ≤ lim.word := by
    have : 12*H*S ≤ lim.space := by omega
    have : ((12*H*S : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    have := E.hsw; omega
  have hw64 := E.hw64
  have hPw : ((2^t : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : 2^t ≤ 12*H*S)) hSw
  obtain ⟨βb, hβb⟩ : ∃ βb, decide (2^t ≤ b) = βb := ⟨_, rfl⟩
  unfold l2wbrBBody
  refine IEnds.seq 20 (l2wbrFlag_iends (vi := 9) (fl := 12) (lo := 13) (a := b) (Pn := 2^t) l3 l9
    (by omega) hPw (by omega) (by omega) (by omega) (by omega) (by omega)) ?_ (by omega)
  rintro σ1 r1 ⟨f12, f13, hm1, rfl, hl1⟩
  have hk : ∀ y, y ≠ 12 → y ≠ 13 → σ1.loc y = σ.loc y := hl1
  have e3 : σ1.loc 3 = ((2^t : ℕ) : ℤ) := by rw [hk 3 (by omega) (by omega), l3]
  have e4 : σ1.loc 4 = D := by rw [hk 4 (by omega) (by omega), l4]
  have e1 : σ1.loc 1 = outB := by rw [hk 1 (by omega) (by omega), l1]
  have e7 : σ1.loc 7 = (m : ℤ) := by rw [hk 7 (by omega) (by omega), l7]
  have e8 : σ1.loc 8 = h := by rw [hk 8 (by omega) (by omega), l8]
  have e9 : σ1.loc 9 = b := by rw [hk 9 (by omega) (by omega), l9]
  have e20 : σ1.loc 20 = ((inB+12*h*S : ℕ) : ℤ) := by rw [hk 20 (by omega) (by omega), l20]
  have hbl : b % 2^t < 2^t := Nat.mod_lt _ hPpos
  have hib0 := l2wbr_addr_lt (P := 2^t) (D := D) (H := H) (h := h) (bl := b%2^t) (al := 0) (g := 0)
    (δ := 0) hh hbl hPpos hD (by norm_num)
  rw [← hSd] at hib0
  simp only [Nat.zero_mul, Nat.add_zero] at hib0
  have houtle := l2wbr_out_le (m := m) (D := D) (H := H) (h := h) (b := b) (a := 0) hh hb hmpos
  generalize hblE : b%2^t = bl at *
  have hSwz : (12:ℤ)*(H:ℤ)*(S:ℤ) ≤ lim.word := by exact_mod_cast hSw
  have hib0z : (12:ℤ)*(h:ℤ)*(S:ℤ) + (bl:ℤ)*2^t*(D:ℤ) < 12*(H:ℤ)*(S:ℤ) := by exact_mod_cast hib0
  have p1 : (0:ℤ) ≤ (bl:ℤ)*2^t := by positivity
  have p2 : (0:ℤ) ≤ (bl:ℤ)*2^t*(D:ℤ) := by positivity
  have p3 : (0:ℤ) ≤ 12*(h:ℤ)*(S:ℤ) := by positivity
  have p4 : (bl:ℤ)*2^t ≤ (bl:ℤ)*2^t*(D:ℤ) := by
    have : (1:ℤ) ≤ D := by exact_mod_cast hD
    exact le_mul_of_one_le_right p1 this
  have hinz : (inB : ℤ) + 12*(H:ℤ)*(S:ℤ) ≤ outB := by exact_mod_cast hin
  have hoz : (outB : ℤ) ≤ lim.space := by exact_mod_cast houtS
  have hsw' := E.hsw
  have hin0 : (0:ℤ) ≤ inB := by positivity
  refine IEnds.setAtThen' ((inB+12*h*S+bl*2^t*D : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, e20, f13, e3, e4, abs_le, -abs_mul]
    and_intros <;> linarith
  · simp [Expr.val, Op.eval, e20, f13, e3, e4]
  rw [← hm] at hout
  simp only [Nat.zero_mul, Nat.add_zero] at houtle
  have hY3 : ((h:ℤ)*(m:ℤ)+(b:ℤ))*(m:ℤ)*(D:ℤ) + (D:ℤ) ≤ (H:ℤ)*(m:ℤ)*(m:ℤ)*(D:ℤ) := by
    exact_mod_cast houtle
  have hoz2 : (outB:ℤ) + (H:ℤ)*(m:ℤ)*(m:ℤ)*(D:ℤ) ≤ lim.space := by exact_mod_cast hout
  have hm1z : (1:ℤ) ≤ m := by exact_mod_cast hmpos
  have hD1z : (1:ℤ) ≤ D := by exact_mod_cast hD
  have q0 : (0:ℤ) ≤ (h:ℤ)*(m:ℤ) := by positivity
  have q1 : (0:ℤ) ≤ (h:ℤ)*(m:ℤ)+(b:ℤ) := by positivity
  have q2 : (h:ℤ)*(m:ℤ)+(b:ℤ) ≤ ((h:ℤ)*(m:ℤ)+(b:ℤ))*(m:ℤ) := le_mul_of_one_le_right q1 hm1z
  have q3 : ((h:ℤ)*(m:ℤ)+(b:ℤ))*(m:ℤ) ≤ ((h:ℤ)*(m:ℤ)+(b:ℤ))*(m:ℤ)*(D:ℤ) := by
    exact le_mul_of_one_le_right (by positivity) hD1z
  have q4 : (0:ℤ) ≤ (h:ℤ)*(m:ℤ)*(m:ℤ)*(D:ℤ) := by positivity
  have q5 : (h:ℤ)*(m:ℤ) ≤ (h:ℤ)*(m:ℤ)+(b:ℤ) := by omega
  refine IEnds.setAtThen' ((outB+(h*m+b)*m*D : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, e1, e8, e7, e9, e4, abs_le, -abs_mul]
    and_intros <;> linarith
  · simp [Expr.val, Op.eval, Function.update_apply, e1, e8, e7, e9, e4]
  refine (l2wbrALoop_iends (P := P) (d := d) (right := right) (t := t) (H := H) (D := D)
    (inB := inB) (outB := outB) (h := h) (b := b) (W := W) (μ0 := μ0) E hh (by omega)
    (by simp [Function.update_apply, e3]) (by simp [Function.update_apply, e4])
    (by simp [Function.update_apply, hk 5 (by omega) (by omega), l5])
    (by simp [Function.update_apply, hk 6 (by omega) (by omega), l6, hSd])
    (by simp [Function.update_apply, e7, hm])
    (by simp [Function.update_apply, f12])
    (by simp [Function.update_apply, hblE, hSd])
    (by simp [Function.update_apply, ← hm])
    (by simp [Function.update_apply, hk 29 (by omega) (by omega), l29, hSd])
    (by simp [Function.update_apply, hk 30 (by omega) (by omega), l30, hSd])
    (by simp [Function.update_apply, hk 31 (by omega) (by omega), l31, hSd])
    (fun z hz => by show σ1.mem z = _; rw [hm1]; exact hμ z hz)
    (by rw [hSd] at hlive; exact hlive)).mono ?_ ?_
  · simp [Expr.cost]
  · rintro σ' r' ⟨gW, gl⟩
    refine ⟨by simpa [hm1] using gW, fun y hy => ?_⟩
    have hy' : y ≠ 12 ∧ y ≠ 13 ∧ y ≠ 23 ∧ y ≠ 24 ∧ l2wbrKeepB y := by
      unfold l2wbrKeepC at hy; unfold l2wbrKeepB; omega
    rw [gl y hy'.2.2.2.2]
    simp [Function.update_apply, hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2.1, hk y hy'.1 hy'.2.1]

def l2wbrKeepD (y : ℕ) : Prop := y < 9 ∨ (20 ≤ y ∧ y ≤ 22) ∨ (28 ≤ y ∧ y ≤ 31)

set_option maxHeartbeats 4000000 in
theorem l2wbrBLoop_iends {σ : State} {r : Set ℤ} {right : Bool} {t H D inB outB h : ℕ}
    {W μ0 : ℕ → ℤ} (E : L2StEnv lim t H D inB outB W μ0) (hh : h < H)
    (l3 : σ.loc 3 = ((2^t : ℕ) : ℤ)) (l4 : σ.loc 4 = D)
    (l5 : σ.loc 5 = if right then 1 else 0)
    (l6 : σ.loc 6 = ((2^t*2^t*D : ℕ) : ℤ)) (l7 : σ.loc 7 = ((2*2^t : ℕ) : ℤ))
    (l1 : σ.loc 1 = outB) (l8 : σ.loc 8 = h)
    (l20 : σ.loc 20 = ((inB+12*h*(2^t*2^t*D) : ℕ) : ℤ))
    (l29 : σ.loc 29 = ((3*(2^t*2^t*D) : ℕ) : ℤ)) (l30 : σ.loc 30 = ((6*(2^t*2^t*D) : ℕ) : ℤ))
    (l31 : σ.loc 31 = ((9*(2^t*2^t*D) : ℕ) : ℤ))
    (hμ : ∀ z < outB, σ.mem z = μ0 z)
    (hlive : ∀ z, inB ≤ z → z < inB+12*H*(2^t*2^t*D) → (z : ℤ) ∈ r) :
    IEnds lim P d l2wbrBLoop σ r ((2*2^t)*((2*2^t)*(80*D+78)+68)+6) fun σ' r' =>
      WrR outB (l2wbrStep right D t W) (h*(2*2^t)*(2*2^t)*D) ((2*2^t)*((2*2^t)*D)) σ.mem σ'.mem
        r r' ∧ ∀ y, l2wbrKeepD y → σ'.loc y = σ.loc y := by
  have hw64 := E.hw64
  have hPw : ((2*2^t : ℕ) : ℤ) ≤ lim.word := by
    have hD := E.hD
    have hH := E.hH
    have h1 := l2wbr_two_le t H D hD hH
    have h2 : 12*H*(2^t*2^t*D) ≤ lim.space := by
      have := E.hin; have := E.hout; omega
    have : ((2*2^t : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : 2*2^t ≤ lim.space)
    have := E.hsw; omega
  refine (l2wbrLoopWr (σ := σ) (r := r) (i := 9) (k := 7) (outB := outB)
    (ob := h*(2*2^t)*(2*2^t)*D) (n := 2*2^t) (len := (2*2^t)*D)
    (Tb := (2*2^t)*(80*D+78)+60) (T := (2*2^t)*((2*2^t)*(80*D+78)+68)+6)
    (F := l2wbrStep right D t W) l2wbrKeepC (by omega) (Or.inl (by omega)) l7 hPw ?_
    (le_of_eq (by ring))).mono le_rfl ?_
  · intro j hj σ' r' hc gl gm hr
    have kC : ∀ y, y ≠ 9 → (y < 10 ∨ (20 ≤ y ∧ y ≤ 22) ∨ (28 ≤ y ∧ y ≤ 31)) →
        σ'.loc y = σ.loc y := fun y h9 hy => gl y hy h9
    have key := l2wbrBBody_iends (P := P) (d := d) (σ := σ') (r := r') (right := right) (t := t)
      (H := H) (D := D) (inB := inB) (outB := outB) (h := h) (b := j) (W := W) (μ0 := μ0)
      E hh hj (by rw [kC 3 (by omega) (by omega), l3]) (by rw [kC 4 (by omega) (by omega), l4])
      (by rw [kC 5 (by omega) (by omega), l5]) (by rw [kC 6 (by omega) (by omega), l6])
      (by rw [kC 7 (by omega) (by omega), l7]) (by rw [kC 1 (by omega) (by omega), l1])
      (by rw [kC 8 (by omega) (by omega), l8]) hc
      (by rw [kC 20 (by omega) (by omega), l20]) (by rw [kC 29 (by omega) (by omega), l29])
      (by rw [kC 30 (by omega) (by omega), l30]) (by rw [kC 31 (by omega) (by omega), l31])
      (fun z hz => by rw [gm z (Or.inl (by omega)), hμ z hz])
      (fun z h1 h2 => hr (hlive z h1 h2))
    refine key.mono le_rfl ?_
    rintro σ'' r'' ⟨hw, hl⟩
    refine ⟨?_, hl 9 (by unfold l2wbrKeepC; omega), fun y hy _ => hl y hy⟩
    rw [show h*(2*2^t)*(2*2^t)*D + j*((2*2^t)*D) = (h*(2*2^t)+j)*(2*2^t)*D by ring]
    exact hw
  · rintro σ' r' ⟨gl, gW⟩
    exact ⟨gW, fun y hy => gl y (by unfold l2wbrKeepD at hy; unfold l2wbrKeepC; omega)
      (by unfold l2wbrKeepD at hy; omega)⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRootsStageH` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots, stage: the outer `h` loop

One round of the `h` loop (`v8`): set `v20 := inB + 12·h·S`, then run the `b'` loop.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def l2wbrHBody : Stmt := .set 20 (v 0 +' k 12 *' v 8 *' v 6) ;; l2wbrBLoop

def l2wbrHLoop : Stmt := Stmt.for 8 (v 2) l2wbrHBody

def l2wbrKeepE (y : ℕ) : Prop := y < 9 ∨ (21 ≤ y ∧ y ≤ 22) ∨ (28 ≤ y ∧ y ≤ 31)

def l2wbrKeepF (y : ℕ) : Prop := y < 8 ∨ (21 ≤ y ∧ y ≤ 22) ∨ (28 ≤ y ∧ y ≤ 31)

/-- The time of the `b` loop. -/
def l2wbrTB (D t : ℕ) : ℕ := (2*2^t)*((2*2^t)*(80*D+78)+68)+6

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem l2wbrHBody_iends {σ : State} {r : Set ℤ} {right : Bool} {t H D inB outB h : ℕ}
    {W μ0 : ℕ → ℤ} (E : L2StEnv lim t H D inB outB W μ0) (hh : h < H)
    (l0 : σ.loc 0 = inB) (l3 : σ.loc 3 = ((2^t : ℕ) : ℤ)) (l4 : σ.loc 4 = D)
    (l5 : σ.loc 5 = if right then 1 else 0)
    (l6 : σ.loc 6 = ((2^t*2^t*D : ℕ) : ℤ)) (l7 : σ.loc 7 = ((2*2^t : ℕ) : ℤ))
    (l1 : σ.loc 1 = outB) (l8 : σ.loc 8 = h)
    (l29 : σ.loc 29 = ((3*(2^t*2^t*D) : ℕ) : ℤ)) (l30 : σ.loc 30 = ((6*(2^t*2^t*D) : ℕ) : ℤ))
    (l31 : σ.loc 31 = ((9*(2^t*2^t*D) : ℕ) : ℤ))
    (hμ : ∀ z < outB, σ.mem z = μ0 z)
    (hlive : ∀ z, inB ≤ z → z < inB+12*H*(2^t*2^t*D) → (z : ℤ) ∈ r) :
    IEnds lim P d l2wbrHBody σ r (l2wbrTB D t + 8) fun σ' r' =>
      WrR outB (l2wbrStep right D t W) (h*(2*2^t)*(2*2^t)*D) ((2*2^t)*((2*2^t)*D)) σ.mem σ'.mem
        r r' ∧ ∀ y, l2wbrKeepE y → σ'.loc y = σ.loc y := by
  have hD := E.hD
  have hH := E.hH
  obtain ⟨S, hSd⟩ : ∃ S, S = 2^t*2^t*D := ⟨_, rfl⟩
  have hSpos : 1 ≤ S := by
    have : 1 ≤ 2^t := Nat.one_le_two_pow
    rw [hSd]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hin := E.hin
  have hout := E.hout
  rw [← hSd] at l6 l29 l30 l31 hlive hin
  have hhS : h*S + S ≤ H*S := by
    have := Nat.mul_le_mul_right S hh
    rw [Nat.succ_mul] at this; exact this
  have e12 : 12*h*S = 12*(h*S) := by ring
  have e12' : 12*H*S = 12*(H*S) := by ring
  have h1 : 12*h ≤ 12*(h*S) := by nlinarith
  have houtS : outB ≤ lim.space := by
    have : 0 ≤ H*(2*2^t)*(2*2^t)*D := Nat.zero_le _
    omega
  have hinz : (inB : ℤ) + ((12*(H*S) : ℕ) : ℤ) ≤ outB := by
    rw [← e12']; exact_mod_cast hin
  have hoz : (outB : ℤ) ≤ lim.space := by exact_mod_cast houtS
  have hsw := E.hsw
  have hw64 := E.hw64
  have hz : ((12*(h*S) : ℕ) : ℤ) + ((12*S : ℕ) : ℤ) ≤ ((12*(H*S) : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 12*(h*S) + 12*S ≤ 12*(H*S))
  have hz1 : ((12*h : ℕ) : ℤ) ≤ ((12*(h*S) : ℕ) : ℤ) := by exact_mod_cast h1
  unfold l2wbrHBody
  refine IEnds.setAtThen' ((inB+12*h*S : ℕ) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l0, l8, l6, abs_le, true_and, -abs_mul]
    push_cast at hz hz1 hinz ⊢
    have p1 : (0:ℤ) ≤ (h:ℤ)*(S:ℤ) := by positivity
    have p2 : (0:ℤ) ≤ (inB:ℤ) := by positivity
    have p3 : (0:ℤ) ≤ (S:ℤ) := by positivity
    and_intros <;> linarith
  · simp only [Expr.val, Op.eval, l0, l8, l6]; push_cast; ring
  refine (l2wbrBLoop_iends (P := P) (d := d) (σ := ⟨Function.update σ.loc 20 ((inB+12*h*S : ℕ) : ℤ), σ.mem⟩)
    (right := right) (t := t) (H := H) (D := D)
    (inB := inB) (outB := outB) (h := h) (W := W) (μ0 := μ0) E hh
    (by simp [Function.update_apply, l3]) (by simp [Function.update_apply, l4])
    (by simp [Function.update_apply, l5]) (by simp [Function.update_apply, l6, hSd])
    (by simp [Function.update_apply, l7]) (by simp [Function.update_apply, l1])
    (by simp [Function.update_apply, l8])
    (by simp [Function.update_apply, hSd])
    (by simp [Function.update_apply, l29, hSd]) (by simp [Function.update_apply, l30, hSd])
    (by simp [Function.update_apply, l31, hSd])
    hμ (by rw [hSd] at hlive; exact hlive)).mono ?_ ?_
  · simp [Expr.cost, l2wbrTB]
  · rintro σ' r' ⟨gW, gl⟩
    refine ⟨gW, fun y hy => ?_⟩
    have hy' : y ≠ 20 ∧ l2wbrKeepD y := by unfold l2wbrKeepE at hy; unfold l2wbrKeepD; omega
    rw [gl y hy'.2]
    simp [Function.update_apply, hy'.1]

set_option maxHeartbeats 4000000 in
theorem l2wbrHLoop_iends {σ : State} {r : Set ℤ} {right : Bool} {t H D inB outB : ℕ}
    {W μ0 : ℕ → ℤ} (E : L2StEnv lim t H D inB outB W μ0)
    (l0 : σ.loc 0 = inB) (l2 : σ.loc 2 = H) (l3 : σ.loc 3 = ((2^t : ℕ) : ℤ)) (l4 : σ.loc 4 = D)
    (l5 : σ.loc 5 = if right then 1 else 0)
    (l6 : σ.loc 6 = ((2^t*2^t*D : ℕ) : ℤ)) (l7 : σ.loc 7 = ((2*2^t : ℕ) : ℤ))
    (l1 : σ.loc 1 = outB)
    (l29 : σ.loc 29 = ((3*(2^t*2^t*D) : ℕ) : ℤ)) (l30 : σ.loc 30 = ((6*(2^t*2^t*D) : ℕ) : ℤ))
    (l31 : σ.loc 31 = ((9*(2^t*2^t*D) : ℕ) : ℤ))
    (hμ : ∀ z < outB, σ.mem z = μ0 z)
    (hlive : ∀ z, inB ≤ z → z < inB+12*H*(2^t*2^t*D) → (z : ℤ) ∈ r) :
    IEnds lim P d l2wbrHLoop σ r (H*(l2wbrTB D t+16)+6) fun σ' r' =>
      WrR outB (l2wbrStep right D t W) 0 (H*((2*2^t)*((2*2^t)*D))) σ.mem σ'.mem r r' ∧
        ∀ y, l2wbrKeepF y → σ'.loc y = σ.loc y := by
  have hHw : (H : ℤ) ≤ lim.word := by
    have hD := E.hD
    have hH := E.hH
    have h1 : H ≤ 12*H*(2^t*2^t*D) := by
      have : 1 ≤ 2^t*2^t*D := by
        have : 1 ≤ 2^t := Nat.one_le_two_pow
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith
    have h2 : 12*H*(2^t*2^t*D) ≤ lim.space := by
      have := E.hin; have := E.hout; omega
    have : (H : ℤ) ≤ lim.space := by exact_mod_cast (by omega : H ≤ lim.space)
    have := E.hsw; omega
  refine (l2wbrLoopWr (σ := σ) (r := r) (i := 8) (k := 2) (outB := outB)
    (ob := 0) (n := H) (len := (2*2^t)*((2*2^t)*D)) (Tb := l2wbrTB D t + 8)
    (T := H*(l2wbrTB D t+16)+6) (F := l2wbrStep right D t W) l2wbrKeepE (by omega)
    (Or.inl (by omega)) l2 hHw ?_ (le_of_eq (by ring))).mono le_rfl ?_
  · intro j hj σ' r' hc gl gm hr
    have kE : ∀ y, y ≠ 8 → (y < 9 ∨ (21 ≤ y ∧ y ≤ 22) ∨ (28 ≤ y ∧ y ≤ 31)) →
        σ'.loc y = σ.loc y := fun y h8 hy => gl y hy h8
    have key := l2wbrHBody_iends (P := P) (d := d) (σ := σ') (r := r') (right := right) (t := t)
      (H := H) (D := D) (inB := inB) (outB := outB) (h := j) (W := W) (μ0 := μ0)
      E hj (by rw [kE 0 (by omega) (by omega), l0]) (by rw [kE 3 (by omega) (by omega), l3])
      (by rw [kE 4 (by omega) (by omega), l4]) (by rw [kE 5 (by omega) (by omega), l5])
      (by rw [kE 6 (by omega) (by omega), l6]) (by rw [kE 7 (by omega) (by omega), l7])
      (by rw [kE 1 (by omega) (by omega), l1]) hc
      (by rw [kE 29 (by omega) (by omega), l29])
      (by rw [kE 30 (by omega) (by omega), l30]) (by rw [kE 31 (by omega) (by omega), l31])
      (fun z hz => by rw [gm z (Or.inl (by omega)), hμ z hz])
      (fun z h1 h2 => hr (hlive z h1 h2))
    refine key.mono le_rfl ?_
    rintro σ'' r'' ⟨hw, hl⟩
    refine ⟨?_, hl 8 (by unfold l2wbrKeepE; omega), fun y hy _ => hl y hy⟩
    rw [show 0 + j*((2*2^t)*((2*2^t)*D)) = j*(2*2^t)*(2*2^t)*D by ring]
    exact hw
  · rintro σ' r' ⟨gl, gW⟩
    exact ⟨gW, fun y hy => gl y (by unfold l2wbrKeepF at hy; unfold l2wbrKeepE; omega)
      (by unfold l2wbrKeepF at hy; omega)⟩

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRootsStageMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots: the stage procedure

Body (frame `[inB, outB, H, P, D, rf]`):
```
if H = 0 then v0 := 0 else
  v6 := P·P·D ; v7 := 2P ; v29 := 3·v6 ; v30 := 6·v6 ; v31 := 9·v6
  for v8 < H: v20 := inB + 12·v8·v6 ; for v9 < v7: ... (see `StageB`, `StageA`, `StageG`)
  v0 := 0
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def l2wbrStageBody : Stmt :=
  .ite (v 2 =' k 0) (.set 0 (k 0))
    (.set 6 (v 3 *' v 3 *' v 4) ;; .set 7 (v 3 +' v 3) ;;
     .set 29 (k 3 *' v 6) ;; .set 30 (k 6 *' v 6) ;; .set 31 (k 9 *' v 6) ;;
     l2wbrHLoop ;; .set 0 (k 0))

def l2wbrStageLib (_ : ℕ) : Program := [l2wbrStageBody]

theorem l2wbr_clock (t H D : ℕ) (hD : 1 ≤ D) (hH : 1 ≤ H) :
    H*(l2wbrTB D t+16)+34 ≤ 250*(H*((2*2^t)*(2*2^t))*D+1) := by
  have hP : 1 ≤ 2^t := Nat.one_le_two_pow
  obtain ⟨P, hPd⟩ : ∃ P, P = 2^t := ⟨_, rfl⟩
  rw [← hPd] at hP ⊢
  unfold l2wbrTB
  rw [← hPd]
  have h1 : P ≤ P*P*D := by nlinarith
  have h2 : P*P ≤ P*P*D := Nat.le_mul_of_pos_right _ hD
  have h3 : 1 ≤ P*P*D := by nlinarith
  have key : (2*P)*((2*P)*(80*D+78)+68)+6+16 ≤ 790*(P*P*D) := by nlinarith
  calc H*((2*P)*((2*P)*(80*D+78)+68)+6+16)+34 ≤ H*(790*(P*P*D))+34 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ key) _
    _ ≤ 250*(H*((2*P)*(2*P))*D+1) := by nlinarith

theorem frontierL2WBR_stage_done : type_of% @frontierL2WBR_stage := by
  refine ⟨{ lib := l2wbrStageLib, entry := 0, C := 250, depth := 0, spec := ?_ }⟩
  intro base P hInst lim d mem live right t H D inB outB W hW hlive hbd hin hout hD hdep hsw hw64
  have hb0 : P[base+0]? = some l2wbrStageBody := by
    rw [hInst 0 (by simp [l2wbrStageLib])]; simp [l2wbrStageLib]
  refine IMeets.of_body hb0 ?_
  unfold l2wbrStageBody
  have h4t : (4:ℕ)^t = 2^t*2^t := by rw [← mul_pow]; norm_num
  have h4s : (4:ℕ)^(t+1) = (2*2^t)*(2*2^t) := by rw [pow_succ, h4t]; ring
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro _
      refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]) ?_
      refine ⟨subset_rfl, fun z _ => rfl, fun i h0 hi => ?_, fun j hj => ?_⟩
      · simp at hi; omega
      · simp at hj
    · intro hc
      exfalso; apply hc
      simp [Cond.Holds, Expr.val, frame]
  · have hlen : 12*H*4^t*D = 12*H*(2^t*2^t*D) := by rw [h4t]; ring
    have hlen2 : H*4^(t+1)*D = H*((2*2^t)*((2*2^t)*D)) := by rw [h4s]; ring
    have hlen3 : H*(2*2^t)*(2*2^t)*D = H*4^(t+1)*D := by rw [h4s]; ring
    rw [hlen] at hW hbd hin
    have hlive' : ∀ z, inB ≤ z → z < inB+12*H*(2^t*2^t*D) → (z:ℤ) ∈ live := by
      intro z h1 h2
      have h4z : (4:ℤ)^t = 2^t*2^t := by rw [← mul_pow]; norm_num
      have h2' : (z:ℤ) < (inB:ℤ) + 12*(H:ℤ)*((2:ℤ)^t*2^t*(D:ℤ)) := by exact_mod_cast h2
      have := hlive ((z:ℤ)-inB) (by omega) (by rw [h4z]; linarith)
      simpa using this
    have E : L2StEnv lim t H D inB outB W mem :=
      ⟨hD, hH, hW, hbd, hin, by omega, hsw, hw64⟩
    have hclk := l2wbr_clock t H D hD hH
    rw [← h4s] at hclk
    have hP1 : 1 ≤ 2^t := Nat.one_le_two_pow
    have hS1 : 1 ≤ 2^t*2^t*D := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hPS : 2^t ≤ 2^t*2^t*D := by
      have h2 : 2^t ≤ 2^t*2^t := Nat.le_mul_of_pos_right _ hP1
      have h3 : 2^t*2^t ≤ 2^t*2^t*D := Nat.le_mul_of_pos_right _ hD
      omega
    have hPP : 2^t*2^t ≤ 2^t*2^t*D := Nat.le_mul_of_pos_right _ hD
    have hS12 : 9*(2^t*2^t*D) ≤ 12*H*(2^t*2^t*D) := by
      have := Nat.mul_le_mul_right (2^t*2^t*D) (show 9 ≤ 12*H by omega)
      exact this
    have hS2 := l2wbr_two_le t H D hD hH
    have houtS : outB ≤ lim.space := by omega
    have hSw : ((12*H*(2^t*2^t*D) : ℕ) : ℤ) ≤ lim.word := by
      have : 12*H*(2^t*2^t*D) ≤ lim.space := by omega
      have : ((12*H*(2^t*2^t*D) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
      omega
    have w1 : ((2^t*2^t : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2^t*2^t ≤ 12*H*(2^t*2^t*D))) hSw
    have w2 : ((2^t*2^t*D : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2^t*2^t*D ≤ 12*H*(2^t*2^t*D))) hSw
    have w3 : ((2*2^t : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hS2) hSw
    have w4 : ((9*(2^t*2^t*D) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hS12) hSw
    have hrest : ∀ σ6 : State, σ6.mem = mem → σ6.loc 0 = inB → σ6.loc 1 = outB → σ6.loc 2 = H →
        σ6.loc 3 = ((2^t : ℕ) : ℤ) → σ6.loc 4 = D → σ6.loc 5 = (if right then 1 else 0) →
        σ6.loc 6 = ((2^t*2^t*D : ℕ) : ℤ) → σ6.loc 7 = ((2*2^t : ℕ) : ℤ) →
        σ6.loc 29 = ((3*(2^t*2^t*D) : ℕ) : ℤ) → σ6.loc 30 = ((6*(2^t*2^t*D) : ℕ) : ℤ) →
        σ6.loc 31 = ((9*(2^t*2^t*D) : ℕ) : ℤ) →
        IEnds lim P d (l2wbrHLoop ;; .set 0 (k 0)) σ6 live (H*(l2wbrTB D t+16)+6+2)
          fun σ' r' => live ⊆ r' ∧
            (∀ z, (z < outB ∨ outB+H*4^(t+1)*D ≤ z) → σ'.mem z = mem z) ∧
            oracleLightDenseSpan r' outB (H*4^(t+1)*D) ∧
            ∀ j < H*4^(t+1)*D, σ'.mem (outB+j) = l2wbrStep right D t W j := by
      intro σ6 hm l0 l1 l2 l3 l4 l5 l6 l7 l29 l30 l31
      refine IEnds.seq (H*(l2wbrTB D t+16)+6) (l2wbrHLoop_iends (P := P) (d := d) (σ := σ6)
        (r := live) (right := right) (t := t) (H := H) (D := D) (inB := inB) (outB := outB)
        (W := W) (μ0 := mem) E l0 l2 l3 l4 l5 l6 l7 l1 l29 l30 l31
        (fun z hz => by rw [hm]) hlive') ?_ (by omega)
      rintro σ' r' ⟨gW, gl⟩
      refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]) ?_
      refine ⟨gW.2.2.1, fun z hz => ?_, fun i h0 hi => ?_, fun j hj => ?_⟩
      · show σ'.mem z = mem z
        rw [hlen2] at hz
        rw [gW.1 z (by omega), hm]
      · obtain ⟨q, rfl⟩ : ∃ q : ℕ, i = (q:ℤ) := ⟨i.toNat, by omega⟩
        have hq : q < H*4^(t+1)*D := by exact_mod_cast hi
        rw [hlen2] at hq
        have := gW.2.2.2 q hq
        simpa using this
      · rw [hlen2] at hj
        have := gW.2.1 j hj
        simpa using this
    have w1' : (2:ℤ)^t*2^t ≤ lim.word := by exact_mod_cast w1
    have w2' : (2:ℤ)^t*2^t*(D:ℤ) ≤ lim.word := by exact_mod_cast w2
    have w3' : 2*(2:ℤ)^t ≤ lim.word := by exact_mod_cast w3
    have w4' : 9*((2:ℤ)^t*2^t*(D:ℤ)) ≤ lim.word := by exact_mod_cast w4
    have p1 : (0:ℤ) ≤ (2:ℤ)^t*2^t := by positivity
    have p2 : (0:ℤ) ≤ (2:ℤ)^t*2^t*(D:ℤ) := by positivity
    have p3 : (0:ℤ) ≤ (2:ℤ)^t := by positivity
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost]; omega)
    · intro hc
      exfalso
      simp [Cond.Holds, Expr.val, frame] at hc
      omega
    · intro _
      refine IEnds.setAtThen' (((2^t*2^t*D : ℕ)) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le, -abs_mul]
        and_intros <;> linarith
      · simp [Expr.val, Op.eval, frame]
      refine IEnds.setAtThen' ((2*2^t : ℕ) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le, -abs_mul]
        and_intros <;> linarith
      · simp [Expr.val, Op.eval, frame, Function.update_apply]; ring
      refine IEnds.setAtThen' ((3*(2^t*2^t*D) : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
        (by simp [Expr.cost]; omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le, -abs_mul]
        and_intros <;> linarith
      · simp [Expr.val, Op.eval, frame, Function.update_apply]
      refine IEnds.setAtThen' ((6*(2^t*2^t*D) : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
        (by simp [Expr.cost]; omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le, -abs_mul]
        and_intros <;> linarith
      · simp [Expr.val, Op.eval, frame, Function.update_apply]
      refine IEnds.setAtThen' ((9*(2^t*2^t*D) : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
        (by simp [Expr.cost]; omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le, -abs_mul]
        and_intros <;> linarith
      · simp [Expr.val, Op.eval, frame, Function.update_apply]
      refine (hrest _ rfl (by simp [frame, Function.update_apply]) (by simp [frame, Function.update_apply])
        (by simp [frame, Function.update_apply]) (by simp [frame, Function.update_apply])
        (by simp [frame, Function.update_apply]) (by simp [frame, Function.update_apply])
        (by simp [frame, Function.update_apply]) (by simp [frame, Function.update_apply])
        (by simp [frame, Function.update_apply]) (by simp [frame, Function.update_apply])
        (by simp [frame, Function.update_apply])).mono ?_ (fun _ _ h => h)
      simp [Expr.cost]
      omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBR_stage_done

end

/-! ### merged from `FrontierL2_Build_BKVecSortLoops` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec, sort: the key, table, fix and compare loops
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section Loops

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2vs_natw (hsw : (lim.space : ℤ) ≤ lim.word) {z : ℕ} (hz : z ≤ lim.space) : (z : ℤ) ≤ lim.word := by
  have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
  omega

theorem l2vs_off_lt {t : ℕ} (ht : t < 8) : l2vsOff t < 12 := by unfold l2vsOff; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
/-- The key loop: the raw digits of every key into `kt`, and their maximum in `v 11`. -/
theorem l2vsKeys_iends {σ : State} {r : Set ℤ} {m dk kt : ℕ} (raw : ℕ → ℕ → ℤ)
    (h5 : σ.loc 5 = m) (h6 : σ.loc 6 = dk) (h7 : σ.loc 7 = kt)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hsp : kt+8*m ≤ lim.space) (hdk : dk+15*m ≤ kt)
    (hraw : ∀ i < m, ∀ t < 8, σ.mem (dk+15*i+l2vsOff t) = raw i t ∧
      ((dk+15*i+l2vsOff t : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (Stmt.for 13 (v 5) l2vsKey) σ r (300*m+6) fun σ' r' =>
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (∀ i < m, ∀ t < 8, σ'.mem (kt+8*i+t) = raw i t ∧ ((kt+8*i+t : ℕ) : ℤ) ∈ r') ∧
      (∀ z, (z < kt ∨ kt+8*m ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
      (∀ i < m, ∀ t < 8, raw i t ≤ σ'.loc 11) ∧
      (∀ K : ℤ, σ.loc 11 ≤ K → (∀ i < m, ∀ t < 8, raw i t ≤ K) → σ'.loc 11 ≤ K) ∧
      σ.loc 11 ≤ σ'.loc 11 := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => l2vs_natw hsw hz
  refine IEnds.for (fun j σ' r' =>
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 19 → σ'.loc y = σ.loc y) ∧
      (∀ i < j, ∀ t < 8, σ'.mem (kt+8*i+t) = raw i t ∧ ((kt+8*i+t : ℕ) : ℤ) ∈ r') ∧
      (∀ z, (z < kt ∨ kt+8*j ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
      (∀ i < j, ∀ t < 8, raw i t ≤ σ'.loc 11) ∧
      (∀ K : ℤ, σ.loc 11 ≤ K → (∀ i < j, ∀ t < 8, raw i t ≤ K) → σ'.loc 11 ≤ K) ∧
      σ.loc 11 ≤ σ'.loc 11)
    m 290 ?_ ?_ ?_ ?_ (hW m (by omega)) ?_
  · refine ⟨fun y _ _ h3 _ _ _ => Function.update_of_ne h3 _ _,fun i hi => absurd hi (by omega),
      fun z _ => rfl,subset_rfl,fun i hi => absurd hi (by omega),fun K hK _ => ?_,?_⟩
    · simpa [Function.update_apply] using hK
    · simp [Function.update_apply]
  · rintro j σ1 r1 hj h13 ⟨i1,i2,i3,i4,i5,i6,i7⟩
    have l6 : σ1.loc 6 = dk := by rw [i1 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h6
    have l7 : σ1.loc 7 = kt := by rw [i1 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h7
    unfold l2vsKey
    have hE14 : ESR lim σ1 r1 (v 6 +' k 15 *' v 13) ((dk+15*j : ℕ) : ℤ) :=
      ESR.addN (ESR.var l6) (ESR.mulN (ESR.const (by omega)) (ESR.var h13) (hW _ (by omega)))
        (hW _ (by omega))
    refine IEnds.setG hE14 (by simp only [Expr.cost]; omega) fun σ2 h14 hl2 hm2 => ?_
    have hE15 : ESR lim σ2 r1 (v 7 +' k 8 *' v 13) ((kt+8*j : ℕ) : ℤ) :=
      ESR.addN (ESR.var (by rw [hl2 7 (by omega)]; exact l7))
        (ESR.mulN (ESR.const (by omega)) (ESR.var (by rw [hl2 13 (by omega)]; exact h13)) (hW _ (by omega)))
        (hW _ (by omega))
    refine IEnds.setG hE15 (by simp only [Expr.cost]; omega) fun σ3 h15 hl3 hm3 => ?_
    have h14' : σ3.loc 14 = ((dk+15*j : ℕ) : ℤ) := by rw [hl3 14 (by omega)]; exact h14
    have hm31 : σ3.mem = σ1.mem := hm3.trans hm2
    have hl31 : ∀ y, y ≠ 14 → y ≠ 15 → σ3.loc y = σ1.loc y := fun y a b => by rw [hl3 y b,hl2 y a]
    -- the first six digits
    refine IEnds.l2vsSeq (T₁ := 33*6+6) (l2vsPuts_iends (σ := σ3) (r := r1) (n := 6) (b0 := kt+8*j) (A := kt)
      (fun t => raw j t) (by omega) (by omega) (by omega) ?_ (by simp [Expr.cost]) (by simp [Expr.cost]))
      (fun σ4 r4 h4 => ?_) (by simp only [Expr.cost]; omega)
    · intro t σ' r' ht h12 hl hm hr
      have hl14 : σ'.loc 14 = ((dk+15*j : ℕ) : ℤ) := by rw [hl 14 (by omega) (by omega) (by omega)]; exact h14'
      have hl15 : σ'.loc 15 = ((kt+8*j : ℕ) : ℤ) := by rw [hl 15 (by omega) (by omega) (by omega)]; exact h15
      obtain ⟨hv,hlv⟩ := hraw j hj t (by omega)
      have ho : l2vsOff t = t := if_pos ht
      rw [ho] at hv hlv
      refine ⟨ESR.load (ESR.addN (ESR.var hl14) (ESR.var h12) (hW _ (by omega))) (by omega) ?_ ?_,
        ESR.addN (ESR.var hl15) (ESR.var h12) (hW _ (by omega))⟩
      · rw [hm _ (by omega),hm31,i3 _ (Or.inl (by omega))]; exact hv
      · exact hr (i4 hlv)
    obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8⟩ := h4
    -- the last two digits
    refine IEnds.mono (l2vsPuts_iends (σ := σ4) (r := r4) (n := 2) (b0 := kt+8*j+6) (A := kt)
      (fun t => raw j (6+t)) (by omega) (by omega) (by omega) ?_ (by simp [Expr.cost]) (by simp [Expr.cost]))
      (by simp only [Expr.cost]; omega) ?_
    · intro t σ' r' ht h12 hl hm hr
      have hl14 : σ'.loc 14 = ((dk+15*j : ℕ) : ℤ) := by
        rw [hl 14 (by omega) (by omega) (by omega),p1 14 (by omega) (by omega) (by omega)]; exact h14'
      have hl15 : σ'.loc 15 = ((kt+8*j : ℕ) : ℤ) := by
        rw [hl 15 (by omega) (by omega) (by omega),p1 15 (by omega) (by omega) (by omega)]; exact h15
      obtain ⟨hv,hlv⟩ := hraw j hj (6+t) (by omega)
      have ho : l2vsOff (6+t) = 10+t := by unfold l2vsOff; rw [if_neg (by omega)]; omega
      rw [ho,← Nat.add_assoc] at hv hlv
      refine ⟨ESR.load (ESR.addN (ESR.addN (ESR.var hl14) (ESR.const (by omega)) (hW _ (by omega)))
        (ESR.var h12) (hW _ (by omega))) (by omega) ?_ ?_,
        ESR.addN (ESR.addN (ESR.var hl15) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var h12)
          (hW _ (by omega))⟩
      · rw [hm _ (by omega),p3 _ (Or.inl (by omega)),hm31,i3 _ (Or.inl (by omega))]; exact hv
      · exact hr (p4 (i4 hlv))
    rintro σ5 r5 ⟨q1,q2,q3,q4,q5,q6,q7,q8⟩
    have hloc : ∀ y, y ≠ 11 → y ≠ 12 → y ≠ 14 → y ≠ 15 → y ≠ 19 → σ5.loc y = σ1.loc y := fun y a b c e f => by
      rw [q1 y a b f,p1 y a b f,hl31 y c e]
    refine ⟨by rw [hloc 13 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h13,
      fun y a b c e f g => ?_,fun i hi t ht => ?_,fun z hz => ?_,i4.trans (p4.trans q4),
      fun i hi t ht => ?_,fun K hK hR => ?_,?_⟩
    · simp only [Function.update_apply,if_neg c]
      rw [hloc y a b e f g,i1 y a b c e f g]
    · simp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · rw [q3 _ (Or.inl (by omega)),p3 _ (Or.inl (by omega)),hm31]
        exact ⟨(i2 i hi t ht).1,q4 (p4 (i2 i hi t ht).2)⟩
      · by_cases h6 : t < 6
        · rw [q3 _ (Or.inl (by omega))]
          exact ⟨p2 t h6,q4 (p5 t h6)⟩
        · obtain ⟨u,rfl⟩ : ∃ u, t = 6+u := ⟨t-6,by omega⟩
          have e : kt+8*i+(6+u) = kt+8*i+6+u := by omega
          rw [e]
          exact ⟨q2 u (by omega),q5 u (by omega)⟩
    · simp only
      rw [q3 _ (by omega),p3 _ (by omega),hm31,i3 _ (by omega)]
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 13 by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · have : σ3.loc 11 = σ1.loc 11 := hl31 11 (by omega) (by omega)
        have := i5 i hi t ht
        have := p6; have := q6
        omega
      · by_cases h6 : t < 6
        · have := p7 t h6; have := q6; omega
        · obtain ⟨u,rfl⟩ : ∃ u, t = 6+u := ⟨t-6,by omega⟩
          exact q7 u (by omega)
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 13 by omega)]
      refine q8 K (p8 K ?_ fun t ht => hR j (by omega) t (by omega)) fun t ht => hR j (by omega) (6+t) (by omega)
      rw [hl31 11 (by omega) (by omega)]
      exact i6 K hK fun i hi t ht => hR i (by omega) t ht
    · simp only [Function.update_apply,if_neg (show (11 : ℕ) ≠ 13 by omega)]
      have : σ3.loc 11 = σ1.loc 11 := hl31 11 (by omega) (by omega)
      have := p6; have := q6
      omega
  · rintro σ' r' - ⟨i1,i2,i3,i4,i5,i6,i7⟩
    exact ⟨i1,i2,i3,i4,i5,i6,i7⟩
  · rintro j σ' r' hj - ⟨i1,-⟩
    exact ⟨trivial,by simp only [Expr.val]; rw [i1 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h5,trivial⟩
  · simp only [Expr.cost]; omega

set_option maxHeartbeats 4000000 in
/-- The table `mt[t] = t % sh` for `t < nb`. -/
theorem l2vsTab_iends {σ : State} {r : Set ℤ} {nb mt sh : ℕ}
    (h4 : σ.loc 4 = sh) (h10 : σ.loc 10 = nb) (h16 : σ.loc 16 = mt) (h18 : σ.loc 18 = 0)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word) (hsp : mt+nb+1 ≤ lim.space) :
    IEnds lim P d (Stmt.for 12 (v 10) l2vsTabStep) σ r (30*nb+6) fun σ' r' =>
      (∀ y, y ≠ 12 → y ≠ 18 → σ'.loc y = σ.loc y) ∧
      (∀ t < nb, σ'.mem (mt+t) = ((t % sh : ℕ) : ℤ) ∧ ((mt+t : ℕ) : ℤ) ∈ r') ∧
      (∀ z, (z < mt ∨ mt+nb ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => l2vs_natw hsw hz
  refine IEnds.for (fun j σ' r' =>
      (∀ y, y ≠ 12 → y ≠ 18 → σ'.loc y = σ.loc y) ∧ σ'.loc 18 = ((j % sh : ℕ) : ℤ) ∧
      (∀ t < j, σ'.mem (mt+t) = ((t % sh : ℕ) : ℤ) ∧ ((mt+t : ℕ) : ℤ) ∈ r') ∧
      (∀ z, (z < mt ∨ mt+j ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r') nb 16 ?_ ?_ ?_ ?_ (hW nb (by omega)) ?_
  · refine ⟨fun y h1 _ => Function.update_of_ne h1 _ _,?_,fun t ht => absurd ht (by omega),fun z _ => rfl,
      subset_rfl⟩
    simp [Function.update_apply,h18]
  · rintro j σ1 r1 hj h12 ⟨i1,i18,i2,i3,i4⟩
    have l16 : σ1.loc 16 = mt := by rw [i1 16 (by omega) (by omega)]; exact h16
    have l4 : σ1.loc 4 = sh := by rw [i1 4 (by omega) (by omega)]; exact h4
    have hjm : j % sh ≤ j := Nat.mod_le _ _
    unfold l2vsTabStep
    refine IEnds.storeG (b := mt+j) (ESR.addN (ESR.var l16) (ESR.var h12) (hW _ (by omega))) (ESR.var i18)
      (by omega) (by simp only [Expr.cost]; omega) fun σ2 hl2 hm2 ho2 => ?_
    refine IEnds.setG (ESR.addN (ESR.var (by rw [hl2]; exact i18)) (ESR.const (by omega)) (hW (j % sh+1) (by omega)))
      (by simp only [Expr.cost]; omega) fun σ3 h18' hl3 hm3 => ?_
    have l4' : σ3.loc 4 = sh := by rw [hl3 4 (by omega),hl2]; exact l4
    have hpost : ∀ σ4 : State, σ4.loc 18 = (((j+1) % sh : ℕ) : ℤ) → (∀ y, y ≠ 18 → σ4.loc y = σ3.loc y) →
        σ4.mem = σ3.mem → σ4.loc 12 = j ∧
          (∀ y, y ≠ 12 → y ≠ 18 → Function.update σ4.loc 12 ((j : ℤ)+1) y = σ.loc y) ∧
          Function.update σ4.loc 12 ((j : ℤ)+1) 18 = (((j+1) % sh : ℕ) : ℤ) ∧
          (∀ t < j+1, σ4.mem (mt+t) = ((t % sh : ℕ) : ℤ) ∧ ((mt+t : ℕ) : ℤ) ∈ insert ((mt+j : ℕ) : ℤ) r1) ∧
          (∀ z, (z < mt ∨ mt+(j+1) ≤ z) → σ4.mem z = σ.mem z) ∧ r ⊆ insert ((mt+j : ℕ) : ℤ) r1 := by
      intro σ4 a1 a2 a3
      refine ⟨by rw [a2 12 (by omega),hl3 12 (by omega),hl2]; exact h12,fun y b1 b2 => ?_,?_,fun t ht => ?_,
        fun z hz => ?_,i4.trans (Set.subset_insert _ _)⟩
      · rw [Function.update_of_ne b1,a2 y b2,hl3 y b2,hl2]; exact i1 y b1 b2
      · rw [Function.update_of_ne (by omega)]; exact a1
      · rw [a3,hm3]
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht|rfl
        · rw [ho2 _ (by omega)]; exact ⟨(i2 t ht).1,Set.mem_insert_of_mem _ (i2 t ht).2⟩
        · exact ⟨hm2,Set.mem_insert _ _⟩
      · rw [a3,hm3,ho2 _ (by omega)]; exact i3 z (by omega)
    have hms := l2vs_mod_succ j sh
    refine IEnds.l2vsIteEq (ESR.var h18') (ESR.var l4') (fun he => ?_) (fun he => ?_)
      (by simp only [Expr.cost]; omega)
    · have he' : j % sh+1 = sh := by exact_mod_cast he
      refine IEnds.l2vsSetL (ESR.const (by omega)) (by simp only [Expr.cost]; omega) fun σ4 a1 a2 a3 => ?_
      obtain ⟨b1,b2,b3,b4,b5,b6⟩ := hpost σ4 (by rw [a1,hms,if_pos he']) a2 a3
      exact ⟨b1,b2,b3,b4,b5,b6⟩
    · have he' : ¬ j % sh+1 = sh := fun h => he (by exact_mod_cast h)
      obtain ⟨b1,b2,b3,b4,b5,b6⟩ := hpost σ3 (by rw [h18',hms,if_neg he']) (fun _ _ => rfl) rfl
      exact IEnds.skip ⟨b1,b2,b3,b4,b5,b6⟩
  · rintro σ' r' - ⟨i1,-,i2,i3,i4⟩
    exact ⟨i1,i2,i3,i4⟩
  · rintro j σ' r' hj - ⟨i1,-⟩
    exact ⟨trivial,by simp only [Expr.val]; rw [i1 10 (by omega) (by omega)]; exact h10,trivial⟩
  · simp only [Expr.cost]; omega

set_option maxHeartbeats 4000000 in
/-- Digit 7 of every key through the table: `c7 i ↦ c7 i % sh`. -/
theorem l2vsFix_iends {σ : State} {r : Set ℤ} {m kt mt sh nb : ℕ} (c7 : ℕ → ℕ)
    (h5 : σ.loc 5 = m) (h7 : σ.loc 7 = kt) (h16 : σ.loc 16 = mt)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hlay : kt+8*m ≤ mt) (hsp : mt+nb ≤ lim.space)
    (hc : ∀ i < m, σ.mem (kt+8*i+7) = (c7 i : ℤ) ∧ ((kt+8*i+7 : ℕ) : ℤ) ∈ r ∧ c7 i < nb)
    (htab : ∀ t < nb, σ.mem (mt+t) = ((t % sh : ℕ) : ℤ) ∧ ((mt+t : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (Stmt.for 13 (v 5) l2vsFix) σ r (30*m+6) fun σ' r' =>
      (∀ y, y ≠ 13 → y ≠ 15 → σ'.loc y = σ.loc y) ∧
      (∀ i < m, σ'.mem (kt+8*i+7) = ((c7 i % sh : ℕ) : ℤ)) ∧
      (∀ z, (∀ i < m, z ≠ kt+8*i+7) → σ'.mem z = σ.mem z) ∧ r ⊆ r' := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => l2vs_natw hsw hz
  refine IEnds.for (fun j σ' r' =>
      (∀ y, y ≠ 13 → y ≠ 15 → σ'.loc y = σ.loc y) ∧
      (∀ i < j, σ'.mem (kt+8*i+7) = ((c7 i % sh : ℕ) : ℤ)) ∧
      (∀ z, (∀ i < j, z ≠ kt+8*i+7) → σ'.mem z = σ.mem z) ∧ r ⊆ r') m 20 ?_ ?_ ?_ ?_ (hW m (by omega)) ?_
  · exact ⟨fun y h1 _ => Function.update_of_ne h1 _ _,fun i hi => absurd hi (by omega),fun z _ => rfl,subset_rfl⟩
  · rintro j σ1 r1 hj h13 ⟨i1,i2,i3,i4⟩
    have l7 : σ1.loc 7 = kt := by rw [i1 7 (by omega) (by omega)]; exact h7
    have l16 : σ1.loc 16 = mt := by rw [i1 16 (by omega) (by omega)]; exact h16
    obtain ⟨c1,c2,c3⟩ := hc j hj
    obtain ⟨t1,t2⟩ := htab (c7 j) c3
    unfold l2vsFix
    refine IEnds.setG (ESR.addN (ESR.var l7) (ESR.mulN (ESR.const (by omega)) (ESR.var h13) (hW _ (by omega)))
      (hW _ (by omega))) (by simp only [Expr.cost]; omega) fun σ2 h15 hl2 hm2 => ?_
    have hA : ESR lim σ2 r1 (v 15 +' k 7) ((kt+8*j+7 : ℕ) : ℤ) :=
      ESR.addN (ESR.var h15) (ESR.const (by omega)) (hW _ (by omega))
    have hin : ESR lim σ2 r1 (M (v 15 +' k 7)) ((c7 j : ℕ) : ℤ) := by
      refine ESR.load hA (by omega) ?_ (i4 c2)
      rw [hm2,i3 _ (fun i hi => by omega)]; exact c1
    have hout : ESR lim σ2 r1 (M (v 16 +' M (v 15 +' k 7))) ((c7 j % sh : ℕ) : ℤ) := by
      refine ESR.load (ESR.addN (ESR.var (by rw [hl2 16 (by omega)]; exact l16)) hin (hW _ (by omega)))
        (by omega) ?_ (i4 t2)
      rw [hm2,i3 _ (fun i hi => by omega)]; exact t1
    refine IEnds.l2vsStoreL hA hout (by omega) (by simp only [Expr.cost]; omega) fun σ3 hl3 hm3 ho3 => ?_
    refine ⟨by rw [hl3,hl2 13 (by omega)]; exact h13,fun y a b => ?_,fun i hi => ?_,fun z hz => ?_,
      i4.trans (Set.subset_insert _ _)⟩
    · show Function.update σ3.loc 13 ((j : ℤ)+1) y = σ.loc y
      rw [Function.update_of_ne a,hl3,hl2 y b]; exact i1 y a b
    · simp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · rw [ho3 _ (by omega),hm2]; exact i2 i hi
      · exact hm3
    · simp only
      rw [ho3 _ (hz j (by omega)),hm2]; exact i3 z fun i hi => hz i (by omega)
  · rintro σ' r' - ⟨i1,i2,i3,i4⟩
    exact ⟨i1,i2,i3,i4⟩
  · rintro j σ' r' hj - ⟨i1,-⟩
    exact ⟨trivial,by simp only [Expr.val]; rw [i1 5 (by omega) (by omega)]; exact h5,trivial⟩
  · simp only [Expr.cost]; omega

set_option maxHeartbeats 4000000 in
/-- Compare the 8 digits of the records at `a` and `b`: flag `v 20` stays `0` iff they agree. -/
theorem l2vsCmps_iends {σ : State} {r : Set ℤ} {a b : ℕ}
    (h14 : σ.loc 14 = a) (h15 : σ.loc 15 = b) (h20 : σ.loc 20 = 0)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hrd : ∀ t < 8, ((a+t : ℕ) : ℤ) ∈ r ∧ ((b+t : ℕ) : ℤ) ∈ r ∧ a+t < lim.space ∧ b+t < lim.space) :
    IEnds lim P d (Stmt.for 12 (k 8) l2vsCmp) σ r 200 fun σ' r' =>
      (∀ y, y ≠ 12 → y ≠ 20 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      (σ'.loc 20 = 0 ↔ ∀ t < 8, σ.mem (a+t) = σ.mem (b+t)) := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => l2vs_natw hsw hz
  refine IEnds.for (fun j σ' r' =>
      (∀ y, y ≠ 12 → y ≠ 20 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      (σ'.loc 20 = 0 ↔ ∀ t < j, σ.mem (a+t) = σ.mem (b+t))) 8 13 ?_ ?_ ?_ ?_ (by omega) ?_
  · refine ⟨fun y h1 _ => Function.update_of_ne h1 _ _,rfl,rfl,?_⟩
    simp [Function.update_apply,h20]
  · rintro j σ1 r1 hj h12 ⟨i1,i2,rfl,i3⟩
    obtain ⟨a1,a2,a3,a4⟩ := hrd j hj
    have l14 : σ1.loc 14 = a := by rw [i1 14 (by omega) (by omega)]; exact h14
    have l15 : σ1.loc 15 = b := by rw [i1 15 (by omega) (by omega)]; exact h15
    have hA := ESR.load (r := r1) (w := σ.mem (a+j)) (ESR.addN (ESR.var l14) (ESR.var h12) (hW _ (by omega)))
      (by omega) (by rw [i2]) a1
    have hB := ESR.load (r := r1) (w := σ.mem (b+j)) (ESR.addN (ESR.var l15) (ESR.var h12) (hW _ (by omega)))
      (by omega) (by rw [i2]) a2
    unfold l2vsCmp
    refine IEnds.l2vsIteEq hA hB (fun he => ?_) (fun he => ?_) (by simp only [Expr.cost]; omega)
    · refine IEnds.skip ⟨h12,fun y y1 y2 => ?_,i2,rfl,?_⟩
      · dsimp only; rw [Function.update_of_ne y1]; exact i1 y y1 y2
      · dsimp only; rw [Function.update_of_ne (by omega),i3]
        constructor
        · intro h t ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht|rfl
          · exact h t ht
          · exact he
        · intro h t ht; exact h t (by omega)
    · refine IEnds.l2vsSetL (ESR.const (by omega)) (by simp only [Expr.cost]; omega) fun σ2 a5 a6 a7 => ?_
      refine ⟨by rw [a6 12 (by omega)]; exact h12,fun y y1 y2 => ?_,a7.trans i2,rfl,?_⟩
      · dsimp only; rw [Function.update_of_ne y1,a6 y y2]; exact i1 y y1 y2
      · dsimp only; rw [Function.update_of_ne (by omega),a5]
        constructor
        · intro h; norm_num at h
        · intro h; exact absurd (h j (by omega)) he
  · rintro σ' r' - ⟨i1,i2,i3,i4⟩
    exact ⟨i1,i2,i3,i4⟩
  · intro j σ' r' _ _ _
    exact ⟨by simp [Expr.Safe]; omega,rfl,trivial⟩
  · simp only [Expr.cost]; omega

end Loops

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecSortScan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec, sort: the break scan

`l2vsScan` writes the bucket starts of the sorted keys at `sb`: the break list
`l2vsBrk f m` of the sorted codes `f`, then `m` (`l2vsScan_iends`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section Scan

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The invariant of the scan loop. -/
def L2vsScanInv (f : ℕ → ℕ) (σ0 : State) (r0 : Set ℤ) (m sb : ℕ) (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ y, y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 18 → y ≠ 20 → σ.loc y = σ0.loc y) ∧
  σ.loc 18 = ((l2wBrk f j).length : ℤ) ∧
  (∀ z, (z < sb ∨ sb+m+1 ≤ z) → σ.mem z = σ0.mem z) ∧
  (∀ b (h : b < (l2wBrk f j).length), σ.mem (sb+b) = ((l2wBrk f j)[b] : ℤ) ∧ ((sb+b : ℕ) : ℤ) ∈ r) ∧
  r0 ⊆ r

set_option maxHeartbeats 16000000 in
theorem l2vsScan_iends {σ : State} {r : Set ℤ} {m kt ord sb : ℕ} (π : List ℕ) (f : ℕ → ℕ)
    (h5 : σ.loc 5 = m) (h7 : σ.loc 7 = kt) (h8 : σ.loc 8 = ord) (h17 : σ.loc 17 = sb)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hlen : π.length = m) (hlt : ∀ i ∈ π, i < m) (hseg : SegN σ.mem ord π)
    (hpl : OracleWalshInitializedRange r ord m)
    (hrec : ∀ i < m, ∀ t < 8, ((kt+8*i+t : ℕ) : ℤ) ∈ r)
    (hlay : kt+8*m ≤ ord) (hlay2 : ord+m ≤ sb) (hsp : sb+m+1 ≤ lim.space)
    (hf : ∀ j, j+1 < m → (f (j+1) = f j ↔
      ∀ t < 8, σ.mem (kt+8*π.getD (j+1) 0+t) = σ.mem (kt+8*π.getD j 0+t))) :
    IEnds lim P d l2vsScan σ r (250*m+50) fun σ' r' =>
      (∀ y, y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 18 → y ≠ 20 → σ'.loc y = σ.loc y) ∧
      σ'.loc 18 = ((l2vsBrk f m).length : ℤ) ∧
      (∀ z, (z < sb ∨ sb+m+1 ≤ z) → σ'.mem z = σ.mem z) ∧
      (∀ b ≤ (l2vsBrk f m).length, σ'.mem (sb+b) = (l2wOff (l2vsBrk f m) m b : ℤ) ∧
        ((sb+b : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => l2vs_natw hsw hz
  have hgl : ∀ i < m, π.getD i 0 < m := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hlt _ (List.getElem_mem _)
  unfold l2vsScan
  refine IEnds.l2vsIteEq (ESR.var h5) (ESR.const (n := 0) (by omega)) (fun hm0 => ?_) (fun hm0 => ?_)
    (by simp only [Expr.cost]; omega)
  · -- no keys
    have hm : m = 0 := by exact_mod_cast hm0
    subst hm
    refine IEnds.storeG (b := sb) (ESR.var h17) (ESR.const (n := 0) (by omega)) (by omega)
      (by simp only [Expr.cost]; omega) fun σ1 hl1 hm1 ho1 => ?_
    refine IEnds.l2vsSetL (ESR.const (n := 0) (by omega)) (by simp only [Expr.cost]; omega)
      fun σ2 a1 a2 a3 => ?_
    have hB : l2vsBrk f 0 = [] := by simp [l2vsBrk]
    rw [hB]
    refine ⟨fun y _ _ _ _ y5 _ => by rw [a2 y y5,hl1],by rw [a1]; simp,
      fun z hz => by rw [a3,ho1 z (by omega)],fun b hb => ?_,Set.subset_insert _ _⟩
    simp only [List.length_nil,Nat.le_zero] at hb
    subst hb
    refine ⟨by rw [a3]; simpa [l2wOff] using hm1,Set.mem_insert _ _⟩
  · have hm : 0 < m := by
      have : (m : ℤ) ≠ ((0 : ℕ) : ℤ) := hm0
      have : m ≠ 0 := by exact_mod_cast this
      omega
    have hB : l2vsBrk f m = l2wBrk f (m-1) := if_neg (by omega)
    rw [hB]
    refine IEnds.storeG (b := sb) (ESR.var h17) (ESR.const (n := 0) (by omega)) (by omega)
      (by simp only [Expr.cost]; omega) fun σ1 hl1 hm1 ho1 => ?_
    refine IEnds.setG (x := 18) (ESR.const (n := 1) (by omega)) (by simp only [Expr.cost]; omega)
      fun σ2 h18 hl2 hm2 => ?_
    have hBrkLen : ∀ j, (l2wBrk f j).length ≤ j+1 := l2wBrk_length_le
    refine IEnds.l2vsSeq (T₁ := (m-1)*250+8) (Q₁ := L2vsScanInv f σ (insert ((sb : ℕ) : ℤ) r) m sb (m-1))
      ?_ ?_ (by simp only [Expr.cost]; omega)
    · refine IEnds.forVar (L2vsScanInv f σ (insert ((sb : ℕ) : ℤ) r) m sb) (m-1) (fun _ => 240) ?_ ?_
        (fun σ' r' _ h => h) ?_ (hW _ (by omega)) ?_
      · refine ⟨fun y y1 y2 y3 y4 y5 y6 => ?_,?_,fun z hz => ?_,fun b hb => ?_,subset_rfl⟩
        · show Function.update σ2.loc 13 0 y = σ.loc y
          rw [Function.update_of_ne y2,hl2 y y5,hl1]
        · show Function.update σ2.loc 13 0 18 = _
          rw [Function.update_of_ne (by omega),h18]; simp [l2wBrk]
        · show σ2.mem z = σ.mem z
          rw [hm2,ho1 z (by omega)]
        · simp only [l2wBrk,List.length_singleton] at hb
          obtain rfl : b = 0 := by omega
          show σ2.mem (sb+0) = _ ∧ _
          rw [hm2]
          simp only [Nat.add_zero]
          exact ⟨by rw [hm1]; simp [l2wBrk],Set.mem_insert _ _⟩
      · intro j σ1' r1 hj h13 hI
        obtain ⟨i1,i18,i2,i3,i4⟩ := hI
        have l7 : σ1'.loc 7 = kt := by rw [i1 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h7
        have l8 : σ1'.loc 8 = ord := by rw [i1 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h8
        have l17 : σ1'.loc 17 = sb := by rw [i1 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h17
        have hmem : ∀ z < sb, σ1'.mem z = σ.mem z := fun z hz => i2 z (Or.inl hz)
        have hr' : r ⊆ r1 := (Set.subset_insert _ _).trans i4
        have hseg' : SegN σ1'.mem ord π := fun i hi => by
          have : i < m := by simpa [hlen] using hi
          rw [hmem _ (by omega)]; exact hseg i hi
        have hpl' : OracleWalshInitializedRange r1 ord π.length := by rw [hlen]; exact hpl.mono hr'
        have hj1 : j+1 < π.length := by omega
        have hA1 : ESR lim σ1' r1 (v 8 +' v 13 +' k 1) ((ord+(j+1) : ℕ) : ℤ) :=
          ESR.addN (za := ord+j) (zb := 1) (ESR.addN (ESR.var l8) (ESR.var h13) (hW _ (by omega)))
            (ESR.const (by omega)) (hW _ (by omega))
        have hq1 := l2wbk_permload_esr hA1 hj1 hseg' hpl' (by omega)
        have hg1 := hgl (j+1) (by omega)
        have hg0 := hgl j (by omega)
        refine IEnds.setG (ESR.addN (ESR.var l7) (ESR.mulN (ESR.const (by omega)) hq1 (hW _ (by omega)))
          (hW _ (by omega))) (by simp only [Expr.cost]; omega) fun σ2' h14 hl2' hm2' => ?_
        have hseg2 : SegN σ2'.mem ord π := by rw [hm2']; exact hseg'
        have hA0 : ESR lim σ2' r1 (v 8 +' v 13) ((ord+j : ℕ) : ℤ) :=
          ESR.addN (ESR.var (by rw [hl2' 8 (by omega)]; exact l8)) (ESR.var (by rw [hl2' 13 (by omega)]; exact h13))
            (hW _ (by omega))
        have hq0 := l2wbk_permload_esr hA0 (by omega) hseg2 hpl' (by omega)
        refine IEnds.setG (ESR.addN (ESR.var (by rw [hl2' 7 (by omega)]; exact l7))
          (ESR.mulN (ESR.const (by omega)) hq0 (hW _ (by omega))) (hW _ (by omega)))
          (by simp only [Expr.cost]; omega) fun σ3 h15 hl3 hm3 => ?_
        refine IEnds.setG (x := 20) (ESR.const (n := 0) (by omega)) (by simp only [Expr.cost]; omega)
          fun σ4 h20 hl4 hm4 => ?_
        have h14' : σ4.loc 14 = ((kt+8*π.getD (j+1) 0 : ℕ) : ℤ) := by
          rw [hl4 14 (by omega),hl3 14 (by omega)]; exact h14
        have h15' : σ4.loc 15 = ((kt+8*π.getD j 0 : ℕ) : ℤ) := by rw [hl4 15 (by omega)]; exact h15
        have hm41 : σ4.mem = σ1'.mem := by rw [hm4,hm3,hm2']
        refine IEnds.l2vsSeq (T₁ := 200) (l2vsCmps_iends (σ := σ4) (r := r1) h14' h15' (by rw [h20]; rfl) hsw h100
          (fun t ht => ⟨hr' (hrec _ hg1 t ht),hr' (hrec _ hg0 t ht),by omega,by omega⟩))
          (fun σ5 r5 h5' => ?_) (by simp only [Expr.cost]; omega)
        obtain ⟨c1,c2,rfl,c3⟩ := h5'
        have hloc5 : ∀ y, y ≠ 12 → y ≠ 14 → y ≠ 15 → y ≠ 20 → σ5.loc y = σ1'.loc y := fun y a b c e => by
          rw [c1 y a e,hl4 y e,hl3 y c,hl2' y b]
        have hiff : σ5.loc 20 = 0 ↔ f (j+1) = f j := by
          rw [c3,hf j (by omega),hm41]
          constructor
          · intro h t ht
            rw [← hmem _ (by omega),← hmem _ (by omega)]; exact h t ht
          · intro h t ht
            rw [hmem _ (by omega),hmem _ (by omega)]; exact h t ht
        have l18 : σ5.loc 18 = ((l2wBrk f j).length : ℤ) := by
          rw [hloc5 18 (by omega) (by omega) (by omega) (by omega)]; exact i18
        have l13 : σ5.loc 13 = j := by rw [hloc5 13 (by omega) (by omega) (by omega) (by omega)]; exact h13
        refine IEnds.l2vsIteEq (ESR.var rfl) (ESR.const (n := 0) (by omega)) (fun he => ?_) (fun he => ?_)
          (by simp only [Expr.cost]; omega)
        · have hfe : f (j+1) = f j := hiff.1 (by exact_mod_cast he)
          have hB' : l2wBrk f (j+1) = l2wBrk f j := by rw [l2wBrk_succ,if_pos hfe,List.append_nil]
          refine IEnds.skip ⟨l13,?_⟩
          simp only [L2vsScanInv]
          rw [hB']
          refine ⟨fun y y1 y2 y3 y4 y5 y6 => ?_,?_,fun z hz => ?_,fun b hb => ?_,i4⟩
          · rw [Function.update_of_ne y2,hloc5 y y1 y3 y4 y6]; exact i1 y y1 y2 y3 y4 y5 y6
          · rw [Function.update_of_ne (by omega)]; exact l18
          · rw [c2,hm41]; exact i2 z hz
          · rw [c2,hm41]; exact i3 b hb
        · have hfe : ¬ f (j+1) = f j := fun h => he (by rw [hiff.2 h]; rfl)
          have hB' : l2wBrk f (j+1) = l2wBrk f j ++ [j+1] := by rw [l2wBrk_succ,if_neg hfe]
          have hLj := hBrkLen j
          generalize hL : l2wBrk f j = L at i18 i3 hB' hLj l18
          have hS1 : ESR lim σ5 r5 (v 17 +' v 18) ((sb+L.length : ℕ) : ℤ) :=
            ESR.addN (ESR.var (by rw [hloc5 17 (by omega) (by omega) (by omega) (by omega)]; exact l17))
              (ESR.var l18) (hW _ (by omega))
          have hS2 : ESR lim σ5 r5 (v 13 +' k 1) ((j+1 : ℕ) : ℤ) :=
            ESR.addN (ESR.var l13) (ESR.const (by omega)) (hW _ (by omega))
          refine IEnds.storeG hS1 hS2 (by omega) (by simp only [Expr.cost]; omega) fun σ6 hl6 hm6 ho6 => ?_
          refine IEnds.l2vsSetL (ESR.addN (ESR.var (by rw [hl6]; exact l18)) (ESR.const (n := 1) (by omega))
            (hW _ (by omega))) (by simp only [Expr.cost]; omega) fun σ7 a1 a2 a3 => ?_
          refine ⟨by rw [a2 13 (by omega),hl6]; exact l13,?_⟩
          simp only [L2vsScanInv]
          rw [hB']
          refine ⟨fun y y1 y2 y3 y4 y5 y6 => ?_,?_,fun z hz => ?_,fun b hb => ?_,
            i4.trans (Set.subset_insert _ _)⟩
          · rw [Function.update_of_ne y2,a2 y y5,hl6,hloc5 y y1 y3 y4 y6]; exact i1 y y1 y2 y3 y4 y5 y6
          · rw [Function.update_of_ne (by omega),a1]; simp
          · rw [a3,ho6 _ (by omega),c2,hm41]; exact i2 z hz
          · simp only [List.length_append,List.length_singleton] at hb
            rw [a3]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb|rfl
            · rw [ho6 _ (by omega),c2,hm41,List.getElem_append_left hb]
              exact ⟨(i3 b hb).1,Set.mem_insert_of_mem _ (i3 b hb).2⟩
            · rw [hm6]; simp
      · rintro j σ' r' hj - ⟨i1,-⟩
        have l5 : σ'.loc 5 = ((m : ℕ) : ℤ) := by
          rw [i1 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h5
        have := ESR.subN (r := r') (ESR.var l5) (ESR.const (n := 1) (by omega)) hm (hW _ (by omega))
        exact ⟨this.1,this.2.1,this.2.2⟩
      · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Expr.cost]
        have : (m-1)*(1+1+1+240+7) = (m-1)*250 := by ring
        omega
    · rintro σ' r' ⟨i1,i18,i2,i3,i4⟩
      have l17 : σ'.loc 17 = sb := by rw [i1 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h17
      have l5 : σ'.loc 5 = m := by rw [i1 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h5
      have hLl := hBrkLen (m-1)
      generalize hL : l2wBrk f (m-1) = L at i18 i3 hLl ⊢
      have hS1 : ESR lim σ' r' (v 17 +' v 18) ((sb+L.length : ℕ) : ℤ) :=
        ESR.addN (ESR.var l17) (ESR.var i18) (hW _ (by omega))
      refine IEnds.l2vsStoreL hS1 (ESR.var l5) (by omega) (by simp only [Expr.cost]; omega) fun σ'' a1 a2 a3 => ?_
      refine ⟨fun y y1 y2 y3 y4 y5 y6 => by rw [a1]; exact i1 y y1 y2 y3 y4 y5 y6,by rw [a1]; exact i18,
        fun z hz => by rw [a3 _ (by omega)]; exact i2 z hz,fun b hb => ?_,
        (Set.subset_insert _ _).trans (i4.trans (Set.subset_insert _ _))⟩
      rcases Nat.lt_or_ge b L.length with hb'|hb'
      · rw [a3 _ (by omega),l2wOff_lt_of hb']
        exact ⟨(i3 b hb').1,Set.mem_insert_of_mem _ (i3 b hb').2⟩
      · obtain rfl : b = L.length := by omega
        rw [a2,l2wOff_len]
        exact ⟨rfl,Set.mem_insert _ _⟩

end Scan

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecSortTail` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec, sort: the tail of the body

`l2vsTail_iends`: after the keys, the table and digit 7 are in place, the radix sort, the bucket
scan and the record finish the body.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem ESR.l2vsTo {lim : Limits} {σ : State} {r : Set ℤ} {e : Expr} {z z' : ℤ} (h : ESR lim σ r e z)
    (hz : z = z') : ESR lim σ r e z' := hz ▸ h

/-- The cells of key `i` only read the words `< 12` of its record. -/
theorem l2vs_cell_congr {sh : ℕ} {μ μ' : ℕ → ℤ} {dk i : ℕ}
    (h : ∀ t < 12, μ' (dk+15*i+t) = μ (dk+15*i+t)) : l2wbvCellAt sh μ' dk i = l2wbvCellAt sh μ dk i := by
  have h0 := h 0 (by norm_num)
  simp only [Nat.add_zero] at h0
  simp only [l2wbvCellAt,h0,h 1 (by norm_num),h 2 (by norm_num),h 3 (by norm_num),h 10 (by norm_num),
    h 4 (by norm_num),h 11 (by norm_num),h 5 (by norm_num)]

def l2vsTime (m K : ℕ) : ℕ := 1300*m+500*K+2000

set_option maxHeartbeats 32000000 in
theorem l2vsTail_iends {lim : Limits} {P : Program} {d base : ℕ} {μ : ℕ → ℤ} {live : Set ℤ}
    {e sh m dk K kt ord cnt nb mt sb T : ℕ} {σ4 : State} {r4 : Set ℤ}
    (hR : P[base+1]? = some (l2bkRadixBody 8 (base+2) (base+3)))
    (hC : P[base+2]? = some countSortBody) (hCp : P[base+3]? = some copyBody)
    (hd : d+2 ≤ lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hdk : dk+15*m ≤ e)
    (hraw : ∀ i < m, ∀ t < 12, 0 ≤ μ (dk+15*i+t) ∧ μ (dk+15*i+t) < K ∧ ((dk+15*i+t : ℕ) : ℤ) ∈ live)
    (hK : 1 ≤ K) (hroom : e+11*m+2*K+6 ≤ lim.space)
    (hkt : kt = e+4) (hord : ord = kt+8*m) (hcnt : cnt = ord+2*m) (hmt : mt = cnt+nb+1) (hsb : sb = mt+nb)
    (hnb1 : 1 ≤ nb) (hnbK : nb ≤ K)
    (hT : l2vsTime m K ≤ T+40+(300*m+6)+16+(30*nb+6)+(30*m+6))
    (u3 : σ4.loc 3 = e) (u5 : σ4.loc 5 = m) (u7 : σ4.loc 7 = kt) (u8 : σ4.loc 8 = ord)
    (u9 : σ4.loc 9 = cnt) (u10 : σ4.loc 10 = nb) (u17 : σ4.loc 17 = sb)
    (hdig : ∀ i < m, ∀ t < 8, σ4.mem (kt+8*i+t) = (l2vsDig sh μ dk i t : ℤ) ∧
      ((kt+8*i+t : ℕ) : ℤ) ∈ r4 ∧ l2vsDig sh μ dk i t < nb)
    (hmem4 : ∀ z < kt, σ4.mem z = μ z) (hhi : ∀ z, sb+m+1 ≤ z → σ4.mem z = μ z)
    (hlive0 : live ⊆ r4) :
    IEnds lim P d (.call (base+1) [v 5, v 7, k 8, v 9, v 10, v 8] 21 ;; l2vsScan ;; l2vsRec) σ4 r4 T
      fun σ' r' => ∃ f : ℕ, σ'.loc 0 = (e : ℤ) ∧ e ≤ f ∧ f ≤ e+11*m+2*K+6 ∧ live ⊆ r' ∧
        (∀ z, (z < e ∨ f ≤ z) → σ'.mem z = μ z) ∧ L2WBVSortAt sh σ'.mem r' dk m e e f := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => l2vs_natw hsw hz
  unfold l2vsTime at hT
  -- the radix sort
  have hRad := l2bkRadix_imeets (lim := lim) (P := P) (d := d+1) (p := base+1) (pCount := base+2)
    (pCopy := base+3) (np := 8) (n := m) (key := kt) (stride := 8) (cnt := cnt) (nb := nb) (perm := ord)
    (μ := σ4.mem) (r := r4) (l2vsDig sh μ dk) hR hC hCp (by omega) hsw (by omega) le_rfl (by omega)
    (by rw [hord]; omega) (by omega) (by omega)
    (fun i hi t ht => by rw [show kt+i*8+t = kt+8*i+t by ring]; exact (hdig i hi t ht).1)
    (fun i hi t ht => (hdig i hi t ht).2.2)
    (fun i hi t ht => by rw [show kt+i*8+t = kt+8*i+t by ring]; exact (hdig i hi t ht).2.1)
  refine IEnds.callG hRad (.cons (ESR.var u5) (.cons (ESR.var u7) (.cons (ESR.const (by omega))
    (.cons (ESR.var u9) (.cons (ESR.var u10) (.cons (ESR.var u8) .nil)))))) (by omega)
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; unfold l2bkRadixTime; linarith)
    fun ret μ5 r5 hRet σ5 h21 hl5 hm5 => ?_
  obtain ⟨-,⟨π,hπ,hseg,hsort⟩,y1,y2,y3,y4⟩ := hRet
  have hlen : π.length = m := by rw [hπ.length_eq,List.length_range]
  have hπlt : ∀ i ∈ π, i < m := fun i hi => List.mem_range.mp (hπ.mem_iff.mp hi)
  have v5 : σ5.loc 5 = m := by rw [hl5 5 (by omega)]; exact u5
  have v7 : σ5.loc 7 = kt := by rw [hl5 7 (by omega)]; exact u7
  have v8 : σ5.loc 8 = ord := by rw [hl5 8 (by omega)]; exact u8
  have v17 : σ5.loc 17 = sb := by rw [hl5 17 (by omega)]; exact u17
  have v3 : σ5.loc 3 = e := by rw [hl5 3 (by omega)]; exact u3
  have hmem5 : ∀ z < ord, σ5.mem z = σ4.mem z := fun z hz => by rw [hm5]; exact y1 z hz
  -- the sorted codes
  set dg : ℕ → ℕ → ℕ := fun i t => if t < 8 then l2vsDig sh μ dk i t else 0 with hdg
  set f : ℕ → ℕ := fun j => l2bkCode dg nb 8 (π.getD j 0) with hf
  have hgl : ∀ j < m, π.getD j 0 < m := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hπlt _ (List.getElem_mem _)
  have hfiff : ∀ j < m, ∀ j' < m, f j = f j' ↔
      ∀ t < 8, l2vsDig sh μ dk (π.getD j 0) t = l2vsDig sh μ dk (π.getD j' 0) t := fun j hj j' hj' =>
    l2vs_code_iff (fun t ht => (hdig _ (hgl j hj) t ht).2.2) (fun t ht => (hdig _ (hgl j' hj') t ht).2.2)
  have hmono : ∀ i j, i ≤ j → j < m → f i ≤ f j := fun i j hij hj =>
    l2bk_pairwise_mono hsort hij (by omega)
  -- the scan
  refine IEnds.l2vsSeq (T₁ := 250*m+50) (l2vsScan_iends (σ := σ5) (r := r5) π f v5 v7 v8 v17 hsw h100 hlen hπlt
    (by rw [hm5]; exact hseg) (by simpa using y4) (fun i hi t ht => y3 (hdig i hi t ht).2.1) (by omega) (by omega)
    (by omega) ?_) (fun σ6 r6 hsc => ?_)
    (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; unfold l2bkRadixTime; omega)
  · intro j hj
    rw [hfiff (j+1) hj j (by omega)]
    have hg1 := hgl (j+1) hj
    have hg0 := hgl j (by omega)
    constructor
    · intro h t ht
      rw [hmem5 _ (by omega),hmem5 _ (by omega),(hdig _ hg1 t ht).1,(hdig _ hg0 t ht).1,h t ht]
    · intro h t ht
      have := h t ht
      rw [hmem5 _ (by omega),hmem5 _ (by omega),(hdig _ hg1 t ht).1,(hdig _ hg0 t ht).1] at this
      exact_mod_cast this
  obtain ⟨w1,w18,w2,w3,w4⟩ := hsc
  obtain ⟨b0,bLen,bLe,bInc,bIn,bDist⟩ := l2vs_brk hmono
  have hoffle := l2vs_off_le hmono
  generalize hLdef : l2vsBrk f m = L at w18 w3 b0 bLen bLe bInc bIn bDist hoffle
  have z3 : σ6.loc 3 = e := by rw [w1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact v3
  have z5 : σ6.loc 5 = m := by rw [w1 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact v5
  have z8 : σ6.loc 8 = ord := by rw [w1 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact v8
  have z17 : σ6.loc 17 = sb := by rw [w1 17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact v17
  have hzz : True → σ6.loc 3 = e ∧ σ6.loc 5 = m ∧ σ6.loc 8 = ord ∧ σ6.loc 17 = sb ∧ σ6.loc 18 = L.length :=
    fun _ => ⟨z3,z5,z8,z17,w18⟩
  clear z3 z5 z8 z17 w18 u3 u5 u7 u8 u9 u10 u17 v3 v5 v7 v8 v17 h21
  -- the record
  unfold l2vsRec
  refine IEnds.storeG (b := e) (ESR.var (hzz trivial).1) ((ESR.addN (ESR.addN (ESR.var (hzz trivial).2.2.2.1) (ESR.var (hzz trivial).2.1) (hW _ (by omega)))
    (ESR.const (n := 1) (by omega)) (hW _ (by omega)))) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; unfold l2bkRadixTime; omega)
    fun σ7 a7 b7 c7 => ?_
  refine IEnds.storeG (b := e+1) (ESR.addN (ESR.var (show σ7.loc 3 = ((e : ℕ) : ℤ) by rw [a7]; exact (hzz trivial).1)) (ESR.const (n := 1) (by omega))
    (hW _ (by omega))) (ESR.var (show σ7.loc 18 = ((L.length : ℕ) : ℤ) by rw [a7]; exact (hzz trivial).2.2.2.2)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; unfold l2bkRadixTime; omega)
    fun σ8 a8 b8 c8 => ?_
  refine IEnds.storeG (b := e+2) (ESR.addN (ESR.var (show σ8.loc 3 = ((e : ℕ) : ℤ) by rw [a8,a7]; exact (hzz trivial).1)) (ESR.const (n := 2) (by omega))
    (hW _ (by omega))) (ESR.var (show σ8.loc 8 = ((ord : ℕ) : ℤ) by rw [a8,a7]; exact (hzz trivial).2.2.1)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; unfold l2bkRadixTime; omega)
    fun σ9 a9 b9 c9 => ?_
  refine IEnds.storeG (b := e+3) (ESR.addN (ESR.var (show σ9.loc 3 = ((e : ℕ) : ℤ) by rw [a9,a8,a7]; exact (hzz trivial).1)) (ESR.const (n := 3) (by omega))
    (hW _ (by omega))) (ESR.var (show σ9.loc 17 = ((sb : ℕ) : ℤ) by rw [a9,a8,a7]; exact (hzz trivial).2.2.2.1)) (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; unfold l2bkRadixTime; omega)
    fun σ10 a10 b10 c10 => ?_
  refine IEnds.l2vsSetL (x := 0) (ESR.var (show σ10.loc 3 = ((e : ℕ) : ℤ) by rw [a10,a9,a8,a7]; exact (hzz trivial).1)) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; unfold l2bkRadixTime; omega)
    fun σ11 a11 b11 c11 => ?_
  -- the final memory
  have hfin : ∀ z, z ≠ e → z ≠ e+1 → z ≠ e+2 → z ≠ e+3 → σ11.mem z = σ6.mem z := fun z h1 h2 h3 h4 => by
    rw [c11,c10 z h4,c9 z h3,c8 z h2,c7 z h1]
  have hfin6 : ∀ z, kt ≤ z → σ11.mem z = σ6.mem z := fun z hz => hfin z (by omega) (by omega) (by omega) (by omega)
  have hlow : ∀ z < kt, e+3 < z ∨ z < e → σ11.mem z = μ z := fun z hz hz' => by
    rw [hfin z (by omega) (by omega) (by omega) (by omega),w2 z (Or.inl (by omega)),hmem5 z (by omega),
      hmem4 z hz]
  have hdkμ : ∀ z < e, σ11.mem z = μ z := fun z hz => hlow z (by omega) (Or.inr hz)
  have hlive : live ⊆ r6 := hlive0.trans (y3.trans w4)
  have hins : r6 ⊆ insert ((e+3 : ℕ) : ℤ) (insert ((e+2 : ℕ) : ℤ) (insert ((e+1 : ℕ) : ℤ) (insert ((e : ℕ) : ℤ) r6))) :=
    fun z hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)))
  have hcellμ : ∀ i < m, l2wbvCellAt sh σ11.mem dk i = l2wbvCellAt sh μ dk i := fun i hi =>
    l2vs_cell_congr fun t ht => hdkμ _ (by omega)
  have hcell : ∀ i < m, ∀ i' < m, l2wbvCellAt sh σ11.mem dk i = l2wbvCellAt sh σ11.mem dk i' ↔
      ∀ t < 8, l2vsDig sh μ dk i t = l2vsDig sh μ dk i' t := fun i hi i' hi' => by
    rw [hcellμ i hi,hcellμ i' hi']
    exact l2vs_cell_iff (fun t ht => (hraw i hi t ht).1) (fun t ht => (hraw i' hi' t ht).1)
  have hnodup : π.Nodup := hπ.nodup_iff.mpr List.nodup_range
  refine ⟨sb+m+1,a11,by omega,by omega,hlive.trans hins,fun z hz => ?_,L.length,ord,sb,fun t => π.getD t 0,
    l2wOff L m,?_⟩
  · rcases hz with hz|hz
    · exact hdkμ z hz
    · rw [hfin6 z (by omega),w2 z (Or.inr hz),hm5,y2 z (by omega),hhi z (by omega)]
  refine ⟨fun i hi => ?_,fun i h0 h4 => ?_,le_rfl,by omega,by omega,by omega,fun i h0 h4 => ?_,by omega,by omega,
    fun i h0 h4 => ?_,fun t ht => ?_,fun t ht t' ht' h => ?_,fun s hs => ?_,b0,bLen,bInc,
    fun s hs t h1 h2 => ?_,fun s hs s' hs' h => ?_⟩
  · simp only [List.length_cons,List.length_nil] at hi
    have e0 : σ11.mem e = ((sb+m+1 : ℕ) : ℤ) := by rw [c11,c10 e (by omega),c9 e (by omega),c8 e (by omega),b7]
    have e1 : σ11.mem (e+1) = (L.length : ℤ) := by rw [c11,c10 _ (by omega),c9 _ (by omega),b8]
    have e2 : σ11.mem (e+2) = (ord : ℤ) := by rw [c11,c10 _ (by omega),b9]
    have e3 : σ11.mem (e+3) = (sb : ℤ) := by rw [c11,b10]
    interval_cases i
    · simpa using e0
    · simpa using e1
    · simpa using e2
    · simpa using e3
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp
  · have := y4 i h0 h4
    exact hins (w4 this)
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n ≤ L.length := by omega
    exact hins (by simpa using (w3 n hn).2)
  · refine ⟨?_,hgl t ht⟩
    rw [hfin6 _ (by omega),w2 _ (Or.inl (by omega)),hm5]
    exact hseg.read (by omega)
  · simp only at h
    rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)] at h
    exact (hnodup.getElem_inj_iff).mp h
  · rw [hfin6 _ (by omega)]; exact (w3 s hs).1
  · have hsl := hoffle (s+1) (by omega)
    have hs0 := hoffle s (by omega)
    have hbs := bInc s hs
    have hft := bIn s hs t h1 h2
    simp only
    rw [hcell _ (hgl t (by omega)) _ (hgl _ (by omega))]
    exact (hfiff t (by omega) _ (by omega)).mp hft
  · simp only at h
    have hsl := bInc s hs
    have hsl' := bInc s' hs'
    have h1 := hoffle (s+1) (by omega)
    have h2 := hoffle (s'+1) (by omega)
    rw [hcell _ (hgl _ (by omega)) _ (hgl _ (by omega))] at h
    exact bDist s hs s' hs' ((hfiff _ (by omega) _ (by omega)).mpr h)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecSortBody` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec, sort: the body

`l2vsBody_imeets`: from `[r, lay, d₁, e]`, with the header word `sh` at `M(lay+1)+4`, `m` and `dk`
at `d₁+1, d₁+2`, and every raw cell word in `[0, K)`, the body writes the buckets
`L2WBVSortAt sh` at `so = e` inside `[e, e+11m+2K+6)` in `1300m+500K+2000` steps.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


set_option maxHeartbeats 64000000 in
theorem l2vsBody_imeets {lim : Limits} {P : Program} {d base : ℕ} {μ : ℕ → ℤ} {live : Set ℤ}
    {r lay d₁ e hdr sh m dk K : ℕ}
    (hb0 : P[base]? = some (l2vsBody (base+1)))
    (hR : P[base+1]? = some (l2bkRadixBody 8 (base+2) (base+3)))
    (hC : P[base+2]? = some countSortBody) (hCp : P[base+3]? = some copyBody)
    (hd : d+2 ≤ lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (mh : μ (lay+1) = hdr) (msh : μ (hdr+4) = sh) (mm : μ (d₁+1) = m) (mdk : μ (d₁+2) = dk)
    (lh : ((lay+1 : ℕ) : ℤ) ∈ live) (lsh : ((hdr+4 : ℕ) : ℤ) ∈ live)
    (lm : ((d₁+1 : ℕ) : ℤ) ∈ live) (ldk : ((d₁+2 : ℕ) : ℤ) ∈ live)
    (hlo1 : lay+1 < e) (hlo2 : hdr+4 < e) (hlo3 : d₁+2 < e) (hdk : dk+15*m ≤ e)
    (hraw : ∀ i < m, ∀ t < 12, 0 ≤ μ (dk+15*i+t) ∧ μ (dk+15*i+t) < K ∧ ((dk+15*i+t : ℕ) : ℤ) ∈ live)
    (hK : 1 ≤ K) (hroom : e+11*m+2*K+6 ≤ lim.space) :
    IMeets lim P base d [(r : ℤ),(lay : ℤ),(d₁ : ℤ),(e : ℤ)] μ live (l2vsTime m K)
      fun ret μ' live' => ∃ f : ℕ, ret = (e : ℤ) ∧ e ≤ f ∧ f ≤ e+11*m+2*K+6 ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ f ≤ z) → μ' z = μ z) ∧ L2WBVSortAt sh μ' live' dk m e e f := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => l2vs_natw hsw hz
  obtain ⟨kt,hkt⟩ : ∃ kt, kt = e+4 := ⟨_,rfl⟩
  obtain ⟨ord,hord⟩ : ∃ o, o = kt+8*m := ⟨_,rfl⟩
  obtain ⟨cnt,hcnt⟩ : ∃ c, c = ord+2*m := ⟨_,rfl⟩
  refine IMeets.of_body hb0 ?_
  unfold l2vsBody
  -- the prelude
  refine IEnds.l2vsSeq (T₁ := 40) (Q₁ := fun σ r' => σ.mem = μ ∧ r' = live ∧ σ.loc 3 = e ∧
      σ.loc 4 = sh ∧ σ.loc 5 = m ∧ σ.loc 6 = dk ∧ σ.loc 7 = kt ∧ σ.loc 8 = ord ∧ σ.loc 9 = cnt ∧
      σ.loc 11 = 0) ?_ ?_ (by unfold l2vsTime; omega)
  · unfold l2vsPre
    have f1 : (frame [(r : ℤ),(lay : ℤ),(d₁ : ℤ),(e : ℤ)]) 1 = ((lay : ℕ) : ℤ) := rfl
    have f2 : (frame [(r : ℤ),(lay : ℤ),(d₁ : ℤ),(e : ℤ)]) 2 = ((d₁ : ℕ) : ℤ) := rfl
    have f3 : (frame [(r : ℤ),(lay : ℤ),(d₁ : ℤ),(e : ℤ)]) 3 = ((e : ℕ) : ℤ) := rfl
    refine IEnds.setG (x := 4) (ESR.load (ESR.addN (ESR.load (ESR.addN (ESR.var f1) (ESR.const (n := 1) (by omega))
      (hW _ (by omega))) (by omega) mh lh) (ESR.const (n := 4) (by omega)) (hW _ (by omega))) (by omega) msh lsh)
      (by simp only [Expr.cost]; omega) fun σ1 a1 b1 c1 => ?_
    refine IEnds.setG (x := 5) (ESR.load (ESR.addN (ESR.var (by rw [b1 2 (by omega)]; exact f2))
      (ESR.const (n := 1) (by omega)) (hW _ (by omega))) (w := ((m : ℕ) : ℤ)) (by omega) (by rw [c1]; exact mm) lm)
      (by simp only [Expr.cost]; omega) fun σ2 a2 b2 c2 => ?_
    refine IEnds.setG (x := 6) (ESR.load (ESR.addN (ESR.var (by rw [b2 2 (by omega),b1 2 (by omega)]; exact f2))
      (ESR.const (n := 2) (by omega)) (hW _ (by omega))) (w := ((dk : ℕ) : ℤ)) (by omega) (by rw [c2,c1]; exact mdk) ldk)
      (by simp only [Expr.cost]; omega) fun σ3 a3 b3 c3 => ?_
    have l3 : σ3.loc 3 = e := by rw [b3 3 (by omega),b2 3 (by omega),b1 3 (by omega)]; exact f3
    refine IEnds.setG (x := 7) ((ESR.addN (ESR.var l3) (ESR.const (n := 4) (by omega)) (hW _ (by omega))).l2vsTo
      (z' := (kt : ℤ)) (by rw [hkt])) (by simp only [Expr.cost]; omega) fun σ4 a4 b4 c4 => ?_
    have l5 : σ4.loc 5 = m := by rw [b4 5 (by omega),b3 5 (by omega)]; exact a2
    refine IEnds.setG (x := 8) ((ESR.addN (ESR.var a4) (ESR.mulN (ESR.const (n := 8) (by omega)) (ESR.var l5)
      (hW _ (by omega))) (hW _ (by omega))).l2vsTo (z' := (ord : ℤ)) (by rw [hord])) (by simp only [Expr.cost]; omega)
      fun σ5 a5 b5 c5 => ?_
    refine IEnds.setG (x := 9) ((ESR.addN (ESR.var a5) (ESR.mulN (ESR.const (n := 2) (by omega))
      (ESR.var (by rw [b5 5 (by omega)]; exact l5)) (hW _ (by omega))) (hW _ (by omega))).l2vsTo (z' := (cnt : ℤ)) (by rw [hcnt]))
      (by simp only [Expr.cost]; omega) fun σ6 a6 b6 c6 => ?_
    refine IEnds.l2vsSetL (x := 11) (ESR.const (n := 0) (by omega)) (by simp only [Expr.cost]; omega)
      fun σ7 a7 b7 c7 => ?_
    refine ⟨by rw [c7,c6,c5,c4,c3,c2,c1],rfl,?_,?_,?_,?_,?_,?_,?_,by rw [a7]; rfl⟩
    · rw [b7 3 (by omega),b6 3 (by omega),b5 3 (by omega),b4 3 (by omega)]; exact l3
    · rw [b7 4 (by omega),b6 4 (by omega),b5 4 (by omega),b4 4 (by omega),b3 4 (by omega),b2 4 (by omega)]
      exact a1
    · rw [b7 5 (by omega),b6 5 (by omega),b5 5 (by omega)]; exact l5
    · rw [b7 6 (by omega),b6 6 (by omega),b5 6 (by omega),b4 6 (by omega)]; exact a3
    · rw [b7 7 (by omega),b6 7 (by omega),b5 7 (by omega)]; exact a4
    · rw [b7 8 (by omega),b6 8 (by omega)]; exact a5
    · rw [b7 9 (by omega)]; exact a6
  rintro σ0 r0 ⟨q0,hr0,q3,q4,q5,q6,q7,q8,q9,q11⟩
  subst r0
  -- the keys
  refine IEnds.l2vsSeq (T₁ := 300*m+6) (l2vsKeys_iends (σ := σ0) (r := live) (m := m) (dk := dk) (kt := kt)
    (fun i t => μ (dk+15*i+l2vsOff t)) q5 q6 q7 hsw h100 (by omega) (by omega) ?_) (fun σ1 r1 hk => ?_)
    (by unfold l2vsTime; omega)
  · intro i hi t ht
    rw [q0]; exact ⟨rfl,(hraw i hi (l2vsOff t) (l2vs_off_lt ht)).2.2⟩
  obtain ⟨k1,k2,k3,k4,k5,k6,k7⟩ := hk
  have hraw' : ∀ i < m, ∀ t < 8, 0 ≤ μ (dk+15*i+l2vsOff t) ∧ μ (dk+15*i+l2vsOff t) < K := fun i hi t ht =>
    ⟨(hraw i hi _ (l2vs_off_lt ht)).1,(hraw i hi _ (l2vs_off_lt ht)).2.1⟩
  have hmx0 : 0 ≤ σ1.loc 11 := by rw [← q11]; exact k7
  have hmxK : σ1.loc 11 ≤ (K : ℤ)-1 := k6 _ (by rw [q11]; omega) fun i hi t ht => by
    have := (hraw' i hi t ht).2; omega
  obtain ⟨mx,hmx⟩ : ∃ mx : ℕ, σ1.loc 11 = mx := ⟨(σ1.loc 11).toNat,(Int.toNat_of_nonneg hmx0).symm⟩
  have hmxK' : mx+1 ≤ K := by omega
  have hrawmx : ∀ i < m, ∀ t < 8, (μ (dk+15*i+l2vsOff t)).toNat ≤ mx := fun i hi t ht => by
    have := k5 i hi t ht; have := (hraw' i hi t ht).1; omega
  obtain ⟨nb,hnb⟩ : ∃ nb, nb = mx+1 := ⟨_,rfl⟩
  obtain ⟨mt,hmt⟩ : ∃ mt, mt = cnt+nb+1 := ⟨_,rfl⟩
  obtain ⟨sb,hsb⟩ : ∃ sb, sb = mt+nb := ⟨_,rfl⟩
  have hloc1 : ∀ y, y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 19 → σ1.loc y = σ0.loc y := k1
  have r3 : σ1.loc 3 = e := by rw [hloc1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q3
  have r4 : σ1.loc 4 = sh := by rw [hloc1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q4
  have r5 : σ1.loc 5 = m := by rw [hloc1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q5
  have r7 : σ1.loc 7 = kt := by rw [hloc1 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q7
  have r8 : σ1.loc 8 = ord := by rw [hloc1 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q8
  have r9 : σ1.loc 9 = cnt := by rw [hloc1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact q9
  clear q3 q4 q5 q6 q7 q8 q9 q11 hmx0 hmxK k7
  -- the middle
  refine IEnds.l2vsSeq (T₁ := 16) (Q₁ := fun σ r' => σ.mem = σ1.mem ∧ r' = r1 ∧ σ.loc 3 = e ∧ σ.loc 4 = sh ∧
      σ.loc 5 = m ∧ σ.loc 7 = kt ∧ σ.loc 8 = ord ∧ σ.loc 9 = cnt ∧ σ.loc 10 = nb ∧ σ.loc 16 = mt ∧
      σ.loc 17 = sb ∧ σ.loc 18 = 0) ?_ ?_ (by unfold l2vsTime; omega)
  · unfold l2vsMid
    refine IEnds.setG (x := 10) ((ESR.addN (ESR.var hmx) (ESR.const (n := 1) (by omega)) (hW _ (by omega))).l2vsTo
      (z' := (nb : ℤ)) (by rw [hnb])) (by simp only [Expr.cost]; omega) fun σ2 a1 b1 c1 => ?_
    refine IEnds.setG (x := 16) ((ESR.addN (ESR.addN (ESR.var (by rw [b1 9 (by omega)]; exact r9)) (ESR.var a1)
      (hW _ (by omega))) (ESR.const (n := 1) (by omega)) (hW _ (by omega))).l2vsTo (z' := (mt : ℤ)) (by rw [hmt]))
      (by simp only [Expr.cost]; omega) fun σ3 a2 b2 c2 => ?_
    refine IEnds.setG (x := 17) ((ESR.addN (ESR.var a2) (ESR.var (by rw [b2 10 (by omega)]; exact a1))
      (hW _ (by omega))).l2vsTo (z' := (sb : ℤ)) (by rw [hsb])) (by simp only [Expr.cost]; omega) fun σ4 a3 b3 c3 => ?_
    refine IEnds.l2vsSetL (x := 18) (ESR.const (n := 0) (by omega)) (by simp only [Expr.cost]; omega)
      fun σ5 a4 b4 c4 => ?_
    have hb : ∀ y, y ≠ 10 → y ≠ 16 → y ≠ 17 → y ≠ 18 → σ5.loc y = σ1.loc y := fun y y1 y2 y3 y4 => by
      rw [b4 y y4,b3 y y3,b2 y y2,b1 y y1]
    refine ⟨by rw [c4,c3,c2,c1],rfl,by rw [hb 3 (by omega) (by omega) (by omega) (by omega)]; exact r3,
      by rw [hb 4 (by omega) (by omega) (by omega) (by omega)]; exact r4,
      by rw [hb 5 (by omega) (by omega) (by omega) (by omega)]; exact r5,
      by rw [hb 7 (by omega) (by omega) (by omega) (by omega)]; exact r7,
      by rw [hb 8 (by omega) (by omega) (by omega) (by omega)]; exact r8,
      by rw [hb 9 (by omega) (by omega) (by omega) (by omega)]; exact r9,
      by rw [b4 10 (by omega),b3 10 (by omega),b2 10 (by omega)]; exact a1,
      by rw [b4 16 (by omega),b3 16 (by omega)]; exact a2,by rw [b4 17 (by omega)]; exact a3,
      by rw [a4]; rfl⟩
  rintro σ2 r2 ⟨m0,hr2,s3,s4,s5,s7,s8,s9,s10,s16,s17,s18⟩
  subst r2
  have hS : True → σ2.loc 3 = e ∧ σ2.loc 4 = sh ∧ σ2.loc 5 = m ∧ σ2.loc 7 = kt ∧ σ2.loc 8 = ord ∧
      σ2.loc 9 = cnt ∧ σ2.loc 10 = nb ∧ σ2.loc 16 = mt ∧ σ2.loc 17 = sb ∧ σ2.loc 18 = 0 :=
    fun _ => ⟨s3,s4,s5,s7,s8,s9,s10,s16,s17,s18⟩
  clear s3 s4 s5 s7 s8 s9 s10 s16 s17 s18 r3 r4 r5 r7 r8 r9 hmx
  -- the table
  refine IEnds.l2vsSeq (T₁ := 30*nb+6) (l2vsTab_iends (σ := σ2) (r := r1) (hS trivial).2.1 (hS trivial).2.2.2.2.2.2.1 (hS trivial).2.2.2.2.2.2.2.1 (hS trivial).2.2.2.2.2.2.2.2.2 hsw h100 (by omega))
    (fun σ3 r3' ht => ?_) (by unfold l2vsTime; omega)
  obtain ⟨t1,t2,t3,t4⟩ := ht
  -- digit 7
  refine IEnds.l2vsSeq (T₁ := 30*m+6) (l2vsFix_iends (σ := σ3) (r := r3') (m := m) (kt := kt) (mt := mt)
    (sh := sh) (nb := nb) (fun i => (μ (dk+15*i+11)).toNat)
    (by rw [t1 5 (by decide) (by decide)]; exact (hS trivial).2.2.1) (by rw [t1 7 (by decide) (by decide)]; exact (hS trivial).2.2.2.1)
    (by rw [t1 16 (by decide) (by decide)]; exact (hS trivial).2.2.2.2.2.2.2.1) hsw h100 (by omega) (by omega) ?_ t2)
    (fun σ4 r4 hfx => ?_) (by unfold l2vsTime; omega)
  · intro i hi
    have e7 := (k2 i hi 7 (by norm_num))
    have h7 : l2vsOff 7 = 11 := rfl
    rw [h7] at e7
    refine ⟨?_,t4 e7.2,?_⟩
    · rw [t3 _ (Or.inl (by omega)),m0,e7.1,Int.toNat_of_nonneg (hraw i hi 11 (by norm_num)).1]
    · have := hrawmx i hi 7 (by norm_num); rw [h7] at this; omega
  obtain ⟨x1,x2,x3,x4⟩ := hfx
  -- the digits in memory
  have hdig : ∀ i < m, ∀ t < 8, σ4.mem (kt+8*i+t) = (l2vsDig sh μ dk i t : ℤ) ∧
      ((kt+8*i+t : ℕ) : ℤ) ∈ r4 ∧ l2vsDig sh μ dk i t < nb := by
    intro i hi t ht
    refine ⟨?_,x4 (t4 (k2 i hi t ht).2),?_⟩
    · by_cases h7 : t < 7
      · rw [x3 _ (fun i' hi' => by omega),t3 _ (Or.inl (by omega)),m0,(k2 i hi t ht).1]
        simp only [l2vsDig,if_pos h7]
        exact (Int.toNat_of_nonneg (hraw' i hi t ht).1).symm
      · obtain rfl : t = 7 := by omega
        rw [x2 i hi]; simp [l2vsDig]
    · unfold l2vsDig
      split_ifs with h7
      · have := hrawmx i hi t ht; omega
      · have := hrawmx i hi 7 (by norm_num)
        have h711 : l2vsOff 7 = 11 := rfl
        rw [h711] at this
        have := Nat.mod_le (μ (dk+15*i+11)).toNat sh
        omega
  have u5 : σ4.loc 5 = m := by rw [x1 5 (by decide) (by decide),t1 5 (by decide) (by decide)]; exact (hS trivial).2.2.1
  have u7 : σ4.loc 7 = kt := by rw [x1 7 (by decide) (by decide),t1 7 (by decide) (by decide)]; exact (hS trivial).2.2.2.1
  have u8 : σ4.loc 8 = ord := by rw [x1 8 (by decide) (by decide),t1 8 (by decide) (by decide)]; exact (hS trivial).2.2.2.2.1
  have u9 : σ4.loc 9 = cnt := by rw [x1 9 (by decide) (by decide),t1 9 (by decide) (by decide)]; exact (hS trivial).2.2.2.2.2.1
  have u10 : σ4.loc 10 = nb := by rw [x1 10 (by decide) (by decide),t1 10 (by decide) (by decide)]; exact (hS trivial).2.2.2.2.2.2.1
  have u3 : σ4.loc 3 = e := by rw [x1 3 (by decide) (by decide),t1 3 (by decide) (by decide)]; exact (hS trivial).1
  have u17 : σ4.loc 17 = sb := by rw [x1 17 (by decide) (by decide),t1 17 (by decide) (by decide)]; exact (hS trivial).2.2.2.2.2.2.2.2.1
  have hmem4 : ∀ z < kt, σ4.mem z = μ z := fun z hz => by
    rw [x3 _ (fun i' hi' => by omega),t3 _ (Or.inl (by omega)),m0,k3 _ (Or.inl hz),q0]
  have hhi : ∀ z, sb+m+1 ≤ z → σ4.mem z = μ z := fun z hz => by
    rw [x3 z (fun i hi => by omega),t3 z (Or.inr (by omega)),m0,k3 z (Or.inr (by omega)),q0]
  exact l2vsTail_iends hR hC hCp hd hsw h100 hdk hraw hK hroom hkt hord hcnt hmt hsb (by omega) (by omega)
    (by omega) u3 u5 u7 u8 u9 u10 u17 hdig hmem4 hhi (k4.trans (t4.trans x4))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecSort` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, vec: the sort part `frontierL2WBV_sort`

`frontierL2WBV_sort_done : type_of% @frontierL2WBV_sort`.

The library `l2vsLib` (`l2vsBody`, an 8-pass word radix sort `l2bkRadixBody 8`, `countSortBody`,
`copyBody`) buckets the `m` distinct keys of the directory by their cell (`l2vsBody_imeets`):
it writes the 8 digits of every key (raw cell words, and `copy rank % sh` through a table of
`t % sh`), sorts them, and scans the sorted digit vectors for the bucket starts.

Bounds: every raw word is `< Kmax` (`l2vs_dir_bounds`), so `nb ≤ Kmax ≤ 40·bankWork` when `m > 0`,
and `m ≤ Σ #cols ≤ 2·Σ panelWork`. The scratch is `11m+2nb+6 ≤ 11·Kmax^13+2·Kmax+6`, polynomial
by `l2bk_kmax_poly`. Clock `1300m+500nb+2000 ≤ 20000·(bankWork+Σ panelWork+1)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem l2vs_scratch_poly (s0 k0 : ℕ) : ∃ s k : ℕ, ∀ pars : List ℕ,
    11*(polyBound s0 k0 pars)^13+2*polyBound s0 k0 pars+8 ≤ polyBound s k pars := by
  refine ⟨13*s0+5,13*k0,fun pars => ?_⟩
  have hQ : 0 < (pars.map (· + 1)).prod := List.prod_pos fun a ha => by
    simp only [List.mem_map] at ha
    obtain ⟨b,-,rfl⟩ := ha
    omega
  have hB1 : 1 ≤ polyBound s0 k0 pars := by
    unfold polyBound
    exact Nat.mul_pos (by positivity) (Nat.pow_pos hQ)
  have he : polyBound (13*s0+5) (13*k0) pars = 32*(polyBound s0 k0 pars)^13 := by
    unfold polyBound
    rw [mul_pow,← pow_mul,← pow_mul,pow_add]
    ring
  rw [he]
  have h1 : polyBound s0 k0 pars ≤ (polyBound s0 k0 pars)^13 := Nat.le_self_pow (by norm_num) _
  have h2 : 1 ≤ (polyBound s0 k0 pars)^13 := Nat.one_le_pow _ _ hB1
  omega

set_option maxHeartbeats 16000000 in
theorem frontierL2WBV_sort_done : type_of% @frontierL2WBV_sort := by
  intro ps
  obtain ⟨s0,k0,hKp⟩ := l2bk_kmax_poly ps.pairC
  obtain ⟨s1,k1,hpoly⟩ := l2vs_scratch_poly s0 k0
  refine ⟨{
    lib := l2vsLib
    entry := 0
    C := 20000
    depth := 2
    scratch := fun pars => 11*(polyBound s0 k0 pars)^13+2*polyBound s0 k0 pars+8
    scratch_poly := ⟨s1,k1,hpoly⟩
    word := fun _ => 0
    word_poly := ⟨0,0,fun _ => Nat.zero_le _⟩
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr e₀ d₁ f₁ e D hLaid hlr hOut hPlan hfe
    hDir hf₁ hdep hsp hsw hw
  obtain ⟨hb0,hR,hC,hCp⟩ := l2vsLib_get hInst
  obtain ⟨⟨hIn,-,hGood,-⟩,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,-,-,-,-,-,hL⟩ := hLaid
  dsimp only [L2BLayout] at hL
  obtain ⟨-,-,-,-,-,a6,a7,-,-,-,a11,-,-,-⟩ := hL
  obtain ⟨m,dk,rk,hSeg,hSp,hd1,hd2,hd3,hd4,hSpk,-,-,-,hWit,hUniq,-⟩ := hDir
  obtain ⟨tab,-,-,hrt,htf,-⟩ := hPlan
  set Kmax := l2bkKmax x hp plan with hKmax
  set B := polyBound s0 k0 (foldedScratchOracleTask.pars x) with hB
  have hKB : Kmax ≤ B := hKp x hp plan hGood
  obtain ⟨hb1,hb2,hb3,hb4⟩ := l2vs_dir_bounds hOut hWit hUniq
  have hK2 : 2 ≤ Kmax := l2bk_two_le_kmax
  -- the word size
  have h100 : (100 : ℤ) ≤ lim.word := by
    have h1' : (2 : ℤ)^132 ≤ (2*x.n : ℤ)^132 :=
      pow_le_pow_left₀ (by norm_num) (by have : (1 : ℤ) ≤ x.n := (by exact_mod_cast hn); omega) 132
    have h2' : (100 : ℤ) ≤ (2 : ℤ)^132 := by norm_num
    exact h2'.trans (h1'.trans hIn.word)
  -- the header word `sh`
  have hh4 : mem (hdr+4) = ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ) := by
    have := a6 4 (by simp [oracleLightLowWorkspaceHeader])
    simpa [oracleLightLowWorkspaceHeader] using this
  have lsh : ((hdr+4 : ℕ) : ℤ) ∈ live := by
    have := a7 4 (by omega) (by norm_num); push_cast; exact this
  have lh : ((gh.lay+1 : ℕ) : ℤ) ∈ live := by
    have := hLayL 1 (by omega) (by norm_num); push_cast; exact this
  have mm : mem (d₁+1) = m := by simpa using hSeg 1 (by simp)
  have mdk : mem (d₁+2) = dk := by simpa using hSeg 2 (by simp)
  have lm : ((d₁+1 : ℕ) : ℤ) ∈ live := by have := hSp 1 (by omega) (by norm_num); push_cast; exact this
  have ldk : ((d₁+2 : ℕ) : ℤ) ∈ live := by have := hSp 2 (by omega) (by norm_num); push_cast; exact this
  -- the word bound `K`
  obtain ⟨K,hKdef⟩ : ∃ K, K = if 0 < m then Kmax else 1 := ⟨_,rfl⟩
  have hK1 : 1 ≤ K := by rw [hKdef]; split_ifs <;> omega
  have hKle : K ≤ Kmax := by rw [hKdef]; split_ifs <;> omega
  have hraw : ∀ i < m, ∀ t < 12, 0 ≤ mem (dk+15*i+t) ∧ mem (dk+15*i+t) < K ∧
      ((dk+15*i+t : ℕ) : ℤ) ∈ live := by
    intro i hi t ht
    have hK' : K = Kmax := by rw [hKdef,if_pos (by omega)]
    obtain ⟨c1,c2⟩ := hb1 i hi t (by omega)
    refine ⟨c1,by rw [hK']; exact c2,?_⟩
    have := hSpk (15*i+t) (by omega) (by push_cast; omega)
    push_cast; rw [← add_assoc] at this; exact this
  have hm13 : m ≤ B^13 := hb3.trans (Nat.pow_le_pow_left hKB 13)
  have hroom : e+11*m+2*K+6 ≤ lim.space := by
    have : e+(11*B^13+2*B+8) ≤ lim.space := hsp
    omega
  have hbody := l2vsBody_imeets (r := r) (lay := gh.lay) (d₁ := d₁) (e := e) (hdr := hdr)
    (sh := plan.shiftsL.length*plan.shiftsR.length) (m := m) (dk := dk) (K := K) (live := live)
    hb0 hR hC hCp (by omega) hsw h100 h1 hh4 mm mdk lh lsh lm ldk (by omega) (by omega) (by omega)
    (by omega) hraw hK1 hroom
  have hsum := l2bk_sum_le D
  refine (hbody.mono ?_ ?_)
  · unfold l2vsTime
    by_cases hm0 : 0 < m
    · have hK' : K = Kmax := by rw [hKdef,if_pos hm0]
      have := hb4 hm0
      rw [hK']
      nlinarith
    · have hK' : K = 1 := by rw [hKdef,if_neg hm0]
      rw [hK']
      nlinarith
  · rintro ret μ' live' ⟨f,hret,hef,hfle,hlv,hfr,hsort⟩
    refine ⟨e,f,hret,hef,?_,hlv,hfr,fun m' dk' rk' hSeg' => ?_⟩
    · show f ≤ e+(11*B^13+2*B+8)
      omega
    · have e1 : (m' : ℤ) = m := by
        have := hSeg' 1 (by simp); simp at this; rw [← this,mm]
      have e2 : (dk' : ℤ) = dk := by
        have := hSeg' 2 (by simp); simp at this; rw [← this,mdk]
      have e1' : m' = m := by exact_mod_cast e1
      have e2' : dk' = dk := by exact_mod_cast e2
      rw [e1',e2']
      exact hsort

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBV_sort_done

end

/-! ### merged from `FrontierL2_Build_BankScatter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: the scatter part `L2WBScatter`

Body (frame `[r, bt, st]`):
```
v3 := M(r+2) ; v4 := M(r+1)                        -- len, tab
for v5 < v3:
  v6 := M(v4+8·v5+4) ; v7 := 1 ; for v8 < v6: v7 := v7·a      -- K = a^depth
  v9 := M(v1+v5) ; v10 := M(v2+1+2·v5) ; v11 := M(v2+2+2·v5) ; v12 := M(v4+8·v5+3)
  for v13 < v12: v14 := M(v10+v13) ; for v15 < v11: M(v9+v15·v7+v13) := M(v14+v15)
v0 := 0
```
The generic run (`l2wsBody_iends`) is stated over abstract geometry `L2WSGeo`; the instantiation
`frontierL2WBF_scatter_done` takes `a = l2wAction.cols`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The program -/

def l2wsCol : Stmt := Stmt.for 15 (v 11) (.store (v 9 +' v 15 *' v 7 +' v 13) (M (v 14 +' v 15)))

def l2wsCols : Stmt := Stmt.for 13 (v 12) (.set 14 (M (v 10 +' v 13)) ;; l2wsCol)

def l2wsRoundBody (a : ℕ) : Stmt :=
  .set 6 (M (v 4 +' k 8 *' v 5 +' k 4)) ;;
  .set 7 (k 1) ;;
  Stmt.for 8 (v 6) (.set 7 (v 7 *' k a)) ;;
  .set 9 (M (v 1 +' v 5)) ;;
  .set 10 (M (v 2 +' k 1 +' k 2 *' v 5)) ;;
  .set 11 (M (v 2 +' k 2 +' k 2 *' v 5)) ;;
  .set 12 (M (v 4 +' k 8 *' v 5 +' k 3)) ;;
  l2wsCols

def l2wsBody (a : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 2)) ;;
  .set 4 (M (v 0 +' k 1)) ;;
  Stmt.for 5 (v 3) (l2wsRoundBody a) ;;
  .set 0 (k 0)

/-! ## Panel invariant -/

/-- Panel `[p, p+S)` with column stride `K`: cells `(C, V)` done so far hold `mem (q V + C)`, the
rest hold `μ0`; outside the panel nothing changed. Done: `V < u`, or `V = u ∧ C < w`. -/
def L2WSPanelInv (mem μ0 : ℕ → ℤ) (p S K inn nc : ℕ) (q : ℕ → ℕ) (u w : ℕ) (μ : ℕ → ℤ) : Prop :=
  (∀ z, (z < p ∨ p+S ≤ z) → μ z = μ0 z) ∧
  ∀ C V, V < K → C*K+V < S → μ (p+(C*K+V)) =
    if C < inn ∧ V < nc ∧ (V < u ∨ (V = u ∧ C < w)) then mem (q V+C) else μ0 (p+(C*K+V))

theorem l2ws_divmod {K C V C' V' : ℕ} (hV : V < K) (hV' : V' < K) (h : C*K+V = C'*K+V') :
    C = C' ∧ V = V' := by
  have hK : 0 < K := by omega
  have h1 : ∀ C V, V < K → (C*K+V)/K = C := fun C V hV => by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hK,Nat.div_eq_of_lt hV,Nat.zero_add]
  have h2 : ∀ C V, V < K → (C*K+V)%K = V := fun C V hV => by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hV]
  exact ⟨by rw [← h1 C V hV,h,h1 C' V' hV'],by rw [← h2 C V hV,h,h2 C' V' hV']⟩

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2ws_natw {z : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word) (hz : z ≤ lim.space) :
    (z : ℤ) ≤ lim.word := by
  have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
  omega

set_option maxHeartbeats 8000000 in
/-- One column: `for v15 < inn: M(p+v15·K+u) := M(q u+v15)`. -/
theorem l2wsCol_iends {σ : State} {r0 : Set ℤ} {mem μ0 : ℕ → ℤ} {p S K inn nc u : ℕ}
    {q : ℕ → ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h7 : σ.loc 7 = K) (h9 : σ.loc 9 = p) (h11 : σ.loc 11 = inn) (h13 : σ.loc 13 = u)
    (h14 : σ.loc 14 = q u) (hu : u < nc) (hnc : nc ≤ K) (hS : inn*K ≤ S)
    (hpS : p+S ≤ lim.space)
    (hsrc : ∀ c < inn, p+S ≤ q u+c ∧ q u+c < lim.space ∧ ((q u+c : ℕ) : ℤ) ∈ r0 ∧
      μ0 (q u+c) = mem (q u+c))
    (hI : L2WSPanelInv mem μ0 p S K inn nc q u 0 σ.mem) :
    IEnds lim P d l2wsCol σ r0 (20*inn+6) fun σ' r' => (∀ y, y ≠ 15 → σ'.loc y = σ.loc y) ∧
      r0 ⊆ r' ∧ L2WSPanelInv mem μ0 p S K inn nc q (u+1) 0 σ'.mem := by
  have hK : 1 ≤ K := by omega
  have hinnS : inn ≤ S := le_trans (Nat.le_mul_of_pos_right inn hK) hS
  refine IEnds.for (fun w σ' r' => (∀ y, y ≠ 15 → σ'.loc y = σ.loc y) ∧ r0 ⊆ r' ∧
      L2WSPanelInv mem μ0 p S K inn nc q u w σ'.mem) inn 12
    ⟨fun y hy => by simp [Function.update_apply,hy],le_rfl,hI⟩ ?_ ?_ ?_
    (l2ws_natw hsw (by omega)) (by simp only [Expr.cost]; omega)
  · rintro w σ' r' hw h15 ⟨aloc,aL,aM1,aM2⟩
    have l7 : σ'.loc 7 = K := by rw [aloc 7 (by omega),h7]
    have l9 : σ'.loc 9 = p := by rw [aloc 9 (by omega),h9]
    have l13 : σ'.loc 13 = u := by rw [aloc 13 (by omega),h13]
    have l14 : σ'.loc 14 = q u := by rw [aloc 14 (by omega),h14]
    have hwK : w*K+u < S := by
      have : (w+1)*K ≤ inn*K := Nat.mul_le_mul_right K (by omega)
      rw [Nat.succ_mul] at this; omega
    obtain ⟨s1,s2,s3,s4⟩ := hsrc w hw
    have hval : σ'.mem (q u+w) = mem (q u+w) := by rw [aM1 _ (Or.inr s1)]; exact s4
    have hav : (v 9 +' v 15 *' v 7 +' v 13).val σ' = ((p+(w*K+u) : ℕ) : ℤ) := by
      simp only [Expr.val,Op.eval,l7,l9,l13,h15]; push_cast; ring
    have hev : (M (v 14 +' v 15)).val σ' = mem (q u+w) := by
      simp only [Expr.val,Op.eval,l14,h15]
      rw [show ((q u : ℤ)+(w : ℤ)).toNat = q u+w by omega]; exact hval
    refine IEnds.store ⟨⟨trivial,⟨trivial,trivial,?_⟩,?_⟩,trivial,?_⟩ ⟨⟨trivial,trivial,?_⟩,?_⟩ ?_
      ⟨⟨trivial,⟨trivial,trivial⟩⟩,trivial⟩ ⟨⟨trivial,trivial⟩,?_⟩ (by simp only [Expr.cost]; omega) ?_
    · simp only [Expr.val,Op.eval,l7,h15]
      have := l2ws_natw (z := w*K) hsw (by omega)
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast this
    · simp only [Expr.val,Op.eval,l7,l9,h15]
      have := l2ws_natw (z := p+w*K) hsw (by omega)
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast this
    · change |(v 9 +' v 15 *' v 7 +' v 13).val σ'| ≤ lim.word
      rw [hav,abs_of_nonneg (by positivity)]; exact l2ws_natw hsw (by omega)
    · simp only [Expr.val,Op.eval,l14,h15]
      have := l2ws_natw (z := q u+w) hsw (by omega)
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast this
    · simp only [Limits.Addr,Expr.val,Op.eval,l14,h15]
      constructor
      · positivity
      · exact_mod_cast s2
    · rw [hav]; constructor
      · positivity
      · exact_mod_cast (show p+(w*K+u) < lim.space by omega)
    · simp only [Expr.val,Op.eval,l14,h15]; exact aL (by exact_mod_cast s3)
    rw [hav,hev,Int.toNat_natCast]
    refine ⟨h15,fun y hy => ?_,aL.trans (Set.subset_insert _ _),fun z hz => ?_,fun C V hV hCS => ?_⟩
    · simp only [Function.update_apply,if_neg hy]; exact aloc y hy
    · dsimp only
      rw [Function.update_of_ne (by omega)]; exact aM1 z hz
    · dsimp only
      by_cases hCV : C = w ∧ V = u
      · obtain ⟨rfl,rfl⟩ := hCV
        rw [Function.update_self,if_pos ⟨hw,hu,Or.inr ⟨rfl,by omega⟩⟩]
      · have hne : p+(C*K+V) ≠ p+(w*K+u) := by
          intro h
          exact hCV (l2ws_divmod hV (by omega) (by omega))
        rw [Function.update_of_ne hne,aM2 C V hV hCS]
        split_ifs <;> first | rfl | omega
  · rintro σ' r' h15 ⟨aloc,aL,aM1,aM2⟩
    refine ⟨aloc,aL,aM1,fun C V hV hCS => ?_⟩
    rw [aM2 C V hV hCS]
    split_ifs <;> first | rfl | omega
  · rintro w σ' r' hw h15 ⟨aloc,-,-⟩
    exact ⟨trivial,by simp [Expr.val,aloc 11 (by omega),h11],trivial⟩

set_option maxHeartbeats 8000000 in
/-- All columns of one panel. -/
theorem l2wsCols_iends {σ : State} {r0 : Set ℤ} {mem μ0 : ℕ → ℤ} {p S K inn nc sp : ℕ}
    {q : ℕ → ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h7 : σ.loc 7 = K) (h9 : σ.loc 9 = p) (h10 : σ.loc 10 = sp) (h11 : σ.loc 11 = inn)
    (h12 : σ.loc 12 = nc) (hnc : nc ≤ K) (hK : 1 ≤ K) (hS : inn*K ≤ S) (hKS : K ≤ S)
    (hpS : p+S ≤ lim.space)
    (hsp : ∀ u < nc, sp+u < lim.space ∧ ((sp+u : ℕ) : ℤ) ∈ r0 ∧ μ0 (sp+u) = q u ∧ p+S ≤ sp+u)
    (hsrc : ∀ u < nc, ∀ c < inn, p+S ≤ q u+c ∧ q u+c < lim.space ∧ ((q u+c : ℕ) : ℤ) ∈ r0 ∧
      μ0 (q u+c) = mem (q u+c))
    (hI : L2WSPanelInv mem μ0 p S K inn nc q 0 0 σ.mem) :
    IEnds lim P d l2wsCols σ r0 (nc*(20*inn+19)+6) fun σ' r' =>
      (∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → σ'.loc y = σ.loc y) ∧ r0 ⊆ r' ∧
      L2WSPanelInv mem μ0 p S K inn nc q nc 0 σ'.mem := by
  refine IEnds.for (fun u σ' r' => (∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → σ'.loc y = σ.loc y) ∧
      r0 ⊆ r' ∧ L2WSPanelInv mem μ0 p S K inn nc q u 0 σ'.mem) nc (20*inn+11)
    ⟨fun y h1 _ _ => by simp [Function.update_apply,h1],le_rfl,hI⟩ ?_ ?_ ?_
    (l2ws_natw hsw (by omega)) (by simp only [Expr.cost]; ring_nf; omega)
  · rintro u σ' r' hu h13 ⟨aloc,aL,aM⟩
    obtain ⟨s1,s2,s3,s4⟩ := hsp u hu
    have l10 : σ'.loc 10 = sp := by rw [aloc 10 (by omega) (by omega) (by omega),h10]
    have hm : σ'.mem (sp+u) = q u := by rw [aM.1 _ (Or.inr s4)]; exact s3
    refine IEnds.setThen (q u : ℤ) ⟨⟨trivial,trivial,?_⟩,?_⟩ ?_ ⟨⟨trivial,trivial⟩,?_⟩
      (by simp only [Expr.cost]; omega) ?_
    · simp only [Expr.val,Op.eval,l10,h13]
      have := l2ws_natw (z := sp+u) hsw (by omega)
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast this
    · simp only [Limits.Addr,Expr.val,Op.eval,l10,h13]
      constructor
      · positivity
      · exact_mod_cast s1
    · simp only [Expr.val,Op.eval,l10,h13]
      rw [show ((sp : ℤ)+(u : ℤ)).toNat = sp+u by omega]; exact hm
    · simp only [Expr.val,Op.eval,l10,h13]; exact aL (by exact_mod_cast s2)
    refine (l2wsCol_iends (σ := { σ' with loc := Function.update σ'.loc 14 (q u : ℤ) }) (u := u)
      (nc := nc) (mem := mem) (μ0 := μ0) hsw ?_ ?_ ?_ ?_ ?_ hu hnc hS
      hpS (fun c hc => ?_) aM).mono (by simp only [Expr.cost]; omega) ?_
    · simp [Function.update_apply,aloc 7 (by omega) (by omega) (by omega),h7]
    · simp [Function.update_apply,aloc 9 (by omega) (by omega) (by omega),h9]
    · simp [Function.update_apply,aloc 11 (by omega) (by omega) (by omega),h11]
    · simp [Function.update_apply,h13]
    · simp [Function.update_apply]
    · obtain ⟨t1,t2,t3,t4⟩ := hsrc u hu c hc
      exact ⟨t1,t2,aL t3,t4⟩
    rintro σ'' r'' ⟨bloc,bL,bM⟩
    refine ⟨?_,fun y h1 h2 h3 => ?_,aL.trans bL,?_⟩
    · rw [bloc 13 (by omega)]; simp [Function.update_apply,h13]
    · simp only [Function.update_apply,if_neg h1]
      rw [bloc y h3]; simp [Function.update_apply,h2,aloc y h1 h2 h3]
    · exact bM
  · rintro σ' r' h13 ⟨aloc,aL,aM⟩
    exact ⟨aloc,aL,aM⟩
  · rintro u σ' r' hu h13 ⟨aloc,-,-⟩
    exact ⟨trivial,by simp [Expr.val,aloc 12 (by omega) (by omega) (by omega),h12],trivial⟩

end

/-! ## Abstract geometry and the outer loop -/

/-- The data the scatter reads, as functions of the job index. -/
structure L2WSGeo where
  len : ℕ
  tab : ℕ
  E : ℕ
  f : ℕ
  ptr : ℕ → ℕ
  S : ℕ → ℕ
  sp : ℕ → ℕ
  inn : ℕ → ℕ
  nc : ℕ → ℕ
  dep : ℕ → ℕ
  q : ℕ → ℕ → ℕ

/-- What job `j` provides in memory. -/
def L2WSGeo.JobOk (g : L2WSGeo) (a : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (bt st j : ℕ) : Prop :=
  mem (g.tab+8*j+3) = g.nc j ∧ mem (g.tab+8*j+4) = g.dep j ∧
  ((g.tab+8*j+3 : ℕ) : ℤ) ∈ live ∧ ((g.tab+8*j+4 : ℕ) : ℤ) ∈ live ∧
  mem (bt+j) = g.ptr j ∧ ((bt+j : ℕ) : ℤ) ∈ live ∧
  bt+g.len ≤ g.ptr j ∧ g.ptr j+g.S j ≤ g.E ∧
  g.inn j*a^g.dep j ≤ g.S j ∧ a^g.dep j ≤ g.S j ∧ g.nc j ≤ a^g.dep j ∧
  mem (st+1+2*j) = g.sp j ∧ mem (st+2+2*j) = g.inn j ∧
  ((st+1+2*j : ℕ) : ℤ) ∈ live ∧ ((st+2+2*j : ℕ) : ℤ) ∈ live ∧ st+2+2*j < g.f ∧
  g.E ≤ g.sp j ∧ g.sp j+g.nc j ≤ g.f ∧
  ∀ u < g.nc j, mem (g.sp j+u) = g.q j u ∧ ((g.sp j+u : ℕ) : ℤ) ∈ live ∧ g.E ≤ g.q j u ∧
    g.q j u+g.inn j ≤ g.f ∧ ∀ c < g.inn j, ((g.q j u+c : ℕ) : ℤ) ∈ live

def L2WSGeo.Ok (g : L2WSGeo) (a : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (r bt st : ℕ) : Prop :=
  mem (r+1) = g.tab ∧ mem (r+2) = g.len ∧ ((r+1 : ℕ) : ℤ) ∈ live ∧ ((r+2 : ℕ) : ℤ) ∈ live ∧
  r+3 ≤ bt ∧ g.tab+8*g.len ≤ bt ∧ bt+g.len ≤ g.E ∧ g.E ≤ st ∧ st < g.f ∧
  (∀ j < g.len, g.JobOk a mem live bt st j) ∧
  (∀ i j, i < j → j < g.len → g.ptr i+g.S i ≤ g.ptr j)

/-- The invariant of the outer loop before round `j`. -/
def L2WSInv (g : L2WSGeo) (a : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (r bt st j : ℕ) (σ : State)
    (live' : Set ℤ) : Prop :=
  σ.loc 0 = r ∧ σ.loc 1 = bt ∧ σ.loc 2 = st ∧ σ.loc 3 = g.len ∧ σ.loc 4 = g.tab ∧ live ⊆ live' ∧
  (∀ z, (∀ i < j, z < g.ptr i ∨ g.ptr i+g.S i ≤ z) → σ.mem z = mem z) ∧
  ∀ i < j, ∀ C V, V < a^g.dep i → C*a^g.dep i+V < g.S i →
    σ.mem (g.ptr i+(C*a^g.dep i+V)) =
      if C < g.inn i ∧ V < g.nc i then mem (g.q i V+C) else mem (g.ptr i+(C*a^g.dep i+V))

def l2wsR (g : L2WSGeo) (j : ℕ) : ℕ := 60+12*g.dep j+g.nc j*(20*g.inn j+19)

def l2wsTime (g : L2WSGeo) : ℕ := (∑ j ∈ Finset.range g.len, (l2wsR g j+8))+20

theorem l2ws_load {σ : State} {e : Expr} {z : ℕ} {w : ℤ} (he : e.val σ = (z : ℤ))
    (hm : σ.mem z = w) : (M e).val σ = w := by
  simp only [Expr.val,he,Int.toNat_natCast]; exact hm

theorem l2ws_loadReads {σ : State} {r : Set ℤ} {e : Expr} {z : ℕ}
    (hr : OracleNativeExpressionReads σ r e) (he : e.val σ = (z : ℤ)) (hz : ((z : ℕ) : ℤ) ∈ r) :
    OracleNativeExpressionReads σ r (M e) := ⟨hr,by rw [he]; exact hz⟩

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2ws_loadSafe {σ : State} {e : Expr} {z : ℕ} (hs : e.Safe lim σ) (he : e.val σ = (z : ℤ))
    (hz : z < lim.space) : (M e).Safe lim σ :=
  ⟨hs,by rw [he]; exact ⟨by positivity,by exact_mod_cast hz⟩⟩

set_option maxHeartbeats 16000000 in
/-- One round of the outer loop. -/
theorem l2wsRound {a : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {r bt st : ℕ} (g : L2WSGeo)
    (hOk : g.Ok a mem live r bt st) (ha : 2 ≤ a) (hsw : (lim.space : ℤ) ≤ lim.word)
    (haw : (a : ℤ) ≤ lim.word) (h8 : (8 : ℤ) ≤ lim.word) (hf : g.f ≤ lim.space)
    (j : ℕ) (σ : State) (live' : Set ℤ) (hj : j < g.len) (h5 : σ.loc 5 = j)
    (hI : L2WSInv g a mem live r bt st j σ live') :
    IEnds lim P d (l2wsRoundBody a) σ live' (l2wsR g j) fun σ' r' =>
      σ'.loc 5 = j ∧ L2WSInv g a mem live r bt st (j+1)
        { σ' with loc := Function.update σ'.loc 5 ((j : ℤ)+1) } r' := by
  obtain ⟨i0,i1,i2,i3,i4,iL,iM,iP⟩ := hI
  obtain ⟨-,-,-,-,hrb,htb,hbE,hEs,hsf,hJob,hDis⟩ := hOk
  obtain ⟨n3,n4,l3,l4,mb,lb,pb,pe,hiS,haS,hnc,ms1,ms2,ls1,ls2,hs2f,hspE,hspf,hsrc⟩ := hJob j hj
  have hkeep : ∀ z, (z < bt+g.len ∨ g.E ≤ z) → σ.mem z = mem z := fun z hz => iM z fun i hi => by
    obtain ⟨-,-,-,-,-,-,pb',pe',-⟩ := hJob i (by omega)
    omega
  have hdK : g.dep j < a^g.dep j := Nat.lt_pow_self (by omega)
  unfold l2wsRoundBody l2wsR
  -- v6 := depth
  have e6 : (v 4 +' k 8 *' v 5 +' k 4).val σ = ((g.tab+8*j+4 : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,i4,h5]
  refine IEnds.setThen (g.dep j : ℤ) (l2ws_loadSafe (by lp_side [i4,h5]) e6 (by omega))
    (l2ws_load e6 (by rw [hkeep _ (Or.inl (by omega))]; exact n4))
    (l2ws_loadReads (by simp [OracleNativeExpressionReads]) e6 (iL l4))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.setThen 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) trivial
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.seq (12*g.dep j+6) (l2wbPow_iends (c := a) (t := g.dep j) (by omega) (by simp)
    (by simp) (l2ws_natw hsw (by omega)) (l2ws_natw hsw (by omega))) ?_
    (by simp only [Expr.cost]; omega)
  rintro σ₂ r₂ ⟨a7,aloc,amem,rfl⟩
  simp only [Function.update_apply] at aloc
  have l0 : σ₂.loc 0 = r := by rw [aloc 0 (by omega) (by omega)]; simpa using i0
  have l1 : σ₂.loc 1 = bt := by rw [aloc 1 (by omega) (by omega)]; simpa using i1
  have l2 : σ₂.loc 2 = st := by rw [aloc 2 (by omega) (by omega)]; simpa using i2
  have l3' : σ₂.loc 3 = g.len := by rw [aloc 3 (by omega) (by omega)]; simpa using i3
  have l4' : σ₂.loc 4 = g.tab := by rw [aloc 4 (by omega) (by omega)]; simpa using i4
  have l5 : σ₂.loc 5 = j := by rw [aloc 5 (by omega) (by omega)]; simpa using h5
  have hm2 : ∀ z, (z < bt+g.len ∨ g.E ≤ z) → σ₂.mem z = mem z := fun z hz => by
    rw [amem]; exact hkeep z hz
  -- v9 := ptr
  have e9 : (v 1 +' v 5).val σ₂ = ((bt+j : ℕ) : ℤ) := by simp [Expr.val,Op.eval,l1,l5]
  refine IEnds.setThen (g.ptr j : ℤ) (l2ws_loadSafe (by lp_side [l1,l5]) e9 (by omega))
    (l2ws_load e9 (by rw [hm2 _ (Or.inl (by omega))]; exact mb))
    (l2ws_loadReads (by simp [OracleNativeExpressionReads]) e9 (iL lb))
    (by simp only [Expr.cost]; omega) ?_
  -- v10 := sp
  have e10 : (v 2 +' k 1 +' k 2 *' v 5).val { σ₂ with loc := Function.update σ₂.loc 9 (g.ptr j : ℤ) } =
      ((st+1+2*j : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,Function.update_apply,l2,l5]
  refine IEnds.setThen (g.sp j : ℤ)
    (l2ws_loadSafe (by lp_side [l2,l5]) e10 (by omega))
    (l2ws_load e10 (by rw [hm2 _ (Or.inr (by omega))]; exact ms1))
    (l2ws_loadReads (by simp [OracleNativeExpressionReads]) e10 (iL ls1))
    (by simp only [Expr.cost]; omega) ?_
  -- v11 := inner
  have e11 : (v 2 +' k 2 +' k 2 *' v 5).val { { σ₂ with loc := Function.update σ₂.loc 9 (g.ptr j : ℤ) }
      with loc := Function.update (Function.update σ₂.loc 9 (g.ptr j : ℤ)) 10 (g.sp j : ℤ) } =
      ((st+2+2*j : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,Function.update_apply,l2,l5]
  refine IEnds.setThen (g.inn j : ℤ)
    (l2ws_loadSafe (by lp_side [l2,l5]) e11 (by omega))
    (l2ws_load e11 (by rw [hm2 _ (Or.inr (by omega))]; exact ms2))
    (l2ws_loadReads (by simp [OracleNativeExpressionReads]) e11 (iL ls2))
    (by simp only [Expr.cost]; omega) ?_
  -- v12 := #cols
  have e12 : (v 4 +' k 8 *' v 5 +' k 3).val { { { σ₂ with loc := Function.update σ₂.loc 9 (g.ptr j : ℤ) }
      with loc := Function.update (Function.update σ₂.loc 9 (g.ptr j : ℤ)) 10 (g.sp j : ℤ) } with
      loc := Function.update (Function.update (Function.update σ₂.loc 9 (g.ptr j : ℤ)) 10 (g.sp j : ℤ))
        11 (g.inn j : ℤ) } = ((g.tab+8*j+3 : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,Function.update_apply,l4',l5]
  refine IEnds.setThen (g.nc j : ℤ)
    (l2ws_loadSafe (by lp_side [l4',l5]) e12 (by omega))
    (l2ws_load e12 (by rw [hm2 _ (Or.inl (by omega))]; exact n3))
    (l2ws_loadReads (by simp [OracleNativeExpressionReads]) e12 (iL l3))
    (by simp only [Expr.cost]; omega) ?_
  -- the panel
  refine (l2wsCols_iends (mem := mem) (μ0 := σ.mem) (p := g.ptr j) (S := g.S j) (K := a^g.dep j)
    (inn := g.inn j) (nc := g.nc j) (sp := g.sp j) (q := g.q j) hsw ?_ ?_ ?_ ?_ ?_ hnc (by omega)
    hiS haS (by omega) (fun u hu => ?_) (fun u hu c hc => ?_) ?_).mono
    (by simp only [Expr.cost]; omega) ?_
  · simp [Function.update_apply,a7]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · obtain ⟨t1,t2,t3,t4,-⟩ := hsrc u hu
    refine ⟨by omega,iL t2,?_,by omega⟩
    rw [hkeep _ (Or.inr (by omega))]; exact t1
  · obtain ⟨t1,t2,t3,t4,t5⟩ := hsrc u hu
    exact ⟨by omega,by omega,iL (t5 c hc),hkeep _ (Or.inr (by omega))⟩
  · refine ⟨fun z _ => by simp [amem],fun C V _ _ => ?_⟩
    rw [if_neg (by omega)]; simp [amem]
  rintro σ₃ r₃ ⟨bloc,bL,bM⟩
  refine ⟨?_,?_,?_,?_,?_,?_,iL.trans bL,fun z hz => ?_,fun i hi C V hV hCS => ?_⟩
  · rw [bloc 5 (by omega) (by omega) (by omega)]; simp [Function.update_apply,l5]
  · simp [Function.update_apply,bloc 0 (by omega) (by omega) (by omega),l0]
  · simp [Function.update_apply,bloc 1 (by omega) (by omega) (by omega),l1]
  · simp [Function.update_apply,bloc 2 (by omega) (by omega) (by omega),l2]
  · simp [Function.update_apply,bloc 3 (by omega) (by omega) (by omega),l3']
  · simp [Function.update_apply,bloc 4 (by omega) (by omega) (by omega),l4']
  · show σ₃.mem z = mem z
    rw [bM.1 z (hz j (by omega))]
    exact iM z fun i hi => hz i (by omega)
  · show σ₃.mem _ = _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
    · have hd := hDis i j hlt hj
      rw [bM.1 _ (Or.inl (by omega))]
      exact iP i hlt C V hV hCS
    · rw [bM.2 C V hV hCS,iM _ fun i' hi' => Or.inr (by have := hDis i' i hi' hj; omega)]
      split_ifs <;> first | rfl | omega

set_option maxHeartbeats 16000000 in
/-- The run of the scatter body from `[r, bt, st]`. -/
theorem l2wsBody_iends {a : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {r bt st : ℕ} (g : L2WSGeo)
    (hOk : g.Ok a mem live r bt st) (ha : 2 ≤ a) (hsw : (lim.space : ℤ) ≤ lim.word)
    (haw : (a : ℤ) ≤ lim.word) (h8 : (8 : ℤ) ≤ lim.word) (hf : g.f ≤ lim.space) :
    IEnds lim P d (l2wsBody a) ⟨frame [(r : ℤ),(bt : ℤ),(st : ℤ)], mem⟩ live (l2wsTime g)
      fun σ' live' => live ⊆ live' ∧ (∀ z, (z < bt+g.len ∨ g.E ≤ z) → σ'.mem z = mem z) ∧
        ∀ i < g.len, ∀ C V, V < a^g.dep i → C*a^g.dep i+V < g.S i →
          σ'.mem (g.ptr i+(C*a^g.dep i+V)) =
            if C < g.inn i ∧ V < g.nc i then mem (g.q i V+C) else mem (g.ptr i+(C*a^g.dep i+V)) := by
  obtain ⟨hm1,hm2,hl1,hl2,hrb,htb,hbE,hEs,hsf,hJob,hDis⟩ := id hOk
  have e1 : (v 0 +' k 1).val ⟨frame [(r : ℤ),(bt : ℤ),(st : ℤ)], mem⟩ = ((r+1 : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,frame]
  have e2 : (v 0 +' k 2).val ⟨frame [(r : ℤ),(bt : ℤ),(st : ℤ)], mem⟩ = ((r+2 : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,frame]
  unfold l2wsBody l2wsTime
  refine IEnds.setThen (g.len : ℤ) (l2ws_loadSafe (by lp_side []) e2 (by omega)) (l2ws_load e2 hm2)
    (l2ws_loadReads (by simp [OracleNativeExpressionReads]) e2 hl2) (by simp only [Expr.cost]; omega) ?_
  have e1' : (v 0 +' k 1).val { (⟨frame [(r : ℤ),(bt : ℤ),(st : ℤ)], mem⟩ : State) with
      loc := Function.update (frame [(r : ℤ),(bt : ℤ),(st : ℤ)]) 3 (g.len : ℤ) } = ((r+1 : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,frame,Function.update_apply]
  refine IEnds.setThen (g.tab : ℤ) (l2ws_loadSafe (by lp_side []) e1' (by omega)) (l2ws_load e1' hm1)
    (l2ws_loadReads (by simp [OracleNativeExpressionReads]) e1' hl1) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.seq (Q₁ := L2WSInv g a mem live r bt st g.len)
    ((∑ j ∈ Finset.range g.len, (l2wsR g j+8))+6) ?_ ?_ (by simp only [Expr.cost]; omega)
  · refine IEnds.forVar (L2WSInv g a mem live r bt st) g.len (fun j => l2wsR g j) ?_
      (fun j σ r' hj h5 hI => l2wsRound g hOk ha hsw haw h8 hf j σ r' hj h5 hI)
      (fun σ r h h' => h') ?_ (l2ws_natw hsw (by omega)) ?_
    · refine ⟨by simp [frame],by simp [frame],by simp [frame],by simp [frame],by simp [frame],le_rfl,
        fun z _ => rfl,fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · rintro j σ r' hj h5 ⟨i0,i1,i2,i3,-⟩
      exact ⟨trivial,i3,trivial⟩
    · have e : ∑ j ∈ Finset.range g.len, ((v 3).cost+l2wsR g j+7) =
          ∑ j ∈ Finset.range g.len, (l2wsR g j+8) :=
        Finset.sum_congr rfl fun j _ => by simp only [Expr.cost]; ring
      rw [e]; simp only [Expr.cost]; omega
  · rintro σ r' ⟨i0,i1,i2,i3,i4,iL,iM,iP⟩
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp only [Expr.cost]; omega)
      ⟨iL,fun z hz => iM z fun i hi => ?_,fun i hi => iP i hi⟩
    obtain ⟨-,-,-,-,-,-,pb,pe,-⟩ := hJob i hi
    omega

end

end

noncomputable section

/-! ## Instantiation -/

/-- The geometry read from the plan at `tab`, the panels at `bt` and the sources at `st`. -/
def l2wsGeoOf {M k : ℕ} (D : List (L2WJob M k)) (mem : ℕ → ℤ) (tab bt st f : ℕ) : L2WSGeo where
  len := D.length
  tab := tab
  E := l2wbEnd D bt
  f := f
  ptr := fun j => l2wbPtr D bt j
  S := fun j => (l2wAction.inner*l2wAction.cols)^(mem (tab+8*j+4)).toNat
  sp := fun j => (mem (st+1+2*j)).toNat
  inn := fun j => (mem (st+2+2*j)).toNat
  nc := fun j => (mem (tab+8*j+3)).toNat
  dep := fun j => (mem (tab+8*j+4)).toNat
  q := fun j u => (mem ((mem (st+1+2*j)).toNat+u)).toNat

theorem l2ws_ptr_le {M k : ℕ} (D : List (L2WJob M k)) (bt : ℕ) {i j : ℕ} (hij : i < j)
    (hj : j < D.length) : l2wbPtr D bt i+l2wbSize (D[i]'(by omega)) ≤ l2wbPtr D bt j := by
  unfold l2wbPtr
  have h : ((D.take (i+1)).map l2wbSize).sum ≤ ((D.take j).map l2wbSize).sum := by
    have e := List.take_append_drop (i+1) (D.take j)
    rw [List.take_take,min_eq_left (by omega)] at e
    conv_rhs => rw [← e]
    rw [List.map_append,List.sum_append]
    omega
  rw [List.take_add_one,List.map_append,List.sum_append,List.getElem?_eq_getElem (by omega)] at h
  simp only [Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
  omega

theorem l2ws_sum_le {M k : ℕ} (D : List (L2WJob M k)) (F : ℕ → ℕ) (c : ℕ)
    (h : ∀ j (hj : j < D.length), F j ≤ c*l2wPanelWork D[j]) :
    ∑ j ∈ Finset.range D.length, F j ≤ c*(D.map l2wPanelWork).sum := by
  induction D generalizing F with
  | nil => simp
  | cons J D ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    have h1 := ih (fun j => F (j+1)) fun j hj => by
      have := h (j+1) (by simp; omega); simpa using this
    have h0 := h 0 (by simp)
    simp only [List.map_cons,List.sum_cons,List.getElem_cons_zero] at h0 ⊢
    rw [Nat.mul_add]; omega

theorem l2ws_round_le {A a dep nc inn : ℕ} (hA : 2 ≤ A) (ha : 2 ≤ a) (hnc : nc ≤ a^dep)
    (hinn : inn ≤ A^dep) : 60+12*dep+nc*(20*inn+19)+8 ≤ 119*(A*a)^dep := by
  have h1 : dep < a^dep := Nat.lt_pow_self (by omega)
  have h2 : 1 ≤ A^dep := Nat.one_le_pow _ _ (by omega)
  have h3 : nc*inn ≤ a^dep*A^dep := Nat.mul_le_mul hnc hinn
  have h4 : a^dep ≤ a^dep*A^dep := Nat.le_mul_of_pos_right _ h2
  rw [mul_pow]
  have e : nc*(20*inn+19) = 20*(nc*inn)+19*nc := by ring
  have e2 : A^dep*a^dep = a^dep*A^dep := by ring
  rw [e,e2]; omega

theorem l2ws_A_ge : 2 ≤ l2wAction.inner ∧ 2 ≤ l2wAction.cols := by
  obtain ⟨t,ht,-,hi,hc,-⟩ := l2wAction_spec
  rw [hi,hc]
  exact ⟨le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2^10) ht),
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2^110) ht)⟩

/-- The library. -/
def l2wbsLib (_base : ℕ) : Program := [l2wsBody l2wAction.cols]

set_option maxHeartbeats 16000000 in
theorem frontierL2WBF_scatter_done : Nonempty L2WBScatter := by
  refine ⟨⟨l2wbsLib,0,120,0,l2wAction.cols+8,?_⟩⟩
  intro base P hInst lim d x _ hp hn source plan mem live lay B r fr bt st f D hOut hPlan hfb hTab
    hZero hSrc hEs hsf hdep hfsp hsw hw
  have hb0 : P[base+0]? = some (l2wsBody l2wAction.cols) := by
    rw [hInst 0 (by simp [l2wbsLib])]; simp [l2wbsLib]
  obtain ⟨hA2,ha2⟩ := l2ws_A_ge
  have hw' : ((l2wAction.cols+8 : ℕ) : ℤ) ≤ lim.word := hw
  push_cast at hw'
  have haw : (l2wAction.cols : ℤ) ≤ lim.word := by omega
  have h8 : (8 : ℤ) ≤ lim.word := by omega
  obtain ⟨tab,hSeg,hSpR,hrt,htf,hSpT,hJ⟩ := id hPlan
  have hrow : ∀ j (hj : j < D.length), mem (tab+8*j+3) = (D[j].cols.length : ℤ) ∧
      mem (tab+8*j+4) = (D[j].depth : ℤ) ∧ ((tab+8*j+3 : ℕ) : ℤ) ∈ live ∧
      ((tab+8*j+4 : ℕ) : ℤ) ∈ live := by
    intro j hj
    obtain ⟨rp,cp,gp,hS,-⟩ := hJ ⟨j,hj⟩
    refine ⟨?_,?_,?_,?_⟩
    · have := hS 3 (by simp); simpa [Nat.add_assoc] using this
    · have := hS 4 (by simp); simpa [Nat.add_assoc] using this
    · have := hSpT (8*j+3) (by omega) (by push_cast; omega)
      push_cast; simpa [add_assoc] using this
    · have := hSpT (8*j+4) (by omega) (by push_cast; omega)
      push_cast; simpa [add_assoc] using this
  have hdj : ∀ j (hj : j < D.length), (mem (tab+8*j+4)).toNat = D[j].depth := fun j hj => by
    rw [(hrow j hj).2.1]; simp
  have hcj : ∀ j (hj : j < D.length), (mem (tab+8*j+3)).toNat = D[j].cols.length := fun j hj => by
    rw [(hrow j hj).1]; simp
  -- facts of a good plan
  have hGood : ∀ (inst : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
      L2WPlanGood x hp hn source plan hW D → ∀ j (hj : j < D.length),
      (l2wsGeoOf D mem tab bt st f).JobOk l2wAction.cols mem live bt st j ∧
      (mem (st+2+2*j)).toNat = l2wInner x hp hW D[j].grp ∧
      l2wInner x hp hW D[j].grp ≤ l2wAction.inner^D[j].depth ∧
      D[j].cols.length ≤ l2wAction.cols^D[j].depth ∧
      ∀ u < D[j].cols.length, ∀ c < l2wInner x hp hW D[j].grp,
        mem ((l2wsGeoOf D mem tab bt st f).q j u+c) = l2wBEntry x hp hn source plan hW D[j] c u := by
    intro inst hW G j hj
    obtain ⟨hspan,-,hstf,hJs⟩ := hSrc inst hW G
    obtain ⟨sp,hsp1,hinn,hesp,hspf,hspl,hv⟩ := hJs ⟨j,hj⟩
    have hsp1' : mem (st+1+2*j) = (sp : ℤ) := hsp1
    have hinn' : mem (st+2+2*j) = (l2wInner x hp hW D[j].grp : ℤ) := hinn
    have hesp' : l2wbEnd D bt ≤ sp := hesp
    have hspf' : sp+D[j].cols.length ≤ f := hspf
    have hspl' : oracleLightDenseSpan live sp D[j].cols.length := hspl
    have hv' : ∀ u (hu : u < D[j].cols.length), ∃ q : ℕ, mem (sp+u) = q ∧ l2wbEnd D bt ≤ q ∧
        q+l2wInner x hp hW D[j].grp ≤ f ∧ oracleLightDenseSpan live q (l2wInner x hp hW D[j].grp) ∧
        ∀ c < l2wInner x hp hW D[j].grp, mem (q+c) = l2wBEntry x hp hn source plan hW D[j] c u :=
      fun u hu => hv ⟨u,hu⟩
    obtain ⟨hd,-,-,-,hcl⟩ := G.2.2.1 ⟨j,hj⟩
    have hd' : D[j].depth = l2wDepth x hp hW D[j].grp := hd
    have hcl' : D[j].cols.length ≤ l2wAction.cols^D[j].depth := hcl
    have hspj : (mem (st+1+2*j)).toNat = sp := by rw [hsp1']; simp
    have hinnj : (mem (st+2+2*j)).toNat = l2wInner x hp hW D[j].grp := by rw [hinn']; simp
    have hinnA : l2wInner x hp hW D[j].grp ≤ l2wAction.inner^D[j].depth := by
      rw [hd']; unfold l2wDepth
      exact (Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hq : ∀ u (hu : u < D[j].cols.length), (l2wsGeoOf D mem tab bt st f).q j u =
        (mem (sp+u)).toNat := fun u hu => by
      show (mem ((mem (st+1+2*j)).toNat+u)).toNat = _; rw [hspj]
    refine ⟨?_,hinnj,hinnA,hcl',fun u hu c hc => ?_⟩
    · have hpa := l2wbPtr_add_le D bt ⟨j,hj⟩
      have hpg := l2wbPtr_ge D bt j
      have hsz : l2wbSize D[j] = (l2wAction.inner*l2wAction.cols)^D[j].depth := rfl
      have hpa' : l2wbPtr D bt j+l2wbSize D[j] ≤ l2wbEnd D bt := hpa
      simp only [L2WSGeo.JobOk,l2wsGeoOf]
      rw [hdj j hj,hcj j hj,hspj,hinnj]
      have hApos : 1 ≤ l2wAction.inner^D[j].depth := Nat.one_le_pow _ _ (by omega)
      have hmulp : (l2wAction.inner*l2wAction.cols)^D[j].depth =
          l2wAction.inner^D[j].depth*l2wAction.cols^D[j].depth := mul_pow _ _ _
      refine ⟨(hrow j hj).1,(hrow j hj).2.1,(hrow j hj).2.2.1,(hrow j hj).2.2.2,
        (hTab.2 ⟨j,hj⟩).1,?_,hpg,by omega,?_,?_,hcl',hsp1',hinn',?_,?_,by omega,hesp',hspf',
        fun u hu => ?_⟩
      · have := hTab.1 j (by omega) (by exact_mod_cast hj); push_cast; exact this
      · rw [hmulp]; exact Nat.mul_le_mul_right _ hinnA
      · rw [hmulp]; exact Nat.le_mul_of_pos_left _ hApos
      · have := hspan (2*j) (by omega) (by push_cast; omega)
        push_cast; rw [show (st : ℤ)+1+2*(j : ℤ) = (st : ℤ)+1+2*(j : ℤ) from rfl]
        simpa [add_assoc] using this
      · have := hspan (2*j+1) (by omega) (by push_cast; omega)
        convert this using 1; push_cast; ring
      · obtain ⟨q,hq1,hq2,hq3,hq4,-⟩ := hv' u hu
        have hqn : (mem (sp+u)).toNat = q := by rw [hq1]; simp
        rw [hqn]
        refine ⟨hq1,?_,hq2,hq3,fun c hc => ?_⟩
        · have := hspl' u (by omega) (by exact_mod_cast hu); push_cast; exact this
        · have := hq4 c (by omega) (by exact_mod_cast hc); push_cast; exact this
    · obtain ⟨q,hq1,-,-,-,hq5⟩ := hv' u hu
      rw [hq u hu,hq1]; simp only [Int.toNat_natCast]
      exact hq5 c hc
  have hOk : (l2wsGeoOf D mem tab bt st f).Ok l2wAction.cols mem live r bt st := by
    have hm1 : mem (r+1) = (tab : ℤ) := by simpa using hSeg 1 (by simp)
    have hm2 : mem (r+2) = (D.length : ℤ) := by simpa using hSeg 2 (by simp)
    have hl1 : ((r+1 : ℕ) : ℤ) ∈ live := by
      have := hSpR 1 (by norm_num) (by norm_num); push_cast; exact this
    have hl2 : ((r+2 : ℕ) : ℤ) ∈ live := by
      have := hSpR 2 (by norm_num) (by norm_num); push_cast; exact this
    refine ⟨hm1,hm2,hl1,hl2,by omega,by show tab+8*D.length ≤ bt; omega,
      by show bt+D.length ≤ l2wbEnd D bt; unfold l2wbEnd; omega,hEs,hsf,fun j hj => ?_,
      fun i j hij hj => ?_⟩
    · rcases hOut with ⟨-,rfl⟩|⟨inst,hW,G⟩
      · exact absurd hj (by simp [l2wsGeoOf])
      · exact (hGood inst hW G j hj).1
    · have hj' : j < D.length := hj
      show l2wbPtr D bt i+(l2wAction.inner*l2wAction.cols)^(mem (tab+8*i+4)).toNat ≤ l2wbPtr D bt j
      rw [hdj i (by omega)]
      exact l2ws_ptr_le D bt hij hj'
  have hT : l2wsTime (l2wsGeoOf D mem tab bt st f) ≤ 120*((D.map l2wPanelWork).sum+1) := by
    unfold l2wsTime
    rcases hOut with ⟨-,rfl⟩|⟨inst,hW,G⟩
    · simp [l2wsGeoOf]
    · have hS := l2ws_sum_le D (fun j => l2wsR (l2wsGeoOf D mem tab bt st f) j+8) 119 fun j hj => by
        obtain ⟨-,hinnj,hinnA,hcl,-⟩ := hGood inst hW G j hj
        show 60+12*(mem (tab+8*j+4)).toNat+(mem (tab+8*j+3)).toNat*(20*(mem (st+2+2*j)).toNat+19)+8
          ≤ _
        rw [hdj j hj,hcj j hj,hinnj]
        have := l2ws_round_le hA2 ha2 hcl hinnA
        have hP : (l2wAction.inner*l2wAction.cols)^D[j].depth ≤ l2wPanelWork D[j] := by
          unfold l2wPanelWork; omega
        have : 119*(l2wAction.inner*l2wAction.cols)^D[j].depth ≤ 119*l2wPanelWork D[j] :=
          Nat.mul_le_mul_left _ hP
        omega
      have hlen : (l2wsGeoOf D mem tab bt st f).len = D.length := rfl
      rw [hlen]
      omega
  have key := l2wsBody_iends (P := P) (d := d) (l2wsGeoOf D mem tab bt st f) hOk ha2 hsw haw h8 hfsp
  refine IMeets.of_body hb0 (key.mono hT ?_)
  rintro σ' live' ⟨hL,hK,hF⟩
  refine ⟨hL,fun z hz => hK z hz,?_⟩
  intro inst' hW' G' j c v
  have hj := j.isLt
  obtain ⟨-,hinnj,-,-,hval⟩ := hGood inst' hW' G' j.val hj
  have hF' := hF j.val hj
  simp only [l2wsGeoOf] at hF'
  rw [hdj j.val hj] at hF'
  have hV : (finFunctionFinEquiv v).val < l2wAction.cols^D[j.val].depth := (finFunctionFinEquiv v).isLt
  have hidx : h2QDenseIndex c v =
      (finFunctionFinEquiv c).val*l2wAction.cols^D[j.val].depth+(finFunctionFinEquiv v).val := rfl
  have hlt : h2QDenseIndex c v < (l2wAction.inner*l2wAction.cols)^D[j.val].depth :=
    h2QDenseIndex_lt' c v
  have h1 := hF' _ _ hV (by rw [← hidx]; exact hlt)
  simp only [hcj j.val hj,hinnj] at h1
  show σ'.mem (l2wbPtr D bt j.val+h2QDenseIndex c v) = _
  rw [hidx,h1]
  by_cases hc : (finFunctionFinEquiv c).val < l2wInner x hp hW' D[j.val].grp ∧
      (finFunctionFinEquiv v).val < D[j.val].cols.length
  · rw [if_pos hc]
    exact hval _ hc.2 _ hc.1
  · rw [if_neg hc]
    have hz := hZero j (h2QDenseIndex c v) hlt
    rw [← hidx]
    refine hz.trans ?_
    unfold l2wBEntry
    split_ifs with h
    · exact absurd h hc
    · rfl

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBF_scatter_done

end

/-! ### merged from `FrontierL2_Build_BankSrc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: the source part `L2WBSrc`

Body (frame `[r, d₁, d₂]`):
```
v3 := M(r+2) ; v4 := M(r+1) ; v5 := M(d₁+3) ; v6 := M(d₂+1) ; v7 := M(d₂)   -- len, tab, rk, vt, st
v8 := v7+1+2·v3                                                            -- cur
for v9 < v3:
  v10 := M(v5+v9) ; v11 := M(v4+8·v9+3) ; M(v7+1+2·v9) := v8                -- rp, #cols
  if 0 < v11 then M(v7+2+2·v9) := M(v6+2·M(v10)+1) else M(v7+2+2·v9) := 0
  for v12 < v11: M(v8+v12) := M(v6+2·M(v10+v12))
  v8 := v8+v11
M(v7) := v8 ; v0 := v7
```
All reads are below `st = f₂`, all writes in `[f₂, f)` with `f = f₂+1+2·len+Σ #cols`.
The generic run (`l2wsrcBody_iends`) is stated over abstract data (`L2WSrcOk`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The program -/

def l2wsrcA : Stmt :=
  .set 10 (M (v 5 +' v 9)) ;; .set 11 (M (v 4 +' k 8 *' v 9 +' k 3)) ;;
  .store (v 7 +' k 1 +' k 2 *' v 9) (v 8)

def l2wsrcB : Stmt :=
  .ite (k 0 <' v 11) (.store (v 7 +' k 2 +' k 2 *' v 9) (M (v 6 +' k 2 *' M (v 10) +' k 1)))
    (.store (v 7 +' k 2 +' k 2 *' v 9) (k 0))

def l2wsrcCol : Stmt :=
  Stmt.for 12 (v 11) (.store (v 8 +' v 12) (M (v 6 +' k 2 *' M (v 10 +' v 12))))

def l2wsrcRound : Stmt := l2wsrcA ;; l2wsrcB ;; l2wsrcCol ;; .set 8 (v 8 +' v 11)

def l2wsrcBody : Stmt :=
  .set 3 (M (v 0 +' k 2)) ;; .set 4 (M (v 0 +' k 1)) ;; .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 2 +' k 1)) ;; .set 7 (M (v 2)) ;; .set 8 (v 7 +' k 1 +' k 2 *' v 3) ;;
  Stmt.for 9 (v 3) l2wsrcRound ;; .store (v 7) (v 8) ;; .set 0 (v 7)

/-- The column pointers: `st+1+2·len+Σ_{i<j} nc i`. -/
def l2wsrcPtr (st len : ℕ) (nc : ℕ → ℕ) (j : ℕ) : ℕ := st+1+2*len+∑ i ∈ Finset.range j, nc i

theorem l2wsrcPtr_succ (st len : ℕ) (nc : ℕ → ℕ) (j : ℕ) :
    l2wsrcPtr st len nc (j+1) = l2wsrcPtr st len nc j+nc j := by
  unfold l2wsrcPtr; rw [Finset.sum_range_succ]; omega

theorem l2wsrcPtr_mono (st len : ℕ) (nc : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    l2wsrcPtr st len nc i ≤ l2wsrcPtr st len nc j := by
  unfold l2wsrcPtr
  have := Finset.sum_le_sum_of_subset (f := nc) (Finset.range_mono h)
  omega

theorem l2wsrcPtr_ge (st len : ℕ) (nc : ℕ → ℕ) (j : ℕ) : st+1+2*len ≤ l2wsrcPtr st len nc j := by
  unfold l2wsrcPtr; omega

/-! ## Helpers -/

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wsrc_natw {z : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word) (hz : z ≤ lim.space) :
    (z : ℤ) ≤ lim.word := by
  have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
  omega

/-- `x := M(a) ; s`. -/
theorem IEnds.l2wsrcLoadThen {σ : State} {r : Set ℤ} {T x : ℕ} {a : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℕ) (w : ℤ) (hav : a.val σ = (z : ℤ)) (has : a.Safe lim σ)
    (hz : z < lim.space) (hm : σ.mem z = w) (hra : OracleNativeExpressionReads σ r a)
    (hl : ((z : ℕ) : ℤ) ∈ r) (hT : a.cost+1+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x w } r (T-(a.cost+1+1)) Q) :
    IEnds lim P d (.set x (M a) ;; s) σ r T Q :=
  IEnds.setThen w ⟨has,by rw [hav]; exact ⟨by positivity,by exact_mod_cast hz⟩⟩
    (by simp only [Expr.val,hav,Int.toNat_natCast]; exact hm) ⟨hra,by rw [hav]; exact hl⟩ hT h

set_option maxHeartbeats 8000000 in
theorem l2wsrcA_iends {σ : State} {r0 : Set ℤ} {rk tab st j p R N : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h8w : (8 : ℤ) ≤ lim.word)
    (h4 : σ.loc 4 = tab) (h5 : σ.loc 5 = rk) (h7 : σ.loc 7 = st) (h8 : σ.loc 8 = p)
    (h9 : σ.loc 9 = j)
    (hR : σ.mem (rk+j) = R) (hRl : ((rk+j : ℕ) : ℤ) ∈ r0) (hRs : rk+j < lim.space)
    (hN : σ.mem (tab+8*j+3) = N) (hNl : ((tab+8*j+3 : ℕ) : ℤ) ∈ r0) (hNs : tab+8*j+3 < lim.space)
    (hS : st+1+2*j < lim.space) :
    IEnds lim P d l2wsrcA σ r0 23 fun σ' r' => (∀ y, y ≠ 10 → y ≠ 11 → σ'.loc y = σ.loc y) ∧
      σ'.loc 10 = R ∧ σ'.loc 11 = N ∧ (∀ z, z ≠ st+1+2*j → σ'.mem z = σ.mem z) ∧
      σ'.mem (st+1+2*j) = p ∧ r' = insert ((st+1+2*j : ℕ) : ℤ) r0 := by
  unfold l2wsrcA
  refine IEnds.l2wsrcLoadThen (rk+j) R (by simp [Expr.val,Op.eval,h5,h9]) (by lp_side [h5,h9]) hRs hR
    (by simp [OracleNativeExpressionReads]) hRl (by simp only [Expr.cost]; omega) ?_
  refine IEnds.l2wsrcLoadThen (tab+8*j+3) N (by simp [Expr.val,Op.eval,h4,h9])
    (by lp_side [h4,h9]) hNs hN (by simp [OracleNativeExpressionReads]) hNl
    (by simp only [Expr.cost]; omega) ?_
  have hav : (v 7 +' k 1 +' k 2 *' v 9).val { { σ with loc := Function.update σ.loc 10 (R : ℤ) } with
      loc := Function.update (Function.update σ.loc 10 (R : ℤ)) 11 (N : ℤ) } =
      ((st+1+2*j : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,h7,h9]
  refine IEnds.store (by lp_side [h7,h9]) trivial (by rw [hav]; exact ⟨by positivity,by exact_mod_cast hS⟩)
    (by simp [OracleNativeExpressionReads]) trivial (by simp only [Expr.cost]; omega) ?_
  rw [hav,Int.toNat_natCast]
  refine ⟨fun y h1 h2 => by simp [h1,h2],by simp,by simp,
    fun z hz => by simp [hz],by simp [h8],rfl⟩

set_option maxHeartbeats 8000000 in
theorem l2wsrcB_iends {σ : State} {r0 : Set ℤ} {vt st j R N I0 : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h8w : (8 : ℤ) ≤ lim.word)
    (h6 : σ.loc 6 = vt) (h7 : σ.loc 7 = st) (h9 : σ.loc 9 = j) (h10 : σ.loc 10 = R)
    (h11 : σ.loc 11 = N) (hS : st+2+2*j < lim.space)
    (hI : 0 < N → σ.mem R = I0 ∧ ((R : ℕ) : ℤ) ∈ r0 ∧ R < lim.space ∧
      ((vt+2*I0+1 : ℕ) : ℤ) ∈ r0 ∧ vt+2*I0+1 < lim.space) :
    IEnds lim P d l2wsrcB σ r0 21 fun σ' r' => σ'.loc = σ.loc ∧
      (∀ z, z ≠ st+2+2*j → σ'.mem z = σ.mem z) ∧
      (0 < N → σ'.mem (st+2+2*j) = σ.mem (vt+2*I0+1)) ∧ r' = insert ((st+2+2*j : ℕ) : ℤ) r0 := by
  have hav : (v 7 +' k 2 +' k 2 *' v 9).val σ = ((st+2+2*j : ℕ) : ℤ) := by
    simp [Expr.val,Op.eval,h7,h9]
  unfold l2wsrcB
  refine IEnds.ite (by lp_side [h11]) ⟨trivial,trivial⟩ (fun hc => ?_) (fun hc => ?_)
    (by simp only [Cond.cost,Expr.cost]; omega)
  · have hN : 0 < N := by simpa [Cond.Holds,Expr.val,h11] using hc
    obtain ⟨m1,m2,m3,m4,m5⟩ := hI hN
    have hev : (v 6 +' k 2 *' M (v 10) +' k 1).val σ = ((vt+2*I0+1 : ℕ) : ℤ) := by
      simp [Expr.val,Op.eval,h6,h10,m1]
    refine IEnds.store (by lp_side [h7,h9])
      ⟨by lp_side [h6,h10,m1],by rw [hev]; exact ⟨by positivity,by exact_mod_cast m5⟩⟩
      (by rw [hav]; exact ⟨by positivity,by exact_mod_cast hS⟩)
      (by simp [OracleNativeExpressionReads])
      ⟨⟨⟨trivial,⟨trivial,⟨trivial,by simp only [Expr.val,h10]; exact m2⟩⟩⟩,trivial⟩,by rw [hev]; exact m4⟩
      (by simp only [Cond.cost,Expr.cost]; omega) ?_
    rw [hav,Int.toNat_natCast]
    refine ⟨rfl,fun z hz => by simp [hz],fun _ => ?_,rfl⟩
    simp only [Function.update_self]
    show σ.mem ((v 6 +' k 2 *' M (v 10) +' k 1).val σ).toNat = _
    rw [hev,Int.toNat_natCast]
  · have hN : ¬ 0 < N := by simpa [Cond.Holds,Expr.val,h11] using hc
    refine IEnds.store (by lp_side [h7,h9]) (by simp [Expr.Safe]; omega)
      (by rw [hav]; exact ⟨by positivity,by exact_mod_cast hS⟩)
      (by simp [OracleNativeExpressionReads]) trivial
      (by simp only [Cond.cost,Expr.cost]; omega) ?_
    rw [hav,Int.toNat_natCast]
    exact ⟨rfl,fun z hz => by simp [hz],fun h => absurd h hN,rfl⟩

set_option maxHeartbeats 8000000 in
/-- The column loop: `for v12 < n: M(p+v12) := M(vt+2·M(q+v12))`. -/
theorem l2wsrcCol_iends {σ : State} {r0 : Set ℤ} {vt p q n : ℕ} {I : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h8w : (8 : ℤ) ≤ lim.word)
    (h6 : σ.loc 6 = vt) (h8 : σ.loc 8 = p) (h10 : σ.loc 10 = q) (h11 : σ.loc 11 = n)
    (hpn : p+n ≤ lim.space)
    (hsrc : ∀ u < n, σ.mem (q+u) = (I u : ℤ) ∧ ((q+u : ℕ) : ℤ) ∈ r0 ∧ q+u < p ∧
      ((vt+2*I u : ℕ) : ℤ) ∈ r0 ∧ vt+2*I u < p) :
    IEnds lim P d l2wsrcCol σ r0 (21*n+6) fun σ' r' => (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧
      r0 ⊆ r' ∧ (∀ z, (z < p ∨ p+n ≤ z) → σ'.mem z = σ.mem z) ∧
      ∀ u < n, σ'.mem (p+u) = σ.mem (vt+2*I u) ∧ ((p+u : ℕ) : ℤ) ∈ r' := by
  unfold l2wsrcCol
  refine IEnds.for (fun w σ' r' => (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧ r0 ⊆ r' ∧
      (∀ z, (z < p ∨ p+w ≤ z) → σ'.mem z = σ.mem z) ∧
      ∀ u < w, σ'.mem (p+u) = σ.mem (vt+2*I u) ∧ ((p+u : ℕ) : ℤ) ∈ r') n 13
    ⟨fun y hy => by simp [hy],le_rfl,fun z _ => rfl,
      fun u hu => absurd hu (Nat.not_lt_zero _)⟩ ?_ ?_ ?_
    (l2wsrc_natw hsw (by omega)) (by simp only [Expr.cost]; ring_nf; omega)
  · rintro w σ' r' hw h12 ⟨aloc,aL,aM,aP⟩
    have l6 : σ'.loc 6 = vt := by rw [aloc 6 (by omega),h6]
    have l8 : σ'.loc 8 = p := by rw [aloc 8 (by omega),h8]
    have l10 : σ'.loc 10 = q := by rw [aloc 10 (by omega),h10]
    obtain ⟨s1,s2,s3,s4,s5⟩ := hsrc w hw
    have m1 : σ'.mem (q+w) = (I w : ℤ) := by rw [aM _ (Or.inl s3)]; exact s1
    have m2 : σ'.mem (vt+2*I w) = σ.mem (vt+2*I w) := aM _ (Or.inl s5)
    have hqa : (v 10 +' v 12).val σ' = ((q+w : ℕ) : ℤ) := by simp [Expr.val,Op.eval,l10,h12]
    have hea : (v 6 +' k 2 *' M (v 10 +' v 12)).val σ' = ((vt+2*I w : ℕ) : ℤ) := by
      simp only [Expr.val,Op.eval,l6]
      rw [show (v 10 +' v 12).val σ' = ((q+w : ℕ) : ℤ) from hqa] at *
      simp only [Expr.val,Op.eval,l10,h12] at *
      rw [show ((q : ℤ)+(w : ℤ)).toNat = q+w by omega,m1]; push_cast; ring
    have hav : (v 8 +' v 12).val σ' = ((p+w : ℕ) : ℤ) := by simp [Expr.val,Op.eval,l8,h12]
    refine IEnds.store (by lp_side [l8,h12])
      ⟨⟨trivial,⟨by simp only [Expr.Safe]; omega,⟨⟨trivial,trivial,by
        show |(v 10 +' v 12).val σ'| ≤ lim.word
        rw [hqa]; exact abs_le.mpr ⟨by omega,l2wsrc_natw hsw (by omega)⟩⟩,
        by rw [hqa]; exact ⟨by positivity,by exact_mod_cast (show q+w < lim.space by omega)⟩⟩,?_⟩,?_⟩,
        by rw [hea]; exact ⟨by positivity,by exact_mod_cast (show vt+2*I w < lim.space by omega)⟩⟩
      (by rw [hav]; exact ⟨by positivity,by exact_mod_cast (show p+w < lim.space by omega)⟩)
      (by simp [OracleNativeExpressionReads])
      ⟨⟨trivial,⟨trivial,⟨⟨trivial,trivial⟩,by rw [hqa]; exact aL s2⟩⟩⟩,by rw [hea]; exact aL s4⟩
      (by simp only [Expr.cost]; omega) ?_
    · show |(2 : ℤ)*σ'.mem ((v 10 +' v 12).val σ').toNat| ≤ lim.word
      rw [hqa,Int.toNat_natCast,m1,abs_le]
      exact ⟨by omega,by have := l2wsrc_natw (z := 2*I w) hsw (by omega); push_cast at this; exact this⟩
    · show |(v 6 +' k 2 *' M (v 10 +' v 12)).val σ'| ≤ lim.word
      rw [hea,abs_le]
      exact ⟨by omega,l2wsrc_natw hsw (by omega)⟩
    · rw [hav,Int.toNat_natCast]
      have hev : (M (v 6 +' k 2 *' M (v 10 +' v 12))).val σ' = σ.mem (vt+2*I w) := by
        simp only [Expr.val] at hea ⊢
        rw [hea,Int.toNat_natCast,m2]
      refine ⟨h12,fun y hy => ?_,aL.trans (Set.subset_insert _ _),fun z hz => ?_,fun u hu => ?_⟩
      · simp only [Function.update_apply,if_neg hy]; exact aloc y hy
      · dsimp only
        rw [Function.update_of_ne (by omega)]; exact aM z (by omega)
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt|rfl
        · rw [Function.update_of_ne (by omega)]
          exact ⟨(aP u hlt).1,Set.mem_insert_of_mem _ (aP u hlt).2⟩
        · rw [Function.update_self,hev]
          exact ⟨rfl,Set.mem_insert _ _⟩
  · rintro σ' r' h12 ⟨aloc,aL,aM,aP⟩
    exact ⟨aloc,aL,aM,aP⟩
  · rintro w σ' r' hw h12 ⟨aloc,-,-⟩
    exact ⟨trivial,by simp [Expr.val,aloc 11 (by omega),h11],trivial⟩

end

/-! ## The outer loop -/

/-- The data the source procedure reads. -/
def L2WSrcOk (mem : ℕ → ℤ) (live : Set ℤ) (r d₁ d₂ len tab rk vt st : ℕ) (nc rp : ℕ → ℕ)
    (idx : ℕ → ℕ → ℕ) : Prop :=
  mem (r+1) = tab ∧ mem (r+2) = len ∧ ((r+1 : ℕ) : ℤ) ∈ live ∧ ((r+2 : ℕ) : ℤ) ∈ live ∧ r+2 < st ∧
  mem (d₁+3) = rk ∧ ((d₁+3 : ℕ) : ℤ) ∈ live ∧ d₁+3 < st ∧
  mem d₂ = st ∧ mem (d₂+1) = vt ∧ ((d₂ : ℕ) : ℤ) ∈ live ∧ ((d₂+1 : ℕ) : ℤ) ∈ live ∧ d₂+1 < st ∧
  ∀ j < len, mem (tab+8*j+3) = nc j ∧ ((tab+8*j+3 : ℕ) : ℤ) ∈ live ∧ tab+8*j+3 < st ∧
    mem (rk+j) = rp j ∧ ((rk+j : ℕ) : ℤ) ∈ live ∧ rk+j < st ∧
    ∀ u < nc j, mem (rp j+u) = idx j u ∧ ((rp j+u : ℕ) : ℤ) ∈ live ∧ rp j+u < st ∧
      ((vt+2*idx j u : ℕ) : ℤ) ∈ live ∧ ((vt+2*idx j u+1 : ℕ) : ℤ) ∈ live ∧ vt+2*idx j u+1 < st

/-- What round `i` has written. -/
def L2WSrcDone (mem : ℕ → ℤ) (vt st len : ℕ) (nc : ℕ → ℕ) (idx : ℕ → ℕ → ℕ) (μ : ℕ → ℤ)
    (L : Set ℤ) (i : ℕ) : Prop :=
  μ (st+1+2*i) = (l2wsrcPtr st len nc i : ℤ) ∧ ((st+1+2*i : ℕ) : ℤ) ∈ L ∧
    ((st+2+2*i : ℕ) : ℤ) ∈ L ∧ (0 < nc i → μ (st+2+2*i) = mem (vt+2*idx i 0+1)) ∧
    ∀ u < nc i, μ (l2wsrcPtr st len nc i+u) = mem (vt+2*idx i u) ∧
      ((l2wsrcPtr st len nc i+u : ℕ) : ℤ) ∈ L

theorem l2wsrcDone_mono {mem : ℕ → ℤ} {vt st len : ℕ} {nc : ℕ → ℕ} {idx : ℕ → ℕ → ℕ}
    {μ μ' : ℕ → ℤ} {L L' : Set ℤ} {i : ℕ}
    (h : L2WSrcDone mem vt st len nc idx μ L i) (hL : L ⊆ L')
    (hμ : ∀ z, (z = st+1+2*i ∨ z = st+2+2*i ∨
      (l2wsrcPtr st len nc i ≤ z ∧ z < l2wsrcPtr st len nc i+nc i)) → μ' z = μ z) :
    L2WSrcDone mem vt st len nc idx μ' L' i := by
  obtain ⟨d1,d2,d3,d4,d5⟩ := h
  refine ⟨by rw [hμ _ (Or.inl rfl)]; exact d1,hL d2,hL d3,
    fun h => by rw [hμ _ (Or.inr (Or.inl rfl))]; exact d4 h,fun u hu => ⟨?_,hL (d5 u hu).2⟩⟩
  rw [hμ _ (Or.inr (Or.inr ⟨by omega,by omega⟩))]; exact (d5 u hu).1

/-- The invariant of the outer loop before round `j`. -/
def L2WSrcInv (mem : ℕ → ℤ) (live : Set ℤ) (len tab rk vt st : ℕ) (nc : ℕ → ℕ)
    (idx : ℕ → ℕ → ℕ) (j : ℕ) (σ : State) (live' : Set ℤ) : Prop :=
  σ.loc 3 = len ∧ σ.loc 4 = tab ∧ σ.loc 5 = rk ∧ σ.loc 6 = vt ∧ σ.loc 7 = st ∧
  σ.loc 8 = (l2wsrcPtr st len nc j : ℤ) ∧ live ⊆ live' ∧
  (∀ z, (z < st ∨ l2wsrcPtr st len nc j ≤ z) → σ.mem z = mem z) ∧
  ∀ i < j, L2WSrcDone mem vt st len nc idx σ.mem live' i

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
/-- One round of the outer loop. -/
theorem l2wsrcRound_iends {mem : ℕ → ℤ} {live : Set ℤ} {r d₁ d₂ len tab rk vt st : ℕ}
    {nc rp : ℕ → ℕ} {idx : ℕ → ℕ → ℕ}
    (hOk : L2WSrcOk mem live r d₁ d₂ len tab rk vt st nc rp idx)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h8w : (8 : ℤ) ≤ lim.word)
    (hf : l2wsrcPtr st len nc len ≤ lim.space)
    (j : ℕ) (σ : State) (live' : Set ℤ) (hj : j < len) (h9 : σ.loc 9 = j)
    (hI : L2WSrcInv mem live len tab rk vt st nc idx j σ live') :
    IEnds lim P d l2wsrcRound σ live' (54+21*nc j) fun σ' r' =>
      σ'.loc 9 = j ∧ L2WSrcInv mem live len tab rk vt st nc idx (j+1)
        { σ' with loc := Function.update σ'.loc 9 ((j : ℤ)+1) } r' := by
  obtain ⟨i3,i4,i5,i6,i7,i8,iL,iM,iD⟩ := hI
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,hJ⟩ := hOk
  obtain ⟨n1,n2,n3,k1,k2,k3,hU⟩ := hJ j hj
  have hP0 := l2wsrcPtr_ge st len nc j
  have hPs := l2wsrcPtr_succ st len nc j
  have hPl := l2wsrcPtr_mono st len nc (show j+1 ≤ len by omega)
  unfold l2wsrcRound
  refine IEnds.seq 23 (l2wsrcA_iends (R := rp j) (N := nc j) hsw h8w i4 i5 i7 i8 h9
    (by rw [iM _ (Or.inl k3)]; exact k1) (iL k2) (by omega)
    (by rw [iM _ (Or.inl n3)]; exact n1) (iL n2) (by omega) (by omega)) ?_ (by omega)
  rintro σA rA ⟨aloc,a10,a11,aM,a1,rfl⟩
  refine IEnds.seq 21 (l2wsrcB_iends (I0 := idx j 0) hsw h8w
    (by rw [aloc 6 (by omega) (by omega)]; exact i6) (by rw [aloc 7 (by omega) (by omega)]; exact i7)
    (by rw [aloc 9 (by omega) (by omega)]; exact h9) a10 a11 (by omega) (fun hN => ?_)) ?_ (by omega)
  · obtain ⟨u1,u2,u3,u4,u5,u6⟩ := hU 0 hN
    simp only [Nat.add_zero] at u1 u2 u3
    exact ⟨by rw [aM _ (by omega),iM _ (Or.inl u3)]; exact u1,Set.mem_insert_of_mem _ (iL u2),
      by omega,Set.mem_insert_of_mem _ (iL u5),by omega⟩
  rintro σB rB ⟨bloc,bM,b1,rfl⟩
  have hBlow : ∀ z < st, σB.mem z = mem z := fun z hz => by
    rw [bM z (by omega),aM z (by omega),iM z (Or.inl hz)]
  refine IEnds.seq (21*nc j+6) (l2wsrcCol_iends (vt := vt) (p := l2wsrcPtr st len nc j) (q := rp j)
    (n := nc j) (I := idx j) hsw h8w ?_ ?_ ?_ ?_ (by omega) (fun u hu => ?_)) ?_ (by omega)
  · rw [bloc,aloc 6 (by omega) (by omega)]; exact i6
  · rw [bloc,aloc 8 (by omega) (by omega)]; exact i8
  · rw [bloc]; exact a10
  · rw [bloc]; exact a11
  · obtain ⟨u1,u2,u3,u4,u5,u6⟩ := hU u hu
    exact ⟨by rw [hBlow _ u3]; exact u1,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (iL u2)),
      by omega,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (iL u4)),by omega⟩
  rintro σC rC ⟨cloc,cL,cM,cP⟩
  have cy : ∀ y, y ≠ 10 → y ≠ 11 → y ≠ 12 → σC.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [cloc y h3,bloc,aloc y h1 h2]
  have c8 : σC.loc 8 = (l2wsrcPtr st len nc j : ℤ) := by
    rw [cy 8 (by omega) (by omega) (by omega)]; exact i8
  have c9 : σC.loc 9 = j := by rw [cy 9 (by omega) (by omega) (by omega)]; exact h9
  have c11 : σC.loc 11 = nc j := by rw [cloc 11 (by omega),bloc]; exact a11
  have hCB : ∀ z, (z < l2wsrcPtr st len nc j ∨ l2wsrcPtr st len nc j+nc j ≤ z) →
      z ≠ st+1+2*j → z ≠ st+2+2*j → σC.mem z = σ.mem z := fun z h1 h2 h3 => by
    rw [cM z h1,bM z h3,aM z h2]
  refine IEnds.set ⟨trivial,trivial,?_⟩ ⟨trivial,trivial⟩ (by simp only [Expr.cost]; omega) ⟨?_,?_⟩
  · simp only [Expr.val,Op.eval,c8,c11]
    have := l2wsrc_natw (z := l2wsrcPtr st len nc j+nc j) hsw (by omega)
    push_cast at this
    rw [abs_le]; constructor <;> omega
  · simp [c9]
  refine ⟨?_,?_,?_,?_,?_,?_,iL.trans ((Set.subset_insert _ _).trans
    ((Set.subset_insert _ _).trans cL)),fun z hz => ?_,fun i hi => ?_⟩
  · simp [cy 3 (by omega) (by omega) (by omega),i3]
  · simp [cy 4 (by omega) (by omega) (by omega),i4]
  · simp [cy 5 (by omega) (by omega) (by omega),i5]
  · simp [cy 6 (by omega) (by omega) (by omega),i6]
  · simp [cy 7 (by omega) (by omega) (by omega),i7]
  · simp [Expr.val,Op.eval,c8,c11,hPs]
  · show σC.mem z = mem z
    rw [hCB z (by omega) (by omega) (by omega)]
    exact iM z (by omega)
  · show L2WSrcDone mem vt st len nc idx σC.mem rC i
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt|rfl
    · have hgi := l2wsrcPtr_ge st len nc i
      have hsi := l2wsrcPtr_succ st len nc i
      have hmi := l2wsrcPtr_mono st len nc (show i+1 ≤ j by omega)
      refine l2wsrcDone_mono (iD i hlt) ((Set.subset_insert _ _).trans
        ((Set.subset_insert _ _).trans cL)) fun z hz => ?_
      exact hCB z (by omega) (by omega) (by omega)
    · refine ⟨?_,cL (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),cL (Set.mem_insert _ _),
        fun hN => ?_,fun u hu => ?_⟩
      · rw [cM _ (Or.inl (by omega)),bM _ (by omega)]; exact a1
      · obtain ⟨-,-,-,-,-,u6⟩ := hU 0 hN
        rw [cM _ (Or.inl (by omega)),b1 hN,aM _ (by omega),iM _ (Or.inl (by omega))]
      · obtain ⟨-,-,-,-,-,u6⟩ := hU u hu
        obtain ⟨p1,p2⟩ := cP u hu
        exact ⟨by rw [p1,hBlow _ (by omega)],p2⟩

set_option maxHeartbeats 16000000 in
/-- The run of the source body from `[r, d₁, d₂]`. -/
theorem l2wsrcBody_iends {mem : ℕ → ℤ} {live : Set ℤ} {r d₁ d₂ len tab rk vt st : ℕ}
    {nc rp : ℕ → ℕ} {idx : ℕ → ℕ → ℕ}
    (hOk : L2WSrcOk mem live r d₁ d₂ len tab rk vt st nc rp idx)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h8w : (8 : ℤ) ≤ lim.word)
    (hf : l2wsrcPtr st len nc len ≤ lim.space) :
    IEnds lim P d l2wsrcBody ⟨frame [(r : ℤ),(d₁ : ℤ),(d₂ : ℤ)], mem⟩ live
      (62*len+21*(∑ j ∈ Finset.range len, nc j)+50) fun σ' live' =>
      σ'.loc 0 = st ∧ σ'.mem st = (l2wsrcPtr st len nc len : ℤ) ∧ ((st : ℕ) : ℤ) ∈ live' ∧
      live ⊆ live' ∧ (∀ z, (z < st ∨ l2wsrcPtr st len nc len ≤ z) → σ'.mem z = mem z) ∧
      ∀ i < len, L2WSrcDone mem vt st len nc idx σ'.mem live' i := by
  obtain ⟨m1,m2,l1,l2,hr,m3,l3,hd1,m4,m5,l4,l5,hd2,hJ⟩ := id hOk
  have hP0 := l2wsrcPtr_ge st len nc len
  unfold l2wsrcBody
  refine IEnds.l2wsrcLoadThen (r+2) len (by simp [Expr.val,Op.eval,frame]) (by lp_side []) (by omega)
    m2 (by simp [OracleNativeExpressionReads]) l2 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.l2wsrcLoadThen (r+1) tab (by simp [Expr.val,Op.eval,frame,Function.update_apply])
    (by lp_side []) (by omega) m1 (by simp [OracleNativeExpressionReads]) l1
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.l2wsrcLoadThen (d₁+3) rk (by simp [Expr.val,Op.eval,frame,Function.update_apply])
    (by lp_side []) (by omega) m3 (by simp [OracleNativeExpressionReads]) l3
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.l2wsrcLoadThen (d₂+1) vt (by simp [Expr.val,Op.eval,frame,Function.update_apply])
    (by lp_side []) (by omega) m5 (by simp [OracleNativeExpressionReads]) l5
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.l2wsrcLoadThen d₂ st (by simp [Expr.val,frame,Function.update_apply])
    trivial (by omega) m4 trivial l4 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.setThen ((l2wsrcPtr st len nc 0 : ℕ) : ℤ) (by lp_side [])
    (by simp [Expr.val,Op.eval,l2wsrcPtr])
    (by simp [OracleNativeExpressionReads]) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.seq (Q₁ := L2WSrcInv mem live len tab rk vt st nc idx len)
    (62*len+21*(∑ j ∈ Finset.range len, nc j)+6) ?_ ?_ (by simp only [Expr.cost]; omega)
  · refine IEnds.forVar (L2WSrcInv mem live len tab rk vt st nc idx) len (fun j => 54+21*nc j)
      ?_ ?_ (fun σ r h h' => h') ?_ (l2wsrc_natw hsw (by omega)) ?_
    · refine ⟨by simp [frame,Function.update_apply],by simp [frame,Function.update_apply],
        by simp [frame,Function.update_apply],by simp [frame,Function.update_apply],
        by simp [frame,Function.update_apply],by simp [frame,Function.update_apply],le_rfl,
        fun z _ => rfl,fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · intro j σ r' hj h9 hI
      exact l2wsrcRound_iends hOk hsw h8w hf j σ r' hj h9 hI
    · rintro j σ r' hj h9 ⟨i3,-⟩
      exact ⟨trivial,by simp [Expr.val,i3],trivial⟩
    · have e : ∀ j, (v 3).cost+(54+21*nc j)+7 = 62+21*nc j := fun j => by simp only [Expr.cost]; omega
      simp only [e,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,
        ← Finset.mul_sum,Expr.cost]
      omega
  · rintro σ r' ⟨i3,i4,i5,i6,i7,i8,iL,iM,iD⟩
    refine IEnds.storeThen st (l2wsrcPtr st len nc len : ℤ) trivial (by simp [Expr.val,i7]) trivial
      (by simp [Expr.val,i8]) (by omega) trivial trivial (by simp only [Expr.cost]; omega) ?_
    refine IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ⟨?_,?_,Set.mem_insert _ _,
      iL.trans (Set.subset_insert _ _),fun z hz => ?_,fun i hi => ?_⟩
    · simp [Expr.val,i7]
    · simp
    · show Function.update σ.mem st _ z = mem z
      rw [Function.update_of_ne (by omega)]; exact iM z hz
    · have hgi := l2wsrcPtr_ge st len nc i
      refine l2wsrcDone_mono (iD i hi) (Set.subset_insert _ _) fun z hz => ?_
      show Function.update σ.mem st _ z = σ.mem z
      rw [Function.update_of_ne (by omega)]

end

/-! ## Instantiation -/

theorem l2wsrc_panel_ge {M' k' : ℕ} (D : List (L2WJob M' k')) :
    D.length+(D.map fun J => J.cols.length).sum ≤ (D.map l2wPanelWork).sum := by
  have hA : 0 < l2wAction.inner*l2wAction.cols := by
    obtain ⟨t,-,-,hi,hc,-⟩ := l2wAction_spec
    rw [hi,hc]; positivity
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have h1 : 1 ≤ (l2wAction.inner*l2wAction.cols)^J.depth := Nat.one_le_pow _ _ hA
    have h2 : J.cols.length+1 ≤ l2wPanelWork J := by unfold l2wPanelWork; omega
    omega

/-- The library. -/
def l2wsrcLib (_base : ℕ) : Program := [l2wsrcBody]

set_option maxHeartbeats 16000000 in
theorem frontierL2WBK_src_done : Nonempty L2WBSrc := by
  refine ⟨⟨l2wsrcLib,0,70,0,8,?_⟩⟩
  intro base P hInst lim d M' k' D mem live lay B r fr e d₁ f₁ d₂ f₂ m dk rk vt hPlan hfe hSeg1 hSeg2
    hSp1 hSp2 hed1 hd1f1 hf1d2 hd2f2 hrkf hvtf hSprk hSpvt hRank hdep hsp hsw hw
  have hb0 : P[base+0]? = some l2wsrcBody := by
    rw [hInst 0 (by simp [l2wsrcLib])]; simp [l2wsrcLib]
  have h8w : (8 : ℤ) ≤ lim.word := by exact_mod_cast hw
  obtain ⟨tab,hSeg,hSpR,hrt,htf,hSpT,hJ⟩ := id hPlan
  obtain ⟨nc,hnc⟩ : ∃ nc : ℕ → ℕ, nc = fun j => (D.map fun J => J.cols.length).getD j 0 := ⟨_,rfl⟩
  obtain ⟨rp,hrp⟩ : ∃ rp : ℕ → ℕ, rp = fun j => (mem (rk+j)).toNat := ⟨_,rfl⟩
  obtain ⟨idx,hidx⟩ : ∃ idx : ℕ → ℕ → ℕ, idx = fun j u => (mem (rp j+u)).toNat := ⟨_,rfl⟩
  have hncj : ∀ j (hj : j < D.length), nc j = D[j].cols.length := fun j hj => by
    rw [hnc]; dsimp only; rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp
  have hsum : ∑ j ∈ Finset.range D.length, nc j = (D.map fun J => J.cols.length).sum := by
    have := l2wb_sum_range_getD (fun t => t) (D.map fun J => J.cols.length)
    rw [hnc]; simpa [Function.comp_def] using this
  have hchain : r+5 ≤ f₂ := by omega
  have hjob : ∀ j (hj : j < D.length), mem (tab+8*j+3) = nc j ∧ ((tab+8*j+3 : ℕ) : ℤ) ∈ live ∧
      tab+8*j+3 < f₂ ∧ mem (rk+j) = rp j ∧ ((rk+j : ℕ) : ℤ) ∈ live ∧ rk+j < f₂ ∧
      ∀ u < nc j, mem (rp j+u) = idx j u ∧ ((rp j+u : ℕ) : ℤ) ∈ live ∧ rp j+u < f₂ ∧
        ((vt+2*idx j u : ℕ) : ℤ) ∈ live ∧ ((vt+2*idx j u+1 : ℕ) : ℤ) ∈ live ∧
        vt+2*idx j u+1 < f₂ := by
    intro j hj
    obtain ⟨rp',e1,e2,e3,e4⟩ := hRank ⟨j,hj⟩
    obtain ⟨rpp,cp,gp,hS,-⟩ := hJ ⟨j,hj⟩
    simp only [Fin.getElem_fin] at e2 e3 e4 hS
    have hrpj : rp j = rp' := by rw [hrp]; dsimp only; rw [e1]; simp
    rw [hrpj]
    refine ⟨?_,?_,by omega,by rw [e1],?_,by omega,fun u hu => ?_⟩
    · have := hS 3 (by simp); rw [hncj j hj]; simpa [Nat.add_assoc] using this
    · have := hSpT (8*j+3) (by omega) (by push_cast; omega)
      push_cast; simpa [add_assoc] using this
    · have := hSprk j (by omega) (by exact_mod_cast hj)
      push_cast; exact this
    · rw [hncj j hj] at hu
      obtain ⟨i,hi,f1⟩ := e4 u hu
      have hij : idx j u = i := by rw [hidx]; dsimp only; rw [hrpj,f1]; simp
      rw [hij]
      refine ⟨f1,?_,by omega,?_,?_,by omega⟩
      · have := e3 u (by omega) (by exact_mod_cast hu); push_cast; exact this
      · have := hSpvt (2*i) (by omega) (by push_cast; omega); push_cast; exact this
      · have := hSpvt (2*i+1) (by omega) (by push_cast; omega)
        push_cast; rw [show (vt : ℤ)+2*(i : ℤ)+1 = (vt : ℤ)+(2*(i : ℤ)+1) by ring]; exact this
  have hOk : L2WSrcOk mem live r d₁ d₂ D.length tab rk vt f₂ nc rp idx := by
    refine ⟨by simpa using hSeg 1 (by simp),by simpa using hSeg 2 (by simp),?_,?_,by omega,
      by simpa using hSeg1 3 (by simp),?_,by omega,by simpa using hSeg2 0 (by simp),
      by simpa using hSeg2 1 (by simp),?_,?_,by omega,hjob⟩
    · have := hSpR 1 (by norm_num) (by norm_num); push_cast; exact this
    · have := hSpR 2 (by norm_num) (by norm_num); push_cast; exact this
    · have := hSp1 3 (by norm_num) (by norm_num); push_cast; exact this
    · have := hSp2 0 (by norm_num) (by norm_num); simpa using this
    · have := hSp2 1 (by norm_num) (by norm_num); push_cast; exact this
  have hptr : l2wsrcPtr f₂ D.length nc D.length =
      f₂+1+2*D.length+(D.map fun J => J.cols.length).sum := by
    unfold l2wsrcPtr; rw [hsum]
  have key := l2wsrcBody_iends (P := P) (d := d) hOk hsw h8w (by omega)
  have hpw := l2wsrc_panel_ge D
  refine IMeets.of_body hb0 (key.mono (by rw [hsum]; omega) ?_)
  rintro σ' live' ⟨h0,hst,hlst,hL,hF,hDn⟩
  refine ⟨f₂,l2wsrcPtr f₂ D.length nc D.length,h0,le_rfl,by omega,by omega,hst,hlst,hL,
    fun z hz => hF z (by omega),?_,by omega,fun j => ?_⟩
  · intro i h1 h2
    obtain ⟨q,hq|hq⟩ : ∃ q : ℕ, i = 2*q ∨ i = 2*q+1 := ⟨i.toNat/2,by omega⟩
    · have := (hDn q (by omega)).2.1
      rw [show (f₂ : ℤ)+1+i = ((f₂+1+2*q : ℕ) : ℤ) by push_cast; omega]; exact this
    · have := (hDn q (by omega)).2.2.1
      rw [show (f₂ : ℤ)+1+i = ((f₂+2+2*q : ℕ) : ℤ) by push_cast; omega]; exact this
  · have hj := j.isLt
    simp only [Fin.getElem_fin]
    obtain ⟨d1,d2,d3,d4,d5⟩ := hDn j.val hj
    obtain ⟨-,-,-,g1,-,-,gU⟩ := hjob j.val hj
    have hcj := hncj j.val hj
    have hgj := l2wsrcPtr_ge f₂ D.length nc j.val
    have hsj := l2wsrcPtr_succ f₂ D.length nc j.val
    have hmj := l2wsrcPtr_mono f₂ D.length nc (show j.val+1 ≤ D.length by omega)
    refine ⟨l2wsrcPtr f₂ D.length nc j.val,rp j.val,d1,g1,by omega,by omega,?_,fun hN => ?_,
      fun u hu => ?_⟩
    · intro i h1 h2
      have := (d5 i.toNat (by omega)).2
      rw [show ((l2wsrcPtr f₂ D.length nc j.val : ℕ) : ℤ)+i =
        ((l2wsrcPtr f₂ D.length nc j.val+i.toNat : ℕ) : ℤ) by push_cast; omega]; exact this
    · obtain ⟨u1,-⟩ := gU 0 (by omega)
      exact ⟨idx j.val 0,by simpa using u1,d4 (by omega)⟩
    · obtain ⟨u1,-⟩ := gU u (by omega)
      exact ⟨idx j.val u,u1,(d5 u (by omega)).1⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBK_src_done

end

/-! ### merged from `FrontierL2_Build_Cover` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 builder, part `dense`: the cover identity `frontierL2D_cover` -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

theorem frontierL2D_cover_done : type_of% @APSPResearch.Frontier.frontierL2D_cover := by
  intro x _ hp hn source plan w jobs total stage h c
  classical
  obtain ⟨req,hT,hS⟩ := h
  let F : L2Entry jobs total → ℤ := fun e =>
    if selectorLowRaggedTarget (l2Active x hp plan) (req e).1.1 (req e).1.2.1 (req e).1.2.2 = c then
      l2EntryValue e else 0
  have h1 : ∑ j ∈ Finset.range total, (jobs j).contribution ((stage : ℤ)+c) = ∑ e, F e := by
    rw [Finset.sum_range, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold SelectorTileScheduledJob.contribution
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hT ⟨t,a⟩
    simp only at this
    simp only [F,this,l2EntryValue]
    congr 1
    apply propext
    constructor
    · intro hh; exact_mod_cast (add_left_cancel hh).symm
    · intro hh; rw [hh]
  -- every request is exactly one triple
  have key : ∀ (ρ : L2Req x hp plan) (v : ℤ), (∑ j ∈ Finset.range (l2Jobs x hp plan),
      ∑ side : Bool, ∑ i ∈ Finset.range (l2Active x hp plan j), if ρ.1 = (j,side,i) then v else 0) = v := by
    rintro ⟨⟨j0,s0,i0⟩,hj0,hi0⟩ v
    rw [Finset.sum_eq_single j0, Fintype.sum_eq_single s0, Finset.sum_eq_single i0]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hb; exact absurd (Finset.mem_range.2 hi0) hb
    · intro b hb; rw [Finset.sum_eq_zero]; intro i _; simp [Ne.symm hb]
    · intro b _ hb; rw [Finset.sum_eq_zero]; intro s _; rw [Finset.sum_eq_zero]; intro i _
      simp [Ne.symm hb]
    · intro hb; exact absurd (Finset.mem_range.2 hj0) hb
  rw [h1]
  calc ∑ e, F e = ∑ e, ∑ j ∈ Finset.range (l2Jobs x hp plan), ∑ side : Bool,
        ∑ i ∈ Finset.range (l2Active x hp plan j), (if (req e).1 = (j,side,i) then F e else 0) :=
        Finset.sum_congr rfl fun e _ => (key (req e) (F e)).symm
    _ = ∑ j ∈ Finset.range (l2Jobs x hp plan), ∑ side : Bool,
        ∑ i ∈ Finset.range (l2Active x hp plan j), ∑ e, (if (req e).1 = (j,side,i) then F e else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun side _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        unfold l2RaggedValue
        refine Finset.sum_congr rfl fun j hj => ?_
        refine Finset.sum_congr rfl fun side _ => ?_
        refine Finset.sum_congr rfl fun i hi => ?_
        let ρ : L2Req x hp plan := ⟨(j,side,i),Finset.mem_range.1 hj,Finset.mem_range.1 hi⟩
        have hρ := hS ρ
        rw [← hρ, ← Finset.sum_filter]
        have hf : Finset.univ.filter (fun e => (req e).1 = (j,side,i)) =
            Finset.univ.filter (fun e => req e = ρ) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
        rw [hf]
        split_ifs with hc
        · refine Finset.sum_congr rfl fun e he => ?_
          have : req e = ρ := (Finset.mem_filter.1 he).2
          simp only [F,this,ρ,hc,↓reduceIte]
        · refine Finset.sum_eq_zero fun e he => ?_
          have : req e = ρ := (Finset.mem_filter.1 he).2
          simp only [F,this,ρ,hc,↓reduceIte]

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2D_cover_done

end

/-! ### merged from `FrontierL2_Build_EmitHeader` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit header: the stage `L2WELists → L2WEmitted ps l2weW` (skeleton)

## Library (installed at `b`)

`[l2wehBody b, l2weGeoBody (b+3), l2wejBody, log2Body, pcClog4Body, pcCeilBody]`. It has the lists
library's shape, so the prelude `l2welPre b` (and `l2welPre_iends`) is reused verbatim;
`l2wejBody` is unused.

## Code (frame `[0, r, fr]`)

The record at `r` is `[fr₀, pr, bt, lay, B, lt, src, w]` (`src` is the lists' fresh table).

* `l2welPre b`. It sets the registers of `L2welCfg.Regs` and writes the copy prefix table at `fr`.
  It also sets `G = fr+copies+1`, `src2 = G+4` (the spec table `spc`), `base`, `P0` and `acc = 0`.
* `46 stage = base-width = 128+2Σ`, `47 cacc = 0`.
* The **walk** `l2wehRound` handles job `j = t-1-i`:
  1. Load the plan row: `nr, nc, depth, gp`. Then `cnt = nr·nc`.
  2. Call `geo [w, depth, G]`.
  3. Compute `P = P0+acc`, `st = P+cnt+6+bits` and `cacc += cnt`.
  4. Compute `R = stage-2·cacc` (`= l2weR D j`).
  5. Write the 20 words `l2weSpecWords w width D j D[j]` at `spc+S·j` (`S = l2wehS`, the stride). Here `start % k = start`,
     since `start < k`.
  6. `acc += blk`.
* The **record** at `r' = spc+S·t+109` (so `fr' = r'+10 ≥ 119`) is
  `[r'+10, src, w, t, base, hi = P0+acc, stage, width, spc, org = spc+2S·t]`. This gives
  `org+128 = (fr'+9)+S·t`.

## Parts

* `l2wehRound_iends` (native, L): one round, `L2wehInv i → L2wehInv (i+1)`.
* `l2wehWalk_iends` (native, S): the loop (`IEnds.forVar`).
* `l2wehRec_iends` (native, S): the record.
* `l2wehBody_iends` (native, M): prelude (`l2welPre_iends`) ⋙ `46, 47` ⋙ walk ⋙ record.
* `l2weh_decode` (glue, M): from the `L2WELists` facts, either as `l2wel_decode` does or by
  calling it. It also yields the header facts `L2wehWF` (the starts `< k`, `c.width = l2Packed`,
  the space of the spec table and record).
* `l2weh_post` (glue, L): the body output and `frontierL2WE_tiles` at `spec = fr'+9` give
  `L2WEmitted`. The parts of this:
  * `H2QDenseIn2`: the spec words via the tiles' `h2QSpecWords = l2weSpecWords`; the A, B,
    request and offset words from `L2WEAAt`, `L2WPanelsAt`/`L2WEBPtr` and the lists, matched
    against `L2WRealizes`; `h2QDenseIndex u c = ⟦u⟧·inner^d+⟦c⟧`.
  * `L2WOut` and `L2WLay` from the tiles.
* The clock and the need are the lists' (`l2wel_clockFits`, `l2welNeed_poly`). The header time
  is at most the lists' (`l2wehBodyTime_le`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Code -/

/-- The spec stride: the number of words per job in the spec table. -/
def l2wehS : ℕ := 20

/-- The offset of the arena metadata from the arena start. -/
def l2wehMeta : ℕ := 2+l2weK*l2weL+l2weK*l2weRt+l2weO*l2weK

def l2wehRound (b : ℕ) : Stmt :=
  .set 33 (v 8 -' k 1 -' v 32) ;;
  .set 25 (v 7 +' k 8 *' v 33) ;;
  .set 35 (M (v 25 +' k 1)) ;; .set 37 (M (v 25 +' k 3)) ;; .set 38 (M (v 25 +' k 4)) ;;
  .set 39 (M (v 25 +' k 5)) ;;
  .set 40 (v 35 *' v 37) ;;
  .call (b+1) [v 6,v 38,v 26] 41 ;;
  .set 42 (v 30 +' v 31) ;;
  .set 43 (v 42 +' v 40 +' k 6 +' M (v 26 +' k 1)) ;;
  .set 47 (v 47 +' v 40) ;;
  .set 48 (v 46 -' k 2 *' v 47) ;;
  .set 44 (v 27 +' k l2wehS *' v 33) ;;
  .store (v 44) (v 29 +' k 11 *' v 33) ;;
  .store (v 44 +' k 1) (v 43 +' k l2wehMeta) ;;
  .store (v 44 +' k 2) (v 42) ;;
  .store (v 44 +' k 3) (v 29 +' k 11 *' v 8 +' M (v 39 +' k 8) *' v 22) ;;
  .store (v 44 +' k 4) (k 0) ;;
  .store (v 44 +' k 5) (v 48) ;;
  .store (v 44 +' k 6) (v 48 +' v 40) ;;
  .store (v 44 +' k 7) (v 40) ;;
  .store (v 44 +' k 8) (M (v 26 +' k 3)) ;;
  .store (v 44 +' k 9) (M (v 26 +' k 1)) ;;
  .store (v 44 +' k 10) (v 42 +' v 40 +' k 6) ;;
  .store (v 44 +' k 11) (v 42 +' v 40) ;;
  .store (v 44 +' k 12) (v 43) ;;
  .store (v 44 +' k 13) (v 38) ;;
  .store (v 44 +' k 14) (k l2wAction.rows) ;;
  .store (v 44 +' k 15) (k l2wAction.inner) ;;
  .store (v 44 +' k 16) (k l2wAction.cols) ;;
  .store (v 44 +' k 17) (k l2wAction.rank) ;;
  .store (v 44 +' k 18) (k 0) ;;
  .store (v 44 +' k 19) (v 46) ;;
  .set 31 (v 31 +' v 40 +' k 6 +' M (v 26 +' k 1) +' M (v 26))

def l2wehRec : Stmt :=
  .set 50 (v 27 +' k l2wehS *' v 8 +' k 109) ;;
  .store (v 50) (v 50 +' k 10) ;; .store (v 50 +' k 1) (v 5) ;; .store (v 50 +' k 2) (v 6) ;;
  .store (v 50 +' k 3) (v 8) ;; .store (v 50 +' k 4) (v 29) ;; .store (v 50 +' k 5) (v 30 +' v 31) ;;
  .store (v 50 +' k 6) (v 46) ;; .store (v 50 +' k 7) (v 22) ;; .store (v 50 +' k 8) (v 27) ;;
  .store (v 50 +' k 9) (v 27 +' k (2*l2wehS) *' v 8) ;;
  .set 0 (v 50)

def l2wehBody (b : ℕ) : Stmt :=
  l2welPre b ;; .set 46 (v 29 -' v 22) ;; .set 47 (k 0) ;;
  Stmt.for 32 (v 8) (l2wehRound b) ;; l2wehRec

def l2wehLib (b : ℕ) : Program :=
  [l2wehBody b,l2weGeoBody (b+3),l2wejBody,log2Body,pcClog4Body,pcCeilBody]

theorem l2wehLib_get {P : Program} {base : ℕ} (h : Installed P base (l2wehLib base)) :
    P[base+0]? = some (l2wehBody base) ∧ P[base+1]? = some (l2weGeoBody (base+3)) ∧
    P[base+2]? = some l2wejBody ∧ P[base+3]? = some log2Body ∧ P[base+4]? = some pcClog4Body ∧
    P[base+5]? = some pcCeilBody :=
  ⟨h 0 (by simp [l2wehLib]),h 1 (by simp [l2wehLib]),h 2 (by simp [l2wehLib]),
    h 3 (by simp [l2wehLib]),h 4 (by simp [l2wehLib]),h 5 (by simp [l2wehLib])⟩

/-! ## The configuration -/

namespace L2welCfg

variable {Mm k : ℕ} (c : L2welCfg Mm k)

/-- The tracked accumulator `128+2Σ`. -/
def stage : ℕ := 128+2*c.sigma
/-- The record of the header. -/
def rH : ℕ := c.src2+l2wehS*c.t+109
/-- The top of the virtual region. -/
def hi : ℕ := c.P0+(c.D.map (l2weBlk c.w)).sum
/-- The group start of job `j`. -/
def startF (j : ℕ) : ℕ := (c.D.map fun J => J.grp.start).getD j 0
/-- The spec words of job `j`. -/
def specW (j : ℕ) : List ℤ := (c.D[j]?.map fun J => l2weSpecWords c.w c.width c.D j J).getD []

end L2welCfg

/-- (header) The extra walk facts: the group starts. -/
structure L2wehWF {Mm k : ℕ} (c : L2welCfg Mm k) (E : L2welData) (μ : ℕ → ℤ) (live : Set ℤ) :
    Prop where
  start : ∀ j < c.t, μ (E.gp j+8) = c.startF j ∧ ((E.gp j+8 : ℕ) : ℤ) ∈ live ∧
    E.gp j+9 ≤ c.fr ∧ c.startF j < k

/-- (walk) The invariant before round `i`: jobs `t-i … t-1` have their spec words. `μ0, live0`
are the memory and live set after the prelude. -/
def L2wehInv {Mm k : ℕ} (c : L2welCfg Mm k) (μ0 : ℕ → ℤ) (live0 : Set ℤ) (i : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  c.Regs σ ∧
  σ.loc 31 = (((c.D.drop (c.t-i)).map (l2weBlk c.w)).sum : ℕ) ∧
  σ.loc 46 = (c.stage : ℤ) ∧
  σ.loc 47 = (((c.D.drop (c.t-i)).map l2weCnt).sum : ℕ) ∧
  live0 ⊆ r ∧
  (∀ z, z < c.G ∨ c.src2+l2wehS*c.t ≤ z → σ.mem z = μ0 z) ∧
  ∀ j, c.t-i ≤ j → j < c.t →
    Seg σ.mem (c.src2+l2wehS*j) (c.specW j) ∧ oracleLightDenseSpan r (c.src2+l2wehS*j) l2wehS

/-! ## Times -/

def l2wehRoundTime {Mm k : ℕ} (c : L2welCfg Mm k) (j : ℕ) : ℕ := l2weGeoTime (c.depF j)+300

def l2wehWalkTime {Mm k : ℕ} (c : L2welCfg Mm k) : ℕ :=
  ∑ j ∈ Finset.range c.t, (l2wehRoundTime c j+8)+6

def l2wehBodyTime {Mm k : ℕ} (c : L2welCfg Mm k) (K : ℕ) : ℕ :=
  l2welPreTime c K+l2wehWalkTime c+100

theorem l2wehBodyTime_le {Mm k : ℕ} (c : L2welCfg Mm k) (K : ℕ) :
    l2wehBodyTime c K ≤ l2welBodyTime c K := by
  unfold l2wehBodyTime l2welBodyTime l2wehWalkTime l2welWalkTime
  have : ∑ j ∈ Finset.range c.t, (l2wehRoundTime c j+8) ≤ ∑ j ∈ Finset.range c.t, (l2welRoundTime c j+8) :=
    Finset.sum_le_sum fun j _ => by unfold l2wehRoundTime l2welRoundTime; omega
  omega

/-! ## The output of the body -/

/-- After the body (from `σ0`, live set `r0`): the record at `rH`, the memory below `fr` kept, the
spec table. -/
def L2wehBodyOut {Mm k : ℕ} (c : L2welCfg Mm k) (σ0 : State) (r0 : Set ℤ) (σ' : State)
    (r' : Set ℤ) : Prop :=
  σ'.loc 0 = (c.rH : ℤ) ∧
  Seg σ'.mem c.rH [((c.rH+10 : ℕ) : ℤ),(c.src : ℤ),(c.w : ℤ),(c.t : ℤ),(c.base : ℤ),(c.hi : ℤ),
    (c.stage : ℤ),(c.width : ℤ),(c.src2 : ℤ),((c.src2+2*l2wehS*c.t : ℕ) : ℤ)] ∧
  oracleLightDenseSpan r' c.rH 10 ∧
  (∀ z < c.fr, σ'.mem z = σ0.mem z) ∧ r0 ⊆ r' ∧
  ∀ j < c.t, Seg σ'.mem (c.src2+l2wehS*j) (c.specW j) ∧ oracleLightDenseSpan r' (c.src2+l2wehS*j) l2wehS

/-! ## The parts -/

/-- (round, native L) One round of the walk: job `j = t-1-i`. -/
theorem l2wehRound_iends {lim : Limits} {P : Program} {d b : ℕ} {Mm k : ℕ} (c : L2welCfg Mm k)
    (E : L2welData) {μ0 : ℕ → ℤ} {live0 : Set ℤ}
    (hb1 : P[b+1]? = some (l2weGeoBody (b+3))) (hb3 : P[b+3]? = some log2Body)
    (hd : d+1 < lim.depth) (F : L2welWF lim c E μ0 live0) (H : L2wehWF c E μ0 live0)
    (hsp : c.rH+10+l2wehS*c.t ≤ lim.space) {i : ℕ} (hi : i < c.t) {σ : State} {r : Set ℤ} (h32 : σ.loc 32 = i)
    (hI : L2wehInv c μ0 live0 i σ r) :
    IEnds lim P d (l2wehRound b) σ r (l2wehRoundTime c (c.t-1-i)) fun σ' r' =>
      σ'.loc 32 = i ∧ L2wehInv c μ0 live0 (i+1) σ' r' := by
  sorry

/-- (walk, native S) The loop, from `L2wehInv 0` to `L2wehInv t`. -/
theorem l2wehWalk_iends {lim : Limits} {P : Program} {d b : ℕ} {Mm k : ℕ} (c : L2welCfg Mm k)
    (E : L2welData) {μ0 : ℕ → ℤ} {live0 : Set ℤ}
    (hb1 : P[b+1]? = some (l2weGeoBody (b+3))) (hb3 : P[b+3]? = some log2Body)
    (hd : d+1 < lim.depth) (F : L2welWF lim c E μ0 live0) (H : L2wehWF c E μ0 live0)
    (hsp : c.rH+10+l2wehS*c.t ≤ lim.space) {σ : State} {r : Set ℤ}
    (hI : L2wehInv c μ0 live0 0 σ r) :
    IEnds lim P d (Stmt.for 32 (v 8) (l2wehRound b)) σ r (l2wehWalkTime c) fun σ' r' =>
      L2wehInv c μ0 live0 c.t σ' r' := by
  sorry

set_option maxHeartbeats 4000000 in
/-- (record, native S) The record at `rH`. -/
theorem l2wehRec_iends {lim : Limits} {P : Program} {d : ℕ} {Mm kk : ℕ} (c : L2welCfg Mm kk)
    {σ : State} {r : Set ℤ} (hR : c.Regs σ)
    (h31 : σ.loc 31 = (((c.D.map (l2weBlk c.w)).sum : ℕ) : ℤ)) (h46 : σ.loc 46 = (c.stage : ℤ))
    (hsp : c.rH+10+l2wehS*c.t ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hhi : (c.hi : ℤ) ≤ lim.word) :
    IEnds lim P d l2wehRec σ r 80 fun σ' r' =>
      σ'.loc 0 = (c.rH : ℤ) ∧
      Seg σ'.mem c.rH [((c.rH+10 : ℕ) : ℤ),(c.src : ℤ),(c.w : ℤ),(c.t : ℤ),(c.base : ℤ),(c.hi : ℤ),
        (c.stage : ℤ),(c.width : ℤ),(c.src2 : ℤ),((c.src2+2*l2wehS*c.t : ℕ) : ℤ)] ∧
      oracleLightDenseSpan r' c.rH 10 ∧
      (∀ z, (z < c.rH ∨ c.rH+10 ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' := by

  obtain ⟨R1,R2,R3,R4,R5,R6,R7,R8,R11,R14,R17,R18,R21,R22,R26,R27,R29,R30⟩ := hR
  have wsp : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
  have W (x : ℕ) (hx : x ≤ lim.space) : (x : ℤ) ≤ lim.word := l2we_wle hx wsp
  have hS : l2wehS = 20 := rfl
  have hsp' : c.src2+l2wehS*c.t+109+10+l2wehS*c.t ≤ lim.space := hsp
  have h2S : 2*l2wehS*c.t = 2*(l2wehS*c.t) := by ring
  unfold l2wehRec
  refine IEnds.setG (x := 50) (ESR.addN (ESR.addN (ESR.var R27) (ESR.mulN (ESR.const (W l2wehS (by omega)))
    (ESR.var R8) (W _ (by omega))) (W _ (by omega))) (ESR.const (W 109 (by omega))) (W _ (by omega)))
    (by simp [Expr.cost]) fun σ1 h1 h2 h3 => ?_
  have h1' : σ1.loc 50 = (c.rH : ℤ) := h1
  have Vr (τ : State) (hτ : τ.loc = σ1.loc) (n : ℕ) (hn : n ≠ 50) (x : ℤ) (hx : σ.loc n = x) :
      τ.loc n = x := by rw [hτ, h2 n hn]; exact hx
  have A (i : ℕ) (hi : i < 10) (τ : State) (hτ : τ.loc = σ1.loc) (r' : Set ℤ) :
      ESR lim τ r' (v 50 +' k i) ((c.rH+i : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by rw [hτ]; exact h1')) (ESR.const (W i (by omega))) (W _ (by omega))
  refine IEnds.storeG (b := c.rH) (ESR.var h1') (ESR.addN (ESR.var h1') (ESR.const (W 10 (by omega)))
    (W _ (by omega))) (by omega) (by simp [Expr.cost]) fun σ2 p0 m0 o0 => ?_
  have q2 : σ2.loc = σ1.loc := p0
  refine IEnds.storeG (b := c.rH+1) (A 1 (by norm_num) σ2 q2 _)
    (ESR.var (Vr σ2 q2 5 (by norm_num) _ R5)) (by omega) (by simp [Expr.cost]) fun σ3 p1 m1 o1 => ?_
  have q3 : σ3.loc = σ1.loc := p1.trans q2
  refine IEnds.storeG (b := c.rH+2) (A 2 (by norm_num) σ3 q3 _)
    (ESR.var (Vr σ3 q3 6 (by norm_num) _ R6)) (by omega) (by simp [Expr.cost]) fun σ4 p2 m2 o2 => ?_
  have q4 : σ4.loc = σ1.loc := p2.trans q3
  refine IEnds.storeG (b := c.rH+3) (A 3 (by norm_num) σ4 q4 _)
    (ESR.var (Vr σ4 q4 8 (by norm_num) _ R8)) (by omega) (by simp [Expr.cost]) fun σ5 p3 m3 o3 => ?_
  have q5 : σ5.loc = σ1.loc := p3.trans q4
  refine IEnds.storeG (b := c.rH+4) (A 4 (by norm_num) σ5 q5 _)
    (ESR.var (Vr σ5 q5 29 (by norm_num) _ R29)) (by omega) (by simp [Expr.cost]) fun σ6 p4 m4 o4 => ?_
  have q6 : σ6.loc = σ1.loc := p4.trans q5
  refine IEnds.storeG (b := c.rH+5) (A 5 (by norm_num) σ6 q6 _)
    (show ESR lim σ6 _ (v 30 +' v 31) ((c.hi : ℕ) : ℤ) from ESR.addN (ESR.var (Vr σ6 q6 30 (by norm_num) _ R30)) (ESR.var (Vr σ6 q6 31 (by norm_num) _ h31)) hhi) (by omega) (by simp [Expr.cost]) fun σ7 p5 m5 o5 => ?_
  have q7 : σ7.loc = σ1.loc := p5.trans q6
  refine IEnds.storeG (b := c.rH+6) (A 6 (by norm_num) σ7 q7 _)
    (ESR.var (Vr σ7 q7 46 (by norm_num) _ h46)) (by omega) (by simp [Expr.cost]) fun σ8 p6 m6 o6 => ?_
  have q8 : σ8.loc = σ1.loc := p6.trans q7
  refine IEnds.storeG (b := c.rH+7) (A 7 (by norm_num) σ8 q8 _)
    (ESR.var (Vr σ8 q8 22 (by norm_num) _ R22)) (by omega) (by simp [Expr.cost]) fun σ9 p7 m7 o7 => ?_
  have q9 : σ9.loc = σ1.loc := p7.trans q8
  refine IEnds.storeG (b := c.rH+8) (A 8 (by norm_num) σ9 q9 _)
    (ESR.var (Vr σ9 q9 27 (by norm_num) _ R27)) (by omega) (by simp [Expr.cost]) fun σ10 p8 m8 o8 => ?_
  have q10 : σ10.loc = σ1.loc := p8.trans q9
  refine IEnds.storeG (b := c.rH+9) (A 9 (by norm_num) σ10 q10 _)
    (ESR.addN (ESR.var (Vr σ10 q10 27 (by norm_num) _ R27)) (ESR.mulN (ESR.const (W (2*l2wehS) (by omega))) (ESR.var (Vr σ10 q10 8 (by norm_num) _ R8)) (W _ (by omega))) (W _ (by omega))) (by omega) (by simp [Expr.cost]) fun σ11 p9 m9 o9 => ?_
  have q11 : σ11.loc = σ1.loc := p9.trans q10
  refine IEnds.l2vsSetL (ESR.var (show σ11.loc 50 = (c.rH : ℤ) by rw [q11]; exact h1')) (by simp [Expr.cost]) fun σ12 j1 j2 j3 => ?_
  have F : ∀ z, σ12.mem z = if c.rH ≤ z ∧ z < c.rH+10 then
      ([((c.rH+10 : ℕ) : ℤ),(c.src : ℤ),(c.w : ℤ),(c.t : ℤ),(c.base : ℤ),(c.hi : ℤ),(c.stage : ℤ),
        (c.width : ℤ),(c.src2 : ℤ),((c.src2+2*l2wehS*c.t : ℕ) : ℤ)] : List ℤ).getD (z-c.rH) 0
      else σ.mem z := by
    intro z
    rw [j3]
    by_cases g9 : z = c.rH+9
    · subst g9; rw [m9]; simp
    rw [o9 _ g9]
    by_cases g8 : z = c.rH+8
    · subst g8; rw [m8]; simp
    rw [o8 _ g8]
    by_cases g7 : z = c.rH+7
    · subst g7; rw [m7]; simp
    rw [o7 _ g7]
    by_cases g6 : z = c.rH+6
    · subst g6; rw [m6]; simp
    rw [o6 _ g6]
    by_cases g5 : z = c.rH+5
    · subst g5; rw [m5]; simp
    rw [o5 _ g5]
    by_cases g4 : z = c.rH+4
    · subst g4; rw [m4]; simp
    rw [o4 _ g4]
    by_cases g3 : z = c.rH+3
    · subst g3; rw [m3]; simp
    rw [o3 _ g3]
    by_cases g2 : z = c.rH+2
    · subst g2; rw [m2]; simp
    rw [o2 _ g2]
    by_cases g1 : z = c.rH+1
    · subst g1; rw [m1]; simp
    rw [o1 _ g1]
    by_cases g0 : z = c.rH
    · subst g0; rw [m0]; simp
    rw [o0 _ g0, h3, if_neg (by omega)]
  refine ⟨j1,?_,?_,fun z hz => by rw [F, if_neg (by omega)],fun z hz => by
    simp only [Set.mem_insert_iff]; tauto⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rw [F, if_pos (by omega)]
    interval_cases i <;> simp
  · intro i h0 h10
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n < 10 := by omega
    interval_cases n <;> simp

/-- (body, native M) The prelude, the walk and the record. -/
theorem l2wehBody_iends {lim : Limits} {P : Program} {d b : ℕ} {σ : State} {r : Set ℤ}
    {Mm k : ℕ} (c : L2welCfg Mm k) (E : L2welData) {s p lo K : ℕ}
    (hb1 : P[b+1]? = some (l2weGeoBody (b+3))) (hb3 : P[b+3]? = some log2Body)
    (hb4 : P[b+4]? = some pcClog4Body) (hb5 : P[b+5]? = some pcCeilBody) (hd : d+1 < lim.depth)
    (I : L2welIn lim c σ r E.act s p lo K) (F : L2welWF lim c E σ.mem r) (H : L2wehWF c E σ.mem r)
    (hsp : c.rH+10+l2wehS*c.t ≤ lim.space) :
    IEnds lim P d (l2wehBody b) σ r (l2wehBodyTime c K) (L2wehBodyOut c σ r) := by
  sorry

/-- The need of the header: the lists' word and depth. The cells cover the record and also a
gap of `S·t` above it, so that `org = spc+2S·t < fr'+S·t` fits in a word. -/
def l2wehNeed (pars : List ℕ) : Need :=
  ⟨4*(2^l2weWid pars)^2+4*2^l2weWid pars+16,2048*2^l2weWid pars,3⟩

theorem l2wehNeed_of (h : PolyNeedN l2welNeed) : PolyNeedN l2wehNeed := by
  obtain ⟨s,k,hs⟩ := h
  refine ⟨s+11,k,fun ps => ?_⟩
  obtain ⟨h1,h2,h3⟩ := hs ps
  simp only [l2welNeed] at h1 h2 h3
  have e : polyBound (s+11) k ps = 2048*polyBound s k ps := by
    unfold polyBound; rw [pow_add]; ring
  simp only [l2wehNeed]
  refine ⟨?_,?_,?_⟩ <;> rw [e] <;> omega

/-- `L2WELists` with its witnesses named. -/
def L2wehListsAt (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
    (r fr pr bt lt src r₀ : ℕ) (D : List (L2WJob (mid x hp) (outer x hp)))
    (aPtr bPtr reqPtr offPtr : ℕ → ℕ) : Prop :=
  L2welPanelsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr offPtr ∧
  ∀ j : Fin D.length, ∀ i < l2weCnt D[j],
    mem (reqPtr j+i) = l2weReq x hp plan D[j] i ∧
    mem (offPtr j+i) = l2weOff x hp (l2weWid (foldedScratchOracleTask.pars x)) (l2Packed x hp plan) D j D[j] i

theorem l2wehLists_unpack {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : L2WELists ps lim x hp hn source plan gh mem live r fr) :
    ∃ (pr bt lt src r₀ : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))) (aPtr bPtr reqPtr offPtr : ℕ → ℕ),
      L2wehListsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr
        offPtr := by
  obtain ⟨h1,h2,pr,bt,lt,src,r₀,D,aPtr,bPtr,reqPtr,offPtr,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := h
  exact ⟨pr,bt,lt,src,r₀,D,aPtr,bPtr,reqPtr,offPtr,⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩,h12⟩

/-- (decode, glue M) The configuration, the data, the prelude and walk facts, the header facts. -/
theorem l2weh_decode {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr pr bt lt src r₀ d : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    {aPtr bPtr reqPtr offPtr : ℕ → ℕ}
    (hP : L2wehListsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr
      offPtr)
    (hOk : (l2wehNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    ∃ (c : L2welCfg (mid x hp) (outer x hp)) (E : L2welData) (s p lo K : ℕ),
      c.r = r ∧ c.fr = fr ∧ c.pr = pr ∧ c.lay = gh.lay ∧ c.src = src ∧ c.D = D ∧
      c.w = l2weWid (foldedScratchOracleTask.pars x) ∧ c.copies = l2Copies x hp plan ∧
      c.width = l2Packed x hp plan ∧ K ≤ 11*mid x hp+1 ∧
      L2welIn lim c ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live E.act s p lo K ∧ L2welWF lim c E mem live ∧
      L2wehWF c E mem live ∧
      c.rH+10+l2wehS*c.t ≤ fr+(l2wehNeed (foldedScratchOracleTask.pars x)).cells := by
  sorry

/-- (post, glue L) The output of the body gives `L2WEmitted`, with the ghost tiles of
`frontierL2WE_tiles` at `spec = rH+19`. -/
theorem l2weh_post {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr pr bt lt src r₀ : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    {aPtr bPtr reqPtr offPtr : ℕ → ℕ}
    (hTiles : type_of% @frontierL2WE_tiles)
    (hP : L2wehListsAt ps lim x hp hn source plan gh mem live r fr pr bt lt src r₀ D aPtr bPtr reqPtr
      offPtr)
    (hword : ((4*(2^l2weWid (foldedScratchOracleTask.pars x))^2+4*2^l2weWid (foldedScratchOracleTask.pars x)+16 : ℕ) : ℤ) ≤ lim.word)
    (c : L2welCfg (mid x hp) (outer x hp)) (hr : c.r = r) (hfr : c.fr = fr) (hsrc : c.src = src)
    (hD : c.D = D) (hw : c.w = l2weWid (foldedScratchOracleTask.pars x))
    (hwd : c.width = l2Packed x hp plan)
    {σ' : State} {live' : Set ℤ}
    (hOut : L2wehBodyOut c ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live σ' live') :
    L2WEmitted ps l2weW lim x hp hn source plan gh σ'.mem live' c.rH (c.rH+10) := by
  sorry

/-! ## Composition (proved) -/

set_option maxHeartbeats 4000000 in
/-- (composition) `frontierL2WE_header` from the parts and the tiles. -/
theorem frontierL2WE_header_of (hTiles : type_of% @frontierL2WE_tiles)
    (hBody : type_of% @l2wehBody_iends) (hDec : type_of% @l2weh_decode)
    (hPost : type_of% @l2weh_post) (hClk : type_of% @l2wel_clockFits)
    (hNeed : type_of% @l2welNeed_poly) :
    type_of% @frontierL2WE_header := by
  intro ps hPanel
  obtain ⟨Kc,Nc,g,hC⟩ := hClk ps.pairC hPanel
  refine ⟨{
    lib := l2wehLib
    entry := 0
    K := Kc
    N := Nc
    g := g
    need := l2wehNeed
    need_poly := l2wehNeed_of hNeed
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hb0,hb1,hb2,hb3,hb4,hb5⟩ := l2wehLib_get hInst
  obtain ⟨pr,bt,lt,src,r₀,D,aPtr,bPtr,reqPtr,offPtr,hP⟩ := l2wehLists_unpack hPre
  obtain ⟨c,E,s,p,lo,K,cr,cfr,cpr,clay,csrc,cD,cw,ccop,cwd,hK,I,F,H,hcells⟩ := hDec hP hOk
  have hd : d+1 < lim.depth := by have := hOk.depth; simp only [l2wehNeed] at this; omega
  have hsp : c.rH+10+l2wehS*c.t ≤ lim.space := by have := hOk.cells; omega
  have hR := hBody (P := P) (d := d) (b := base) (σ := ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩) (r := live)
    c E hb1 hb3 hb4 hb5 hd I F H hsp
  obtain ⟨σ',t,live',hExec,ht,hOut⟩ := hR
  have hPG : PlanGood x hp plan ps.pairC := hP.1.1.1.2.2.1
  have hPO : L2WPlanOut x hp hn source plan D := by
    obtain ⟨⟨-,-,-,-,-,-,⟨-,-,-,hPan,-⟩,-⟩,-⟩ := hP
    rcases hPan with h0|⟨inst,hW,hG,-⟩
    · exact Or.inl h0
    · exact Or.inr ⟨inst,hW,hG⟩
  have hTime := hC x hp hn source plan D hPG hPO
  have hBT := (l2wehBodyTime_le c K).trans (l2welBodyTime_le c K)
  have ht' : c.t = D.length := by rw [L2welCfg.t,cD]
  have hDT : l2welDTime c.D = l2welDTime D := by rw [cD]
  rw [ccop,ht',hDT] at hBT
  have hword : ((4*(2^l2weWid (foldedScratchOracleTask.pars x))^2+4*2^l2weWid (foldedScratchOracleTask.pars x)+16 : ℕ) : ℤ) ≤ lim.word := by
    exact hOk.word
  obtain ⟨o0,oseg,ospan,olow,olive,ojobs⟩ := hOut
  have hfr : c.fr ≤ c.rH := by unfold L2welCfg.rH L2welCfg.src2 L2welCfg.G; omega
  refine ⟨_,by simpa using hb0,σ',t,live',c.rH,c.rH+10,?_,hExec,o0,by omega,
    by omega,by omega,?_,?_,?_,?_⟩
  · have : t ≤ 12*mid x hp+10*(11*mid x hp+1)+60*l2Copies x hp plan+60*D.length+1200+l2welDTime D := by
      omega
    exact this.trans hTime
  · simpa using oseg 0 (by simp)
  · have := ospan 0 (le_refl _) (by norm_num); simpa using this
  · intro z hz; rw [olow z (by omega)]
  · exact hPost hTiles hP hword c cr cfr csrc cD cw cwd ⟨o0,oseg,ospan,olow,olive,ojobs⟩


end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitHeaderWalk` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit header: the walk and the body

`l2wehWalk_done` and `l2wehBody_done` prove the parts `l2wehWalk_iends` and `l2wehBody_iends`;
the round (`l2wehRound_iends`) stays a hypothesis of the walk.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `L2wehInv` ignores register `32`. -/
theorem L2wehInv.upd32 {Mm kk : ℕ} {c : L2welCfg Mm kk} {μ0 : ℕ → ℤ} {live0 : Set ℤ} {i : ℕ}
    {σ : State} {r : Set ℤ} (z : ℤ) (h : L2wehInv c μ0 live0 i σ r) :
    L2wehInv c μ0 live0 i { σ with loc := Function.update σ.loc 32 z } r := by
  obtain ⟨hR,h31,h46,h47,rest⟩ := h
  refine ⟨hR.of fun y hy _ _ _ _ _ _ _ _ _ _ _ _ => by simp [Function.update_apply,show y ≠ 32 by omega],
    by simp [Function.update_apply,h31],by simp [Function.update_apply,h46],
    by simp [Function.update_apply,h47],rest⟩

/-- The walk facts only read memory below `fr`. -/
theorem L2welWF.l2wehMove {lim : Limits} {Mm kk : ℕ} {c : L2welCfg Mm kk} {E : L2welData}
    {μ μ' : ℕ → ℤ} {live live' : Set ℤ} (F : L2welWF lim c E μ live)
    (hμ : ∀ z < c.fr, μ' z = μ z) (hl : live ⊆ live') : L2welWF lim c E μ' live' := by
  obtain ⟨row,rowL,htab,grp,srcL,hsrc,rows,cols,c1lt,lens,hlen,pos,runs1,sw,wO,bits,wGeo,wTop,wOff,
    wQ,wReq,hsp⟩ := F
  refine ⟨fun j hj => ?_,fun j hj q hq => hl (rowL j hj q hq),htab,fun j hj => ?_,
    fun j hj => ⟨hl (srcL j hj).1,hl (srcL j hj).2⟩,hsrc,fun j hj a ha => ?_,fun j hj b hb => ?_,c1lt,
    fun q hq => ?_,hlen,pos,runs1,sw,wO,bits,wGeo,wTop,wOff,wQ,wReq,hsp⟩
  · have e := row j hj
    rw [hμ (c.tab+8*j) (by omega),hμ (c.tab+8*j+1) (by omega),hμ (c.tab+8*j+2) (by omega),
      hμ (c.tab+8*j+3) (by omega),hμ (c.tab+8*j+4) (by omega),hμ (c.tab+8*j+5) (by omega)]
    exact e
  · obtain ⟨g4,g5,l4,l5,g6⟩ := grp j hj
    rw [hμ (E.gp j+4) (by omega),hμ (E.gp j+5) (by omega)]
    exact ⟨g4,g5,hl l4,hl l5,g6⟩
  · obtain ⟨e,l,b⟩ := rows j hj a ha
    rw [hμ _ b]; exact ⟨e,hl l,b⟩
  · obtain ⟨e0,e1,e2,l0,l1,l2,b2⟩ := cols j hj b hb
    rw [hμ (E.cp j+3*b) (by omega),hμ (E.cp j+3*b+1) (by omega),hμ (E.cp j+3*b+2) (by omega)]
    exact ⟨e0,e1,e2,hl l0,hl l1,hl l2,b2⟩
  · obtain ⟨e,l⟩ := lens q hq
    rw [hμ (c.lengths+q) (by omega)]; exact ⟨e,hl l⟩

theorem L2wehWF.l2wehMove {Mm kk : ℕ} {c : L2welCfg Mm kk} {E : L2welData}
    {μ μ' : ℕ → ℤ} {live live' : Set ℤ} (H : L2wehWF c E μ live)
    (hμ : ∀ z < c.fr, μ' z = μ z) (hl : live ⊆ live') : L2wehWF c E μ' live' := by
  refine ⟨fun j hj => ?_⟩
  obtain ⟨e,l,b,s⟩ := H.start j hj
  rw [hμ (E.gp j+8) (by omega)]; exact ⟨e,hl l,b,s⟩

theorem L2welCfg.specW_length_le {Mm kk : ℕ} (c : L2welCfg Mm kk) (j : ℕ) :
    (c.specW j).length ≤ l2wehS := by
  unfold L2welCfg.specW
  cases c.D[j]? <;> simp [l2weSpecWords, l2wehS]

/-- (walk) from the round. -/
theorem l2wehWalk_of (hRound : type_of% @l2wehRound_iends) : type_of% @l2wehWalk_iends := by
  intro lim P d b Mm kk c E μ0 live0 hb1 hb3 hd F H hsp σ r hI
  have hL : c.L = c.fr+c.copies+5+4*c.t := c.L_eq
  have htw : (c.t : ℤ) ≤ lim.word := by
    have h1 := F.hsp
    have : c.t ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) F.sw
  refine IEnds.forVar (fun j σ r => L2wehInv c μ0 live0 j σ r) c.t
    (fun j => l2wehRoundTime c (c.t-1-j)) (hI.upd32 0)
    (fun j σ r hj h32 hI => (hRound c E hb1 hb3 hd F H hsp hj h32 hI).mono le_rfl
      fun σ' r' h => ⟨h.1,h.2.upd32 _⟩) (fun σ r _ h => h) (fun j σ r _ _ hI => ?_) htw ?_
  · obtain ⟨hR,-⟩ := hI
    obtain ⟨-,-,-,-,-,-,-,h8,-⟩ := hR
    exact ESR.var h8
  · have e : ∑ j ∈ Finset.range c.t, ((v 8).cost+l2wehRoundTime c (c.t-1-j)+7) =
        ∑ j ∈ Finset.range c.t, (l2wehRoundTime c j+8) := by
      rw [← Finset.sum_range_reflect (fun j => l2wehRoundTime c j+8) c.t]
      exact Finset.sum_congr rfl fun j _ => by simp only [Expr.cost]; omega
    rw [e]; unfold l2wehWalkTime; simp only [Expr.cost]; omega

theorem l2wehWalk_done : type_of% @l2wehWalk_iends := l2wehWalk_of l2wehRound_iends

set_option maxHeartbeats 4000000 in
/-- (body) from the walk. -/
theorem l2wehBody_of (hWalk : type_of% @l2wehWalk_iends) : type_of% @l2wehBody_iends := by
  intro lim P d b σ r Mm kk c E s p lo K hb1 hb3 hb4 hb5 hd I F H hsp
  unfold l2wehBody l2wehBodyTime
  refine IEnds.seq (l2welPreTime c K) (l2welPre_iends c hb4 hb5 (by omega) I) ?_ (by omega)
  rintro σ1 r1 ⟨R,h28,h31,hpre,hlow,hsub,hlive⟩
  have R' := R
  obtain ⟨R1,R2,R3,R4,R5,R6,R7,R8,R11,R14,R17,R18,R21,R22,R26,R27,R29,R30⟩ := R'
  have hb : (c.base : ℤ)-(c.width : ℤ) = (c.stage : ℤ) := by
    simp only [L2welCfg.base,L2welCfg.stage]; push_cast; ring
  have hst : c.stage ≤ c.P0+(c.D.map (l2weBlk c.w)).sum := by
    unfold L2welCfg.stage L2welCfg.P0 L2welCfg.base; omega
  have hstW : (c.stage : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hst) F.wTop
  have h0W : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by positivity) hstW
  refine IEnds.setG (x := 46) (ESR.sub (ESR.var R29) (ESR.var R22)
    (by rw [hb,abs_of_nonneg (by positivity)]; exact hstW)) (by simp only [Expr.cost]; omega) fun σ2 f1 f2 f3 => ?_
  refine IEnds.setG (x := 47) (ESR.const h0W) (by simp only [Expr.cost]; omega) fun σ3 g1 g2 g3 => ?_
  have ht : c.t = c.D.length := rfl
  have hI0 : L2wehInv c σ1.mem r1 0 σ3 r1 := by
    refine ⟨R.of fun y hy _ _ _ _ _ _ _ _ _ _ _ _ => by rw [g2 y (by omega),f2 y (by omega)],?_,?_,?_,
      subset_refl _,fun z _ => by rw [g3,f3],fun j hj1 hj2 => by omega⟩
    · rw [g2 31 (by norm_num),f2 31 (by norm_num),h31]; simp [ht]
    · rw [g2 46 (by norm_num),f1,hb]
    · rw [g1]; simp [ht]
  have F1 := F.l2wehMove (fun z hz => hlow z (Or.inl hz)) hsub
  have H1 := H.l2wehMove (fun z hz => hlow z (Or.inl hz)) hsub
  refine IEnds.seq (l2wehWalkTime c) (hWalk c E hb1 hb3 hd F1 H1 hsp hI0) ?_ (by simp only [Expr.cost]; omega)
  rintro σ4 r4 ⟨hR4,h31',h46',h47',hl4,hm4,hj4⟩
  have h31'' : σ4.loc 31 = (((c.D.map (l2weBlk c.w)).sum : ℕ) : ℤ) := by rw [h31']; simp
  refine (l2wehRec_iends c hR4 h31'' h46' hsp F.sw F.wTop).mono (by simp only [Expr.cost]; omega) ?_
  rintro σ5 r5 ⟨o0,oseg,ospan,olow,olive⟩
  have hfr : c.fr+c.copies+1 ≤ c.G := le_refl _
  have hS2 : c.rH = c.src2+l2wehS*c.t+109 := rfl
  have hG2 : c.src2 = c.G+4 := rfl
  refine ⟨o0,oseg,ospan,fun z hz => ?_,fun z hz => olive (hl4 (hsub hz)),fun j hj => ?_⟩
  · rw [olow z (Or.inl (by omega)),hm4 z (Or.inl (by omega)),hlow z (Or.inl hz)]
  · obtain ⟨hs,hsp'⟩ := hj4 j (by omega) hj
    have hlen := c.specW_length_le j
    have hjt : l2wehS*j+l2wehS ≤ l2wehS*c.t := by
      have : j+1 ≤ c.t := hj
      calc l2wehS*j+l2wehS = l2wehS*(j+1) := by ring
        _ ≤ l2wehS*c.t := Nat.mul_le_mul_left _ this
    refine ⟨fun i hi => ?_,fun i h0 h1 => olive (hsp' i h0 h1)⟩
    rw [olow _ (Or.inl (by omega))]
    exact hs i hi

theorem l2wehBody_done : type_of% @l2wehBody_iends := l2wehBody_of l2wehWalk_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_EmitListsGlueClockMid` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit lists glue: `mid` and the copies fit the envelope
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem l2wel_regular_facts {N : ℕ} {pars : List ℕ} (hReg : h2Regular (max N 2) pars) :
    h2Regular N pars ∧ 2 ≤ parN pars ∧ 1 ≤ parS pars ∧ parS pars ≤ parN pars ∧
      parP pars ≤ parN pars ∧ h2Mid pars ≤ h2Env pars := by
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  have hN' : N ≤ parN pars := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ parN pars := (le_max_right _ _).trans hN
  set n := parN pars with hn
  set s := parS pars with hsdef
  set p := parP pars with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨_,_,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hs1 hsn
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hMl : h2Mid pars ≤ Nat.log 2 n+1 := by
    change Nat.clog 4 (s*p) ≤ Nat.log 2 n+1
    have hsp : 1 ≤ s*p := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hM4 := c6_four_pow_clog_le _ hsp
    have h1 : n < 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(Nat.log 2 n+1) := by
      calc n*n < 2^(Nat.log 2 n+1)*2^(Nat.log 2 n+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(Nat.log 2 n+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^(Nat.clog 4 (s*p)) < 4^(Nat.log 2 n+2) := by
      calc 4^(Nat.clog 4 (s*p)) ≤ 4*(s*p) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(Nat.log 2 n+1) := by omega
        _ = 4^(Nat.log 2 n+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  have hlog : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
  have hU := h2EnvU_le pars
  have hU2 : n^2 ≤ h2EnvU pars := by
    unfold h2EnvU
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hn2 : n ≤ n^2 := by nlinarith
  exact ⟨⟨hN',hs,hp2,hpb⟩,hN2,hs1,hsn,hpn,by omega⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2wel_regular_facts

end

-- ported by pkg/scripts/port.py

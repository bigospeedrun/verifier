module

public import Submission.M138
public import Submission.M167
public import Submission.M170
public import Submission.M189
public meta import Submission.M3
public import Submission.M346
public import Submission.M351
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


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
# W16(a) affine kind RAM: the cost of the parts (`ModSr2LayAffineKindRamCost`)

Prefix `sr2lakec`. The cost field of `Sr2lvkpRam` for the kind procedures of `sr2lake2Parts`:
`nd · rad · (Tpe' + 1) + Tdm' + Tfr' + Ted' + Ttu' ≤ sr2lcPow C K N (F − d + kη η)` for
`0 < η ≤ ηmax`, where `X' = Tpar + X + 12 d + 2 m + O(1)` (`Sr2lkrwParts.kindRam`).

* `Tpar = sr2lake1T` is polylogarithmic (`sr2lakec_T1_le`).
* pe: `Tpe ≤ C (NTb + Isz + 1) Sz^K` (`Sr2lake0Pe.hT`), `nd ≤ c (T + 1)² labS`, `rad ≤ 272 Wc!`,
  `NTb ≤ KEY²`, `labS ≤ KEY`, `KEY ≤ N^{k + η/δ}` (`sr2lakrk_key_exp`, `sr2lakrk_pow`),
  `Isz ≤ N^{R+B−G+2η} + N^{A+η} + N^{B+η}`; the margins come from `Sr2StateInv`
  (`k + d ≤ 1/3`, `A, B > 3/4`, `R > 1/3`).
* The consumers: their package `cost` fields.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSectionVars false

/-! ## 1. Layout bounds -/

section Lay

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- `KEY = labS · labT · 17^dX · 17^dZ`. -/
def sr2lakecKey (lay : Sr2lakLay) : ℕ := lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ

theorem sr2lakec_labS_pos (lay : Sr2lakLay) : 1 ≤ lay.labS := by
  unfold Sr2lakLay.labS; exact Nat.succ_le_of_lt (by positivity)

theorem sr2lakec_labS_le (lay : Sr2lakLay) : lay.labS ≤ sr2lakecKey lay := by
  unfold sr2lakecKey
  have h1 : 1 ≤ lay.labT := by unfold Sr2lakLay.labT; exact Nat.succ_le_of_lt (by positivity)
  have h2 : 1 ≤ 17 ^ lay.dX := Nat.one_le_pow _ _ (by norm_num)
  have h3 : 1 ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
  calc lay.labS = lay.labS * 1 * 1 * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) h3

theorem sr2lakec_ntb_le (lay : Sr2lakLay) : sr2lagNTb lay ≤ sr2lakecKey lay * sr2lakecKey lay := by
  unfold sr2lagNTb sr2lakecKey
  have h2 : 1 ≤ 17 ^ lay.dX := Nat.one_le_pow _ _ (by norm_num)
  have h3 : 1 ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
  have e : lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ =
      (lay.labS * lay.labT * 1 * 1) * (lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ) := by ring
  rw [e]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3)

/-- **`Sz ≤ 12 T + 2`**, `T = Wc · nB`. -/
theorem sr2lakec_sz_le :
    sr2lakqSz (sr2lakLay L n η N es) ≤
      12 * (sr2lakzwWc L n * (sr2lakLay L n η N es).nB) + 2 := by
  set lay := sr2lakLay L n η N es with hlay
  set W := sr2lakzwWc L n
  set T := W * lay.nB with hT
  have hW1 : 1 ≤ W := by unfold W sr2lakzwWc; omega
  have hge := sr2lakzw_Wc_ge L n
  have tl : ∀ f : Sr2lakTy → ℕ, (∀ j : Fin L.nb, f (sr2lakTy L n j) ≤ W) → lay.tot f ≤ T :=
    fun f hf => sr2lakzw_tot_le L n η N es f hf
  have hmF : lay.mF ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hmO : lay.mO ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hSP : lay.SP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hAP : lay.AP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRL : lay.RL ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hTP : lay.TP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRT : lay.RT ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRHO : lay.RHO ≤ T := tl _ fun j => by
    have := hge j; unfold sr2lakzwWt at this; show (sr2lakTy L n j).rho ≤ W; omega
  have hdX : lay.dX ≤ T := sr2lakzw_blk_le L n η N es (sr2lakDXk L n) fun j => by
    have := hge j; omega
  have hdZ : lay.dZ ≤ T := sr2lakzw_blk_le L n η N es (sr2lakDZk L n) fun j => by
    have := hge j; omega
  have hnB : lay.nB ≤ T := Nat.le_mul_of_pos_left _ hW1
  unfold sr2lakqSz
  omega

set_option maxHeartbeats 1000000 in
/-- **`nd ≤ (10 + 2^W (1 + W)) (T + 1)² labS`**. -/
theorem sr2lakec_nd_le :
    sr2lagND (sr2lakLay L n η N es) ≤
      (10 + 2 ^ sr2lakzwWc L n * (1 + sr2lakzwWc L n)) *
        (sr2lakzwWc L n * (sr2lakLay L n η N es).nB + 1) ^ 2 *
        (sr2lakLay L n η N es).labS := by
  set lay := sr2lakLay L n η N es with hlay
  set W := sr2lakzwWc L n
  set T := W * lay.nB with hT
  have hW1 : 1 ≤ W := by unfold W sr2lakzwWc; omega
  have hge := sr2lakzw_Wc_ge L n
  have tl : ∀ f : Sr2lakTy → ℕ, (∀ j : Fin L.nb, f (sr2lakTy L n j) ≤ W) → lay.tot f ≤ T :=
    fun f hf => sr2lakzw_tot_le L n η N es f hf
  have hmF : lay.mF ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hSP : lay.SP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hAP : lay.AP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRL : lay.RL ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hTP : lay.TP ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRT : lay.RT ≤ T := tl _ fun j => by have := hge j; unfold sr2lakzwWt at this; omega
  have hRHO : lay.tot (·.rho) ≤ T := tl _ fun j => by
    have := hge j; unfold sr2lakzwWt at this; show (sr2lakTy L n j).rho ≤ W; omega
  have hFF : lay.tot (fun τ => 1 + τ.nF) ≤ T := tl _ fun j => by
    have := hge j; unfold sr2lakzwWt at this; omega
  have hdX : lay.dX ≤ T := sr2lakzw_blk_le L n η N es (sr2lakDXk L n) fun j => by
    have := hge j; omega
  have hdZ : lay.dZ ≤ T := sr2lakzw_blk_le L n η N es (sr2lakDZk L n) fun j => by
    have := hge j; omega
  have hOF : lay.tot (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO)) ≤ 2 ^ W * (1 + W) * lay.nB :=
    sr2lakzw_tot_le L n η N es _ fun j => by
      have := hge j; unfold sr2lakzwWt at this
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega)
  have hnB : lay.nB ≤ T := Nat.le_mul_of_pos_left _ hW1
  have hdIn : lay.dIn ≤ 7 * T := by unfold Sr2lakLay.dIn; omega
  have e : sr2lagND lay = lay.mF * lay.dX + lay.tot (·.rho) * lay.dIn + lay.SP * lay.dX +
      lay.labS * lay.tot (fun τ => 1 + τ.nF) +
      lay.tot (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO)) := rfl
  rw [e]
  clear e
  have hl := sr2lakec_labS_pos lay
  have hT1 : T ≤ T + 1 := Nat.le_succ T
  have sq : (T + 1) ^ 2 = (T + 1) * (T + 1) := by ring
  have a1 : lay.mF * lay.dX ≤ (T + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (hmF.trans hT1) (hdX.trans hT1)
  have a2 : lay.tot (·.rho) * lay.dIn ≤ 7 * (T + 1) ^ 2 := by
    rw [sq]
    calc lay.tot (·.rho) * lay.dIn ≤ (T + 1) * (7 * (T + 1)) :=
          Nat.mul_le_mul (hRHO.trans hT1) (hdIn.trans (by omega))
      _ = 7 * ((T + 1) * (T + 1)) := by ring
  have a3 : lay.SP * lay.dX ≤ (T + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (hSP.trans hT1) (hdX.trans hT1)
  have hT2 : T + 1 ≤ (T + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have a4 : lay.labS * lay.tot (fun τ => 1 + τ.nF) ≤ lay.labS * (T + 1) ^ 2 :=
    Nat.mul_le_mul_left _ ((hFF.trans hT1).trans hT2)
  have a5 : lay.tot (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO)) ≤
      2 ^ W * (1 + W) * (T + 1) ^ 2 * lay.labS := by
    refine hOF.trans ?_
    calc 2 ^ W * (1 + W) * lay.nB ≤ 2 ^ W * (1 + W) * (T + 1) ^ 2 :=
          Nat.mul_le_mul_left _ ((hnB.trans hT1).trans hT2)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have b : (T + 1) ^ 2 ≤ lay.labS * (T + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have e2 : (10 + 2 ^ W * (1 + W)) * (T + 1) ^ 2 * lay.labS =
      10 * (lay.labS * (T + 1) ^ 2) + 2 ^ W * (1 + W) * (T + 1) ^ 2 * lay.labS := by ring
  rw [e2]
  linarith

end Lay

/-! ## 2. `sr2lcPow` algebra and polylog bounds -/

theorem sr2lakec_mul {N : ℕ} (hN : 1 ≤ N) (C1 C2 : ℝ) (K1 K2 : ℕ) (r1 r2 : ℚ) :
    sr2lcPow C1 K1 N r1 * sr2lcPow C2 K2 N r2 = sr2lcPow (C1 * C2) (K1 + K2) N (r1 + r2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold sr2lcPow
  rw [Rat.cast_add, Real.rpow_add hN0, pow_add]
  ring

theorem sr2lakec_le {N : ℕ} (hN : 1 ≤ N) {C C' : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C') {K K' : ℕ}
    (hK : K ≤ K') {r r' : ℚ} (hr : r ≤ r') : sr2lcPow C K N r ≤ sr2lcPow C' K' N r' := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 1 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have h1 := sr2lcPow_mono hC K hN hr
  refine h1.trans ?_
  unfold sr2lcPow
  have hp : (Real.log (N : ℝ) + 1) ^ K ≤ (Real.log (N : ℝ) + 1) ^ K' := pow_le_pow_right₀ hx hK
  have hq : 0 ≤ (N : ℝ) ^ ((r' : ℚ) : ℝ) := by positivity
  have hp0 : 0 ≤ (Real.log (N : ℝ) + 1) ^ K := by positivity
  have := mul_le_mul hCC hp hp0 (hC.trans hCC)
  exact mul_le_mul_of_nonneg_right this hq

theorem sr2lakec_nonneg {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 ≤ C) (K : ℕ) (r : ℚ) :
    0 ≤ sr2lcPow C K N r := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  unfold sr2lcPow; positivity


/-- `log₂ N + 1 ≤ 4 (log N + 1)`. -/
theorem sr2lakec_log2 {N : ℕ} (hN : 1 ≤ N) :
    ((Nat.log2 N : ℕ) : ℝ) + 1 ≤ 4 * (Real.log (N : ℝ) + 1) := by
  have h := sr2so_log2_le hN
  have h1 : ((Nat.log2 N : ℕ) : ℝ) ≤ ((max 1 (Nat.log2 N) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  have h2 : (1 : ℝ) ≤ ((max 1 (Nat.log2 N) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  linarith

/-- A polylog bound `u ≤ a (log₂ N + 1)` raised to `K`. -/
theorem sr2lakec_polylog {N : ℕ} (hN : 1 ≤ N) {u a : ℕ} (hu : u ≤ a * (Nat.log2 N + 1))
    (c K : ℕ) : ((c * u ^ K : ℕ) : ℝ) ≤ sr2lcPow ((c : ℝ) * (4 * a) ^ K) K N 0 := by
  have hl := sr2lakec_log2 hN
  have hu' : (u : ℝ) ≤ (4 * a) * (Real.log (N : ℝ) + 1) := by
    have : (u : ℝ) ≤ (a : ℝ) * ((Nat.log2 N : ℕ) + 1) := by exact_mod_cast hu
    nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  unfold sr2lcPow
  simp only [Rat.cast_zero, Real.rpow_zero, mul_one]
  push_cast
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu' K) (by positivity)

/-! ## 3. The time of the param block -/

/-- **`Tpar` is polylogarithmic.** -/
theorem sr2lakec_T1_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) (m CL KL : ℕ) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lake1T L n η m CL KL N es ≤
      (sr2lakruC L n η m CL + CL + sr2lakruAL (sr2lake1Ss L n η) + 3 * m + 240) *
        (Nat.log2 N + es.sum + 2) ^ (KL + 1) := by
  have h1 := sr2lakru_T_le hk hL n hη m CL KL hdom
  obtain ⟨hde, h1'⟩ := sr2lakru_lf0 hL hdom
  have hs := sr2lake1_shape L n η
  have hlin := sr2lakru_linT_le (sr2lvkdqLf0 L N es) hde h1' (Nat.log2 N) (sr2lake1Ss L n η)
    (fun s h => ⟨hs.p s h, hs.q s h⟩)
  have h0 : sr2lkriTL 0 [] (sr2lnkrqG0 L (sr2lake1Ss L n η) N es) = 0 := rfl
  unfold sr2lake1T sr2lake1ZT sr2lnkrqT
  rw [h0]
  have hlog : srLog2Steps N ≤ 65 * (Nat.log2 N + 1) := by unfold srLog2Steps; omega
  generalize sr2lakrvT L n η m CL KL N es = TV at h1 ⊢
  generalize sr2lvkdrLinT (sr2lvkdqLf0 L N es) (Nat.log2 N) (sr2lake1Ss L n η) = TLn at hlin ⊢
  generalize srLog2Steps N = TL2 at hlog ⊢
  generalize sr2lakruAL (sr2lake1Ss L n η) = A1 at hlin ⊢
  generalize sr2lakruC L n η m CL = C0 at h1 ⊢
  generalize hu : Nat.log2 N + es.sum + 2 = u at h1
  have hnu : Nat.log2 N + 1 ≤ u := by omega
  generalize Nat.log2 N = l at hlin hlog hnu
  have hpow : u ≤ u ^ (KL + 1) := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ (KL + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow1 : u ^ KL ≤ u ^ (KL + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1u : 1 ≤ u ^ (KL + 1) := Nat.one_le_pow _ _ (by omega)
  have e1 : A1 * (l + 1) ≤ A1 * u ^ (KL + 1) := Nat.mul_le_mul_left _ (hnu.trans hpow)
  have e4 : 65 * (l + 1) ≤ 65 * u ^ (KL + 1) := Nat.mul_le_mul_left _ (hnu.trans hpow)
  have e5 : CL * u ^ KL ≤ CL * u ^ (KL + 1) := Nat.mul_le_mul_left _ hpow1
  have e6 : ∀ c : ℕ, c ≤ c * u ^ (KL + 1) := fun c => Nat.le_mul_of_pos_right _ h1u
  have e7 := e6 (3 * m); have e10 := e6 240
  nlinarith

/-! ## 4. Exponent margins (from `Sr2StateInv`, mixed over the blocks) -/

/-- Per-block margins. -/
theorem sr2lakec_blk_marg {b : Sr2Block} {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : b.lrec = .affine a pw) (hb : Sr2BlockOK b) :
    0 ≤ sr2stBlockK b ∧
    3 * sr2stBlockK b + sr2LSlack ≤ sr2fsF b.s - b.d ∧
    sr2stBlockK b + (b.s.R + b.s.B - b.s.G) + sr2LSlack ≤ sr2fsF b.s - b.d ∧
    sr2stBlockK b + b.s.A + sr2LSlack ≤ sr2fsF b.s - b.d ∧
    sr2stBlockK b + b.s.B + sr2LSlack ≤ sr2fsF b.s - b.d ∧
    0 ≤ b.s.R ∧ 0 ≤ b.s.A ∧ 0 ≤ b.s.B - b.s.G ∧ 0 ≤ b.s.B := by
  have hA := sr2la_affOK_of_blockOK hb hr
  have hσ := sr2LSlack_pos
  have h1 := hA.state.dk; have h2 := hA.state.w_lt; have h3 := hA.state.d_pos
  have h4 := hA.state.k_pos; have h5 := hA.state.A_gt; have h6 := hA.state.B_gt
  have h7 := hA.state.RG; have h8 := hA.state.G_lt; have h9 := hA.state.G_nonneg
  have h10 := hA.t_pos
  have hk : sr2stBlockK b = a.k := by unfold sr2stBlockK; rw [hr]
  rw [hk]; unfold sr2fsF
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

/-- The mixed margins at served parameters. -/
theorem sr2lakec_marg {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) {xs : List ℚ} (hxs : S.dom xs) :
    0 ≤ L.k xs ∧
    3 * L.k xs + sr2LSlack ≤ sr2fsF (S.st xs) - S.d xs ∧
    L.k xs + ((S.st xs).R + (S.st xs).B - (S.st xs).G) + sr2LSlack ≤ sr2fsF (S.st xs) - S.d xs ∧
    L.k xs + (S.st xs).A + sr2LSlack ≤ sr2fsF (S.st xs) - S.d xs ∧
    L.k xs + (S.st xs).B + sr2LSlack ≤ sr2fsF (S.st xs) - S.d xs ∧
    0 ≤ (S.st xs).R ∧ 0 ≤ (S.st xs).A ∧ 0 ≤ (S.st xs).B - (S.st xs).G ∧ 0 ≤ (S.st xs).B := by
  have hlam := hL.lam_nonneg xs hxs
  have hsum := hL.lam_sum xs hxs
  have hd := hL.d xs hxs
  rw [hL.st xs hxs]
  have hb : ∀ j : Fin L.nb, 0 ≤ sr2stBlockK (L.blk j) ∧
      3 * sr2stBlockK (L.blk j) + sr2LSlack ≤ sr2fsF (L.blk j).s - (L.blk j).d ∧
      sr2stBlockK (L.blk j) + ((L.blk j).s.R + (L.blk j).s.B - (L.blk j).s.G) + sr2LSlack ≤
        sr2fsF (L.blk j).s - (L.blk j).d ∧
      sr2stBlockK (L.blk j) + (L.blk j).s.A + sr2LSlack ≤ sr2fsF (L.blk j).s - (L.blk j).d ∧
      sr2stBlockK (L.blk j) + (L.blk j).s.B + sr2LSlack ≤ sr2fsF (L.blk j).s - (L.blk j).d ∧
      0 ≤ (L.blk j).s.R ∧ 0 ≤ (L.blk j).s.A ∧ 0 ≤ (L.blk j).s.B - (L.blk j).s.G ∧
      0 ≤ (L.blk j).s.B := fun j => by
    obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
    exact sr2lakec_blk_marg hr (hL.blk j)
  -- `Σ λ_j φ_j ≥ 0` for each per-block margin `φ_j ≥ 0`.
  have pos : ∀ φ : Fin L.nb → ℚ, (∀ j, 0 ≤ φ j) → 0 ≤ ∑ j, L.lam xs j * φ j :=
    fun φ h => Finset.sum_nonneg fun j _ => mul_nonneg (hlam j) (h j)
  have cst : ∑ j, L.lam xs j * sr2LSlack = sr2LSlack := by rw [← Finset.sum_mul, hsum, one_mul]
  simp only [Sr2LaySpec.k, Sr2LaySpec.st, Sr2LaySpec.mix, sr2fsF] at hd ⊢
  have e : ∀ (f g : Fin L.nb → ℚ), ∑ j, L.lam xs j * (f j + g j) =
      ∑ j, L.lam xs j * f j + ∑ j, L.lam xs j * g j := fun f g => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have es : ∀ (f g : Fin L.nb → ℚ), ∑ j, L.lam xs j * (f j - g j) =
      ∑ j, L.lam xs j * f j - ∑ j, L.lam xs j * g j := fun f g => by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have em : ∀ (c : ℚ) (f : Fin L.nb → ℚ), ∑ j, L.lam xs j * (c * f j) =
      c * ∑ j, L.lam xs j * f j := fun c f => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  set K := fun j : Fin L.nb => sr2stBlockK (L.blk j)
  set R := fun j : Fin L.nb => (L.blk j).s.R
  set A := fun j : Fin L.nb => (L.blk j).s.A
  set B := fun j : Fin L.nb => (L.blk j).s.B
  set G := fun j : Fin L.nb => (L.blk j).s.G
  set D := fun j : Fin L.nb => (L.blk j).d
  have p1 := pos (fun j => K j) fun j => (hb j).1
  have p2 := pos (fun j => (R j + A j + B j - D j) - (3 * K j) - sr2LSlack)
    fun j => by have := (hb j).2.1; simp only [K, R, A, B, D]; unfold sr2fsF at this; linarith
  have p3 := pos (fun j => (R j + A j + B j - D j) - (K j + (R j + B j - G j)) - sr2LSlack)
    fun j => by have := (hb j).2.2.1; simp only [K, R, A, B, D, G]; unfold sr2fsF at this; linarith
  have p4 := pos (fun j => (R j + A j + B j - D j) - (K j + A j) - sr2LSlack)
    fun j => by have := (hb j).2.2.2.1; simp only [K, R, A, B, D]; unfold sr2fsF at this; linarith
  have p5 := pos (fun j => (R j + A j + B j - D j) - (K j + B j) - sr2LSlack)
    fun j => by have := (hb j).2.2.2.2.1; simp only [K, R, A, B, D]; unfold sr2fsF at this; linarith
  have p6 := pos (fun j => R j) fun j => (hb j).2.2.2.2.2.1
  have p7 := pos (fun j => A j) fun j => (hb j).2.2.2.2.2.2.1
  have p8 := pos (fun j => B j - G j) fun j => (hb j).2.2.2.2.2.2.2.1
  have p9 := pos (fun j => B j) fun j => (hb j).2.2.2.2.2.2.2.2
  simp only [es, e, em, cst] at p2 p3 p4 p5 p8
  refine ⟨p1, by linarith, by linarith, by linarith, by linarith, p6, p7, by linarith, p9⟩

/-! ## 5. The family's digit count and radix -/

theorem sr2lakec_fam_nd (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ)
    (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) :
    (sr2lake2Fam S L n η N es inst π rd).nd = sr2lagND (sr2lakLay L n η N es) ∧
      (sr2lake2Fam S L n η N es inst π rd).rad = sr2lagRad (sr2lakLay L n η N es) := by
  unfold sr2lake2Fam sr2lakFam
  split <;> exact ⟨rfl, rfl⟩

/-! ## 6. The pe term -/

theorem sr2lakec_rpow_pw {N : ℕ} (r : ℚ) : (N : ℝ) ^ ((r : ℚ) : ℝ) = sr2lcPow 1 0 N r := by
  unfold sr2lcPow; simp

theorem sr2lakec_isz_le (S : Sr2NodeSpec) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 1 ≤ N)
    {es : List ℕ} (h1 : 0 ≤ (S.st (es.map (srExchRate N))).R)
    (h2 : 0 ≤ (S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G)
    (h3 : 0 ≤ (S.st (es.map (srExchRate N))).A) (h4 : 0 ≤ (S.st (es.map (srExchRate N))).B)
    {r : ℚ} (hr1 : (S.st (es.map (srExchRate N))).R + η +
        ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η) ≤ r)
    (hr2 : (S.st (es.map (srExchRate N))).A + η ≤ r)
    (hr3 : (S.st (es.map (srExchRate N))).B + η ≤ r) :
    (sr2lake0Isz S η N es : ℝ) ≤ sr2lcPow 3 0 N r := by
  set s := S.st (es.map (srExchRate N))
  have e1 := srExpSizeExact_le_rpow hN (show 0 ≤ s.R + η by linarith)
  have e2 := srExpSizeExact_le_rpow hN (show 0 ≤ s.B - s.G + η by linarith)
  have e3 := srExpSizeExact_le_rpow hN (show 0 ≤ s.A + η by linarith)
  have e4 := srExpSizeExact_le_rpow hN (show 0 ≤ s.B + η by linarith)
  rw [sr2lakec_rpow_pw] at e1 e2 e3 e4
  have h12 : (srExpSizeExact N (s.R + η) : ℝ) * srExpSizeExact N (s.B - s.G + η) ≤
      sr2lcPow 1 0 N (s.R + η) * sr2lcPow 1 0 N (s.B - s.G + η) :=
    mul_le_mul e1 e2 (by positivity) (sr2lakec_nonneg hN (by norm_num) _ _)
  rw [sr2lakec_mul hN] at h12
  unfold sr2lake0Isz
  push_cast
  have a1 := sr2lakec_le hN (by norm_num : (0 : ℝ) ≤ 1 * 1) (le_refl _) (le_refl 0) hr1
  have a2 := sr2lakec_le hN (by norm_num : (0 : ℝ) ≤ 1) (le_refl _) (le_refl 0) hr2
  have a3 := sr2lakec_le hN (by norm_num : (0 : ℝ) ≤ 1) (le_refl _) (le_refl 0) hr3
  have e : sr2lcPow 3 0 N r = sr2lcPow (1 * 1) 0 N r + sr2lcPow 1 0 N r + sr2lcPow 1 0 N r := by
    unfold sr2lcPow; ring
  rw [e]
  simp only [Nat.add_zero] at h12
  linarith

theorem sr2lakec_pow0 {N : ℕ} (hN : 1 ≤ N) (c : ℝ) : sr2lcPow c 0 N 0 = c := by
  unfold sr2lcPow; simp

/-! ## 7. Polylog pieces -/

/-- **`Tpar + c` is polylogarithmic.** -/
theorem sr2lakec_tpar {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) {m : ℕ} (har : Sr2Arity S m) (hbd : Sr2DomBd S) (n : ℕ) {η : ℚ}
    (hη : 0 ≤ η) (CL KL c : ℕ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ), 1 ≤ N →
      S.dom (es.map (srExchRate N)) →
      ((sr2lake1T L n η m CL KL N es + c : ℕ) : ℝ) ≤ sr2lcPow C K N 0 := by
  obtain ⟨B, hB⟩ := sr2so_es_le hbd
  set C0 := sr2lakruC L n η m CL + CL + sr2lakruAL (sr2lake1Ss L n η) + 3 * m + 240
  refine ⟨((C0 + c : ℕ) : ℝ) * (4 * (m * B + 2 : ℕ)) ^ (KL + 1), KL + 1, by positivity,
    fun N es hN hdom => ?_⟩
  have h1 := sr2lakec_T1_le hk hL n hη m CL KL hdom
  have hlen : es.length = m := by have := har _ hdom; simpa using this
  have hs : es.sum ≤ es.length * (B * max 1 (Nat.log2 N)) := sr2so_sum_le (hB N es hdom)
  rw [hlen] at hs
  have hmx : max 1 (Nat.log2 N) ≤ Nat.log2 N + 1 := by omega
  have hu : Nat.log2 N + es.sum + 2 ≤ (m * B + 2) * (Nat.log2 N + 1) := by
    have : m * (B * max 1 (Nat.log2 N)) ≤ m * B * (Nat.log2 N + 1) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hmx
    nlinarith
  have hp := sr2lakec_polylog hN hu (C0 + c) (KL + 1)
  have h1u : 1 ≤ (Nat.log2 N + es.sum + 2) ^ (KL + 1) := Nat.one_le_pow _ _ (by omega)
  have : sr2lake1T L n η m CL KL N es + c ≤ (C0 + c) * (Nat.log2 N + es.sum + 2) ^ (KL + 1) := by
    have : c ≤ c * (Nat.log2 N + es.sum + 2) ^ (KL + 1) := Nat.le_mul_of_pos_right _ h1u
    rw [add_mul]; exact Nat.add_le_add h1 this
  calc ((sr2lake1T L n η m CL KL N es + c : ℕ) : ℝ)
      ≤ (((C0 + c) * (Nat.log2 N + es.sum + 2) ^ (KL + 1) : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ _ := hp

/-- **The layout polylog**: `(T + 1) ≤ a (log₂ N + 1)`, `T = Wc · nB`. -/
theorem sr2lakec_T_log {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ}
    (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lakzwWc L n * (sr2lakLay L n η N es).nB + 1 ≤
      (sr2lakzwWc L n * (L.nb + 2) + 1) * (Nat.log2 N + 1) := by
  have hbw : 1 ≤ sr2lakBw L n := by
    have hσ1 : sr2LSlack ≤ 1 := by sr2_slack
    have hσ := sr2LSlack_pos
    by_contra h
    have h0 : sr2lakBw L n = 0 := by omega
    rw [h0] at hbig; simp at hbig; linarith
  have h := sr2lakzw_nB_log hk hL n η N es hbw hη hηm hdom
  have := Nat.mul_le_mul_left (sr2lakzwWc L n) h
  have e : (sr2lakzwWc L n * (L.nb + 2) + 1) * (Nat.log2 N + 1) =
      sr2lakzwWc L n * (2 * Nat.log2 N + 2 + L.nb) + 1 +
        (sr2lakzwWc L n * L.nb * Nat.log2 N + Nat.log2 N) := by ring
  omega

/-! ## 8. The pe term -/

set_option maxHeartbeats 4000000 in
/-- **The pe term** `nd · rad · (Tpar + Tpe + c + 1) ≤ N^{F − d + kη η}` up to polylog. -/
theorem sr2lakec_pe {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) {m : ℕ} (har : Sr2Arity S m) (hbd : Sr2DomBd S) (n : ℕ)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) (QP : Sr2lake0Pe S L n) (CL KL c : ℕ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
      (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w),
      1 ≤ N → S.dom (es.map (srExchRate N)) →
      (((sr2lake2Fam S L n η N es inst π rd).nd * (sr2lake2Fam S L n η N es inst π rd).rad *
          (sr2lake1T L n η m CL KL N es + QP.T η N es + c + 1) : ℕ) : ℝ) ≤
        sr2lcPow C K N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          sr2lakKη L n * η) := by
  obtain ⟨CT, KT, hCT, hT⟩ := sr2lakec_tpar hk hL har hbd n hη.le CL KL (c + 1)
  set W := sr2lakzwWc L n
  set a := W * (L.nb + 2) + 1
  set c1 := 10 + 2 ^ W * (1 + W)
  set Ck : ℝ := 4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))
  have hCk : 0 ≤ Ck := by positivity
  set q := η / sr2lnksDel L
  obtain ⟨hq0, hq1⟩ := sr2lakrk_q hk hL hη hηm
  have hKη := sr2lakrk_Kη hk hL n hη.le
  have hRabs : 0 ≤ ∑ j, |(L.blk j).s.R| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hq3 : 3 * q + 2 * η ≤ sr2lakKη L n * η := by
    have : 0 ≤ (∑ j, |(L.blk j).s.R|) * q := mul_nonneg hRabs hq0
    nlinarith
  -- constants
  set CX : ℝ := ((c1 : ℕ) : ℝ) * (4 * a) ^ 2 * ((272 * Nat.factorial W : ℕ) : ℝ) * Ck
  set CS : ℝ := (1 : ℝ) * (4 * (12 * a)) ^ QP.K
  set CY : ℝ := CT + (QP.C : ℝ) * CS * (Ck * Ck + 3 + 1)
  refine ⟨CX * CY, 2 + (KT + QP.K), by positivity, fun N es numR numI numJ w nP inst π rd hN
    hdom => ?_⟩
  set xs := es.map (srExchRate N)
  set lay := sr2lakLay L n η N es
  obtain ⟨mk0, mk3, mkRBG, mkA, mkB, mR, mA, mBG, mB⟩ := sr2lakec_marg hk hL hdom
  set D := sr2fsF (S.st xs) - S.d xs
  set E := D + sr2lakKη L n * η
  set kk := L.k xs
  have hσ := sr2LSlack_pos
  set rs := E - (kk + q)
  -- KEY
  have hkey : ((sr2lakecKey lay : ℕ) : ℝ) ≤ sr2lcPow Ck 0 N (kk + q) := by
    have hg : ∀ j, 0 ≤ sr2stBlockK (L.blk j) ∧ sr2stBlockK (L.blk j) ≤ 1 := fun j => by
      obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
      have := sr2lakrk_rates01 hk hL j hr
      unfold sr2stBlockK; rw [hr]; exact ⟨this.2.2.2.1, this.2.2.2.2⟩
    exact (sr2lakrk_key_exp hk hL n hbig η N es).trans
      (sr2lakrk_pow hk hL n hη hηm hN hdom _ (fun j => (hg j).1) (fun j => (hg j).2) 0)
  have hkey0 : (0 : ℝ) ≤ ((sr2lakecKey lay : ℕ) : ℝ) := Nat.cast_nonneg _
  -- nd · rad
  have hTl := sr2lakec_T_log hk hL n hbig hη hηm hdom
  have hpl := sr2lakec_polylog hN hTl c1 2
  have hnd := sr2lakec_nd_le L n η N es
  have hlab := sr2lakec_labS_le lay
  have hrad := sr2lakzw_rad_le L n η N es
  obtain ⟨hnd_eq, hrad_eq⟩ := sr2lakec_fam_nd S L n η N es inst π rd
  have hX : (((sr2lake2Fam S L n η N es inst π rd).nd * (sr2lake2Fam S L n η N es inst π rd).rad :
      ℕ) : ℝ) ≤ sr2lcPow CX 2 N (kk + q) := by
    rw [hnd_eq, hrad_eq]
    have h1 : sr2lagND lay * sr2lagRad lay ≤
        c1 * (W * lay.nB + 1) ^ 2 * (272 * Nat.factorial W) * sr2lakecKey lay := by
      calc sr2lagND lay * sr2lagRad lay
          ≤ (c1 * (W * lay.nB + 1) ^ 2 * lay.labS) * (272 * Nat.factorial W) :=
            Nat.mul_le_mul hnd hrad
        _ ≤ (c1 * (W * lay.nB + 1) ^ 2 * sr2lakecKey lay) * (272 * Nat.factorial W) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlab)
        _ = _ := by ring
    have h2 : ((sr2lagND lay * sr2lagRad lay : ℕ) : ℝ) ≤
        ((c1 * (W * lay.nB + 1) ^ 2 : ℕ) : ℝ) * ((272 * Nat.factorial W : ℕ) : ℝ) *
          ((sr2lakecKey lay : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr h1; push_cast at this ⊢; linarith
    refine h2.trans ?_
    have hpl0 : (0 : ℝ) ≤ ((c1 * (W * lay.nB + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hr0 : (0 : ℝ) ≤ ((272 * Nat.factorial W : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpw0 : 0 ≤ sr2lcPow ((c1 : ℝ) * (4 * (a : ℝ)) ^ 2) 2 N 0 :=
      sr2lakec_nonneg hN (by positivity) _ _
    have s1 := mul_le_mul_of_nonneg_right hpl hr0
    have s2 := mul_le_mul s1 hkey hkey0 (mul_nonneg hpw0 hr0)
    refine s2.trans (le_of_eq ?_)
    have e1 : sr2lcPow ((c1 : ℝ) * (4 * (a : ℝ)) ^ 2) 2 N 0 * ((272 * Nat.factorial W : ℕ) : ℝ) =
        sr2lcPow ((c1 : ℝ) * (4 * (a : ℝ)) ^ 2 * ((272 * Nat.factorial W : ℕ) : ℝ)) 2 N 0 := by
      unfold sr2lcPow; ring
    rw [e1, sr2lakec_mul hN, zero_add, Nat.add_zero]
  -- Tpe' + 1
  have hTp := hT N es hN hdom
  have hQ := QP.hT η N es hη hηm hdom
  have hSz : sr2lakqSz lay ≤ 12 * (W * lay.nB) + 2 := sr2lakec_sz_le L n η N es
  have hSzl : sr2lakqSz lay ≤ (12 * a) * (Nat.log2 N + 1) := by
    calc sr2lakqSz lay ≤ 12 * (W * lay.nB + 1) := by omega
      _ ≤ 12 * (a * (Nat.log2 N + 1)) := Nat.mul_le_mul_left _ hTl
      _ = _ := by ring
  have hSp : ((1 * sr2lakqSz lay ^ QP.K : ℕ) : ℝ) ≤ sr2lcPow CS QP.K N 0 := by
    convert sr2lakec_polylog hN hSzl 1 QP.K using 2
    simp only [CS]; push_cast; ring
  have hntb := sr2lakec_ntb_le lay
  have hNT : ((sr2lagNTb lay : ℕ) : ℝ) ≤ sr2lcPow (Ck * Ck) 0 N (2 * (kk + q)) := by
    have := (Nat.cast_le (α := ℝ)).mpr hntb
    push_cast at this
    refine this.trans ?_
    have := mul_le_mul hkey hkey hkey0 (sr2lakec_nonneg hN hCk _ _)
    rw [sr2lakec_mul hN] at this
    convert this using 2; ring
  have hIs := sr2lakec_isz_le S hη.le hN mR mBG mA mB
    (r := rs) (by simp only [rs, E]; linarith) (by simp only [rs, E]; linarith)
    (by simp only [rs, E]; linarith)
  have hrs0 : 0 ≤ rs := by simp only [rs, E]; linarith
  have hY1 : ((sr2lagNTb lay + sr2lake0Isz S η N es + 1 : ℕ) : ℝ) ≤
      sr2lcPow (Ck * Ck + 3 + 1) 0 N rs := by
    push_cast
    have a1 := sr2lakec_le hN (mul_nonneg hCk hCk) le_rfl (le_refl 0)
      (show 2 * (kk + q) ≤ rs by simp only [rs, E]; linarith)
    have a3 : (1 : ℝ) ≤ sr2lcPow 1 0 N rs := by
      have := sr2lakec_le hN (by norm_num : (0 : ℝ) ≤ 1) le_rfl (le_refl 0) hrs0
      rwa [sr2lakec_pow0 hN] at this
    have e : sr2lcPow (Ck * Ck + 3 + 1) 0 N rs =
        sr2lcPow (Ck * Ck) 0 N rs + sr2lcPow 3 0 N rs + sr2lcPow 1 0 N rs := by
      unfold sr2lcPow; ring
    rw [e]; linarith
  have hY : ((sr2lake1T L n η m CL KL N es + QP.T η N es + c + 1 : ℕ) : ℝ) ≤
      sr2lcPow CY (KT + QP.K) N rs := by
    have hQr : ((QP.T η N es : ℕ) : ℝ) ≤
        (QP.C : ℝ) * ((sr2lagNTb lay + sr2lake0Isz S η N es + 1 : ℕ) : ℝ) *
          ((1 * sr2lakqSz lay ^ QP.K : ℕ) : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hQ; push_cast at this ⊢; linarith
    have hC0 : (0 : ℝ) ≤ QP.C := Nat.cast_nonneg _
    have b1 := mul_le_mul_of_nonneg_left hY1 hC0
    have b2 := mul_le_mul b1 hSp (Nat.cast_nonneg _)
      (mul_nonneg hC0 (sr2lakec_nonneg hN (by positivity) _ _))
    have e2 : (QP.C : ℝ) * sr2lcPow (Ck * Ck + 3 + 1) 0 N rs * sr2lcPow CS QP.K N 0 =
        sr2lcPow ((QP.C : ℝ) * CS * (Ck * Ck + 3 + 1)) QP.K N rs := by
      rw [mul_assoc, mul_comm (sr2lcPow (Ck * Ck + 3 + 1) 0 N rs), sr2lakec_mul hN]
      unfold sr2lcPow; simp only [zero_add, add_zero]; ring
    rw [e2] at b2
    have b3 := sr2lakec_le hN hCT le_rfl (show KT ≤ KT + QP.K by omega) hrs0
    have b4 := sr2lakec_le hN (by positivity : (0 : ℝ) ≤ (QP.C : ℝ) * CS * (Ck * Ck + 3 + 1))
      le_rfl (show QP.K ≤ KT + QP.K by omega) (le_refl rs)
    have e3 : sr2lcPow CY (KT + QP.K) N rs = sr2lcPow CT (KT + QP.K) N rs +
        sr2lcPow ((QP.C : ℝ) * CS * (Ck * Ck + 3 + 1)) (KT + QP.K) N rs := by
      simp only [CY]; unfold sr2lcPow; ring
    rw [e3]
    have : ((sr2lake1T L n η m CL KL N es + QP.T η N es + c + 1 : ℕ) : ℝ) =
        ((sr2lake1T L n η m CL KL N es + (c + 1) : ℕ) : ℝ) + ((QP.T η N es : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    simp only [CS] at b4
    linarith
  have hX0 : (0 : ℝ) ≤ sr2lcPow CX 2 N (kk + q) := sr2lakec_nonneg hN (by positivity) _ _
  have fin := mul_le_mul hX hY (Nat.cast_nonneg _) hX0
  rw [sr2lakec_mul hN] at fin
  have e4 : kk + q + rs = E := by simp only [rs]; ring
  rw [e4] at fin
  push_cast at fin ⊢
  exact fin

/-! ## 9. The cost of the parts -/

set_option maxHeartbeats 4000000 in
/-- **The cost field** for the kind procedures of `sr2lake2Parts`. -/
theorem sr2lakec_parts_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) {m : ℕ} (har : Sr2Arity S m) (hbd : Sr2DomBd S) {n : ℕ}
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (I : Sr2lake2In S L n m) (η : ℚ) (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) :
    ∃ (N0 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
      (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w),
      N0 ≤ N → S.dom (es.map (srExchRate N)) →
      (((sr2lake2Fam S L n η N es inst π rd).nd * (sr2lake2Fam S L n η N es inst π rd).rad *
          (((sr2lake2Parts hk hL har I η hη hηm).kindRam m har).Tpe N es + 1) +
          ((sr2lake2Parts hk hL har I η hη hηm).kindRam m har).Tdm N es +
          ((sr2lake2Parts hk hL har I η hη hηm).kindRam m har).Tfr N es +
          ((sr2lake2Parts hk hL har I η hη hηm).kindRam m har).Ted N es +
          ((sr2lake2Parts hk hL har I η hη hηm).kindRam m har).Ttu N es : ℕ) : ℝ) ≤
        sr2lcPow C K N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          sr2lakKη L n * η) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 12 * I.d η + 2 * m + 33 := ⟨_, rfl⟩
  obtain ⟨C1, K1, hC1, h1⟩ := sr2lakec_pe hk hL har hbd n hbig hη hηm I.QP I.CL I.KL c
  obtain ⟨C2, K2, hC2, h2⟩ := sr2lakec_tpar hk hL har hbd n hη.le I.CL I.KL (c + 40)
  obtain ⟨NF, CF, KF, hCF, hF⟩ := I.QF.cost η hη hηm
  obtain ⟨NE, CE, KE, hCE, hE⟩ := I.QE.cost η hη hηm
  obtain ⟨NT, CT, KT, hCT, hT⟩ := I.QT.cost η hη hηm
  set Kb := K1 + K2 + KF + KE + KT
  refine ⟨max 1 (max NF (max NE NT)), C1 + 4 * C2 + CF + CE + CT, Kb, by positivity,
    fun N es numR numI numJ w nP inst π rd hN hdom => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNF : NF ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNE : NE ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hN
  have hNT : NT ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hN
  obtain ⟨mk0, mk3, -, -, -, -, -, -, -⟩ := sr2lakec_marg hk hL hdom
  have hσ := sr2LSlack_pos
  set E := sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
    sr2lakKη L n * η
  have hE0 : 0 ≤ E := by
    have : (0 : ℚ) ≤ sr2lakKη L n * η := mul_nonneg (Nat.cast_nonneg _) hη.le
    simp only [E]; linarith
  have b1 := h1 N es inst π rd hN1 hdom
  have b2 := h2 N es hN1 hdom
  have bF := hF N es hNF hdom
  have bE := hE N es hNE hdom
  have bT := hT N es hNT hdom
  have hN1' := hN1
  have r1 := sr2lakec_le hN1 hC1 le_rfl (show K1 ≤ Kb by omega) (le_refl E)
  have r2 := sr2lakec_le hN1 hC2 le_rfl (show K2 ≤ Kb by omega) hE0
  have rF := sr2lakec_le hN1 hCF le_rfl (show KF ≤ Kb by omega) (le_refl E)
  have rE := sr2lakec_le hN1 hCE le_rfl (show KE ≤ Kb by omega) (le_refl E)
  have rT := sr2lakec_le hN1 hCT le_rfl (show KT ≤ Kb by omega) (le_refl E)
  have esum : sr2lcPow (C1 + 4 * C2 + CF + CE + CT) Kb N E = sr2lcPow C1 Kb N E +
      4 * sr2lcPow C2 Kb N E + sr2lcPow CF Kb N E + sr2lcPow CE Kb N E + sr2lcPow CT Kb N E := by
    unfold sr2lcPow; ring
  rw [esum]
  set TP := sr2lake1T L n η m I.CL I.KL N es
  set ND := (sr2lake2Fam S L n η N es inst π rd).nd * (sr2lake2Fam S L n η N es inst π rd).rad
  have hnat : ND * (TP + I.QP.T η N es + 12 * I.d η + 2 * m + 3 + 30 + 1) +
      (TP + 40 + 12 * I.d η + 2 * m + 1 + 30) +
      (TP + I.QF.T η N es + 12 * I.d η + 2 * m + 2 + 30) +
      (TP + I.QE.T η N es + 12 * I.d η + 2 * m + 3 + 30) +
      (TP + I.QT.T η N es + 12 * I.d η + 2 * m + 3 + 30) ≤
      ND * (TP + I.QP.T η N es + c + 1) + 4 * (TP + (c + 40)) + I.QF.T η N es +
        I.QE.T η N es + I.QT.T η N es := by
    have e : TP + I.QP.T η N es + 12 * I.d η + 2 * m + 3 + 30 + 1 = TP + I.QP.T η N es + c + 1 := by
      omega
    rw [e]; omega
  have f1 : ((sr2lake2Parts hk hL har I η hη hηm).kindRam m har).Tpe N es =
      TP + I.QP.T η N es + 12 * I.d η + 2 * m + 3 + 30 := rfl
  have f2 : ((sr2lake2Parts hk hL har I η hη hηm).kindRam m har).Tdm N es =
      TP + 40 + 12 * I.d η + 2 * m + 1 + 30 := rfl
  have f3 : ((sr2lake2Parts hk hL har I η hη hηm).kindRam m har).Tfr N es =
      TP + I.QF.T η N es + 12 * I.d η + 2 * m + 2 + 30 := rfl
  have f4 : ((sr2lake2Parts hk hL har I η hη hηm).kindRam m har).Ted N es =
      TP + I.QE.T η N es + 12 * I.d η + 2 * m + 3 + 30 := rfl
  have f5 : ((sr2lake2Parts hk hL har I η hη hηm).kindRam m har).Ttu N es =
      TP + I.QT.T η N es + 12 * I.d η + 2 * m + 3 + 30 := rfl
  rw [f1, f2, f3, f4, f5]
  have hR := (Nat.cast_le (α := ℝ)).mpr hnat
  refine le_trans hR ?_
  push_cast at b1 b2 bF bE bT hR ⊢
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
# W16(a) affine wEdges: cost of the layout writer and REL (`ModSr2LayAffineKindRamEdDoneG12`)

Prefix `sr2lake8`. The layout writer and REL times have the shape `C (NTb ...) (Sz ...)^K`
(`Sr2lake0LayW.hT`, `sr2lake4RelT`). With `NTb · 2^WT` within the budget and `Sz` polylog they are costs.
-/

namespace APSPResearch.Modular.SharedRows

section Cost

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- `Sz + 1` is polylogarithmic. -/
theorem sr2lake8_sz_polylog (hbw : 1 ≤ sr2lakBw L n) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    ((sr2lakqSz (sr2lakLay L n η N es) + 1 : ℕ) : ℝ) ≤
      (12 * ((sr2lakzwWc L n : ℝ) * (L.nb + 2)) + 3) * 2 * (Real.log N + 1) ^ 1 := by
  have h1 := sr2lakec_sz_le L n η N es
  have h2 := sr2lakzw_nB_log hk hL n η N es hbw hη hηm hdom
  have h3 := sr2lakecc_arith_nB _ _ _ h2
  have hlog := sr2lakec_log_le hN
  have h4 : sr2lakqSz (sr2lakLay L n η N es) + 1 ≤
      12 * (sr2lakzwWc L n * ((L.nb + 2) * (Nat.log2 N + 1))) + 3 := by
    have := Nat.mul_le_mul_left (sr2lakzwWc L n) h3
    omega
  have h5 : ((sr2lakqSz (sr2lakLay L n η N es) + 1 : ℕ) : ℝ) ≤
      12 * ((sr2lakzwWc L n : ℝ) * ((L.nb + 2) * ((Nat.log2 N : ℝ) + 1))) + 3 := by
    exact_mod_cast h4
  have hW : (0 : ℝ) ≤ (sr2lakzwWc L n : ℝ) * (L.nb + 2) := by positivity
  have hl1 : (1 : ℝ) ≤ (Nat.log2 N : ℝ) + 1 := by
    have : (0 : ℝ) ≤ Nat.log2 N := Nat.cast_nonneg _
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hln := Real.log_nonneg hN1
  rw [pow_one]
  nlinarith [mul_le_mul_of_nonneg_left hlog hW]


include hk hL in
/-- **The shape `c (NTb 2^WT + K0) (Sz + 1)^K` is a cost.** -/
theorem sr2lake8_cost_shape (hset : Sr2StepSetup S L) (hbw : 1 ≤ sr2lakBw L n)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (c K0 K : ℕ) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) :
    ∃ (N0 : ℕ) (C : ℝ) (K' : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ), N0 ≤ N →
      S.dom (es.map (srExchRate N)) →
      ((c * (sr2lagNTb (sr2lakLay L n η N es) * 2 ^ sr2lake4WT (sr2lakLay L n η N es) + K0) *
        (sr2lakqSz (sr2lakLay L n η N es) + 1) ^ K : ℕ) : ℝ) ≤
        sr2lcPow C K' N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          sr2lakKη L n * η) := by
  refine ⟨1, c * (sr2lakecC L n + K0) *
    ((12 * ((sr2lakzwWc L n : ℝ) * (L.nb + 2)) + 3) * 2) ^ K, K, ?_, fun N es hN hdom => ?_⟩
  · have := sr2lakecC_nonneg L n
    positivity
  have hr := sr2lake8_r_nonneg (L := L) n hset hdom η hη
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
      S.d (es.map (srExchRate N)) + sr2lakKη L n * η : ℚ)) : ℝ) :=
    Real.one_le_rpow hN1 (by exact_mod_cast hr)
  have hnt := sr2lakec_ntbwt hk hL n hset hbig hη hηm hN hdom
    (numR := sr2lake8XR S η N es) le_rfl
  generalize (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + sr2lakKη L n * η : ℚ) = r at hr h1 hnt ⊢
  have hsz := sr2lake8_sz_polylog hk hL n hbw hη hηm hN hdom
  have hx : ((c * (sr2lagNTb (sr2lakLay L n η N es) * 2 ^ sr2lake4WT (sr2lakLay L n η N es) + K0) : ℕ) : ℝ) ≤
      sr2lcPow (c * (sr2lakecC L n + K0)) 0 N r := by
    unfold sr2lcPow at hnt ⊢
    simp only [pow_zero, mul_one] at hnt ⊢
    unfold sr2lake4WT
    push_cast at hnt ⊢
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
    have hK1 : (K0 : ℝ) ≤ K0 * (N : ℝ) ^ ((r : ℚ) : ℝ) := by nlinarith
    have := mul_le_mul_of_nonneg_left (add_le_add hnt hK1) hc
    refine this.trans (le_of_eq ?_)
    ring
  have := sr2lake8_pow_mulpow (c := K) hx hsz hN
  convert this using 2
  all_goals simp

include hk hL in
theorem sr2lake8_cost_layw (hset : Sr2StepSetup S L) (hbw : 1 ≤ sr2lakBw L n)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (QL : Sr2lake0LayW S L n) :
    Sr2lake2Cost S L n QL.T := by
  intro η hη hηm
  obtain ⟨N0, C, K', hC, h⟩ := sr2lake8_cost_shape hk hL n hset hbw hbig QL.C 1 QL.K hη hηm
  refine ⟨N0, C, K', hC, fun N es hN hdom => ?_⟩
  refine (Nat.cast_le.2 ?_).trans (h N es hN hdom)
  refine (QL.hT η N es hη hdom).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_)
    (Nat.pow_le_pow_left (Nat.le_succ _) _))
  have : 1 ≤ 2 ^ sr2lake4WT (sr2lakLay L n η N es) := Nat.one_le_two_pow
  have := Nat.le_mul_of_pos_right (sr2lagNTb (sr2lakLay L n η N es)) (show 0 < 2 ^ sr2lake4WT (sr2lakLay L n η N es) by omega)
  omega

include hk hL in
theorem sr2lake8_cost_rel (hset : Sr2StepSetup S L) (hbw : 1 ≤ sr2lakBw L n)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {T : ℚ → ℕ → List ℕ → ℕ}
    (hT : ∀ η : ℚ, 0 < η → ∃ C c K0 : ℕ, ∀ (N : ℕ) (es : List ℕ),
      T η N es ≤ sr2lake4RelT C c K0 ((sr2laktrRc S L n).lay η N es)) :
    Sr2lake2Cost S L n (fun η N es => T η N es) := by
  intro η hη hηm
  obtain ⟨C0, c0, K0, hT'⟩ := hT η hη
  obtain ⟨N0, C, K', hC, h⟩ := sr2lake8_cost_shape hk hL n hset hbw hbig C0 K0 c0 hη hηm
  refine ⟨N0, C, K', hC, fun N es hN hdom => ?_⟩
  refine (Nat.cast_le.2 ?_).trans (h N es hN hdom)
  refine (hT' N es).trans ?_
  unfold sr2lake4RelT
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
  exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := sr2lake4WT ((sr2laktrRc S L n).lay η N es)))

end Cost

end APSPResearch.Modular.SharedRows

end
end

module

public import Mathlib
public import Submission.M129
public import Submission.M13
public import Submission.M138
public import Submission.M147
public import Submission.M152
public import Submission.M188
public meta import Submission.M3
public import Submission.M35
public import Submission.M53
public import Submission.M54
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
# Shared-rows 2.8532298: the crossing fields of the projected family (`ModSr2LayVisKindProjRestCrossDone`)

Prefix `sr2lvkprc`. **`sr2lvkpr_cross_done : type_of% @sr2lvkpr_cross`**:
* `sig_le` (`K0 = 2`): `σ_j ≤ Σσ ≤ n (Σ λ cap + σ) ≤ n R ≤ 3n/2` (`sr2lvkprc_sum_le`);
* `child_R`, `child_G`: `sr2lvkprx_child` (ModSr2LayVisKindProjRestCross);
* `sizes`: `cI = numI` and `capA ≤ inst.capA` (as the dense route), and
  `cJ = SL · nNmP` of `sr2lvkpPar` (`sr2lvkprc_mem`). The crossing count of the full bit geometry
  is the crossing sum (`sr2lvkprc_sigma`: the cells are disjoint images, so
  `|U₁ \ U₂| = Σ_q |T₁q \ T₂q|`), and `FF + FO ≤ n (B − w − k)` (`sr2lvkprc_FFO`: `_total` with
  `x = o`, `F = fc`, then `room`). The generic exponent count is `sr2lvkprc_cJ_gen`.
`N0 = 2^{m0}` gives `2 ≤ N`, `3 ≤ n η` and the `_sig_cap` threshold.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Generic cell sets -/

section CellsGen

variable {t H : ℕ} {P : ℕ → Bool} {kk : ℕ → ℕ} {Lw : ℕ → ℕ} {NOd : ℕ}

/-- The projected part of a difference is the union of the per-cell differences. -/
theorem sr2lvkprc_U_sdiff {T₁ T₂ : ℕ × ℕ × ℕ → Finset ℕ}
    (h₁ : ∀ q, Sr2lvkpcIs t H P kk q → T₁ q ⊆ range (Lw q.2.1))
    (h₂ : ∀ q, Sr2lvkpcIs t H P kk q → T₂ q ⊆ range (Lw q.2.1)) :
    sr2lvkpcU (t := t) (H := H) (P := P) (kk := kk) Lw NOd T₁ \
        sr2lvkpcU (t := t) (H := H) (P := P) (kk := kk) Lw NOd T₂ =
      sr2lvkpcU (t := t) (H := H) (P := P) (kk := kk) Lw NOd (fun q => T₁ q \ T₂ q) := by
  have h₃ : ∀ q, Sr2lvkpcIs t H P kk q → T₁ q \ T₂ q ⊆ range (Lw q.2.1) :=
    fun q hq => sdiff_subset.trans (h₁ q hq)
  ext y
  rw [mem_sdiff, sr2lvkpc_U_mem h₁, sr2lvkpc_U_mem h₂, sr2lvkpc_U_mem h₃]
  constructor
  · rintro ⟨⟨q, hq, i, hi, rfl⟩, hn⟩
    exact ⟨q, hq, i, mem_sdiff.2 ⟨hi, fun hi2 => hn ⟨q, hq, i, hi2, rfl⟩⟩, rfl⟩
  · rintro ⟨q, hq, i, hi, rfl⟩
    rw [mem_sdiff] at hi
    refine ⟨⟨q, hq, i, hi.1, rfl⟩, ?_⟩
    rintro ⟨q', hq', i', hi', he⟩
    have a1 := mem_range.1 (h₁ q hq hi.1)
    have a2 := mem_range.1 (h₂ q' hq' hi')
    by_cases hqq : q' = q
    · subst hqq
      have : i = i' := by omega
      exact hi.2 (this ▸ hi')
    · rcases sr2lvkpc_lex_total hqq with hl | hl
      · have := sr2lvkpc_off_lt Lw hq' hq hl; omega
      · have := sr2lvkpc_off_lt Lw hq hq' hl; omega

/-- Size of the projected part: the sum of the cell sizes. -/
theorem sr2lvkprc_U_card {T : ℕ × ℕ × ℕ → Finset ℕ}
    (hT : ∀ q, Sr2lvkpcIs t H P kk q → T q ⊆ range (Lw q.2.1)) :
    (sr2lvkpcU (t := t) (H := H) (P := P) (kk := kk) Lw NOd T).card =
      ∑ q ∈ sr2lvkpcCells t H P kk, (T q).card := by
  unfold sr2lvkpcU
  rw [card_biUnion]
  · exact sum_congr rfl fun q _ => card_image_of_injective _ (add_left_injective _)
  · intro q hq q' hq' hne
    rw [Function.onFun, disjoint_left]
    intro y hy hy'
    simp only [mem_image] at hy hy'
    obtain ⟨i, hi, rfl⟩ := hy
    obtain ⟨i', hi', he⟩ := hy'
    have h1 := (sr2lvkpc_mem t H P kk).1 hq
    have h2 := (sr2lvkpc_mem t H P kk).1 hq'
    have := mem_range.1 (hT q h1 hi)
    have := mem_range.1 (hT q' h2 hi')
    rcases sr2lvkpc_lex_total hne with hl | hl
    · have := sr2lvkpc_off_lt Lw h1 h2 hl; omega
    · have := sr2lvkpc_off_lt Lw h2 h1 hl; omega

/-- A sum over the cells, by group. -/
theorem sr2lvkprc_cells_sum (f : ℕ × ℕ × ℕ → ℕ) :
    ∑ q ∈ sr2lvkpcCells t H P kk, f q =
      ∑ g ∈ range H, if P g then ∑ s ∈ range t, ∑ c ∈ range (kk g), f (s, g, c) else 0 := by
  unfold sr2lvkpcCells
  rw [sum_biUnion]
  · rw [sum_filter, sum_product, sum_comm]
    refine sum_congr rfl fun g _ => ?_
    by_cases hP : P g = true
    · simp only [hP, ite_true]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_image]
      intro c₁ _ c₂ _ h
      simpa using h
    · simp [hP]
  · intro p _ p' _ hne
    rw [Function.onFun, disjoint_left]
    intro q hq hq'
    simp only [mem_image] at hq hq'
    obtain ⟨c, -, rfl⟩ := hq
    obtain ⟨c', -, he⟩ := hq'
    apply hne
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.1.symm he.2.1.symm

end CellsGen

/-- Differences of a split union. -/
theorem sr2lvkprc_union_sdiff_card {A₁ A₂ U₁ U₂ : Finset ℕ} {n : ℕ} (hA₁ : A₁ ⊆ range n)
    (hA₂ : A₂ ⊆ range n) (hU₁ : ∀ y ∈ U₁, n ≤ y) (hU₂ : ∀ y ∈ U₂, n ≤ y) :
    ((A₁ ∪ U₁) \ (A₂ ∪ U₂)).card = (A₁ \ A₂).card + (U₁ \ U₂).card := by
  have e : (A₁ ∪ U₁) \ (A₂ ∪ U₂) = (A₁ \ A₂) ∪ (U₁ \ U₂) := by
    ext y
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, fun h => h2 (Or.inl h)⟩
      · exact Or.inr ⟨h1, fun h => h2 (Or.inr h)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨Or.inl h1, ?_⟩
        rintro (h | h)
        · exact h2 h
        · have := mem_range.1 (hA₁ h1); have := hU₂ y h; omega
      · refine ⟨Or.inr h1, ?_⟩
        rintro (h | h)
        · have := mem_range.1 (hA₂ h); have := hU₁ y h1; omega
        · exact h2 h
  rw [e, card_union_of_disjoint]
  rw [disjoint_left]
  intro y h1 h2
  have := mem_range.1 (hA₁ (mem_sdiff.1 h1).1)
  have := hU₁ y (mem_sdiff.1 h2).1
  omega

/-! ## 2. The crossing count of the full bit geometry -/

section Sigma

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- **The crossing count of `sr2lvkpPar` is the crossing sum.** -/
theorem sr2lvkprc_sigma (word : ℕ → ℕ) (l₁ l₂ : ℕ) :
    (sr2lvkpPar L W η N es word).sigma l₁ l₂ =
      (sr2lvkpSig L W η N es l₁ (word l₁) l₂ (word l₂)).sum := by
  set Gd := sr2lvkpGd L W N es
  set C := sr2lvkpCellsOf L W η N es
  have hT : ∀ l, ∀ q, Sr2lvkpcIs (sr2lvkpT L W η N es) L.nb (sr2lvkpIsP L W)
      (sr2lvkpKk L W η N es) q → C.cellSet l (word l) q.1 q.2.1 q.2.2 ⊆ range (C.Lc q.2.1) :=
    fun l q _ => (sr2lvkpi_cellSet L W η N es l (word l) _ _ _).1
  have hSO : ∀ l, (sr2lvkpPar L W η N es word).SO l = Gd.SO (word l) ∪
      sr2lvkpcU (t := sr2lvkpT L W η N es) (H := L.nb) (P := sr2lvkpIsP L W)
        (kk := sr2lvkpKk L W η N es) C.Lc Gd.NO
        (fun q => C.cellSet l (word l) q.1 q.2.1 q.2.2) := fun l => by
    rw [← sr2lvkpi_projSO]; rfl
  have hSF : ∀ l, (sr2lvkpPar L W η N es word).SF l = Gd.SF (word l) := fun l => rfl
  have hO : ∀ l, Gd.SO (word l) ⊆ range Gd.NO := fun l => ((Gd.par_ok word l).2.2.1)
  have hGd := Gd.sigma_eq word l₁ l₂
  simp only [Sr2lvgPar.sigma, Sr2lvgPar.xF, Sr2lvgPar.xO] at hGd ⊢
  rw [hSF, hSF, hSO, hSO, sr2lvkprc_union_sdiff_card (hO l₁) (hO l₂)
    (fun y hy => (sr2lvkpc_U_range (hT l₁) y hy).1) (fun y hy => (sr2lvkpc_U_range (hT l₂) y hy).1),
    sr2lvkprc_U_sdiff (hT l₁) (hT l₂), sr2lvkprc_U_card
      (T := fun q => C.cellSet l₁ (word l₁) q.1 q.2.1 q.2.2 \ C.cellSet l₂ (word l₂) q.1 q.2.1 q.2.2)
      (fun q hq => sdiff_subset.trans (hT l₁ q hq)), sr2lvkprc_cells_sum]
  have e1 : (Gd.SF (word l₁) \ Gd.SF (word l₂)).card + (Gd.SO (word l₁) \ Gd.SO (word l₂)).card =
      (Gd.sig (word l₁) (word l₂)).sum := hGd
  rw [← add_assoc, e1]
  simp only [sr2lvkpSig, List.sum_ofFn, sr2lvkpSigJ, sum_add_distrib, Sr2lvkdGeo.sig]
  congr 1
  rw [Finset.sum_range]

end Sigma

/-! ## 3. Exponent arithmetic for the child names -/

/-- **Child names of a bit geometry**: `SL · nNmP ≤ N^{B − k − (G + σ/n) + η'}` for any
`σ ≤ sigma`, given `FF + FO ≤ n (B − w − k)`, `nK ≥ n k − 1`, `3 ≤ n η`, `3 η ≤ η'`. -/
theorem sr2lvkprc_cJ_gen (g : Sr2lvgPar) (hg : g.OK) (l₁ l₂ σ : ℕ) (hσ : σ ≤ g.sigma l₁ l₂)
    {N : ℕ} (hn1 : 1 ≤ Nat.log2 N) {B G wo k η η' : ℚ} (hη : 0 ≤ η) (hηη : 3 * η ≤ η')
    (hηn : (3 : ℚ) ≤ Nat.log2 N * η) (h0S : 0 ≤ wo - G + η) (h0P : 0 ≤ B - wo + η)
    (hr0 : 0 ≤ B - k - (G + srExchRate N σ) + η')
    (hnK : (Nat.log2 N : ℝ) * (k : ℝ) - 1 ≤ (g.nK : ℝ))
    (hFFO : ((g.FF + g.FO : ℕ) : ℝ) ≤ (Nat.log2 N : ℝ) * ((B - wo - k : ℚ) : ℝ))
    {numJ nP SLOTS : ℕ} (hJ : numJ ≤ nP * SLOTS) (hS : SLOTS ≤ srExpSizeExact N (wo - G + η))
    (hP : nP ≤ srExpSizeExact N (B - wo + η)) :
    sr2lvgSL numJ nP * g.nNmP nP l₁ l₂ ≤ srExpSizeExact N (B - k - (G + srExchRate N σ) + η') := by
  set n := Nat.log2 N
  have hES := srDyadicExpExact_le_mul n h0S
  have hEP := srDyadicExpExact_le_mul n h0P
  set ES := srDyadicExpExact n (wo - G + η)
  set EP := srDyadicExpExact n (B - wo + η)
  obtain ⟨-, hF1c, -, hO1c⟩ := hg l₁
  obtain ⟨-, hF2c, -, hO2c⟩ := hg l₂
  have h1 := card_sdiff_add_card_inter (g.SF l₁) (g.SF l₂)
  have h2 := card_sdiff_add_card_inter (g.SO l₁) (g.SO l₂)
  rw [hF1c] at h1; rw [hO1c] at h2
  have hsig : g.sigma l₁ l₂ = (g.SF l₁ \ g.SF l₂).card + (g.SO l₁ \ g.SO l₂).card := rfl
  have hb : (g.bF l₁ l₂).card + (g.bO l₁ l₂).card = g.FF + g.FO - g.sigma l₁ l₂ := by
    change (g.SF l₁ ∩ g.SF l₂).card + (g.SO l₁ ∩ g.SO l₂).card = _
    omega
  have hσle : g.sigma l₁ l₂ ≤ g.FF + g.FO := by omega
  have hSL : sr2lvgSL numJ nP ≤ 2 ^ (ES + 1) := by
    unfold sr2lvgSL
    have h1 : numJ / nP ≤ SLOTS := Nat.div_le_of_le_mul hJ
    have := Nat.one_le_two_pow (n := ES)
    have : SLOTS ≤ 2 ^ ES := hS
    rw [pow_succ]; omega
  have hU : g.unS nP + 1 ≤ 2 ^ (EP - (g.nK + g.FF + g.FO) + 1) := by
    change nP / 2 ^ (g.nK + g.FF + g.FO) + 1 ≤ _
    set s := g.nK + g.FF + g.FO
    have hP' : nP ≤ 2 ^ EP := hP
    have h1 : nP ≤ 2 ^ s * 2 ^ (EP - s) := by
      rw [← pow_add]; exact hP'.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 := Nat.div_le_of_le_mul h1
    have h3 : 1 ≤ 2 ^ (EP - s) := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hpow : sr2lvgSL numJ nP * g.nNmP nP l₁ l₂ ≤
      2 ^ (ES + 1 + (g.FF + g.FO - g.sigma l₁ l₂) + (EP - (g.nK + g.FF + g.FO) + 1)) := by
    unfold Sr2lvgPar.nNmP
    calc sr2lvgSL numJ nP * (2 ^ (g.bF l₁ l₂).card * (2 ^ (g.bO l₁ l₂).card * (g.unS nP + 1)))
        ≤ 2 ^ (ES + 1) * (2 ^ (g.bF l₁ l₂).card * (2 ^ (g.bO l₁ l₂).card *
            2 ^ (EP - (g.nK + g.FF + g.FO) + 1))) := by gcongr
      _ = _ := by rw [← hb]; simp only [← pow_add]; ring_nf
  refine hpow.trans ?_
  unfold srExpSizeExact
  refine Nat.pow_le_pow_right (by norm_num) ?_
  rw [srDyadicExpExact_ge_iff _ _ hr0]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hx : (srExchRate N σ : ℝ) * n = σ := by
    unfold srExchRate
    have : max 1 (n : ℚ) = n := max_eq_right (by exact_mod_cast hn1)
    rw [this]; push_cast; field_simp
  have hηnR : (3 : ℝ) ≤ n * (η : ℝ) := by exact_mod_cast hηn
  have hηηR : 3 * (η : ℝ) ≤ η' := by exact_mod_cast hηη
  have hnn : (0 : ℝ) ≤ n := by positivity
  have p2 := mul_le_mul_of_nonneg_left hηηR hnn
  have hσR : (σ : ℝ) ≤ (g.sigma l₁ l₂ : ℝ) := by exact_mod_cast hσ
  have hmul : (n : ℝ) * (((B - k - (G + srExchRate N σ) + η' : ℚ)) : ℝ) =
      n * ((B : ℝ) - k - G + η') - σ := by
    rw [← hx]; push_cast; ring
  rw [hmul]
  push_cast at hES hEP hFFO ⊢
  rw [Nat.cast_sub hσle]
  push_cast
  rcases le_total EP (g.nK + g.FF + g.FO) with h | h
  · rw [Nat.sub_eq_zero_of_le h]
    push_cast
    nlinarith
  · rw [Nat.cast_sub h]
    push_cast
    nlinarith

/-! ## 4. The excess of the projected cells and `FF + FO` -/

section FFO

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
include hL hset hW hdom

/-- **The projected cells' overshoot**: for `0 ≤ x ≤ o`,
`Lr Σ_P λ (x + σ/4) + (Lr Σ lam + nb M) σ/8 ≤ n Σ_P λ x + σ n`. -/
theorem sr2lvkprc_excess (hF : Sr2StepFBound S) (hη : 0 ≤ η) (hηm : η ≤ sr2LSlack ^ 2 / 16)
    (hn : 16 * (3 * (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) +
      (L.nb * sr2lvkpMB L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 8) ≤
        3 * ((sr2LSlack : ℚ) : ℝ) * (Nat.log2 N : ℝ))
    (x : Fin L.nb → ℚ) (hx0 : ∀ j, 0 ≤ x j) (hxo : ∀ j, x j ≤ (W j).o) :
    sr2lvkdLr L η N * ∑ j, (if sr2lvkpIsP L W j.val then
        ((L.lam (sr2lvkdXs N es) j * (x j + sr2LSlack / 4) : ℚ) : ℝ) else 0) +
      (sr2lvkdLr L η N * ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) + L.nb * sr2lvkpMB L W) *
        ((sr2LSlack : ℚ) : ℝ) / 8 ≤
      (Nat.log2 N : ℝ) * ((∑ j, if sr2lvkpIsP L W j.val then L.lam (sr2lvkdXs N es) j * x j
        else 0 : ℚ) : ℝ) + ((sr2LSlack : ℚ) : ℝ) * (Nat.log2 N : ℝ) := by
  set xs := sr2lvkdXs N es
  set σ : ℚ := sr2LSlack
  have hσ : (0 : ℚ) < σ := sr2LSlack_pos
  have hσ1 : σ ≤ 1 / 16 := by simp only [σ]; sr2_slack
  set P : ℚ := ∑ j, if sr2lvkpIsP L W j.val then L.lam xs j * x j else 0
  set Q : ℚ := ∑ j, if sr2lvkpIsP L W j.val then L.lam xs j else 0
  have hl : ∀ j, 0 ≤ L.lam xs j := fun j => hL.lam_nonneg _ hdom j
  have ho : ∀ j, 0 ≤ (W j).o := fun j => (hx0 j).trans (hxo j)
  have hii : ∑ j, (if sr2lvkpIsP L W j.val then
      ((L.lam xs j * (x j + σ / 4) : ℚ) : ℝ) else 0) = (P : ℝ) + ((σ : ℚ) : ℝ) / 4 * (Q : ℝ) := by
    simp only [P, Q, Rat.cast_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases hP : sr2lvkpIsP L W j.val
    · simp
    · simp only [ite_true]; push_cast; ring
  have hP0 : 0 ≤ P := sum_nonneg fun j _ => by
    split
    · exact mul_nonneg (hl j) (hx0 j)
    · exact le_rfl
  have hP2 : P ≤ 2 := by
    refine le_trans (sum_le_sum fun j _ => ?_) (sr2lvkprx_mix_o hL hset hW hdom hF)
    split
    · exact mul_le_mul_of_nonneg_left (hxo j) (hl j)
    · exact mul_nonneg (hl j) (ho j)
  have hQ0 : 0 ≤ Q := sum_nonneg fun j _ => by
    split
    · exact hl j
    · exact le_rfl
  have hQ1 : Q ≤ 1 := by
    rw [← hL.lam_sum _ hdom]
    refine sum_le_sum fun j _ => ?_
    split
    · exact le_rfl
    · exact hl j
  have hΛ := sr2lvkprg_lam_le hL hset hF hW hdom
  have hΛ0 : 0 ≤ ∑ j, sr2lvkpLam L W N es j :=
    sum_nonneg fun j _ => sr2lvkprf_lam_nonneg hL hW hdom j
  have hΛR : ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) = ((∑ j, sr2lvkpLam L W N es j : ℚ) : ℝ) := by
    push_cast; rfl
  have hLr : sr2lvkdLr L η N = (Nat.log2 N : ℝ) * (1 + ((η / σ : ℚ) : ℝ)) +
      (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by
    unfold sr2lvkdLr; push_cast; ring
  have ha : η / σ ≤ σ / 16 := by
    rw [div_le_iff₀ hσ]; nlinarith
  have hexc := sr2lvkprx_excess (n := (Nat.log2 N : ℝ)) (a := ((η / σ : ℚ) : ℝ))
    (c0 := (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ)) (P := (P : ℝ)) (Q := (Q : ℝ))
    (Λ := ((∑ j, sr2lvkpLam L W N es j : ℚ) : ℝ)) (D := (L.nb * sr2lvkpMB L W : ℝ))
    (σ := ((σ : ℚ) : ℝ)) (by exact_mod_cast hσ)
    (by rw [show (1 / 16 : ℝ) = ((1 / 16 : ℚ) : ℝ) by norm_num]; exact_mod_cast hσ1)
    (by exact_mod_cast div_nonneg hη hσ.le) (by push_cast; exact_mod_cast ha)
    (Nat.cast_nonneg _) (by have : (0 : ℚ) ≤ (2 * L.nb + 4) / sr2LSlack := by positivity
                            exact_mod_cast this)
    (by exact_mod_cast hP0) (by exact_mod_cast hP2) (by exact_mod_cast hQ0)
    (by exact_mod_cast hQ1) (by exact_mod_cast hΛ0) (by exact_mod_cast hΛ) (by positivity) hn
  rw [hii, hΛR, hLr]
  nlinarith

/-- **`FF + FO ≤ n (B − w − k)`** for the full bit geometry (any tag words). -/
theorem sr2lvkprc_FFO (hF : Sr2StepFBound S) (hη : 0 ≤ η)
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) (hηm : η ≤ sr2LSlack ^ 2 / 16)
    (hn : 16 * (3 * (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) +
      (L.nb * sr2lvkpMB L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 8) ≤
        3 * ((sr2LSlack : ℚ) : ℝ) * (Nat.log2 N : ℝ)) (word : ℕ → ℕ) :
    (((sr2lvkpPar L W η N es word).FF + (sr2lvkpPar L W η N es word).FO : ℕ) : ℝ) ≤
      (Nat.log2 N : ℝ) * (((S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) -
        L.k (sr2lvkdXs N es) : ℚ) : ℝ) := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set Gd := sr2lvkpGd L W N es
  set t := sr2lvkpT L W η N es
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hl : ∀ j, 0 ≤ L.lam xs j := fun j => hL.lam_nonneg _ hdom j
  have ho : ∀ j, 0 ≤ (W j).o := fun j => by
    rcases (hW j).o_pos with h | h
    · rw [h]
    · linarith
  have hf : ∀ j, 0 ≤ (W j).f := fun j => by linarith [(hW j).f_pos]
  have hFF : (((sr2lvkpPar L W η N es word).FF : ℕ) : ℝ) ≤ (n : ℝ) * ((L.mix xs fun j => (W j).f
      : ℚ) : ℝ) := sr2lvkdd_floor_sum_le hL hdom n _ hf
  -- the dense omitted sources
  have hFOd : ((Gd.FO : ℕ) : ℚ) ≤ (n : ℚ) * ∑ j, (if sr2lvkpIsP L W j.val then 0 else
      L.lam xs j * (W j).o) := by
    change ((∑ j, (if sr2lvkpIsP L W j.val then 0 else
      ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊) : ℕ) : ℚ) ≤ _
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    split_ifs
    · simp
    · have := Nat.floor_le (show 0 ≤ L.lam xs j * (W j).o * (n : ℚ) by
        have := mul_nonneg (hl j) (ho j); positivity)
      linarith
  -- the projected cells
  have hrep : ((t * sr2lvkpRepW L W η N es (sr2lvkpFc L W) : ℕ) : ℝ) =
      ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        (((∑ s ∈ range t, ∑ c ∈ range (sr2lvkpKk L W η N es j.val), sr2lvkpFc L W j.val : ℕ))
          : ℝ) else 0) := by
    unfold sr2lvkpRepW
    rw [Finset.sum_range (fun g => if sr2lvkpIsP L W g then
      sr2lvkpKk L W η N es g * sr2lvkpFc L W g else 0), mul_sum]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    split
    · simp only [sum_const, card_range, smul_eq_mul]; ring
    · simp
  have hT := sr2lvkprx_total hL hW hη hdom (fun j => (W j).o) ho (fun j => le_rfl)
    (fun j _ _ => sr2lvkpFc L W j.val)
    (fun j hP _ _ => by
      have := sr2lvkprx_fc L W hW hBig j.2 hP
      simpa only [Fin.eta] using this)
  have hE := sr2lvkprc_excess hL hset hW hdom hF hη hηm hn (fun j => (W j).o) ho (fun j => le_rfl)
  have hFO : ((sr2lvkpPar L W η N es word).FO : ℕ) =
      Gd.FO + t * sr2lvkpRepW L W η N es (sr2lvkpFc L W) := rfl
  -- room
  have hroom : L.mix xs (fun j => (W j).f) + ∑ j, (if sr2lvkpIsP L W j.val then 0 else
      L.lam xs j * (W j).o) + (∑ j, if sr2lvkpIsP L W j.val then L.lam xs j * (W j).o else 0) +
        sr2LSlack ≤ (S.st xs).B - S.w xs - L.k xs := by
    have hB : (S.st xs).B = ∑ j, L.lam xs j * (L.blk j).s.B := by rw [hL.st _ hdom]; rfl
    have hw : S.w xs = ∑ j, L.lam xs j * (L.blk j).w := hL.w _ hdom
    have hk : L.k xs = ∑ j, L.lam xs j * (W j).k := by rw [sr2lvkdd_k hW]; rfl
    have hsl : ∑ j, L.lam xs j * sr2LSlack = sr2LSlack := by
      rw [← sum_mul, hL.lam_sum _ hdom, one_mul]
    rw [hB, hw, hk, ← hsl]
    unfold Sr2LaySpec.mix
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left (hW j).room (hl j)
    split_ifs <;> nlinarith
  have hroomR : (((L.mix xs (fun j => (W j).f) + ∑ j, (if sr2lvkpIsP L W j.val then 0 else
      L.lam xs j * (W j).o) + (∑ j, if sr2lvkpIsP L W j.val then L.lam xs j * (W j).o else 0) +
        sr2LSlack : ℚ)) : ℝ) ≤ ((((S.st xs).B - S.w xs - L.k xs : ℚ)) : ℝ) := by
    exact_mod_cast hroom
  have hFOdR : ((Gd.FO : ℕ) : ℝ) ≤ (n : ℝ) * ((∑ j, (if sr2lvkpIsP L W j.val then 0 else
      L.lam xs j * (W j).o) : ℚ) : ℝ) := by exact_mod_cast hFOd
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hroomR hnn
  rw [Nat.cast_add, hFO, Nat.cast_add, hrep]
  push_cast at this hE hT hFF hFOdR ⊢
  nlinarith

end FFO

/-! ## 5. Tuples of the projected family -/

/-- **The tuples of the projected family.** -/
theorem sr2lvkprc_mem (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) (φ) (ξ : ℕ → ZMod (2 ^ w))
    {c : Sr2Tup numR numJ w nP} (hc : c ∈ (sr2lvkpFamAt S L W η N es inst π rd).tups φ ξ) :
    c.pop = 0 ∧ c.cI = numI ∧ c.ti.capA = sr2lvtCapA rd numR ∧
      ∃ l₁ l₂, c.sig = sr2lvkpSig L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
          (sr2lvkpWord L W η N es φ l₂) ∧
        c.cJ = sr2lvgSL numJ nP *
          (sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ)).nNmP nP l₁ l₂ := by
  by_cases h : 0 < numR ∧ 0 < numJ
  · have ht : (sr2lvkpFamAt S L W η N es inst π rd).tups φ ξ = sr2lvtTups inst π
        (sr2lvkpFrameOf L W η N es π φ) rd ξ
        (sr2lvkpLabOf L W η N es π ⟨0, h.1⟩ ⟨0, h.2⟩ φ) := dif_pos h
    rw [ht] at hc
    obtain ⟨τ, -, rfl⟩ := sr2lvt_mem inst π _ rd ξ _ hc
    exact ⟨rfl, rfl, rfl, _, _, rfl, rfl⟩
  · have ht : (sr2lvkpFamAt S L W η N es inst π rd).tups φ ξ = [] := dif_neg h
    rw [ht] at hc; simp at hc

/-! ## 6. `Σσ ≤ 3n/2` -/

section SumLe

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
include hL hset hW hdom

/-- **`Σσ ≤ 2 n`**. -/
theorem sr2lvkprc_sum_le (hF : Sr2StepFBound S) (hη : 0 ≤ η)
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) (hηm : η ≤ sr2LSlack ^ 2 / 16)
    (hn : 16 * (3 * (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) +
      (L.nb * sr2lvkpMB L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 8) ≤
        3 * ((sr2LSlack : ℚ) : ℝ) * (Nat.log2 N : ℝ))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (l₁ X₁ l₂ X₂ : ℕ) :
    (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂).sum ≤ 2 * Nat.log2 N := by
  set xs := sr2lvkdXs N es
  have hsum := sr2lvkprx_sig_cap hL hset hW hdom hF hη hBig hηm hn l₁ X₁ l₂ X₂
  set n := Nat.log2 N
  have hl : ∀ j, 0 ≤ L.lam xs j := fun j => hL.lam_nonneg _ hdom j
  have hsl : ∑ j, L.lam xs j * sr2LSlack = sr2LSlack := by
    rw [← sum_mul, hL.lam_sum _ hdom, one_mul]
  have hR : (S.st xs).R = ∑ j, L.lam xs j * (L.blk j).s.R := by rw [hL.st _ hdom]; rfl
  have s1 : ∑ j, L.lam xs j * sr2lvkdcCap (L.blk j).s (W j) + sr2LSlack ≤ (S.st xs).R := by
    rw [hR, ← hsl, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (sr2lvkprx_cap_blk hL hW hcap j).1 (hl j)
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hF3 := hF xs hdom
  unfold sr2fsF at hF3
  have := hinv.A_gt; have := hinv.B_gt
  have hσ := sr2LSlack_pos
  have hR32 : ∑ j, L.lam xs j * sr2lvkdcCap (L.blk j).s (W j) + sr2LSlack ≤ 2 := by linarith
  have hR32R : (((∑ j, L.lam xs j * sr2lvkdcCap (L.blk j).s (W j) + sr2LSlack : ℚ)) : ℝ) ≤ 2 := by
    exact_mod_cast hR32
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hR32R hnn
  have h2 : (((sr2lvkpSig L W η N es l₁ X₁ l₂ X₂).sum : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    push_cast at hsum this ⊢
    nlinarith
  exact_mod_cast h2

end SumLe

/-! ## 7. The crossing fields -/

/-- `3 η ≤ kη η`. -/
theorem sr2lvkprc_Keta_ge (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) :
    3 * η ≤ (sr2lvkpKη L W : ℚ) * η := by
  have : (16 : ℚ) ≤ (sr2lvkpKη L W : ℚ) := by
    unfold sr2lvkpKη; push_cast
    have : (0 : ℚ) ≤ (⌈(∑ j, |(sr2lvkdTy L W j).price| + 8) / (sr2LSlack : ℝ)⌉₊ : ℚ) :=
      Nat.cast_nonneg _
    linarith
  nlinarith

/-- **The crossing fields of the projected family.** -/
theorem sr2lvkpr_cross_done : stub_pi% @sr2lvkpr_cross.stmt := by
  intro S L hL hset m har hF W hW hcap hproj η hη hηmax
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  set T : ℚ := 16 * (3 * ((2 * L.nb + 4) / sr2LSlack) + (L.nb * sr2lvkpMB L W) * sr2LSlack / 8) /
    (3 * sr2LSlack)
  set m0 := ⌈3 / η⌉₊ + ⌈T⌉₊ + 1
  refine ⟨2 ^ m0, 2, Nat.one_le_two_pow, ?_⟩
  intro lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := m0); omega
  have hlog : m0 ≤ Nat.log2 N := (Nat.le_log2 hN0).2 hN
  set n := Nat.log2 N
  have hN2 : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ m0 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hn1 : 1 ≤ n := by omega
  have hnT : T ≤ (n : ℚ) :=
    (Nat.le_ceil T).trans (by exact_mod_cast (by omega : ⌈T⌉₊ ≤ n))
  have hnη : 3 / η ≤ (n : ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈3 / η⌉₊ ≤ n))
  have hηn : (3 : ℚ) ≤ n * η := by
    rw [div_le_iff₀ hη] at hnη; linarith
  have hn : 16 * (3 * (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) +
      (L.nb * sr2lvkpMB L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 8) ≤
        3 * ((sr2LSlack : ℚ) : ℝ) * (n : ℝ) := by
    have h3 : (0 : ℚ) < 3 * sr2LSlack := by positivity
    have : 16 * (3 * ((2 * L.nb + 4) / sr2LSlack) + (L.nb * sr2lvkpMB L W) * sr2LSlack / 8) ≤
        3 * sr2LSlack * (n : ℚ) := by
      have := (div_le_iff₀ h3).1 hnT
      linarith
    exact_mod_cast this
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  have hBig := sr2lvkpb_big L W hW
  have hηm : η ≤ sr2LSlack ^ 2 / 16 := hηmax
  obtain ⟨_, _, _, hinv⟩ := hset _ hdom
  obtain ⟨-, -, hJ, -, -, hP, -, hS⟩ := hpre.pool
  have hsz := hpre.size
  have hchild := fun l₁ X₁ l₂ X₂ =>
    sr2lvkprx_child hL hset hW hdom hF hη.le hBig hηm hn hcap hN2 l₁ X₁ l₂ X₂
  refine {
    sig_le := fun l₁ X₁ l₂ X₂ σ hσm => ?_
    child_R := fun l₁ X₁ l₂ X₂ => (hchild l₁ X₁ l₂ X₂).1
    child_G := fun l₁ X₁ l₂ X₂ => (hchild l₁ X₁ l₂ X₂).2
    sizes := fun φ _ ξ c hc => ?_ }
  · -- sig_le
    have hs := sr2lvkprc_sum_le hL hset hW hdom hF hη.le hBig hηm hn hcap l₁ X₁ l₂ X₂
    simp only [sr2lvkpSig, List.mem_ofFn] at hσm
    obtain ⟨j, rfl⟩ := hσm
    have h1 : sr2lvkpSigJ L W η N es l₁ X₁ l₂ X₂ j ≤ (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂).sum := by
      simp only [sr2lvkpSig, List.sum_ofFn]
      exact single_le_sum (f := sr2lvkpSigJ L W η N es l₁ X₁ l₂ X₂) (fun _ _ => Nat.zero_le _)
        (mem_univ j)
    change _ ≤ 2 * (n + 1)
    omega
  · -- sizes
    obtain ⟨hpop, hcI, hcA, l₁, l₂, hsig, hcJ⟩ := sr2lvkprc_mem S L W η N es inst π _ φ ξ hc
    set word := sr2lvkpWord L W η N es φ
    have hG := (hchild l₁ (word l₁) l₂ (word l₂)).2.1
    obtain ⟨hR', hA', hB', hX', hG'⟩ := sr2lvkdc_child (S := S) hW N es
      (sr2lvkpSig L W η N es l₁ (word l₁) l₂ (word l₂))
    rw [hB', hG'] at hG
    have hηη := sr2lvkprc_Keta_ge L W hη.le
    obtain ⟨_, _, _, hinv'⟩ := hset _ hpre.dom
    have := hinv'.X_nonneg; have := hinv'.G_nonneg; have := hinv'.G_lt; have := hinv'.w_lt
    have := hinv'.A_gt; have := hinv'.B_gt; have := hinv'.X_le
    show c.cI ≤ _ ∧ _
    rw [hpop, hsig, hA', hB', hX', hG']
    refine ⟨?_, ?_, ?_⟩
    · rw [hcI]
      exact hsz.2.1.trans (srExpSizeExact_mono _ (by linarith) (by linarith))
    · rw [hcJ]
      have hnK : (n : ℝ) * ((L.k (es.map (srExchRate N)) : ℚ) : ℝ) - 1 ≤
          (((sr2lvkpPar L W η N es word).nK : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one (L.k (es.map (srExchRate N)) * (n : ℚ))
        have h : (n : ℚ) * L.k (es.map (srExchRate N)) - 1 ≤
            ((⌊L.k (es.map (srExchRate N)) * (n : ℚ)⌋₊ : ℕ) : ℚ) := by linarith
        exact_mod_cast h
      have hσle : (sr2lvkpSig L W η N es l₁ (word l₁) l₂ (word l₂)).sum ≤
          (sr2lvkpPar L W η N es word).sigma l₁ l₂ :=
        (sr2lvkprc_sigma L W η N es word l₁ l₂).ge
      refine sr2lvkprc_cJ_gen (wo := S.w (es.map (srExchRate N))) (k := L.k (es.map (srExchRate N)))
        (B := (S.st (es.map (srExchRate N))).B) (G := (S.st (es.map (srExchRate N))).G)
        _ (sr2lvkpi_par_ok L W η N es word) l₁ l₂ _ hσle hn1 hη.le hηη hηn (by linarith) (by linarith) (by linarith) hnK
        (sr2lvkprc_FFO hL hset hW hdom hF hη.le hBig hηm hn word) hJ hS hP
    · rw [hcA]
      exact (sr2lvkdc_capA csr).trans (hsz.2.2.2.1.trans
        (srExpSizeExact_mono _ (by linarith) (by linarith)))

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
# Projected wTups: the stored crossing counts are words (`ModSr2LayVisKindProjRamTuSw`)

Prefix `sr2lvkptsw`. **`sr2lvkptsw_sigw`**: every entry of the stored pair values `sr2lvkpaeS` is at
most `NF + NO` of the full geometry, hence at most `2^(8 Wb + 2 nb + 32)` once `nK + NF + NO ≤ Wb`.
This is the `hsigw` hypothesis of the adapter spec (`Sr2lkrtaMSpec`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- A generic bound: the crossing sum of a valid geometry is at most `NF + NO`. -/
theorem sr2lvkptsw_sigma_le (g : Sr2lvgPar) (hg : g.OK) (l₁ l₂ : ℕ) :
    g.sigma l₁ l₂ ≤ g.NF + g.NO := by
  obtain ⟨h1, -, h2, -⟩ := hg l₁
  have e1 := card_le_card h1
  have e2 := card_le_card h2
  rw [card_range] at e1 e2
  have a1 := card_le_card (sdiff_subset (s := g.SF l₁) (t := g.SF l₂))
  have a2 := card_le_card (sdiff_subset (s := g.SO l₁) (t := g.SO l₂))
  change (g.SF l₁ \ g.SF l₂).card + (g.SO l₁ \ g.SO l₂).card ≤ _
  omega

/-- **The stored crossing counts are words.** -/
theorem sr2lvkptsw_sigw (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) {Wb : ℕ} {B : ℤ}
    (hwb : (sr2lvkpaeG L W η N es φ).nK + (sr2lvkpaeG L W η N es φ).NF +
      (sr2lvkpaeG L W η N es φ).NO ≤ Wb)
    (hB : ((2 ^ (8 * Wb + 2 * L.nb + 32) : ℕ) : ℤ) ≤ B) :
    ∀ l₁ < 2 ^ (sr2lvkpaeG L W η N es φ).nK, ∀ l₂ < 2 ^ (sr2lvkpaeG L W η N es φ).nK,
      ∀ r < L.nb, ((sr2lvkpaeS L W η N es φ l₁ l₂).getD r 0 : ℤ) ≤ B := by
  intro l₁ _ l₂ _ r hr
  have hok := sr2lvkpi_par_ok L W η N es (sr2lvkpWord L W η N es φ)
  have hsum : (sr2lvkpaeG L W η N es φ).sigma l₁ l₂ =
      (sr2lvkpSig L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
        (sr2lvkpWord L W η N es φ l₂)).sum :=
    sr2lvkprc_sigma L W η N es (sr2lvkpWord L W η N es φ) l₁ l₂
  have hle : (sr2lvkpaeG L W η N es φ).sigma l₁ l₂ ≤ (sr2lvkpaeG L W η N es φ).NF +
      (sr2lvkpaeG L W η N es φ).NO := sr2lvkptsw_sigma_le (sr2lvkpaeG L W η N es φ) hok l₁ l₂
  have h1 : (sr2lvkpaeS L W η N es φ l₁ l₂).getD r 0 ≤
      (sr2lvkpaeS L W η N es φ l₁ l₂).sum := by
    change (sr2lvkpSig L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
      (sr2lvkpWord L W η N es φ l₂)).getD r 0 ≤ (sr2lvkpSig L W η N es l₁ _ l₂ _).sum
    unfold sr2lvkpSig
    rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_ofFn, List.sum_ofFn]
    exact single_le_sum (f := sr2lvkpSigJ L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
      (sr2lvkpWord L W η N es φ l₂)) (fun _ _ => Nat.zero_le _) (mem_univ (⟨r, hr⟩ : Fin L.nb))
  have h2 : (sr2lvkpaeS L W η N es φ l₁ l₂).sum ≤ Wb := by
    change (sr2lvkpSig L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
      (sr2lvkpWord L W η N es φ l₂)).sum ≤ _
    omega
  have h3 : Wb < 2 ^ Wb := Nat.lt_two_pow_self
  have h4 : 2 ^ Wb ≤ 2 ^ (8 * Wb + 2 * L.nb + 32) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : (((sr2lvkpaeS L W η N es φ l₁ l₂).getD r 0 : ℕ) : ℤ) ≤ ((2 ^ (8 * Wb + 2 * L.nb + 32) : ℕ) : ℤ) := by
    exact_mod_cast (h1.trans h2).trans (h3.le.trans h4)
  exact h5.trans hB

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
# wTups: the provisional adapter statement and the projected glue (`ModSr2LayVisKindProjRamTuS`)

Prefix `sr2lvkptu`. `Sr2lvkptuSpec lim Q iA d TA EB Scr` is the **agreed shape** of the generic
tuple adapter `sr2lkrta_meets` (a87ab452e7e1dd9b1 / successor, ModSr2LayKindRamLibTupsAd*),
written as a predicate so that the wrappers can be finished before it lands: for any stored
geometry `g, sigOf` with frame `F`, the procedure at `iA` (args `sr2lcArgs ++ [PH, TUP, PG, Wb,
SCR]`) writes the tuple system of the dense labelling `sr2lvlLab g sigOf π v₀ j₀` in
`[TUP, TEND)`, `TEND ≤ TUP + EB`, using scratch `[SCR, SCR + Scr)`, within time `TA`. `TA`, `EB`,
`Scr` are abstract in `(g, nb, Wb, numR, numI, numJ, nP, w, capA)`. Word:
`2^(8Wb+2nb+32) + space ≤ word` (B = 4Wb + nb + 12) and the core facts `2·2^w`, `numR + numJ + numI + 2^w`.
The CSR facts are `Sr2Room.below` at `TUP`, the `L_VAL` range (`= Sr2lkrtLR csr`) and the clamped sentinel
`TUP + 2^(w+1) ≤ space` (NOT `Sr2Room` at the restricted space: with all lists empty `L_VAL` is
unconstrained; the adapter clamps the CSR, ModSr2LayKindRamLibTupsClamp; agreed with
ac69b414e2721bf1d, 2026-12-23).

When `sr2lkrta_meets` builds: prove `Sr2lvkptuSpec` from it (Meets.mono for a monotone time
bound) and use `sr2lvkptu_ad` here (projected) / `sr2lvkdtu_ad` (dense).

**`sr2lvkptu_ad`**: the adapter hypothesis `Sr2lvkptuAd` of the projected core from the spec,
the contract's `Sr2lcPre`, phases, and the arithmetic facts.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The provisional statement of the tuple adapter** at `(lim, Q, iA, d)`. -/
def Sr2lvkptuSpec (lim : Limits) (Q : Program) (iA d : ℕ)
    (TA EB Scr : Sr2lvgPar → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) (nb Wb : ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w))
    (N POOL SLOTS PH TUP PG PGE SCR SFT SOT RFT ROT SIGT : ℕ),
    (∀ a, sr2stIn csr a → a < TUP) →
    (∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w) →
    TUP + 2 ^ (w + 1) ≤ lim.space →
    (∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)) → POOL + numJ ≤ TUP →
    Sr2lcPhasesAt μ PH F.nCls ξ → PH + F.nCls ≤ TUP →
    (∀ (x : Fin numR) (a : Fin nP), (F.cls (x, a)).val = x.val * nP + a.val) →
    (0 < numR ∧ 0 < numJ → (sr2lkrlEdgeList inst π g).toFinset = sr2lcEdges inst π F) →
    (∀ h : 0 < numR ∧ 0 < numJ,
      Sr2lvtLabOK inst π F (sr2lvlLab g sigOf π ⟨0, h.1⟩ ⟨0, h.2⟩) ∧
        Sr2lvtRpOK inst π F (sr2lvlLab g sigOf π ⟨0, h.1⟩ ⟨0, h.2⟩)) →
    Sr2lkrlParLoc μ PG PGE g sigOf nb →
    μ (PG + 5) = SFT → μ (PG + 6) = SOT → μ (PG + 7) = RFT → μ (PG + 8) = ROT →
    μ (PG + 9) = SIGT → PG + 11 ≤ PGE →
    (SFT + 2 ^ g.nK * g.NF ≤ PGE ∧ SOT + 2 ^ g.nK * g.NO ≤ PGE ∧
      RFT + 2 ^ g.nK * g.NF ≤ PGE ∧ ROT + 2 ^ g.nK * g.NO ≤ PGE ∧
      SIGT + 2 ^ g.nK * 2 ^ g.nK * nb ≤ PGE) →
    (PG ≤ SFT ∧ PG ≤ SOT ∧ PG ≤ SIGT) →
    g.OK → g.nK + g.NF + g.NO ≤ Wb → numR ≤ 2 ^ Wb → numJ ≤ 2 ^ Wb → nP ≤ 2 ^ Wb →
    TUP + EB g nb Wb numR numI numJ nP w inst.capA inst.capB ≤ PG → PGE ≤ SCR →
    SCR + Scr g nb Wb numR numI numJ nP w inst.capA inst.capB ≤ lim.space →
    ((2 ^ (8 * Wb + 2 * nb + 32) : ℕ) : ℤ) + lim.space ≤ lim.word →
    (∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, ∀ r < nb, ((sigOf l₁ l₂).getD r 0 : ℤ) ≤ lim.word) →
    ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word → ((numR + numJ + numI + 2 ^ w : ℕ) : ℤ) ≤ lim.word →
    d + 12 < lim.depth →
    Meets lim Q iA d (sr2lcArgs csr N nP POOL SLOTS ++
        [(PH : ℤ), (TUP : ℤ), (PG : ℤ), (Wb : ℤ), (SCR : ℤ)]) μ
      (TA g nb Wb numR numI numJ nP w inst.capA inst.capB)
      (fun res μ' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧
        TEND ≤ TUP + EB g nb Wb numR numI numJ nP w inst.capA inst.capB ∧
        Sr2TupMemLoc μ' TUP TEND
          (if h : 0 < numR ∧ 0 < numJ then
            sr2lvtTups inst π F (Sr2lcRd.ofCsr csr) ξ (sr2lvlLab g sigOf π ⟨0, h.1⟩ ⟨0, h.2⟩)
          else []) ∧
        ∀ a < TUP, μ' a = μ a)

/-- **The generic glue**: the spec at a memory `μ'` that agrees with `μ` below `PG`, from the
contract's facts on `μ` (CSR, room, pool, phases transported to `μ'`). -/
theorem sr2lvkptu_glue {lim lim' : Limits} {Q : Program} {iA d : ℕ}
    {TA EB Scr : Sr2lvgPar → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hS : Sr2lvkptuSpec lim' Q iA d TA EB Scr)
    {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {nb Wb : ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ} (csr : SrListCsr inst μ)
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} {ξ : ℕ → ZMod (2 ^ w)}
    {N POOL SLOTS PH TUP PG PGE SCR : ℕ}
    (hroom : Sr2Room csr lim TUP)
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)) (hPT : POOL + numJ ≤ TUP)
    (hph : Sr2lcPhasesAt μ PH F.nCls ξ) (hPH : PH + F.nCls ≤ TUP)
    (hag : ∀ a < PG, μ' a = μ a)
    (hcls : ∀ (x : Fin numR) (a : Fin nP), (F.cls (x, a)).val = x.val * nP + a.val)
    (hF : 0 < numR ∧ 0 < numJ → (sr2lkrlEdgeList inst π g).toFinset = sr2lcEdges inst π F)
    (hlab : ∀ h : 0 < numR ∧ 0 < numJ,
      Sr2lvtLabOK inst π F (sr2lvlLab g sigOf π ⟨0, h.1⟩ ⟨0, h.2⟩) ∧
        Sr2lvtRpOK inst π F (sr2lvlLab g sigOf π ⟨0, h.1⟩ ⟨0, h.2⟩))
    (hPL : Sr2lkrlParLoc μ' PG PGE g sigOf nb)
    {SFT SOT RFT ROT SIGT : ℕ}
    (h5 : μ' (PG + 5) = SFT) (h6 : μ' (PG + 6) = SOT) (h7 : μ' (PG + 7) = RFT)
    (h8 : μ' (PG + 8) = ROT) (h9 : μ' (PG + 9) = SIGT) (h11 : PG + 11 ≤ PGE)
    (hTB : SFT + 2 ^ g.nK * g.NF ≤ PGE ∧ SOT + 2 ^ g.nK * g.NO ≤ PGE ∧
      RFT + 2 ^ g.nK * g.NF ≤ PGE ∧ ROT + 2 ^ g.nK * g.NO ≤ PGE ∧
      SIGT + 2 ^ g.nK * 2 ^ g.nK * nb ≤ PGE)
    (hPGS : PG ≤ SFT ∧ PG ≤ SOT ∧ PG ≤ SIGT)
    (hok : g.OK) (hwb : g.nK + g.NF + g.NO ≤ Wb) (hnR : numR ≤ 2 ^ Wb) (hnJ : numJ ≤ 2 ^ Wb)
    (hnP : nP ≤ 2 ^ Wb)
    (hEB : TUP + EB g nb Wb numR numI numJ nP w inst.capA inst.capB ≤ PG) (hPS : PGE ≤ SCR)
    (hsp : SCR + Scr g nb Wb numR numI numJ nP w inst.capA inst.capB ≤ lim'.space)
    (hsent : TUP + 2 ^ (w + 1) ≤ lim'.space)
    (hw1 : ((2 ^ (8 * Wb + 2 * nb + 32) : ℕ) : ℤ) + lim'.space ≤ lim'.word)
    (hsigw : ∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, ∀ r < nb, ((sigOf l₁ l₂).getD r 0 : ℤ) ≤ lim'.word)
    (hw2 : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim'.word)
    (hw3 : ((numR + numJ + numI + 2 ^ w : ℕ) : ℤ) ≤ lim'.word) (hd : d + 12 < lim'.depth) :
    Meets lim' Q iA d (sr2lcArgs csr N nP POOL SLOTS ++
        [(PH : ℤ), (TUP : ℤ), (PG : ℤ), (Wb : ℤ), (SCR : ℤ)]) μ'
      (TA g nb Wb numR numI numJ nP w inst.capA inst.capB)
      (fun res μ'' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧
        TEND ≤ TUP + EB g nb Wb numR numI numJ nP w inst.capA inst.capB ∧
        Sr2TupMemLoc μ'' TUP TEND
          (if h : 0 < numR ∧ 0 < numJ then
            sr2lvtTups inst π F (Sr2lcRd.ofCsr csr) ξ (sr2lvlLab g sigOf π ⟨0, h.1⟩ ⟨0, h.2⟩)
          else []) ∧
        ∀ a < TUP, μ'' a = μ' a) := by
  have hTP : TUP ≤ PG := by omega
  have hag' : ∀ a, sr2stIn csr a → μ' a = μ a :=
    fun a ha => hag a (lt_of_lt_of_le (hroom.below a ha) hTP)
  have hLR : ∀ p < (sr2lvkptuCsr csr hag').lOff (numR * numJ),
      0 ≤ μ' ((sr2lvkptuCsr csr hag').L_VAL + p) ∧
        μ' ((sr2lvkptuCsr csr hag').L_VAL + p) < 2 ^ w := fun p hp => by
    change p < csr.lOff (numR * numJ) at hp
    have e : μ' (csr.L_VAL + p) = μ (csr.L_VAL + p) :=
      hag' _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))
    change 0 ≤ μ' (csr.L_VAL + p) ∧ μ' (csr.L_VAL + p) < 2 ^ w
    rw [e]; exact hroom.lrange p hp
  exact hS g sigOf nb Wb inst μ' (sr2lvkptuCsr csr hag') π F ξ N POOL SLOTS PH TUP PG PGE SCR
    SFT SOT RFT ROT SIGT hroom.below hLR hsent
    (fun j => (hag _ (by have := j.isLt; omega)).trans (hpool j)) hPT
    (fun c hc => (hag _ (by omega)).trans (hph c hc)) hPH hcls hF hlab hPL h5 h6 h7 h8 h9 h11
    hTB hPGS hok hwb hnR hnJ hnP hEB hPS hsp hw1 hsigw hw2 hw3 hd

set_option maxHeartbeats 4000000 in
/-- **The projected adapter hypothesis from the spec.** -/
theorem sr2lvkptu_ad {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} {N : ℕ}
    {es : List ℕ} {lim lim' : Limits} {Q : Program} {iA d : ℕ}
    {TA EB Scr : Sr2lvgPar → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hS : Sr2lvkptuSpec lim' Q iA d TA EB Scr)
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {π : Fin numJ → Fin nP} {POOL SLOTS PH TUP PB : ℕ}
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (ξ : ℕ → ZMod (2 ^ w))
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP)
    (hph : Sr2lcPhasesAt μ PH (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nCls ξ)
    (hPH : PH + (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nCls ≤ TUP)
    (hEB : TUP + EB (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkptuWb L W η N es numR numJ nP) numR numI
      numJ nP w inst.capA inst.capB ≤ PB)
    (hsp : PB + sr2lvkprpNp L.nb + sr2lvkpgiLen L W η N es +
      Scr (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkptuWb L W η N es numR numJ nP) numR numI numJ nP w
        inst.capA inst.capB ≤ lim'.space)
    (hsent : TUP + 2 ^ (w + 1) ≤ lim'.space)
    (hw1 : ((2 ^ (8 * sr2lvkptuWb L W η N es numR numJ nP + 2 * L.nb + 32) : ℕ) : ℤ) + lim'.space ≤ lim'.word)
    (hw2 : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim'.word)
    (hw3 : ((numR + numJ + numI + 2 ^ w : ℕ) : ℤ) ≤ lim'.word) (hd : d + 12 < lim'.depth) :
    Sr2lvkptuAd L W η N es lim' Q iA d csr POOL SLOTS PH TUP PB φ
      ((sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ)
      (TA (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkptuWb L W η N es numR numJ nP) numR numI numJ nP w
        inst.capA inst.capB) := by
  intro μ' hag hPL hTabs
  obtain ⟨t5, t6, t7, t8, t9, h11, hTB⟩ := sr2lvkptu_tabs L W η N es φ hTabs
  obtain ⟨hwb, hn⟩ := sr2lvkptu_wb L W η N es numR numJ nP φ
  have hdec := hpre.pool.2.1
  rw [sr2lvkptu_aargs, sr2lvkptu_tups S L W η N es inst π (Sr2lcRd.ofCsr csr) φ ξ]
  refine (sr2lvkptu_glue (N := N) (SLOTS := SLOTS) hS csr hpre.room hpre.pool.1 hpre.pool_below hph hPH
    (fun a ha => hag a (Or.inl ha)) (fun x a => rfl) (fun _ => sr2lvkpeb_hF hW inst π φ)
    (fun h => sr2lvkpeb_lab hW inst π hdec φ ⟨0, h.1⟩ ⟨0, h.2⟩) hPL t5 t6 t7 t8 t9 h11 hTB
    ⟨by omega, by omega, by omega⟩
    (sr2lvkpi_par_ok L W η N es _) (Nat.le_of_succ_le hwb) (by omega) (by omega) (by omega)
    (hEB.trans (Nat.le_add_right _ _)) le_rfl
    hsp hsent
    hw1 (sr2lvkptsw_sigw L W η N es φ (Nat.le_of_succ_le hwb)
      (by have := hw1; have h0 : (0 : ℤ) ≤ lim'.space := Nat.cast_nonneg _; linarith))
    hw2 hw3 hd).mono le_rfl ?_
  rintro r μ'' ⟨TEND, h1, h2, h3, h4, h5⟩
  exact ⟨TEND, h1, h2, h3.trans hEB, h4, h5⟩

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
# Dense visible kind RAM: the wEdges core (`ModSr2LayVisKindDenseRamEc`)

Prefix `sr2lvkdec`. The dense edge core `sr2lvkdecBody` (args `[PB, FR, OUTC, EDG, POOL, LOFF,
numR, numJ, nP]`): the G procedure at `PG = PB + sr2lvkdtLen nb` (as in `sr2lvkdwf_meets`), then
`Wb = nK + Bt + log₂(numR + numJ + nP) + 1` and the generic edge adapter `sr2lkrea_meets` with
scratch from the end of the geometry block.

* `sr2lvkdecELib b`: the 19 procedures of the edge adapter (entry `b`).
* **`sr2lvkdec_meets`**: the edge and class tables of the dense frame
  `sr2lvgFrame (G.par (sr2lveWordN φ)) ent t π` at `EDG`, `CLS` stored at `OUTC`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The edge-adapter block. -/
def sr2lvkdecELib (b : ℕ) : List Stmt :=
  [sr2lkreaBody (b + 1), sr2lkrePGBody (b + 2) (b + 3), sr2lkrePowBody,
   sr2lkreTopBody (b + 4) (b + 11) (b + 10), sr2lkrePairsBody (b + 5), sr2lkreRowBody (b + 6),
   sr2lkreStepBody (b + 7) (b + 8), sr2lkreCntBody, sr2lkrePairBody (b + 9),
   sr2lkreEntBody (b + 10), sr2lkreCopyBody, sr2lkreDAllBody (b + 12), sr2lkreDRowBody (b + 13),
   sr2lkreDonBody (b + 14) (b + 15) (b + 16), sr2lkreBitsBody, sr2lkreLowBody,
   sr2lkreDLoopBody (b + 17), sr2lkreRecvBody (b + 18), sr2lkrePassBody]

/-- The core. Args `[PB, FR, OUTC, EDG, POOL, LOFF, numR, numJ, nP]`; locals `9 PG, 10 SCR,
11 Wb`. -/
def sr2lvkdecBody (nb iGp iLog iEd : ℕ) : Stmt :=
  .set 9 (v 0 +' k (sr2lvkdtLen nb)) ;;
  .call iGp [v 0, v 1, v 9] 10 ;;
  .call iLog [v 6 +' v 7 +' v 8] 11 ;;
  .set 11 (M (v 0 +' k 4) +' M (v 0 +' k (sr2lvkdtE nb)) +' v 11 +' k 1) ;;
  .call iEd [v 9, v 5, v 4, v 6, v 7, v 8, v 11, v 3, v 2, v 10] 0

/-- Time of the core. -/
def sr2lvkdecT {nb : ℕ} (G : Sr2lvkdGeo nb) (X : ℕ → ℕ) (numR numJ nP : ℕ) : ℕ :=
  sr2lvkdgpT G + srLog2Steps (numR + numJ + nP) +
    sr2lkreaT (G.par X) nb (sr2lvkdwfWb G numR numJ nP) numR numJ + 100

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
/-- **The dense edge core meets** its contract. -/
theorem sr2lvkdec_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es))
    {lim : Limits} {P : Program} {p d bG bE iDiv iLog : ℕ}
    (hp : P[p]? = some (sr2lvkdecBody L.nb bG iLog bE))
    (hG : ∀ i < 11, P[bG + i]? = (sr2lvkdwfGLib L.nb bG iDiv)[i]?)
    (hE : ∀ i < 19, P[bE + i]? = (sr2lvkdecELib bE)[i]?)
    (hdv : P[iDiv]? = some srDivNatBody) (hlg : P[iLog]? = some srLog2Body)
    (hd : d + 11 < lim.depth)
    {μ : ℕ → ℤ} {PB FR OUTC EDG POOL LOFF numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w)
    (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2)
    (π : Fin numJ → Fin nP)
    (hseg : Seg μ PB (sr2lvkdqPar L W η N es))
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hFR : FR + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt ≤ OUTC)
    (hIn : ∀ μ'' : ℕ → ℤ, (∀ a < EDG, μ'' a = μ a) →
      (∀ v' : Fin numR, ∀ j : Fin numJ, (inst.L v' j).Nonempty ↔
        μ'' (LOFF + v'.val * numJ + j.val) < μ'' (LOFF + v'.val * numJ + j.val + 1)) ∧
      ∀ j : Fin numJ, μ'' (POOL + j.val) = ((π j).val : ℤ))
    (hOE : OUTC < EDG) (hP0 : 0 < nP) (hPN : nP ≤ numJ + 1)
    (hEB : sr2lkreEB inst π ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) L.nb EDG ≤ PB)
    (hsp : PB + sr2lvkdtLen L.nb + sr2lvkdgpLen (sr2lvkdGeoOf L W N es) +
      sr2lkreCellsW ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) L.nb
        (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) ≤ lim.space)
    (hLs : LOFF + numR * numJ < lim.space) (hPs : POOL + numJ ≤ lim.space)
    (hwG : (lim.space : ℤ) + 2 * 2 ^ ((sr2lvkdGeoOf L W N es).Bt + 1) +
      ((sr2lvkdGeoOf L W N es).nc + 1) * (sr2lvkdGeoOf L W N es).Bt +
      ((sr2lvkdGeoOf L W N es).nc + 1) + 1 ≤ lim.word)
    (hwF : (((2 * sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP + 3) *
      2 ^ (2 * sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP + 2) : ℕ) : ℤ) +
      (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(PB : ℤ), (FR : ℤ), (OUTC : ℤ), (EDG : ℤ), (POOL : ℤ), (LOFF : ℤ),
        (numR : ℤ), (numJ : ℤ), (nP : ℤ)] μ
      (sr2lvkdecT (sr2lvkdGeoOf L W N es) (sr2lveWordN φ) numR numJ nP)
      fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
        CLS ≤ END ∧
        END ≤ sr2lkreEB inst π ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) L.nb EDG ∧
        Sr2lcEdgesLoc μ' EDG CLS L.nb END inst π
          (sr2lvgFrame ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) (sr2lvkdEnt L W η N es)
            (sr2lvkdT L W η N es) (numR := numR) π)
          (sr2lkreaEt ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))
            (fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)) π)
          (sr2lkreaCl ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))
            (fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂))
            numR numJ) ∧
        ∀ a < EDG, a ≠ OUTC → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lvkdecBody sr2lvkdecT
  have gG : ∀ i (hi : i < 11), P[bG + i]? = some ((sr2lvkdwfGLib L.nb bG iDiv)[i]'(by simp [sr2lvkdwfGLib]; omega)) :=
    fun i hi => by rw [hG i hi, List.getElem?_eq_getElem]
  have q0 : P[bG]? = some (sr2lvkdgpBody L.nb (bG + 1) (bG + 2) (bG + 3)) := gG 0 (by norm_num)
  have q1 := gG 1 (by norm_num); have q2 := gG 2 (by norm_num); have q3 := gG 3 (by norm_num)
  have q4 := gG 4 (by norm_num); have q5 := gG 5 (by norm_num); have q6 := gG 6 (by norm_num)
  have q7 := gG 7 (by norm_num); have q8 := gG 8 (by norm_num); have q9 := gG 9 (by norm_num)
  have q10 := gG 10 (by norm_num)
  simp only [sr2lvkdwfGLib, List.getElem_cons_succ, List.getElem_cons_zero] at q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
  have gE : ∀ i (hi : i < 19), P[bE + i]? = some ((sr2lvkdecELib bE)[i]'(by simp [sr2lvkdecELib]; omega)) :=
    fun i hi => by rw [hE i hi, List.getElem?_eq_getElem]
  have e0 : P[bE]? = some (sr2lkreaBody (bE + 1)) := gE 0 (by norm_num)
  have e1 := gE 1 (by norm_num); have e2 := gE 2 (by norm_num); have e3 := gE 3 (by norm_num)
  have e4 := gE 4 (by norm_num); have e5 := gE 5 (by norm_num); have e6 := gE 6 (by norm_num)
  have e7 := gE 7 (by norm_num); have e8 := gE 8 (by norm_num); have e9 := gE 9 (by norm_num)
  have e10 := gE 10 (by norm_num); have e11 := gE 11 (by norm_num)
  have e12 := gE 12 (by norm_num); have e13 := gE 13 (by norm_num)
  have e14 := gE 14 (by norm_num); have e15 := gE 15 (by norm_num)
  have e16 := gE 16 (by norm_num); have e17 := gE 17 (by norm_num)
  have e18 := gE 18 (by norm_num)
  simp only [sr2lvkdecELib, List.getElem_cons_succ, List.getElem_cons_zero] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  have V := sr2lvkdpa_vals hL W hη hdom hseg
  have hgeo := sr2lvkdpa_at hL W hη hdom hseg
  have hnb := hL.nb_pos
  have hbits := sr2lvkdbt_bits φ hdig
  set X := sr2lveWordN φ with hX
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hwF
  have hEBE : EDG ≤ sr2lkreEB inst π ((sr2lvkdGeoOf L W N es).par X) L.nb EDG := by unfold sr2lkreEB; omega
  obtain ⟨PG, hPG⟩ : ∃ x, x = PB + sr2lvkdtLen L.nb := ⟨_, rfl⟩
  have hPGz : (PG : ℤ) = PB + ((sr2lvkdtLen L.nb : ℕ) : ℤ) := by rw [hPG]; push_cast; ring
  rw [← hPG] at hsp
  have hPGs : (PG : ℤ) ≤ lim.space := by
    exact_mod_cast (show PG ≤ lim.space by omega)
  light_set (PG : ℤ) using hPGz
  -- the geometry
  have hLen : sr2lvkdgpLen (sr2lvkdGeoOf L W N es) = 11 + sr2lvkdtlTT (sr2lvkdGeoOf L W N es).nT (sr2lvkdGeoOf L W N es).NF (sr2lvkdGeoOf L W N es).NO + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).nT * L.nb +
      ((sr2lvkdGeoOf L W N es).Bt + 1) * ((sr2lvkdGeoOf L W N es).Bt + 1) := rfl
  have hnn : (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).nT ≤ (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).nT * L.nb := Nat.le_mul_of_pos_right _ hnb
  have hGp := sr2lvkdgp_meets (lim := lim) (P := P) (d := d + 1) q0 q1 q2 q3 q4 q5 q6 hdv q7 q8
    q9 q10 (by omega) (μ := μ) (G := sr2lvkdGeoOf L W N es) (X := X) (PB := PB) (FR := FR) (PG := PG) hgeo
    hbits (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega)
    (by omega) (by rw [hLen] at hsp; omega) hwG
  light_call hGp with r1 μ1 ⟨rfl, hPL, hk1, hTabs⟩
  obtain ⟨t5, t6, t7, t8, t9⟩ := hTabs
  have hk1' : ∀ a < PG, μ1 a = μ a := fun a ha => hk1 a (Or.inl ha)
  -- Wb
  obtain ⟨n0, hn0⟩ : ∃ x, x = numR + numJ + nP := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ x, x = sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP := ⟨_, rfl⟩
  rw [← hWb] at hwF hsp
  have eWb : Wb = (sr2lvkdGeoOf L W N es).nK + (sr2lvkdGeoOf L W N es).Bt + Nat.log2 n0 + 1 := by rw [hWb, hn0]; rfl
  have hn0lt : n0 < 2 ^ (Nat.log2 n0 + 1) := Nat.lt_log2_self
  have h2W : 2 ^ (Nat.log2 n0 + 1) ≤ 2 ^ Wb := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn0z : ((2 * n0 + 2 : ℕ) : ℤ) ≤ lim.word := by
    have e1 : 2 * n0 + 2 ≤ 2 ^ (Wb + 1) := by rw [pow_succ]; omega
    have e2 : 2 ^ (Wb + 1) ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have : ((2 * n0 + 2 : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast e1.trans e2
    linarith
  have hLg := srLog2_meets (lim := lim) (P := P) (d := d + 1) (n := n0) (μ := μ1) hlg
    (by rw [hn0]; omega) hn0z
  have hn0e : ((numR : ℤ) + numJ + nP) = (n0 : ℤ) := by rw [hn0]; push_cast; ring
  rw [← hn0]
  light_call hLg using hn0e with r2 μ2 ⟨rfl, rfl⟩
  have hE : sr2lvkdqE L.nb = sr2lvkdtE L.nb := rfl
  have hEl : sr2lvkdtE L.nb + 18 ≤ sr2lvkdtLen L.nb := by unfold sr2lvkdtLen; omega
  have nK1 : μ2 (PB + 4) = ((sr2lvkdGeoOf L W N es).nK : ℤ) := by rw [hk1' _ (by omega)]; exact V.nK
  have nK2 := sr2lvkdfp_ld (μ := μ2) (a := (PB : ℤ) + 4) (b := PB + 4) (by push_cast; ring) nK1
  have bt1 : μ2 (PB + sr2lvkdtE L.nb) = ((sr2lvkdGeoOf L W N es).Bt : ℤ) := by rw [hk1' _ (by omega)]; exact V.bt
  have bt2 := sr2lvkdfp_ld (μ := μ2) (a := (PB : ℤ) + ((sr2lvkdtE L.nb : ℕ) : ℤ))
    (b := PB + sr2lvkdtE L.nb) (by push_cast; ring) bt1
  have hWbz : (Wb : ℤ) = ((sr2lvkdGeoOf L W N es).nK : ℤ) + (sr2lvkdGeoOf L W N es).Bt + (Nat.log2 n0 : ℤ) + 1 := by rw [eWb]; push_cast; ring
  have hWbw : (Wb : ℤ) ≤ lim.word := by
    have : Wb < 2 ^ Wb := Nat.lt_two_pow_self
    have e2 : 2 ^ Wb ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have : (Wb : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by exact_mod_cast (this.le.trans e2)
    linarith
  light_set (Wb : ℤ) using nK2, nK1, bt2, bt1, hWbz
  -- the edges
  have hgK : 2 ^ ((sr2lvkdGeoOf L W N es).par X).nK = (sr2lvkdGeoOf L W N es).nT := rfl
  have hgF : ((sr2lvkdGeoOf L W N es).par X).NF = (sr2lvkdGeoOf L W N es).NF := rfl
  have hgO : ((sr2lvkdGeoOf L W N es).par X).NO = (sr2lvkdGeoOf L W N es).NO := rfl
  have hgk : ((sr2lvkdGeoOf L W N es).par X).nK = (sr2lvkdGeoOf L W N es).nK := rfl
  have hTT : sr2lvkdtlTT (sr2lvkdGeoOf L W N es).nT (sr2lvkdGeoOf L W N es).NF (sr2lvkdGeoOf L W N es).NO = 2 * ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF) + 2 * ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NO) := rfl
  have hBt : (sr2lvkdGeoOf L W N es).Bt = (sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).NO := rfl
  rw [hLen, hTT] at hsp
  have hnR : numR ≤ 2 ^ Wb := by omega
  have hnP : nP ≤ 2 ^ Wb := by omega
  have hF : 0 < numR ∧ 0 < numJ → (sr2lkrlEdgeList inst π ((sr2lvkdGeoOf L W N es).par X)).toFinset =
      sr2lcEdges inst π (sr2lvgFrame ((sr2lvkdGeoOf L W N es).par X) (sr2lvkdEnt L W η N es) (sr2lvkdT L W η N es)
        (numR := numR) π) :=
    fun _ => (sr2lkrl_edgeList_ok inst π ((sr2lvkdGeoOf L W N es).par X) ((sr2lvkdGeoOf L W N es).par_ok X) _ _).2
  have hEd := sr2lkrea_meets (lim := lim) (P := P) (d := d + 1) e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    e11 e12 e13 e14 e15 e16 e17 e18 inst π _ hF (sigOf := fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (X l₁) (X l₂))
    (nb := L.nb) (Wb := Wb) (PG := PG) (PGE := PG + sr2lvkdgpLen (sr2lvkdGeoOf L W N es)) (SFT := PG + 11)
    (SOT := PG + 11 + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF) (RFT := PG + 11 + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NO)
    (ROT := PG + 11 + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NO + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF)
    (SIGT := PG + 11 + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NO + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).NO)
    (LOFF := LOFF) (PA := POOL) (EDG := EDG) (OUTC := OUTC) (SCR := PG + sr2lvkdgpLen (sr2lvkdGeoOf L W N es))
    (μ := μ2) hPL t5 t6 t7 t8 t9 (by rw [hLen]; omega)
    (by rw [hgK, hgF, hgO, hLen, hTT]; omega) ((sr2lvkdGeoOf L W N es).par_ok X)
    (by rw [hgk, hgF, hgO, eWb, hBt]; omega) hwF
    (fun μ'' h'' => hIn μ'' fun a ha => by
      rw [h'' a (Or.inl ha), hk1' a (by omega)])
    hOE (by omega) le_rfl (by rw [hLen, hTT]; omega) hLs hPs hnR hnP (by omega)
  rw [← hWb]
  light_call hEd with r3 μ3 ⟨CLS, END, hr3, hc3, hEC, hCE, hEE, hloc, hk3⟩
  exact ⟨CLS, END, hr3, hc3, hEC, hCE, hEE, hloc, fun a ha hne =>
    (hk3 a (Or.inl ha) hne).trans (hk1' a (by omega))⟩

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
# Dense visible kind RAM: the wEdges bounds (`ModSr2LayVisKindDenseRamEcB`)

Prefix `sr2lvkdecb`. Instance-uniform (φ-free) bounds for the dense edge core `sr2lvkdec_meets`:
* `sr2lvkdecb_sigma_le`: every crossing count of `G.par X` is at most the crossing cap
  `sr2lvkdecbSm G = Σ_j (min mF_j fF_j + min mO_j fO_j)` (so `2^σ ≲ N^{cap}`, not `N^{cB}`);
* `sr2lvkdecb_trips_le`: `|trips| ≤ nT·(nT·2^Sm)`; `sr2lvkdecb_edges_le`: `|edges| ≤ numR·(numJ·nT)`;
* `sr2lvkdecb_T_le`: the core time is at most the monotone closed form `sr2lvkdecbT G A B`
  (`numR ≤ A`, `numJ ≤ B`, `nP ≤ B + 1`), exact in the exponents (pairs `nT²·2^Sm`, donors
  `A·B·nT`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Crossings -/

theorem sr2lvkdecb_sdiff_le {A B : Finset ℕ} {m f : ℕ} (hA : A ⊆ range (m + f)) (hAc : A.card = f)
    (hB : B ⊆ range (m + f)) (hBc : B.card = f) : (A \ B).card ≤ min m f := by
  refine le_min ?_ ?_
  · have h1 : A \ B ⊆ range (m + f) \ B := sdiff_subset_sdiff hA le_rfl
    have h2 := card_le_card h1
    rw [card_sdiff_of_subset hB, card_range, hBc] at h2
    omega
  · exact (card_le_card sdiff_subset).trans hAc.le

/-- The crossing cap of a dense geometry. -/
def sr2lvkdecbSm {nb : ℕ} (G : Sr2lvkdGeo nb) : ℕ :=
  ∑ j, (min (G.mF j) (G.fF j) + min (G.mO j) (G.fO j))

theorem sr2lvkdecb_sigJ_le {nb : ℕ} (G : Sr2lvkdGeo nb) (X₁ X₂ : ℕ) (j : Fin nb) :
    G.sigJ X₁ X₂ j ≤ min (G.mF j) (G.fF j) + min (G.mO j) (G.fO j) := by
  unfold Sr2lvkdGeo.sigJ
  have h1 := G.secF_mem X₁ j
  have h2 := G.secF_mem X₂ j
  have h3 := G.secO_mem X₁ j
  have h4 := G.secO_mem X₂ j
  exact Nat.add_le_add (sr2lvkdecb_sdiff_le h1.1 h1.2 h2.1 h2.2)
    (sr2lvkdecb_sdiff_le h3.1 h3.2 h4.1 h4.2)

/-- **Every crossing count is at most the cap.** -/
theorem sr2lvkdecb_sigma_le {nb : ℕ} (G : Sr2lvkdGeo nb) (X : ℕ → ℕ) (l₁ l₂ : ℕ) :
    (G.par X).sigma l₁ l₂ ≤ sr2lvkdecbSm G := by
  rw [G.sigma_eq]
  unfold Sr2lvkdGeo.sig
  rw [List.sum_ofFn]
  exact sum_le_sum fun j _ => sr2lvkdecb_sigJ_le G _ _ j

theorem sr2lvkdecb_Sm_le {nb : ℕ} (G : Sr2lvkdGeo nb) : sr2lvkdecbSm G ≤ G.Bt := by
  unfold sr2lvkdecbSm Sr2lvkdGeo.Bt Sr2lvkdGeo.NF Sr2lvkdGeo.NO
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  unfold Sr2lvkdGeo.wF Sr2lvkdGeo.wO
  omega

/-! ## 2. Table lengths -/

theorem sr2lvkdecb_tripLen_le (g : Sr2lvgPar) {s : ℕ} (h : ∀ l₁ l₂, g.sigma l₁ l₂ ≤ s)
    (l₁ l₂ : ℕ) : g.sr2lkrlTripLen l₁ l₂ ≤ 2 ^ s := by
  unfold Sr2lvgPar.sr2lkrlTripLen
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.pow_le_pow_right (by norm_num) (h _ _)

/-- **The number of tuples.** -/
theorem sr2lvkdecb_trips_le (g : Sr2lvgPar) {s : ℕ} (h : ∀ l₁ l₂, g.sigma l₁ l₂ ≤ s) :
    g.trips.length ≤ 2 ^ g.nK * (2 ^ g.nK * 2 ^ s) := by
  unfold Sr2lvgPar.trips
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (2 ^ g.nK * 2 ^ s) ?_).trans (by simp)
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨l₁, -, rfl⟩ := hx
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (2 ^ s) ?_).trans (by simp)
  intro y hy
  simp only [List.mem_map, List.mem_range] at hy
  obtain ⟨l₂, -, rfl⟩ := hy
  split_ifs
  · simp
  · simpa using Nat.pow_le_pow_right (by norm_num) (h l₁ l₂)

/-- **The number of edges.** -/
theorem sr2lvkdecb_edges_le {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (g : Sr2lvgPar) :
    (sr2lkrlEdgeList inst π g).length ≤ numR * (numJ * 2 ^ g.nK) := by
  unfold sr2lkrlEdgeList
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (numJ * 2 ^ g.nK) ?_).trans (by simp)
  intro x hx
  simp only [List.mem_map, List.mem_finRange, true_and] at hx
  obtain ⟨v', rfl⟩ := hx
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ (2 ^ g.nK) ?_).trans (by simp)
  intro y hy
  simp only [List.mem_map, List.mem_finRange, true_and] at hy
  obtain ⟨j, rfl⟩ := hy
  split_ifs
  · unfold sr2lkrlRecvs
    exact (List.length_filterMap_le _ _).trans (by simp)
  · simp

/-! ## 3. Time -/

/-- Closed form of the donor time (φ-free). -/
def sr2lvkdecbDonT {nb : ℕ} (G : Sr2lvkdGeo nb) (Wb : ℕ) : ℕ :=
  2 * sr2lkreBitsT Wb + sr2lkreLowT G.nK + sr2lkreLowT (G.nK + G.FF + G.FO) +
    sr2lkreLowT (G.NF - G.FF + (G.NO - G.FO)) +
    (G.nT * (sr2lkrePassT G.NF + sr2lkrePassT G.NO + 340) + 8) + 200

theorem sr2lvkdecb_donT_eq {nb : ℕ} (G : Sr2lvkdGeo nb) (X : ℕ → ℕ) (Wb : ℕ) :
    sr2lkreDonT (G.par X) Wb = sr2lvkdecbDonT G Wb := by
  unfold sr2lkreDonT sr2lkreDLoopT sr2lkreRecvT sr2lvkdecbDonT
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rfl

/-- Closed form of the pair sweep. -/
def sr2lvkdecbPairsT {nb : ℕ} (G : Sr2lvkdGeo nb) : ℕ :=
  G.nT * (G.nT * (sr2lkreCntT G.NF + sr2lkreCntT G.NO +
    sr2lkrePairT (2 ^ sr2lvkdecbSm G) nb + 110) + 38) + 8

theorem sr2lvkdecb_pairsT_le {nb : ℕ} (G : Sr2lvkdGeo nb) (X : ℕ → ℕ) :
    sr2lkrePairsT (G.par X) nb ≤ sr2lvkdecbPairsT G := by
  have hs := sr2lvkdecb_sigma_le G X
  set C := sr2lkreCntT G.NF + sr2lkreCntT G.NO + sr2lkrePairT (2 ^ sr2lvkdecbSm G) nb + 110
  have hrow : ∀ l₁, sr2lkreRowT (G.par X) nb l₁ ≤ G.nT * C + 8 := fun l₁ => by
    unfold sr2lkreRowT
    have : ∑ l₂ ∈ range (2 ^ (G.par X).nK), (sr2lkreStepT (G.par X) nb l₁ l₂ + 30) ≤
        G.nT * C := by
      refine (Finset.sum_le_card_nsmul _ _ C fun l₂ _ => ?_).trans (by simp; rfl)
      unfold sr2lkreStepT
      have : sr2lkrePairT ((G.par X).sr2lkrlTripLen l₁ l₂) nb ≤
          sr2lkrePairT (2 ^ sr2lvkdecbSm G) nb := by
        unfold sr2lkrePairT
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (sr2lvkdecb_tripLen_le _ hs _ _)) _
      have e1 : (G.par X).NF = G.NF := rfl
      have e2 : (G.par X).NO = G.NO := rfl
      rw [e1, e2]
      omega
    omega
  unfold sr2lkrePairsT
  show _ ≤ G.nT * (G.nT * C + 38) + 8
  have : ∑ l₁ ∈ range (2 ^ (G.par X).nK), (sr2lkreRowT (G.par X) nb l₁ + 30) ≤
      G.nT * (G.nT * C + 38) := by
    refine (Finset.sum_le_card_nsmul _ _ (G.nT * C + 38) fun l₁ _ => ?_).trans (by simp; rfl)
    have := hrow l₁; omega
  omega

/-- **Closed form of the adapter time** at `Wb`, `numR ≤ A`, `numJ ≤ B`. -/
def sr2lvkdecbAT {nb : ℕ} (G : Sr2lvkdGeo nb) (Wb A B : ℕ) : ℕ :=
  sr2lkrePowT (2 * Wb + 3) +
    (sr2lvkdecbPairsT G + (A * (B * (sr2lvkdecbDonT G Wb + 50) + 58) + 8) +
      sr2lkreCopyT ((1 + nb) * (G.nT * (G.nT * 2 ^ sr2lvkdecbSm G))) + 300) + 200 + 50

theorem sr2lvkdecb_aT_le {nb : ℕ} (G : Sr2lvkdGeo nb) (X : ℕ → ℕ) {Wb Wb' numR numJ A B : ℕ}
    (hW : Wb ≤ Wb') (hR : numR ≤ A) (hJ : numJ ≤ B) :
    sr2lkreaT (G.par X) nb Wb numR numJ ≤ sr2lvkdecbAT G Wb' A B := by
  have hp := sr2lvkdecb_pairsT_le G X (nb := nb)
  have ht := sr2lvkdecb_trips_le (G.par X) (sr2lvkdecb_sigma_le G X)
  have hd : sr2lkreDonT (G.par X) Wb ≤ sr2lvkdecbDonT G Wb' := by
    rw [sr2lvkdecb_donT_eq]; unfold sr2lvkdecbDonT sr2lkreBitsT; omega
  have hall : sr2lkreDAllT (G.par X) Wb numR numJ ≤
      A * (B * (sr2lvkdecbDonT G Wb' + 50) + 58) + 8 := by
    unfold sr2lkreDAllT sr2lkreDRowT
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h1 : numJ * (sr2lkreDonT (G.par X) Wb + 50) ≤ B * (sr2lvkdecbDonT G Wb' + 50) :=
      Nat.mul_le_mul hJ (by omega)
    have h2 : numR * (numJ * (sr2lkreDonT (G.par X) Wb + 50) + 8 + 50) ≤
        A * (B * (sr2lvkdecbDonT G Wb' + 50) + 58) := Nat.mul_le_mul hR (by omega)
    omega
  have hc : sr2lkreCopyT ((1 + nb) * (G.par X).trips.length) ≤
      sr2lkreCopyT ((1 + nb) * (G.nT * (G.nT * 2 ^ sr2lvkdecbSm G))) := by
    unfold sr2lkreCopyT
    have := Nat.mul_le_mul_left (1 + nb) ht
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ this) _
  unfold sr2lkreaT sr2lkrePGT sr2lkreTopT sr2lvkdecbAT
  have : sr2lkrePowT (2 * Wb + 3) ≤ sr2lkrePowT (2 * Wb' + 3) := by unfold sr2lkrePowT; omega
  omega

/-- The bit width at `numR ≤ A`, `numJ ≤ B`, `nP ≤ B + 1`. -/
def sr2lvkdecbWb {nb : ℕ} (G : Sr2lvkdGeo nb) (A B : ℕ) : ℕ :=
  G.nK + G.Bt + Nat.log2 (A + B + (B + 1)) + 1

/-- **The closed-form core time.** -/
def sr2lvkdecbT {nb : ℕ} (G : Sr2lvkdGeo nb) (A B : ℕ) : ℕ :=
  sr2lvkdgpT G + srLog2Steps (A + B + (B + 1)) + sr2lvkdecbAT G (sr2lvkdecbWb G A B) A B + 100

theorem sr2lvkdecb_T_le {nb : ℕ} (G : Sr2lvkdGeo nb) (X : ℕ → ℕ) {numR numJ nP A B : ℕ}
    (hR : numR ≤ A) (hJ : numJ ≤ B) (hP : nP ≤ B + 1) :
    sr2lvkdecT G X numR numJ nP ≤ sr2lvkdecbT G A B := by
  have hn : numR + numJ + nP ≤ A + B + (B + 1) := by omega
  have hl := sr2lvkdwb_log2_mono hn
  have h2 := sr2lvkdecb_aT_le G X (nb := nb) (Wb := sr2lvkdwfWb G numR numJ nP)
    (Wb' := sr2lvkdecbWb G A B) (by unfold sr2lvkdwfWb sr2lvkdecbWb; omega) hR hJ
  unfold sr2lvkdecT sr2lvkdecbT
  have h1 : srLog2Steps (numR + numJ + nP) ≤ srLog2Steps (A + B + (B + 1)) := by
    unfold srLog2Steps; omega
  omega

/-! ## 4. Cells and the output bound -/

/-- A φ-free bound of the adapter scratch `sr2lkreCellsW`. -/
def sr2lvkdecbCW {nb : ℕ} (G : Sr2lvkdGeo nb) (Wb : ℕ) : ℕ :=
  2 * Wb + 3 + (2 * Wb + 8 + G.nT * G.nT + (1 + nb) * (G.nT * (G.nT * 2 ^ sr2lvkdecbSm G)))

theorem sr2lvkdecb_cellsW_le {nb : ℕ} (G : Sr2lvkdGeo nb) (X : ℕ → ℕ) (Wb : ℕ) :
    sr2lkreCellsW (G.par X) nb Wb ≤ sr2lvkdecbCW G Wb := by
  have ht := sr2lvkdecb_trips_le (G.par X) (sr2lvkdecb_sigma_le G X)
  have := Nat.mul_le_mul_left (1 + nb) ht
  unfold sr2lkreCellsW sr2lkreCells sr2lvkdecbCW
  exact Nat.add_le_add_left (Nat.add_le_add_left this _) _

/-- Everything the edge core needs above `PB`: param block tail, geometry, adapter scratch, word
excesses. -/
noncomputable def sr2lvkdecbX (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ)
    (es : List ℕ) (numR numJ nP : ℕ) : ℕ :=
  sr2lvkdtLen L.nb + sr2lvkdgpLen (sr2lvkdGeoOf L W N es) +
    sr2lvkdecbCW (sr2lvkdGeoOf L W N es) (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) +
    sr2lvkdwbXG (sr2lvkdGeoOf L W N es) +
    sr2lvkdwbXF (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP)

set_option maxHeartbeats 4000000 in
theorem sr2lvkdecb_cw_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {numR numI numJ w nP : ℕ} (hP0 : 0 < nP)
    (hP1 : nP ≤ numJ + 1) :
    sr2lvkdecbCW (sr2lvkdGeoOf L W N es) (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) ≤
      polyBound (sr2lvkdwbS L W η) (sr2lvkdwbK L W) [N, numR, numI, numJ, 2 ^ w] := by
  set G := sr2lvkdGeoOf L W N es with hG
  set U := ([N, numR, numI, numJ, 2 ^ w].map (· + 1)).prod with hU
  have hUe : U = (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) := by
    rw [hU]; simp
  have p2 : 1 ≤ 2 ^ w + 1 := Nat.le_add_left 1 _
  have p3 : 1 ≤ (numI + 1) * ((numJ + 1) * (2 ^ w + 1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have p4 : 1 ≤ (numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hUN : N + 1 ≤ U := by rw [hUe]; exact Nat.le_mul_of_pos_right _ p4
  have hUR : numR + 1 ≤ U := by
    rw [hUe]; exact (Nat.le_mul_of_pos_right _ p3).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hUJ : numJ + 1 ≤ U := by
    rw [hUe]
    calc numJ + 1 ≤ (numJ + 1) * (2 ^ w + 1) := Nat.le_mul_of_pos_right _ p2
      _ ≤ (numI + 1) * ((numJ + 1) * (2 ^ w + 1)) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ (numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))) :=
          Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hU1 : 1 ≤ U := by omega
  set cK := sr2lvkdszK L
  set cB := sr2lvkdszB L W
  set A := U ^ (cK + cB + 1) with hA
  have hK := sr2lvkdsz_nK hL W hdom
  have hB := sr2lvkdsz_Bt hL W hdom
  have hnT : G.nT ≤ U ^ cK := by
    have : G.nT = 2 ^ G.nK := rfl
    rw [this]
    exact (Nat.pow_le_pow_right (by norm_num) hK).trans
      ((sr2lvkdwb_pow_log N cK).trans (Nat.pow_le_pow_left hUN cK))
  have h2B : 2 ^ G.Bt ≤ U ^ cB :=
    (Nat.pow_le_pow_right (by norm_num) hB).trans
      ((sr2lvkdwb_pow_log N cB).trans (Nat.pow_le_pow_left hUN cB))
  have hKA : U ^ cK ≤ A := Nat.pow_le_pow_right hU1 (by omega)
  have hBA : U ^ cB ≤ A := Nat.pow_le_pow_right hU1 (by omega)
  have hnTA : G.nT ≤ A := hnT.trans hKA
  have h2S : 2 ^ sr2lvkdecbSm G ≤ A :=
    (Nat.pow_le_pow_right (by norm_num) (sr2lvkdecb_Sm_le G)).trans (h2B.trans hBA)
  -- Wb
  set n0 := numR + numJ + nP with hn0
  have hn01 : n0 ≠ 0 := by omega
  have hl2 : 2 ^ (Nat.log2 n0 + 1) ≤ 6 * U := by
    rw [pow_succ]; have := Nat.log2_self_le hn01; omega
  set Wb := sr2lvkdwfWb G numR numJ nP with hWb
  have eWb : Wb = G.nK + G.Bt + (Nat.log2 n0 + 1) := by
    rw [hWb]; unfold sr2lvkdwfWb; rw [← hn0]; omega
  have h2W : 2 ^ Wb ≤ 6 * A := by
    rw [eWb, pow_add, pow_add]
    have e : A = U ^ cK * U ^ cB * U := by rw [hA, pow_add, pow_add, pow_one]
    have : 2 ^ G.nK * 2 ^ G.Bt * 2 ^ (Nat.log2 n0 + 1) ≤ U ^ cK * U ^ cB * (6 * U) :=
      Nat.mul_le_mul (Nat.mul_le_mul hnT h2B) hl2
    rw [e]; nlinarith
  have hWA : Wb ≤ 6 * A := (Nat.lt_two_pow_self).le.trans h2W
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ hU1
  have hPB : polyBound (sr2lvkdwbS L W η) (sr2lvkdwbK L W) [N, numR, numI, numJ, 2 ^ w] =
      2 ^ sr2lvkdwbS L W η * A ^ 4 := by
    show 2 ^ sr2lvkdwbS L W η * U ^ (4 * (cK + cB + 1)) = 2 ^ sr2lvkdwbS L W η * A ^ 4
    rw [hA, ← pow_mul, mul_comm (cK + cB + 1) 4]
  rw [hPB]
  have hS2 : sr2lvkdwbS L W η ≤ 2 ^ sr2lvkdwbS L W η := (Nat.lt_two_pow_self).le
  have hS : 40 + 2 * L.nb ≤ sr2lvkdwbS L W η := by unfold sr2lvkdwbS; omega
  have a2 : A * A ≤ A ^ 4 := by
    calc A * A = A ^ 2 := (pow_two A).symm
      _ ≤ A ^ 4 := Nat.pow_le_pow_right hA1 (by norm_num)
  have a1 : A ≤ A ^ 4 := (Nat.le_mul_of_pos_right _ hA1).trans a2
  have a3 : A * (A * A) ≤ A ^ 4 := by
    calc A * (A * A) = A ^ 3 := by ring
      _ ≤ A ^ 4 := Nat.pow_le_pow_right hA1 (by norm_num)
  have m1 : G.nT * G.nT ≤ A ^ 4 := (Nat.mul_le_mul hnTA hnTA).trans a2
  have m2 : G.nT * (G.nT * 2 ^ sr2lvkdecbSm G) ≤ A ^ 4 :=
    (Nat.mul_le_mul hnTA (Nat.mul_le_mul hnTA h2S)).trans a3
  have m3 : (1 + L.nb) * (G.nT * (G.nT * 2 ^ sr2lvkdecbSm G)) ≤ (1 + L.nb) * A ^ 4 :=
    Nat.mul_le_mul_left _ m2
  have hCW : sr2lvkdecbCW G Wb ≤ (40 + 2 * L.nb) * A ^ 4 := by
    unfold sr2lvkdecbCW
    have : (40 + 2 * L.nb) * A ^ 4 = 24 * A ^ 4 + 11 * A ^ 4 + A ^ 4 + (1 + L.nb) * A ^ 4 +
        (3 + L.nb) * A ^ 4 := by ring
    rw [this]
    have : 1 ≤ A ^ 4 := hA1.trans a1
    have : (3 + L.nb) * 1 ≤ (3 + L.nb) * A ^ 4 := Nat.mul_le_mul_left _ this
    omega
  exact hCW.trans (Nat.mul_le_mul_right _ (hS.trans hS2))

/-- The degree of the cell bound. -/
noncomputable def sr2lvkdecbS (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  sr2lvkdwbS L W η + 1

set_option maxHeartbeats 4000000 in
/-- **The cell bound.** -/
theorem sr2lvkdecb_cells {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {numR numI numJ w nP : ℕ} (hP0 : 0 < nP)
    (hP1 : nP ≤ numJ + 1) :
    sr2lvkdecbX L W N es numR numJ nP ≤
      polyBound (sr2lvkdecbS L W η) (sr2lvkdwbK L W) [N, numR, numI, numJ, 2 ^ w] := by
  have h1 := sr2lvkdwb_cells hL W hη hdom (numR := numR) (numI := numI) (w := w) hP0 hP1
  have h2 := sr2lvkdecb_cw_le hL W (η := η) hdom (numR := numR) (numI := numI) (w := w) hP0 hP1
  have e : polyBound (sr2lvkdecbS L W η) (sr2lvkdwbK L W) [N, numR, numI, numJ, 2 ^ w] =
      2 * polyBound (sr2lvkdwbS L W η) (sr2lvkdwbK L W) [N, numR, numI, numJ, 2 ^ w] := by
    unfold polyBound sr2lvkdecbS; rw [pow_succ]; ring
  rw [e]
  have h3 : sr2lvkdecbX L W N es numR numJ nP ≤ sr2lvkdwbX L W η N es numR numJ nP +
      sr2lvkdecbCW (sr2lvkdGeoOf L W N es) (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) := by
    unfold sr2lvkdecbX sr2lvkdwbX sr2lvkdwfLen
    omega
  omega

/-- The least output-bound constant. -/
def sr2lvkdecbC0 (L : Sr2LaySpec) : ℕ := 8 + L.nb

/-- The least output-bound degree. -/
noncomputable def sr2lvkdecbD0 (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  2 + 2 * sr2lvkdszK L + sr2lvkdszB L W

set_option maxHeartbeats 4000000 in
/-- **The edge and class tables fit in the output bound.** -/
theorem sr2lvkdecb_EB_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (X : ℕ → ℕ) (EDG : ℕ) {c d : ℕ} (hc : sr2lvkdecbC0 L ≤ c) (hd : sr2lvkdecbD0 L W ≤ d) :
    sr2lkreEB inst π ((sr2lvkdGeoOf L W N es).par X) L.nb EDG ≤
      EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := by
  set G := sr2lvkdGeoOf L W N es with hG
  have hE := sr2lvkdecb_edges_le inst π (G.par X)
  have ht := sr2lvkdecb_trips_le (G.par X) (sr2lvkdecb_sigma_le G X)
  obtain ⟨T, hT⟩ : ∃ T, T = sr2lkrwSum (sr2lkrwPs N numR numI numJ w) := ⟨_, rfl⟩
  have hsum : T = N + numR + numI + numJ + 2 ^ w + 1 := by rw [hT]; simp [sr2lkrwSum]
  have h2w : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hT1 : 1 ≤ T := by omega
  have hTN : N + 1 ≤ T := by omega
  set cK := sr2lvkdszK L
  set cB := sr2lvkdszB L W
  have hnT : 2 ^ (G.par X).nK ≤ T ^ cK :=
    (Nat.pow_le_pow_right (by norm_num) (sr2lvkdsz_nK hL W hdom)).trans
      ((sr2lvkdwb_pow_log N cK).trans (Nat.pow_le_pow_left hTN cK))
  have h2S : 2 ^ sr2lvkdecbSm G ≤ T ^ cB :=
    (Nat.pow_le_pow_right (by norm_num) ((sr2lvkdecb_Sm_le G).trans (sr2lvkdsz_Bt hL W hdom))).trans
      ((sr2lvkdwb_pow_log N cB).trans (Nat.pow_le_pow_left hTN cB))
  have hD : T ^ sr2lvkdecbD0 L W ≤ T ^ d := Nat.pow_le_pow_right hT1 hd
  have hD0 : T ^ sr2lvkdecbD0 L W = T * T * (T ^ cK * T ^ cK) * T ^ cB := by
    unfold sr2lvkdecbD0; rw [pow_add, pow_add, two_mul, pow_add, pow_two]
  have hRT : numR ≤ T := by omega
  have hJT : numJ ≤ T := by omega
  have hP1 : 1 ≤ T ^ cK := Nat.one_le_pow _ _ hT1
  have hB1 : 1 ≤ T ^ cB := Nat.one_le_pow _ _ hT1
  have e1 : (sr2lkrlEdgeList inst π (G.par X)).length ≤ T ^ sr2lvkdecbD0 L W := by
    refine hE.trans ?_
    rw [hD0]
    calc numR * (numJ * 2 ^ (G.par X).nK) ≤ T * (T * T ^ cK) :=
          Nat.mul_le_mul hRT (Nat.mul_le_mul hJT hnT)
      _ = T * T * T ^ cK := by ring
      _ ≤ T * T * (T ^ cK * T ^ cK) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hP1)
      _ ≤ _ := Nat.le_mul_of_pos_right _ hB1
  have e2 : (G.par X).trips.length ≤ T ^ sr2lvkdecbD0 L W := by
    refine ht.trans ?_
    rw [hD0]
    calc 2 ^ (G.par X).nK * (2 ^ (G.par X).nK * 2 ^ sr2lvkdecbSm G) ≤
          T ^ cK * (T ^ cK * T ^ cB) := Nat.mul_le_mul hnT (Nat.mul_le_mul hnT h2S)
      _ = 1 * (T ^ cK * T ^ cK) * T ^ cB := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.one_le_iff_ne_zero.mpr (by positivity)))
  have e3 : 1 ≤ T ^ sr2lvkdecbD0 L W := Nat.one_le_pow _ _ hT1
  have e4 : (1 + L.nb) * (G.par X).trips.length ≤ (1 + L.nb) * T ^ sr2lvkdecbD0 L W :=
    Nat.mul_le_mul_left _ e2
  have e5 : (8 + L.nb) * T ^ sr2lvkdecbD0 L W ≤ c * T ^ d :=
    Nat.mul_le_mul hc hD
  unfold sr2lkreEB sr2lkrwBnd
  rw [← hT]
  unfold sr2lvkdecbC0 at hc
  have : (8 + L.nb) * T ^ sr2lvkdecbD0 L W = 2 * T ^ sr2lvkdecbD0 L W + 5 * T ^ sr2lvkdecbD0 L W +
      (1 + L.nb) * T ^ sr2lvkdecbD0 L W := by ring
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
# Shared-rows 2.8532298: the dense visible family, the core's work (`ModSr2LayVisKindFamWork`)

Prefix `sr2lvkdw`. The `work` field of `sr2lvkdFamAt S L W η N es inst π (ofCsr csr)`, term by term
(`r = F − d + kη η`):
* buckets `(eOff numR + 1)(nP + 1) ≤ 4 N^{R + A + B − w + 3η}` (`w ≥ d`);
* tables `numR (numJ + nP) ≤ 2 N^{R + B + 2η}`;
* outer bins `nOut ≤` the price bound;
* tuple headers `#tuples ≤ 2^{2 nK + FF + FO} ≤ N^{B − w + k}` (`room`);
* histograms `(w + 1) 2^w (numR numJ + Σ_edges |L|) ≤ 6 (log N + 1) · 64 N^{R + B + k + w + 2η}`
  (edges: key classes `≤ 2^{nK}`; `Sr2StateInv.setup_costs`: `R + B + k + w < F − d`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Counting lemmas -/

/-- The edge mass is at most the key class size times the donor mass. -/
theorem sr2lvkdw_edges_le {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (B : ℕ)
    (hB : ∀ D, (univ.filter fun P => F.bin P = F.bin D ∧ F.row P = F.row D).card ≤ B) :
    ∑ x ∈ sr2lcEdges inst π F, (inst.L x.1 x.2.1).card ≤ B * (numR * inst.capB) := by
  set f : Fin numR × Fin numJ × Fin numR × Fin nP → ℕ := fun x => (inst.L x.1 x.2.1).card
  have h1 : ∑ x ∈ sr2lcEdges inst π F, f x ≤ ∑ x ∈ univ.filter (fun x :
      Fin numR × Fin numJ × Fin numR × Fin nP =>
      F.bin x.2.2 = F.bin (x.1, π x.2.1) ∧ F.row x.2.2 = F.row (x.1, π x.2.1)), f x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro x hx
    simp only [sr2lcEdges, mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨hx.2.2.1.symm, hx.2.2.2.symm⟩
  have h2 : ∑ x ∈ univ.filter (fun x : Fin numR × Fin numJ × Fin numR × Fin nP =>
      F.bin x.2.2 = F.bin (x.1, π x.2.1) ∧ F.row x.2.2 = F.row (x.1, π x.2.1)), f x =
      ∑ v : Fin numR, ∑ j : Fin numJ, (univ.filter fun P => F.bin P = F.bin (v, π j) ∧
        F.row P = F.row (v, π j)).card * (inst.L v j).card := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
    show ∑ _a ∈ _, (inst.L v j).card = _
    rw [Finset.sum_const, smul_eq_mul]
  rw [h2] at h1
  refine h1.trans ?_
  calc ∑ v : Fin numR, ∑ j : Fin numJ, (univ.filter fun P => F.bin P = F.bin (v, π j) ∧
        F.row P = F.row (v, π j)).card * (inst.L v j).card
      ≤ ∑ v : Fin numR, ∑ j : Fin numJ, B * (inst.L v j).card :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hB _)
    _ = B * ∑ v : Fin numR, ∑ j : Fin numJ, (inst.L v j).card := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    _ ≤ B * ∑ _v : Fin numR, inst.capB :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun v _ => inst.hcapB v)
    _ = B * (numR * inst.capB) := by simp

/-- The valid triples: at most `2^{2 nK} 2^{FF + FO}`. -/
theorem sr2lvkdw_trips_le (g : Sr2lvgPar) (hOK : g.OK) :
    g.trips.length ≤ 2 ^ g.nK * (2 ^ g.nK * 2 ^ (g.FF + g.FO)) := by
  have hσ : ∀ l₁ l₂, g.sigma l₁ l₂ ≤ g.FF + g.FO := fun l₁ l₂ => by
    unfold Sr2lvgPar.sigma Sr2lvgPar.xF Sr2lvgPar.xO
    have h1 := card_le_card (sdiff_subset (s := g.SF l₁) (t := g.SF l₂))
    have h2 := card_le_card (sdiff_subset (s := g.SO l₁) (t := g.SO l₂))
    rw [(hOK l₁).2.1] at h1; rw [(hOK l₁).2.2.2] at h2
    omega
  unfold Sr2lvgPar.trips
  rw [List.length_flatMap]
  have : ∀ x ∈ (List.range (2 ^ g.nK)).map (fun l₁ => ((List.range (2 ^ g.nK)).flatMap
      fun l₂ => if l₁ = l₂ then [] else (List.range (2 ^ g.sigma l₁ l₂)).map
        fun z => (l₁, l₂, z)).length), x ≤ 2 ^ g.nK * 2 ^ (g.FF + g.FO) := by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨l₁, -, rfl⟩ := hx
    rw [List.length_flatMap]
    have : ∀ y ∈ (List.range (2 ^ g.nK)).map (fun l₂ => (if l₁ = l₂ then []
        else (List.range (2 ^ g.sigma l₁ l₂)).map fun z => (l₁, l₂, z)).length),
        y ≤ 2 ^ (g.FF + g.FO) := by
      intro y hy
      simp only [List.mem_map, List.mem_range] at hy
      obtain ⟨l₂, -, rfl⟩ := hy
      split_ifs
      · simp
      · simp only [List.length_map, List.length_range]
        exact Nat.pow_le_pow_right (by norm_num) (hσ l₁ l₂)
    refine (List.sum_le_card_nsmul _ _ this).trans ?_
    simp
  refine (List.sum_le_card_nsmul _ _ this).trans ?_
  simp


/-! ## 2. The work bound -/

theorem sr2lvkdw_rpow_mul {N : ℕ} (hN : 1 ≤ N) (a b : ℝ) :
    (N : ℝ) ^ a * (N : ℝ) ^ b = (N : ℝ) ^ (a + b) :=
  (Real.rpow_add (by exact_mod_cast hN) a b).symm

theorem sr2lvkdw_rpow_le {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (h : a ≤ b) :
    (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

theorem sr2lvkdw_size {N : ℕ} (hN : 1 ≤ N) {r : ℚ} (hr : 0 ≤ r) :
    (1 : ℝ) ≤ srExpSizeExact N r ∧ (srExpSizeExact N r : ℝ) ≤ (N : ℝ) ^ (r : ℝ) :=
  ⟨by exact_mod_cast srExpSizeExact_pos N r, srExpSizeExact_le_rpow hN hr⟩

/-- The word width is logarithmic: `2^w ≤ 32 N^{wo}`, `wo ≤ 1/2` give `w + 1 ≤ 6 (log N + 1)`. -/
theorem sr2lvkdw_w_le {N w : ℕ} (hN : 1 ≤ N) {wo : ℝ} (hwo0 : 0 ≤ wo) (hwo : wo ≤ 1 / 2)
    (h : (2 : ℝ) ^ w ≤ 32 * (N : ℝ) ^ wo) : (w : ℝ) + 1 ≤ 6 * (Real.log N + 1) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hNR, Real.log_pow] at hl
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  rw [h32] at hl
  have hl2 := Real.log_two_gt_d9
  have : wo * Real.log N ≤ Real.log 2 * Real.log N := by nlinarith
  have hw : (w : ℝ) ≤ 5 + Real.log N := by
    by_contra hc
    push_neg at hc
    nlinarith
  linarith

set_option maxHeartbeats 800000 in
/-- **The core work** from the sizes (the generic dense bound). -/
theorem sr2lvkdw_work {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (nT : ℕ)
    {N : ℕ} (hN : 1 ≤ N) {R A B G wo k d η : ℚ} {nK : ℕ}
    (hR : numR ≤ srExpSizeExact N (R + η)) (hJ : numJ ≤ srExpSizeExact N (B - G + η))
    (hA : inst.capA ≤ srExpSizeExact N (A + η)) (hB : inst.capB ≤ srExpSizeExact N (B + η))
    (hP : nP ≤ srExpSizeExact N (B - wo + η)) (hord : 2 ^ w ≤ 32 * srExpSizeExact N wo)
    (hkey : ∀ D, (univ.filter fun P => F.bin P = F.bin D ∧ F.row P = F.row D).card ≤ 2 ^ nK)
    (hnK : (2 : ℝ) ^ nK ≤ (N : ℝ) ^ ((k : ℚ) : ℝ))
    (hnT : (nT : ℝ) ≤ (N : ℝ) ^ (((B - wo + k : ℚ)) : ℝ))
    {C1 : ℝ} {K1 : ℕ} {r : ℚ} (hOut : (F.nOut : ℝ) ≤ sr2lcPow C1 K1 N r) (hC1 : 0 ≤ C1)
    (hη : 0 ≤ η) (hG : 0 ≤ G) (hGB : G ≤ B) (hk : 0 ≤ k) (hwo0 : 0 ≤ wo) (hwo : wo ≤ 1 / 2)
    (hwB : wo ≤ B) (hR0 : 0 ≤ R) (hA0 : 0 ≤ A) (hdw : d ≤ wo)
    (hcost : R + B + k + wo ≤ R + A + B - d) (hr : R + A + B - d + 3 * η ≤ r) :
    (sr2lcWork inst π (Sr2lcRd.ofCsr csr) F nT : ℝ) ≤ sr2lcPow (C1 + 391) (max K1 1) N r := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  set Lg := Real.log N + 1
  have hLg : 1 ≤ Lg := by have := Real.log_nonneg hNR; simp only [Lg]; linarith
  set E : ℝ := (r : ℝ) with hE
  -- the sizes as powers
  obtain ⟨sR1, sR⟩ := sr2lvkdw_size hN (r := R + η) (by linarith)
  obtain ⟨sJ1, sJ⟩ := sr2lvkdw_size hN (r := B - G + η) (by linarith)
  obtain ⟨sA1, sA⟩ := sr2lvkdw_size hN (r := A + η) (by linarith)
  obtain ⟨sB1, sB⟩ := sr2lvkdw_size hN (r := B + η) (by linarith)
  obtain ⟨sP1, sP⟩ := sr2lvkdw_size hN (r := B - wo + η) (by linarith)
  obtain ⟨sW1, sW⟩ := sr2lvkdw_size hN (r := wo) hwo0
  have hRr : (numR : ℝ) ≤ srExpSizeExact N (R + η) := by exact_mod_cast hR
  have hJr : (numJ : ℝ) ≤ srExpSizeExact N (B - G + η) := by exact_mod_cast hJ
  have hAr : (inst.capA : ℝ) ≤ srExpSizeExact N (A + η) := by exact_mod_cast hA
  have hBr : (inst.capB : ℝ) ≤ srExpSizeExact N (B + η) := by exact_mod_cast hB
  have hPr : (nP : ℝ) ≤ srExpSizeExact N (B - wo + η) := by exact_mod_cast hP
  have hordr : ((2 ^ w : ℕ) : ℝ) ≤ 32 * (srExpSizeExact N wo : ℝ) := by exact_mod_cast hord
  push_cast at hordr
  generalize (srExpSizeExact N (R + η) : ℝ) = xR at *
  generalize (srExpSizeExact N (B - G + η) : ℝ) = xJ at *
  generalize (srExpSizeExact N (A + η) : ℝ) = xA at *
  generalize (srExpSizeExact N (B + η) : ℝ) = xB at *
  generalize (srExpSizeExact N (B - wo + η) : ℝ) = xP at *
  generalize (srExpSizeExact N wo : ℝ) = xW at *
  clear hR hJ hA hB hP hord
  have hpow : ∀ a : ℚ, a ≤ r → (N : ℝ) ^ (a : ℝ) ≤ (N : ℝ) ^ E := fun a ha =>
    sr2lvkdw_rpow_le hN (by rw [hE]; exact_mod_cast ha)
  have hNE : (0 : ℝ) ≤ (N : ℝ) ^ E := Real.rpow_nonneg hN0 _
  -- products of the sizes
  have m3 : ∀ a b c : ℚ, (N : ℝ) ^ (a : ℝ) * (N : ℝ) ^ (b : ℝ) * (N : ℝ) ^ (c : ℝ) =
      (N : ℝ) ^ (((a + b + c : ℚ)) : ℝ) := fun a b c => by
    rw [sr2lvkdw_rpow_mul hN, sr2lvkdw_rpow_mul hN]; push_cast; ring_nf
  have m2 : ∀ a b : ℚ, (N : ℝ) ^ (a : ℝ) * (N : ℝ) ^ (b : ℝ) =
      (N : ℝ) ^ (((a + b : ℚ)) : ℝ) := fun a b => by
    rw [sr2lvkdw_rpow_mul hN]; push_cast; ring_nf
  have m4 : ∀ a b c e : ℚ, (N : ℝ) ^ (a : ℝ) * (N : ℝ) ^ (b : ℝ) * (N : ℝ) ^ (c : ℝ) *
      (N : ℝ) ^ (e : ℝ) = (N : ℝ) ^ (((a + b + c + e : ℚ)) : ℝ) := fun a b c e => by
    rw [m3, m2]
  have p0 : ∀ a : ℚ, (0 : ℝ) ≤ (N : ℝ) ^ (a : ℝ) := fun a => Real.rpow_nonneg hN0 _
  -- T1: buckets
  have hT1 : (((Sr2lcRd.ofCsr csr).eOff numR + 1 : ℕ) : ℝ) * ((nP + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) ^ E := by
    have he := csr.eOff_le numR le_rfl
    have he' : ((csr.eOff numR : ℕ) : ℝ) ≤ (numR : ℝ) * inst.capA := by exact_mod_cast he
    change ((csr.eOff numR + 1 : ℕ) : ℝ) * _ ≤ _
    push_cast
    have h1 : (csr.eOff numR : ℝ) + 1 ≤ 2 * (xR * xA) := by
      have : (numR : ℝ) * inst.capA ≤ xR * xA := mul_le_mul hRr hAr (by positivity) (by linarith)
      nlinarith
    have h2 : (nP : ℝ) + 1 ≤ 2 * xP := by linarith
    have h3 : xR * xA * xP ≤ (N : ℝ) ^ E := by
      calc xR * xA * xP ≤ (N : ℝ) ^ (((R + η : ℚ)) : ℝ) * (N : ℝ) ^ (((A + η : ℚ)) : ℝ) *
            (N : ℝ) ^ (((B - wo + η : ℚ)) : ℝ) := by gcongr
        _ = _ := m3 _ _ _
        _ ≤ _ := hpow _ (by linarith)
    calc ((csr.eOff numR : ℝ) + 1) * ((nP : ℝ) + 1) ≤ (2 * (xR * xA)) * (2 * xP) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 4 * (xR * xA * xP) := by ring
      _ ≤ _ := by linarith
  -- T2: tables
  have hT2 : ((numR * (numJ + nP) : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ E := by
    push_cast
    have h1 : xR * xJ ≤ (N : ℝ) ^ E := by
      calc xR * xJ ≤ (N : ℝ) ^ (((R + η : ℚ)) : ℝ) * (N : ℝ) ^ (((B - G + η : ℚ)) : ℝ) := by
            gcongr
        _ = _ := m2 _ _
        _ ≤ _ := hpow _ (by linarith)
    have h2 : xR * xP ≤ (N : ℝ) ^ E := by
      calc xR * xP ≤ (N : ℝ) ^ (((R + η : ℚ)) : ℝ) * (N : ℝ) ^ (((B - wo + η : ℚ)) : ℝ) := by
            gcongr
        _ = _ := m2 _ _
        _ ≤ _ := hpow _ (by linarith)
    have : (numR : ℝ) * (numJ + nP) ≤ xR * (xJ + xP) :=
      mul_le_mul hRr (by linarith) (by positivity) (by linarith)
    nlinarith
  -- T4: tuples
  have hT4 : (nT : ℝ) ≤ (N : ℝ) ^ E := hnT.trans (hpow _ (by linarith))
  -- T5: histograms
  have hw1 : (w : ℝ) + 1 ≤ 6 * Lg := by
    have hwoR : ((wo : ℚ) : ℝ) ≤ 1 / 2 := by
      have : ((wo : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hwo
      simpa using this
    refine sr2lvkdw_w_le hN (wo := (wo : ℝ)) (by exact_mod_cast hwo0) hwoR (hordr.trans ?_)
    linarith
  have hedge := sr2lvkdw_edges_le inst π F (2 ^ nK) hkey
  have hedge' : ((∑ x ∈ sr2lcEdges inst π F, (inst.L x.1 x.2.1).card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ nK * ((numR : ℝ) * inst.capB) := by exact_mod_cast hedge
  have hLg0 : (0 : ℝ) ≤ 6 * Lg := by linarith
  have hT5 : ((w : ℝ) + 1) * 2 ^ w * ((numR : ℝ) * numJ + ∑ x ∈ sr2lcEdges inst π F,
      ((inst.L x.1 x.2.1).card : ℝ)) ≤ (384 * Lg) * (N : ℝ) ^ E := by
    push_cast at hedge'
    have h1 : xR * xJ ≤ (N : ℝ) ^ (((R + B + k + η + η : ℚ)) : ℝ) := by
      calc xR * xJ ≤ (N : ℝ) ^ (((R + η : ℚ)) : ℝ) * (N : ℝ) ^ (((B - G + η : ℚ)) : ℝ) := by
            gcongr
        _ = _ := m2 _ _
        _ ≤ _ := sr2lvkdw_rpow_le hN (by
            exact_mod_cast (show (R + η) + (B - G + η) ≤ R + B + k + η + η by linarith))
    have h2 : (2 : ℝ) ^ nK * (xR * xB) ≤ (N : ℝ) ^ (((R + B + k + η + η : ℚ)) : ℝ) := by
      calc (2 : ℝ) ^ nK * (xR * xB) ≤ (N : ℝ) ^ ((k : ℚ) : ℝ) *
            ((N : ℝ) ^ (((R + η : ℚ)) : ℝ) * (N : ℝ) ^ (((B + η : ℚ)) : ℝ)) := by gcongr
        _ = (N : ℝ) ^ (((R + η : ℚ)) : ℝ) * (N : ℝ) ^ (((B + η : ℚ)) : ℝ) *
            (N : ℝ) ^ ((k : ℚ) : ℝ) := by ring
        _ = _ := m3 _ _ _
        _ = _ := by congr 2; push_cast; ring
    have h3 : (numR : ℝ) * numJ + (2 : ℝ) ^ nK * ((numR : ℝ) * inst.capB) ≤
        2 * (N : ℝ) ^ (((R + B + k + η + η : ℚ)) : ℝ) := by
      have a1 : (numR : ℝ) * numJ ≤ xR * xJ := mul_le_mul hRr hJr (by positivity) (by linarith)
      have a2 : (2 : ℝ) ^ nK * ((numR : ℝ) * inst.capB) ≤ (2 : ℝ) ^ nK * (xR * xB) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hRr hBr (by positivity) (by linarith))
          (by positivity)
      linarith
    have h4 : xW * (N : ℝ) ^ (((R + B + k + η + η : ℚ)) : ℝ) ≤ (N : ℝ) ^ E := by
      calc xW * (N : ℝ) ^ (((R + B + k + η + η : ℚ)) : ℝ) ≤ (N : ℝ) ^ ((wo : ℚ) : ℝ) *
            (N : ℝ) ^ (((R + B + k + η + η : ℚ)) : ℝ) := by gcongr
        _ = _ := m2 _ _
        _ ≤ _ := hpow _ (by linarith)
    have hsum : (numR : ℝ) * numJ + ∑ x ∈ sr2lcEdges inst π F, ((inst.L x.1 x.2.1).card : ℝ) ≤
        2 * (N : ℝ) ^ (((R + B + k + η + η : ℚ)) : ℝ) := by linarith
    have hw0 : (0 : ℝ) ≤ (w : ℝ) + 1 := by positivity
    calc ((w : ℝ) + 1) * 2 ^ w * ((numR : ℝ) * numJ +
          ∑ x ∈ sr2lcEdges inst π F, ((inst.L x.1 x.2.1).card : ℝ))
        ≤ (6 * Lg) * (32 * xW) * (2 * (N : ℝ) ^ (((R + B + k + η + η : ℚ)) : ℝ)) := by
          refine mul_le_mul (mul_le_mul hw1 hordr (by positivity) hLg0) hsum
            (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
            (mul_nonneg hLg0 (by linarith))
      _ = (384 * Lg) * (xW * (N : ℝ) ^ (((R + B + k + η + η : ℚ)) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by linarith)
  -- the sum
  unfold sr2lcWork
  have hOut' : (F.nOut : ℝ) ≤ C1 * Lg ^ (max K1 1) * (N : ℝ) ^ E := by
    refine hOut.trans ?_
    unfold sr2lcPow
    have : Lg ^ K1 ≤ Lg ^ (max K1 1) := pow_le_pow_right₀ hLg (le_max_left _ _)
    have : 0 ≤ (N : ℝ) ^ E := hNE
    change C1 * Lg ^ K1 * (N : ℝ) ^ E ≤ _
    gcongr
  have hLgK : Lg ≤ Lg ^ (max K1 1) := by
    calc Lg = Lg ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hLg (le_max_right _ _)
  have h1K : (1 : ℝ) ≤ Lg ^ (max K1 1) := one_le_pow₀ hLg
  unfold sr2lcPow
  change _ ≤ (C1 + 391) * Lg ^ (max K1 1) * (N : ℝ) ^ E
  push_cast
  push_cast at hT1 hT2
  have e1 : 4 * (N : ℝ) ^ E ≤ 4 * Lg ^ (max K1 1) * (N : ℝ) ^ E := by nlinarith
  have e2 : 2 * (N : ℝ) ^ E ≤ 2 * Lg ^ (max K1 1) * (N : ℝ) ^ E := by nlinarith
  have e4 : (N : ℝ) ^ E ≤ 1 * Lg ^ (max K1 1) * (N : ℝ) ^ E := by nlinarith
  have e5 : 384 * Lg * (N : ℝ) ^ E ≤ 384 * Lg ^ (max K1 1) * (N : ℝ) ^ E := by nlinarith
  linarith


/-! ## 3. The family's inputs to the work bound -/

section Inputs

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  {W : Fin L.nb → Sr2VisWord}
  (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {N : ℕ} (hN : 1 ≤ N)
  {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))

include hset hN hdom in
/-- `2^{nK} ≤ N^{k}`. -/
theorem sr2lvkdw_two_nK :
    (2 : ℝ) ^ (sr2lvkdGeoOf L W N es).nK ≤ (N : ℝ) ^ ((L.k (sr2lvkdXs N es) : ℚ) : ℝ) := by
  set xs := sr2lvkdXs N es
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hk0 : (0 : ℚ) ≤ L.k xs := by have := hinv.k_pos; have := sr2LSlack_pos; linarith
  have hnK : ((sr2lvkdGeoOf L W N es).nK : ℝ) ≤ (Nat.log2 N : ℝ) * ((L.k xs : ℚ) : ℝ) := by
    have h := Nat.floor_le (mul_nonneg hk0 (Nat.cast_nonneg (Nat.log2 N) : (0 : ℚ) ≤ Nat.log2 N))
    have h' : ((⌊L.k xs * (Nat.log2 N : ℚ)⌋₊ : ℕ) : ℝ) ≤ ((L.k xs * (Nat.log2 N : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    change ((⌊L.k xs * (Nat.log2 N : ℚ)⌋₊ : ℕ) : ℝ) ≤ _
    linarith
  have hkR : (0 : ℝ) ≤ ((L.k xs : ℚ) : ℝ) := by exact_mod_cast hk0
  rw [← Real.rpow_natCast]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hnK).trans
    (sr2lvkdp_two_rpow_le hN hkR)

include hL hset hW hN hdom in
/-- The tuple count: `nT ≤ N^{B − w + k}` (`room`). -/
theorem sr2lvkdw_nT {η : ℚ} {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) (φ) (ξ : ℕ → ZMod (2 ^ w)) :
    (((sr2lvkdFamAt S L W η N es inst π rd).tups φ ξ).length : ℝ) ≤
      (N : ℝ) ^ ((((S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) +
        L.k (sr2lvkdXs N es) : ℚ)) : ℝ) := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set G := sr2lvkdGeoOf L W N es
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have := hinv.k_pos; have := sr2LSlack_pos; have := hinv.w_lt; have := hinv.B_gt
  have hk0 : (0 : ℚ) ≤ L.k xs := by linarith
  have hr0 : (0 : ℚ) ≤ (S.st xs).B - S.w xs + L.k xs := by linarith
  have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ ((((S.st xs).B - S.w xs + L.k xs : ℚ)) : ℝ) :=
    Real.rpow_nonneg (by positivity) _
  by_cases h : 0 < numR ∧ 0 < numJ
  swap
  · have ht : (sr2lvkdFamAt S L W η N es inst π rd).tups φ ξ = [] := dif_neg h
    rw [ht]; simpa using hN0
  have ht : (sr2lvkdFamAt S L W η N es inst π rd).tups φ ξ = sr2lvtTups inst π
      (sr2lvgFrame (G.par (sr2lveWordN φ)) (sr2lvkdEnt L W η N es)
        (sr2lvkdT L W η N es) (numR := numR) π) rd ξ
      (sr2lvlLab (G.par (sr2lveWordN φ))
        (fun l₁ l₂ => G.sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)) π ⟨0, h.1⟩ ⟨0, h.2⟩) := dif_pos h
  rw [ht, sr2lvt_len]
  have h1 := sr2lvkdw_trips_le (G.par (sr2lveWordN φ)) (G.par_ok _)
  have h1' : ((G.par (sr2lveWordN φ)).trips.length : ℝ) ≤
      (2 : ℝ) ^ ((2 * G.nK + (G.FF + G.FO) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    have : (2 : ℕ) ^ (G.par (sr2lveWordN φ)).nK * (2 ^ (G.par (sr2lveWordN φ)).nK *
        2 ^ ((G.par (sr2lveWordN φ)).FF + (G.par (sr2lveWordN φ)).FO)) =
        2 ^ (2 * G.nK + (G.FF + G.FO)) := by
      rw [← pow_add, ← pow_add]; congr 1; change G.nK + (G.nK + (G.FF + G.FO)) = _; ring
    rw [this] at h1
    exact_mod_cast h1
  refine h1'.trans ?_
  -- exponent bound
  have hf : ∀ j, 0 ≤ (W j).f := fun j => by linarith [(hW j).f_pos]
  have ho : ∀ j, 0 ≤ (W j).o := fun j => by
    rcases (hW j).o_pos with h | h
    · rw [h]
    · linarith
  have hFF := sr2lvkdd_floor_sum_le hL hdom n _ hf
  have hFO := sr2lvkdd_floor_sum_le hL hdom n _ ho
  have hFFe : (G.FF : ℝ) = ((∑ j, ⌊L.lam xs j * (W j).f * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
  have hFOe : (G.FO : ℝ) = ((∑ j, ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
  rw [← hFFe] at hFF; rw [← hFOe] at hFO
  have hnK : (G.nK : ℝ) ≤ (n : ℝ) * ((L.k xs : ℚ) : ℝ) := by
    have h := Nat.floor_le (mul_nonneg hk0 (Nat.cast_nonneg n : (0 : ℚ) ≤ n))
    have h' : ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℝ) ≤ ((L.k xs * (n : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    change ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℝ) ≤ _
    linarith
  have hroom : L.mix xs (fun j => (W j).f) + L.mix xs (fun j => (W j).o) ≤
      (S.st xs).B - S.w xs - L.k xs := by
    have hB : (S.st xs).B = L.mix xs (fun j => (L.blk j).s.B) := by rw [hL.st _ hdom]; rfl
    rw [hB, hL.w _ hdom, sr2lvkdd_k hW, sr2lvkdd_mix_add, sr2lvkdd_mix_sub, sr2lvkdd_mix_sub]
    exact sr2lvkdc_mix_le hL hdom fun j => by linarith [(hW j).room]
  have hroomR : ((L.mix xs (fun j => (W j).f) : ℚ) : ℝ) + ((L.mix xs (fun j => (W j).o) : ℚ) : ℝ) ≤
      (((S.st xs).B : ℚ) : ℝ) - ((S.w xs : ℚ) : ℝ) - ((L.k xs : ℚ) : ℝ) := by exact_mod_cast hroom
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hexp : ((2 * G.nK + (G.FF + G.FO) : ℕ) : ℝ) ≤
      (n : ℝ) * ((((S.st xs).B - S.w xs + L.k xs : ℚ)) : ℝ) := by
    push_cast
    have := mul_le_mul_of_nonneg_left hroomR hnn
    nlinarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans
    (sr2lvkdp_two_rpow_le hN (by exact_mod_cast hr0))

end Inputs

/-- `incSize ≥ 1` at positive dimensions. -/
theorem sr2lvkdw_incSize_pos (d : ShareDims) (t L : ℕ) (hL : 1 ≤ L) (hBC : 0 < d.BC)
    (hAC : 0 < d.AC) (hACU : 0 < d.ACU) (hCU : 0 < d.CU) : 1 ≤ incSize d t L := by
  unfold incSize
  have h1 : 0 < d.BC ^ t * d.AC ^ t * d.ACU ^ t * d.CU ^ t := by positivity
  have h2 : 1 ≤ 2 * L - 1 := by omega
  have := Nat.mul_le_mul h1 h2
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
# Projected visible kind RAM: generic closed form of the edge-adapter time (`ModSr2LayVisKindProjRamEdFitA`)

Prefix `sr2lvkpef`. For any valid `g : Sr2lvgPar` (`g.OK`, so every crossing count is at most
`FF + FO`) the adapter time `sr2lkreaT g nb Wb numR numJ` is at most the monotone closed form
`sr2lvkpefAT g nb Wb' A B` (`Wb ≤ Wb'`, `numR ≤ A`, `numJ ≤ B`): `sr2lvkpef_aT_le`. The pair
sweep costs `nT²·2^{FF+FO}` (times a linear factor), the donors `A·B·nT` (times a linear factor).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lvkpef_sigma_le (g : Sr2lvgPar) (hOK : g.OK) (l₁ l₂ : ℕ) :
    g.sigma l₁ l₂ ≤ g.FF + g.FO := by
  unfold Sr2lvgPar.sigma Sr2lvgPar.xF Sr2lvgPar.xO
  have h1 := card_le_card (sdiff_subset (s := g.SF l₁) (t := g.SF l₂))
  have h2 := card_le_card (sdiff_subset (s := g.SO l₁) (t := g.SO l₂))
  rw [(hOK l₁).2.1] at h1; rw [(hOK l₁).2.2.2] at h2
  omega

/-- Closed form of the pair sweep. -/
def sr2lvkpefPairsT (g : Sr2lvgPar) (nb : ℕ) : ℕ :=
  2 ^ g.nK * (2 ^ g.nK * (sr2lkreCntT g.NF + sr2lkreCntT g.NO +
    sr2lkrePairT (2 ^ (g.FF + g.FO)) nb + 110) + 38) + 8

theorem sr2lvkpef_pairsT_le (g : Sr2lvgPar) (hOK : g.OK) (nb : ℕ) :
    sr2lkrePairsT g nb ≤ sr2lvkpefPairsT g nb := by
  have hs := sr2lvkpef_sigma_le g hOK
  set C := sr2lkreCntT g.NF + sr2lkreCntT g.NO + sr2lkrePairT (2 ^ (g.FF + g.FO)) nb + 110
  have hrow : ∀ l₁, sr2lkreRowT g nb l₁ ≤ 2 ^ g.nK * C + 8 := fun l₁ => by
    unfold sr2lkreRowT
    have : ∑ l₂ ∈ range (2 ^ g.nK), (sr2lkreStepT g nb l₁ l₂ + 30) ≤ 2 ^ g.nK * C := by
      refine (Finset.sum_le_card_nsmul _ _ C fun l₂ _ => ?_).trans (by simp)
      unfold sr2lkreStepT
      have : sr2lkrePairT (g.sr2lkrlTripLen l₁ l₂) nb ≤ sr2lkrePairT (2 ^ (g.FF + g.FO)) nb := by
        unfold sr2lkrePairT
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (sr2lvkdecb_tripLen_le _ hs _ _)) _
      omega
    omega
  unfold sr2lkrePairsT
  show _ ≤ 2 ^ g.nK * (2 ^ g.nK * C + 38) + 8
  have : ∑ l₁ ∈ range (2 ^ g.nK), (sr2lkreRowT g nb l₁ + 30) ≤ 2 ^ g.nK * (2 ^ g.nK * C + 38) := by
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ g.nK * C + 38) fun l₁ _ => ?_).trans (by simp)
    have := hrow l₁; omega
  omega

/-- Closed form of the donor time. -/
def sr2lvkpefDonT (g : Sr2lvgPar) (Wb : ℕ) : ℕ :=
  2 * sr2lkreBitsT Wb + sr2lkreLowT g.nK + sr2lkreLowT (g.nK + g.FF + g.FO) +
    sr2lkreLowT (g.MF + g.MO) + (2 ^ g.nK * (sr2lkreRecvT g + 40) + 8) + 200

theorem sr2lvkpef_donT_le (g : Sr2lvgPar) {Wb Wb' : ℕ} (hW : Wb ≤ Wb') :
    sr2lkreDonT g Wb ≤ sr2lvkpefDonT g Wb' := by
  unfold sr2lkreDonT sr2lkreDLoopT sr2lvkpefDonT sr2lkreBitsT
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

/-- **Closed form of the adapter time** at `Wb`, `numR ≤ A`, `numJ ≤ B`. -/
def sr2lvkpefAT (g : Sr2lvgPar) (nb Wb A B : ℕ) : ℕ :=
  sr2lkrePowT (2 * Wb + 3) +
    (sr2lvkpefPairsT g nb + (A * (B * (sr2lvkpefDonT g Wb + 50) + 58) + 8) +
      sr2lkreCopyT ((1 + nb) * (2 ^ g.nK * (2 ^ g.nK * 2 ^ (g.FF + g.FO)))) + 300) + 200 + 50

theorem sr2lvkpef_aT_le (g : Sr2lvgPar) (hOK : g.OK) (nb : ℕ) {Wb Wb' numR numJ A B : ℕ}
    (hW : Wb ≤ Wb') (hR : numR ≤ A) (hJ : numJ ≤ B) :
    sr2lkreaT g nb Wb numR numJ ≤ sr2lvkpefAT g nb Wb' A B := by
  have hp := sr2lvkpef_pairsT_le g hOK nb
  have ht := sr2lvkdw_trips_le g hOK
  have hd := sr2lvkpef_donT_le g hW
  have hall : sr2lkreDAllT g Wb numR numJ ≤ A * (B * (sr2lvkpefDonT g Wb' + 50) + 58) + 8 := by
    unfold sr2lkreDAllT sr2lkreDRowT
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have h1 : numJ * (sr2lkreDonT g Wb + 50) ≤ B * (sr2lvkpefDonT g Wb' + 50) :=
      Nat.mul_le_mul hJ (by omega)
    have h2 : numR * (numJ * (sr2lkreDonT g Wb + 50) + 8 + 50) ≤
        A * (B * (sr2lvkpefDonT g Wb' + 50) + 58) := Nat.mul_le_mul hR (by omega)
    omega
  have hc : sr2lkreCopyT ((1 + nb) * g.trips.length) ≤
      sr2lkreCopyT ((1 + nb) * (2 ^ g.nK * (2 ^ g.nK * 2 ^ (g.FF + g.FO)))) := by
    unfold sr2lkreCopyT
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)) _
  unfold sr2lkreaT sr2lkrePGT sr2lkreTopT sr2lvkpefAT
  have : sr2lkrePowT (2 * Wb + 3) ≤ sr2lkrePowT (2 * Wb' + 3) := by unfold sr2lkrePowT; omega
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
# Projected visible kind RAM: edge tables and time of the wEdges fit (`ModSr2LayVisKindProjRamEdFitE`)

Prefix `sr2lvkpef`.
* `sr2lvkpef_EB_le`: the edge and class tables end below `EDG + c·T^d` for `c ≥ 8 + nb`,
  `d ≥ 8a + 2` (`sr2lvkpefC0`, `sr2lvkpefD0`).
* `sr2lvkpef_cellsW_le`: the adapter scratch is at most the `Wb, nT, 2^{FF+FO}` tail of `XS`.
* `sr2lvkpefT` (instance-free, `A = N^{R+η}`, `B = N^{B−G+η}` sizes) and
  `sr2lvkpef_T_le`: `sr2lvkpaeT … φ + 50 ≤ sr2lvkpefT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The least output-bound constant. -/
def sr2lvkpefC0 (L : Sr2LaySpec) : ℕ := 8 + L.nb

/-- The least output-bound degree. -/
noncomputable def sr2lvkpefD0 (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  8 * sr2lvkpefA L W η + 2

theorem sr2lvkpef_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.log2_zero]
  · exact (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le (by omega)).trans h)

set_option maxHeartbeats 4000000 in
/-- **The edge and class tables fit in the output bound.** -/
theorem sr2lvkpef_EB_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) (EDG : ℕ) {c d : ℕ}
    (hc : sr2lvkpefC0 L ≤ c) (hd : sr2lvkpefD0 L W η ≤ d) :
    sr2lkreEB inst π (sr2lvkpaeG L W η N es φ) L.nb EDG ≤
      EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := by
  obtain ⟨hK, -, -, -, -, -, -, -, hFFO, -⟩ := sr2lvkpef_lin2 hL W hη hdom
  set g := sr2lvkpaeG L W η N es φ
  have hOK : g.OK := sr2lvkpi_par_ok L W η N es _
  have hE := sr2lvkdecb_edges_le inst π g
  have ht := sr2lvkdw_trips_le g hOK
  have enK : g.nK = (sr2lvkpGd L W N es).nK := rfl
  have eF : g.FF + g.FO = (sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO := rfl
  rw [enK] at hE ht; rw [eF] at ht
  obtain ⟨a, ha⟩ : ∃ x, x = sr2lvkpefA L W η := ⟨_, rfl⟩
  rw [← ha] at hK hFFO
  have hDa : sr2lvkpefD0 L W η = 1 + 1 + 2 * a + (2 * a + 4 * a) := by
    unfold sr2lvkpefD0; rw [← ha]; ring
  obtain ⟨T, hT⟩ : ∃ T, T = sr2lkrwSum (sr2lkrwPs N numR numI numJ w) := ⟨_, rfl⟩
  have hsum : T = N + numR + numI + numJ + 2 ^ w + 1 := by rw [hT]; simp [sr2lkrwSum]
  have h2w : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hT2 : 2 ≤ T := by omega
  have hT1 : 1 ≤ T := by omega
  have hTN : N + 1 ≤ T := by omega
  have p1 : ∀ e, 2 ^ e * (N + 1) ^ e ≤ T ^ (2 * e) := fun e => by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hT2 e) (Nat.pow_le_pow_left hTN e)
  have hnT : 2 ^ (sr2lvkpGd L W N es).nK ≤ T ^ (2 * a) :=
    (sr2lvkpef_pow_le le_rfl hK).trans (p1 a)
  have hPF : 2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO) ≤ T ^ (4 * a) := by
    have := (sr2lvkpef_pow_le (y := (sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO)
      (c := 2 * a) (le_refl (N + 1)) (by rw [mul_assoc]; exact hFFO)).trans (p1 (2 * a))
    rwa [show 2 * (2 * a) = 4 * a by ring] at this
  have hD : T ^ sr2lvkpefD0 L W η ≤ T ^ d := Nat.pow_le_pow_right hT1 hd
  have hD0 : T ^ sr2lvkpefD0 L W η = T * T * T ^ (2 * a) * (T ^ (2 * a) * T ^ (4 * a)) := by
    rw [hDa, pow_add, pow_add, pow_add, pow_one, pow_add]
  have hRT : numR ≤ T := by omega
  have hJT : numJ ≤ T := by omega
  have q1 : 1 ≤ T ^ (2 * a) * T ^ (4 * a) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have q2 : 1 ≤ T * T := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e1 : (sr2lkrlEdgeList inst π g).length ≤ T ^ sr2lvkpefD0 L W η := by
    refine hE.trans ?_
    rw [hD0]
    calc numR * (numJ * 2 ^ (sr2lvkpGd L W N es).nK) ≤ T * (T * T ^ (2 * a)) :=
          Nat.mul_le_mul hRT (Nat.mul_le_mul hJT hnT)
      _ = T * T * T ^ (2 * a) := by ring
      _ ≤ _ := Nat.le_mul_of_pos_right _ q1
  have e2 : g.trips.length ≤ T ^ sr2lvkpefD0 L W η := by
    refine ht.trans ?_
    rw [hD0]
    calc 2 ^ (sr2lvkpGd L W N es).nK * (2 ^ (sr2lvkpGd L W N es).nK *
          2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO)) ≤
          T ^ (2 * a) * (T ^ (2 * a) * T ^ (4 * a)) :=
          Nat.mul_le_mul hnT (Nat.mul_le_mul hnT hPF)
      _ ≤ T * T * T ^ (2 * a) * (T ^ (2 * a) * T ^ (4 * a)) := by
          rw [mul_assoc (T * T)]
          exact Nat.le_mul_of_pos_left _ (by positivity)
  have e3 : 1 ≤ T ^ sr2lvkpefD0 L W η := Nat.one_le_pow _ _ hT1
  have e4 : (1 + L.nb) * g.trips.length ≤ (1 + L.nb) * T ^ sr2lvkpefD0 L W η :=
    Nat.mul_le_mul_left _ e2
  have e5 : (8 + L.nb) * T ^ sr2lvkpefD0 L W η ≤ c * T ^ d := Nat.mul_le_mul hc hD
  unfold sr2lkreEB sr2lkrwBnd
  rw [← hT]
  have : (8 + L.nb) * T ^ sr2lvkpefD0 L W η = 2 * T ^ sr2lvkpefD0 L W η +
      5 * T ^ sr2lvkpefD0 L W η + (1 + L.nb) * T ^ sr2lvkpefD0 L W η := by ring
  omega

/-- The adapter scratch. -/
theorem sr2lvkpef_cellsW_le (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (Wb : ℕ) :
    sr2lkreCellsW (sr2lvkpaeG L W η N es φ) L.nb Wb ≤
      2 * Wb + 3 + (2 * Wb + 8 + 2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK +
        (1 + L.nb) * (2 ^ (sr2lvkpGd L W N es).nK * (2 ^ (sr2lvkpGd L W N es).nK *
          2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO)))) := by
  have ht := sr2lvkdw_trips_le _ (sr2lvkpi_par_ok L W η N es (sr2lvkpWord L W η N es φ))
  have := Nat.mul_le_mul_left (1 + L.nb) ht
  unfold sr2lkreCellsW sr2lkreCells
  exact Nat.add_le_add_left (Nat.add_le_add_left this _) _

section T
variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
  (es : List ℕ)

/-- The `numR` size. -/
noncomputable abbrev sr2lvkpefSA : ℕ := srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η)
/-- The `numJ` size. -/
noncomputable abbrev sr2lvkpefSB : ℕ :=
  srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η)

/-- The instance-free edge-writer width. -/
noncomputable def sr2lvkpefWb : ℕ :=
  (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es +
    Nat.log2 (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2) + 1

/-- **The time** of the wEdges package. -/
noncomputable def sr2lvkpefT : ℕ :=
  sr2lvkpgiT L W η N es + srLog2Steps (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2) +
    sr2lvkpefAT (sr2lvkpefG0 L W η N es) L.nb (sr2lvkpefWb S L W η N es) (sr2lvkpefSA S η N es)
      (sr2lvkpefSB S η N es) + 150

end T

/-- **The time bound.** -/
theorem sr2lvkpef_T_le (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) {numR numJ nP : ℕ}
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (hR : numR ≤ sr2lvkpefSA S η N es) (hJ : numJ ≤ sr2lvkpefSB S η N es)
    (hP : nP ≤ numJ + 1) :
    sr2lvkpaeT L W η N es numR numJ nP φ + 50 ≤ sr2lvkpefT S L W η N es := by
  have hl := sr2lvkpef_log2_mono (show numR + nP + 1 ≤ sr2lvkpefSA S η N es +
    sr2lvkpefSB S η N es + 2 by omega)
  have hWb : sr2lvkpaeWb L W η N es numR nP ≤ sr2lvkpefWb S L W η N es := by
    unfold sr2lvkpaeWb sr2lvkpefWb; omega
  have hA := sr2lvkpef_aT_le (sr2lvkpaeG L W η N es φ)
    (sr2lvkpi_par_ok L W η N es (sr2lvkpWord L W η N es φ)) L.nb hWb hR hJ
  have eA : sr2lvkpefAT (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkpefWb S L W η N es)
      (sr2lvkpefSA S η N es) (sr2lvkpefSB S η N es) =
      sr2lvkpefAT (sr2lvkpefG0 L W η N es) L.nb (sr2lvkpefWb S L W η N es)
      (sr2lvkpefSA S η N es) (sr2lvkpefSB S η N es) := rfl
  rw [eA] at hA
  have hS : srLog2Steps (numR + nP + 1) ≤
      srLog2Steps (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2) := by
    unfold srLog2Steps; omega
  unfold sr2lvkpaeT sr2lvkpefT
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
# Projected wTups: the run bundle from the adapter statement (`ModSr2LayVisKindProjRamTuF`)

Prefix `sr2lvkptf`. **`sr2lvkptf_run`**: `Sr2lvkpaTuRun S L W η adc need T c0 d0 0` from
* `hS`: the adapter statement `Sr2lvkptuSpec` at `base + 28` for every program holding `adc base`
  there (every `lim`, `d`);
* `hP : Sr2lvkptfPoly EB Scr cE kE` (polynomial end bound and scratch);
* `hTA`: an instance-free bound `TAu N es` of the adapter time at the contract's instances.
The need `sr2lvkptfNeed` is the wEdges need (`sr2lvkpefNeed` cells: the G block, `Sr2lvkpgiLim`)
plus `polyBound S2 K2` (scratch, sentinel, `2^(4Wb+16)` word excess); the restricted space is
`Sp = PB + np + XS + cE·M^kE + 2^(w+1)`; the time is `T = sr2lvkpefT + TAu + 30`;
`c0 = cE (4(nb+1))^kE`, `d0 = (6a + 3) kE`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- **The polynomial bound of the adapter's end bound and scratch.** -/
def Sr2lvkptfPoly (EB Scr : Sr2lvgPar → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (cE kE : ℕ) :
    Prop :=
  ∀ (g : Sr2lvgPar) (nb Wb numR numI numJ nP w capA capB : ℕ), g.OK → g.nK + g.NF + g.NO ≤ Wb →
    numR ≤ 2 ^ Wb → numJ ≤ 2 ^ Wb → nP ≤ 2 ^ Wb →
    EB g nb Wb numR numI numJ nP w capA capB + Scr g nb Wb numR numI numJ nP w capA capB ≤
      cE * (2 ^ Wb * (nb + 1) * (numI + 1) * 2 ^ w) ^ kE

/-- The sum of the size parameters is at most the product of their successors. -/
theorem sr2lvkptf_T_le_U (N numR numI numJ w : ℕ) :
    N + numR + numI + numJ + 2 ^ w + 1 ≤
      (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) := by
  generalize 2 ^ w = q
  have h1 : numJ + q + 1 ≤ (numJ + 1) * (q + 1) := by nlinarith
  generalize (numJ + 1) * (q + 1) = x1 at h1
  have h2 : numI + x1 ≤ (numI + 1) * x1 := by nlinarith
  generalize (numI + 1) * x1 = x2 at h2
  have h3 : numR + x2 ≤ (numR + 1) * x2 := by nlinarith
  generalize (numR + 1) * x2 = x3 at h3
  have h4 : N + x3 ≤ (N + 1) * x3 := by nlinarith
  omega

/-- **The width bound**: `2^(x + log₂ y + 1) ≤ 4 T^{6a+1}`. -/
theorem sr2lvkptf_pow_Wb {N T x y a : ℕ} (hT : N + 1 ≤ T) (hT2 : 2 ≤ T)
    (hx : x ≤ 3 * (a * (Nat.log2 N + 1))) (hy : y ≤ 2 * T) :
    2 ^ (x + Nat.log2 y + 1) ≤ 4 * T ^ (6 * a + 1) := by
  have h1 : 2 ^ x ≤ 2 ^ (3 * a) * (N + 1) ^ (3 * a) :=
    sr2lvkpef_pow_le le_rfl (by rw [← mul_assoc] at hx; exact hx)
  have h2 : 2 ^ (3 * a) * (N + 1) ^ (3 * a) ≤ T ^ (6 * a) := by
    rw [show 6 * a = 3 * a + 3 * a by ring, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hT2 _) (Nat.pow_le_pow_left hT _)
  have h3 : 2 ^ Nat.log2 y ≤ 2 * T := by
    rcases Nat.eq_zero_or_pos y with rfl | hy0
    · simp [Nat.log2_zero]; omega
    · exact (Nat.log2_self_le (by omega)).trans hy
  calc 2 ^ (x + Nat.log2 y + 1) = 2 ^ x * 2 ^ Nat.log2 y * 2 := by rw [pow_add, pow_add, pow_one]
    _ ≤ T ^ (6 * a) * (2 * T) * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (h1.trans h2) h3)
    _ = 4 * T ^ (6 * a + 1) := by ring

/-- **The adapter size `M`** is at most `4 (nb + 1) T^{6a+3}`. -/
theorem sr2lvkptf_M_le {T Wb nb numI w a : ℕ} (hW : 2 ^ Wb ≤ 4 * T ^ (6 * a + 1))
    (hI : numI + 1 ≤ T) (hw : 2 ^ w ≤ T) :
    2 ^ Wb * (nb + 1) * (numI + 1) * 2 ^ w ≤ 4 * (nb + 1) * T ^ (6 * a + 3) := by
  calc 2 ^ Wb * (nb + 1) * (numI + 1) * 2 ^ w ≤ 4 * T ^ (6 * a + 1) * (nb + 1) * T * T :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hW) hI) hw
    _ = 4 * (nb + 1) * T ^ (6 * a + 3) := by ring

/-- The scratch, sentinel and word excesses of the adapter call. -/
def sr2lvkptfX2 (cE kE Wb nb numR numI numJ w : ℕ) : ℕ :=
  cE * (2 ^ Wb * (nb + 1) * (numI + 1) * 2 ^ w) ^ kE + 2 ^ (w + 1) + 2 ^ (8 * Wb + 2 * nb + 32) +
    (2 * Wb + 3) * 2 ^ (2 * Wb + 2) + 2 * 2 ^ w + (numR + numJ + numI + 2 ^ w)

theorem sr2lvkptf_wb3 (Wb nb : ℕ) :
    (2 * Wb + 3) * 2 ^ (2 * Wb + 2) ≤ 2 ^ (8 * Wb + 2 * nb + 32) := by
  have h1 : 2 * Wb + 3 < 2 ^ (2 * Wb + 3) := Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) ≤ 2 ^ (8 * Wb + 2 * nb + 32) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (Nat.mul_le_mul_right _ h1.le).trans h2

/-- The excess constant. -/
def sr2lvkptfCx (cE nb : ℕ) : ℕ := cE + 2 ^ 34 * 4 ^ nb

/-- The excesses, abstractly. -/
theorem sr2lvkptf_X2_abs {cE kE P q F M Z c32 numR numI numJ : ℕ} (hR : numR ≤ P) (hJ : numJ ≤ P)
    (hPM : P ≤ M) (hqM : q ≤ M) (hIM : numI + 1 ≤ M) (hM1 : 1 ≤ M) (hF : 1 ≤ F)
    (h3 : Z ≤ c32 * F * P ^ 8) (hc : 4 * c32 ≤ 2 ^ 34) (hc1 : 1 ≤ c32) :
    cE * M ^ kE + 2 * q + c32 * F * P ^ 8 + Z + 2 * q + (numR + numJ + numI + q) ≤
      (cE + 2 ^ 34 * F) * M ^ (kE + 8) := by
  have k1 : M ^ kE ≤ M ^ (kE + 8) := Nat.pow_le_pow_right hM1 (by omega)
  have k0 : M ≤ M ^ (kE + 8) := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ _ := Nat.pow_le_pow_right hM1 (by omega)
  have p8 : P ^ 8 ≤ M ^ (kE + 8) :=
    (Nat.pow_le_pow_left hPM 8).trans (Nat.pow_le_pow_right hM1 (by omega))
  obtain ⟨K, hK⟩ : ∃ K, K = M ^ (kE + 8) := ⟨_, rfl⟩
  rw [← hK] at k1 k0 p8 ⊢
  have a1 : cE * M ^ kE ≤ cE * K := Nat.mul_le_mul_left _ k1
  have a2 : c32 * F * P ^ 8 ≤ c32 * F * K := Nat.mul_le_mul_left _ p8
  have a3 : K ≤ F * K := Nat.le_mul_of_pos_left _ (by omega)
  have a4 : 4 * (c32 * F * K) ≤ 2 ^ 34 * F * K := by
    rw [← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  have a5 : F * K ≤ c32 * F * K := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have e : (cE + 2 ^ 34 * F) * K = cE * K + 2 ^ 34 * F * K := by ring
  refine le_trans ?_ (le_of_eq e.symm)
  clear e hK
  linarith

/-- **The excesses** are at most `(cE + 2^34 4^nb) M^{kE+8}`. -/
theorem sr2lvkptf_X2_le (cE kE Wb nb numR numI numJ w : ℕ) (hR : numR ≤ 2 ^ Wb)
    (hJ : numJ ≤ 2 ^ Wb) :
    sr2lvkptfX2 cE kE Wb nb numR numI numJ w ≤
      sr2lvkptfCx cE nb * (2 ^ Wb * (nb + 1) * (numI + 1) * 2 ^ w) ^ (kE + 8) := by
  unfold sr2lvkptfX2 sr2lvkptfCx
  have h3 := sr2lvkptf_wb3 Wb nb
  have e4 : 2 ^ (8 * Wb + 2 * nb + 32) = 2 ^ 32 * 4 ^ nb * (2 ^ Wb) ^ 8 := by
    rw [show 8 * Wb + 2 * nb + 32 = 32 + 2 * nb + Wb * 8 by ring, pow_add, pow_add, pow_mul,
      pow_mul]; norm_num
  have ew : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
  rw [ew, e4]
  rw [e4] at h3
  have hP : 1 ≤ 2 ^ Wb := Nat.one_le_two_pow
  have hq : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have h4 : 1 ≤ 4 ^ nb := Nat.one_le_pow _ _ (by norm_num)
  have hPM : 2 ^ Wb ≤ 2 ^ Wb * (nb + 1) * (numI + 1) * 2 ^ w := by
    rw [mul_assoc, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hq))
  have hqM : 2 ^ w ≤ 2 ^ Wb * (nb + 1) * (numI + 1) * 2 ^ w :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hP (by omega)) (by omega))
  have hIM : numI + 1 ≤ 2 ^ Wb * (nb + 1) * (numI + 1) * 2 ^ w :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hP (by omega))).trans (Nat.le_mul_of_pos_right _ hq)
  exact sr2lvkptf_X2_abs hR hJ hPM hqM hIM (hPM.trans' hP) h4 h3 (by norm_num)
    Nat.one_le_two_pow

/-- A bound `C·T^e` with `T` at most the size product is a `polyBound`. -/
theorem sr2lvkptf_polyB {X C T e N numR numI numJ w : ℕ} (hX : X ≤ C * T ^ e)
    (hT : T ≤ (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))))) :
    X ≤ polyBound C e [N, numR, numI, numJ, 2 ^ w] := by
  unfold polyBound
  rw [sr2lvkpef_U]
  exact hX.trans (Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hT e))

section Defs
variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (cE kE : ℕ)

/-- The output-bound constant. -/
def sr2lvkptfC0 : ℕ := cE * (4 * (L.nb + 1)) ^ kE

/-- The output-bound degree. -/
noncomputable def sr2lvkptfD0 : ℕ := (6 * sr2lvkpefA L W η + 3) * kE

/-- The excess-bound constants. -/
def sr2lvkptfS2 : ℕ := sr2lvkptfCx cE L.nb * (4 * (L.nb + 1)) ^ (kE + 8)
noncomputable def sr2lvkptfK2 : ℕ := (6 * sr2lvkpefA L W η + 3) * (kE + 8)

/-- **The need** of the projected wTups package. -/
noncomputable def sr2lvkptfNeed (ps : List ℕ) : Need :=
  ⟨0, polyBound (sr2lvkpefS L W η) (sr2lvkpefK L W η) ps +
    polyBound (sr2lvkptfS2 L cE kE) (sr2lvkptfK2 L W η kE) ps, 15⟩

end Defs

theorem sr2lvkptf_need_poly (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (cE kE : ℕ) :
    PolyNeedN (sr2lvkptfNeed L W η cE kE) := by
  refine ⟨sr2lvkpefS L W η + sr2lvkptfS2 L cE kE + 4,
    sr2lvkpefK L W η + sr2lvkptfK2 L W η kE, fun ps => ⟨Nat.zero_le _, ?_, ?_⟩⟩
  · show polyBound _ _ ps + polyBound _ _ ps ≤ polyBound _ _ ps
    have h1 := polyBound_mono (s := sr2lvkpefS L W η) (k := sr2lvkpefK L W η)
      (s' := sr2lvkpefS L W η + sr2lvkptfS2 L cE kE + 3)
      (k' := sr2lvkpefK L W η + sr2lvkptfK2 L W η kE) (by omega) (by omega) ps
    have h2 := polyBound_mono (s := sr2lvkptfS2 L cE kE) (k := sr2lvkptfK2 L W η kE)
      (s' := sr2lvkpefS L W η + sr2lvkptfS2 L cE kE + 3)
      (k' := sr2lvkpefK L W η + sr2lvkptfK2 L W η kE) (by omega) (by omega) ps
    have e := polyBound_mul (sr2lvkpefS L W η + sr2lvkptfS2 L cE kE + 3) 1
      (sr2lvkpefK L W η + sr2lvkptfK2 L W η kE) ps
    rw [show 1 + (sr2lvkpefS L W η + sr2lvkptfS2 L cE kE + 3) =
      sr2lvkpefS L W η + sr2lvkptfS2 L cE kE + 4 by ring] at e
    rw [← e]; simp only [pow_one]; omega
  · show 15 ≤ polyBound _ _ ps
    have := Light.one_le_polyBound 0 (sr2lvkpefK L W η + sr2lvkptfK2 L W η kE) ps
    unfold polyBound at this ⊢
    rw [pow_add]
    have h1 : 1 ≤ 2 ^ (sr2lvkpefS L W η + sr2lvkptfS2 L cE kE) := Nat.one_le_two_pow
    simp only [pow_zero, one_mul] at this
    nlinarith

set_option maxHeartbeats 4000000 in
/-- **The size of the projected adapter call**: `M ≤ 4(nb+1) T^{6a+3}`. -/
theorem sr2lvkptf_M {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {numR numI numJ w nP : ℕ} (hP1 : nP ≤ numJ + 1) :
    2 ^ sr2lvkptuWb L W η N es numR numJ nP * (L.nb + 1) * (numI + 1) * 2 ^ w ≤
      4 * (L.nb + 1) * (N + numR + numI + numJ + 2 ^ w + 1) ^ (6 * sr2lvkpefA L W η + 3) := by
  obtain ⟨hK, hNF, hNO, -⟩ := sr2lvkpef_lin2 hL W hη hdom
  have h2w : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hW := sr2lvkptf_pow_Wb (N := N) (T := N + numR + numI + numJ + 2 ^ w + 1)
    (x := (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es)
    (y := numR + numJ + nP + 1) (a := sr2lvkpefA L W η) (by omega) (by omega) (by omega)
    (by omega)
  refine sr2lvkptf_M_le (a := sr2lvkpefA L W η) ?_ (by omega) (by omega)
  unfold sr2lvkptuWb
  exact hW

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
# Projected visible kind RAM: polylog shape of the wEdges time (`ModSr2LayVisKindProjRamEdFitG`)

Prefix `sr2lvkpef`. With `l` at least every count (`nb, Bt + 1, nc + 1, nK, t, Ym, Am, Lm, Km,
W, NF, NO, p0, Wb, FF + FO, |ruList|, log₂(A + B + 2)`), `Q = l⁴`, `E = A·B·nT`,
`K = nT·(nT·2^{FF+FO})`:
* `sr2lvkpef_gpT_le`: the G procedure `≤ 4000 · Q · nT²`;
* `sr2lvkpef_ATs_le`: the adapter `≤ 3000 · Q · (E + K)`;
* `sr2lvkpef_T_shape`: `sr2lvkpefT ≤ 10000 · Q · (E + K)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sr2lvkpef_gpT_le {nK CDL nb Bt nc t Ym Am Lm Km W NF NO nT R0 l : ℕ} (hl : 1 ≤ l)
    (h1 : nK ≤ l) (h2 : CDL ≤ l) (h3 : nb ≤ l) (h4 : Bt + 1 ≤ l) (h5 : nc + 1 ≤ l) (h6 : t ≤ l)
    (h7 : Ym ≤ l) (h8 : Am ≤ l) (h9 : Lm ≤ l) (h10 : Km ≤ l) (h11 : W ≤ l) (h12 : NF ≤ l)
    (h13 : NO ≤ l) (h14 : R0 ≤ l) (hnT : 1 ≤ nT) :
    sr2lvkpgpT nK CDL nb Bt nc t Ym Am Lm Km W NF NO nT (Bt + 1) R0 ≤
      4000 * (l * (l * (l * l)) * (nT * nT)) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = l * (l * (l * l)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = nT * nT := ⟨_, rfl⟩
  rw [← hQ, ← hP]
  have l2 : l ≤ l * l := Nat.le_mul_of_pos_right _ hl
  have l3 : l * l ≤ l * (l * l) := Nat.le_mul_of_pos_left _ hl
  have l4 : l * (l * l) ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hl
  have hP1 : nT ≤ P := by rw [hP]; exact Nat.le_mul_of_pos_right _ hnT
  have hQP : Q ≤ Q * P := Nat.le_mul_of_pos_right _ (by omega)
  -- gtT
  have g1 : sr2lvkpgtT CDL nb (Bt + 1) W ≤ 1000 * Q := by
    unfold sr2lvkpgtT sr2lvkpraT sr2lvkdptT sr2lkrePowT
    have : (Bt + 1) * (Bt + 1) ≤ l * l := Nat.mul_le_mul h4 h4
    omega
  -- preR
  have d1 : (nc + 1) * (113 * Bt + 416) ≤ l * (529 * l) :=
    Nat.mul_le_mul h5 (by omega)
  have d1' : l * (529 * l) = 529 * (l * l) := by ring
  have d2 : nb * ((nc + 1) * (113 * Bt + 416) + 128) ≤ l * (529 * (l * l) + 128) :=
    Nat.mul_le_mul h3 (by omega)
  have d2' : l * (529 * (l * l) + 128) = 529 * (l * (l * l)) + 128 * l := by ring
  have r1 : Km * (33 * Ym + 33 * Am + 20 * Lm + 160) ≤ l * (246 * l) :=
    Nat.mul_le_mul h10 (by omega)
  have r1' : l * (246 * l) = 246 * (l * l) := by ring
  have r2 : nb * (Km * (33 * Ym + 33 * Am + 20 * Lm + 160) + 20 + 200) ≤
      l * (246 * (l * l) + 220) := Nat.mul_le_mul h3 (by omega)
  have r2' : l * (246 * (l * l) + 220) = 246 * (l * (l * l)) + 220 * l := by ring
  have r3 : t * (nb * (Km * (33 * Ym + 33 * Am + 20 * Lm + 160) + 20 + 200) + 10 + 40) ≤
      l * (516 * (l * (l * l))) := Nat.mul_le_mul h6 (by omega)
  have r3' : l * (516 * (l * (l * l))) = 516 * Q := by rw [hQ]; ring
  have pR : sr2lvkpreR nb Bt (nc + 1) t Ym Am Lm Km W NF NO ≤ 1500 * Q := by
    unfold sr2lvkpreR sr2lvkdtT sr2lkreBitsT sr2lvkprbTagT sr2lvkprbRepT sr2lvkprbGrpT
      sr2lvkdrkT
    omega
  have pT : sr2lvkpreT nb Bt (nc + 1) t Ym Am Lm Km W NF NO nT ≤ 1900 * (Q * P) := by
    unfold sr2lvkpreT
    have : nT * (sr2lvkpreR nb Bt (nc + 1) t Ym Am Lm Km W NF NO + 300) ≤ nT * (1800 * Q) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : nT * (1800 * Q) = 1800 * (Q * nT) := by ring
    have : Q * nT ≤ Q * P := Nat.mul_le_mul_left _ hP1
    omega
  -- prlT
  have s1 : t * (R0 * 26 + 10 + 40) ≤ l * (76 * l) := Nat.mul_le_mul h6 (by omega)
  have s1' : l * (76 * l) = 76 * (l * l) := by ring
  have s2 : nb * (26 * Bt + (t * (R0 * 26 + 10 + 40) + 20) + 300) ≤ l * (422 * (l * l)) :=
    Nat.mul_le_mul h3 (by omega)
  have s2' : l * (422 * (l * l)) = 422 * (l * (l * l)) := by ring
  have pL : sr2lvkprlT nb Bt R0 t nT ≤ 600 * (Q * P) := by
    unfold sr2lvkprlT sr2lvkprsPairT sr2lvkprsSumT sr2lvkdctT
    rw [← hP]
    have : P * (nb * (26 * Bt + (t * (R0 * 26 + 10 + 40) + 20) + 300) + 60 + 40) ≤
        P * (522 * Q) := Nat.mul_le_mul_left _ (by linarith)
    have e : P * (522 * Q) = 522 * (Q * P) := by ring
    linarith
  unfold sr2lvkpgpT sr2lvkpgcT
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sr2lvkpef_ATs_le (g : Sr2lvgPar) (nb Wb A B l : ℕ) (hl : 1 ≤ l) (hA : 1 ≤ A)
    (hB : 1 ≤ B) (h1 : nb ≤ l) (h2 : Wb ≤ l) (h3 : g.nK ≤ l) (h4 : g.NF ≤ l) (h5 : g.NO ≤ l)
    (h6 : g.FF + g.FO ≤ l) :
    sr2lvkpefAT g nb Wb A B ≤ 3000 * (l * (l * (l * l)) *
      (A * B * 2 ^ g.nK + 2 ^ g.nK * (2 ^ g.nK * 2 ^ (g.FF + g.FO)))) := by
  have hMF : g.MF + g.MO ≤ 2 * l := by unfold Sr2lvgPar.MF Sr2lvgPar.MO; omega
  unfold sr2lvkpefAT sr2lvkpefPairsT sr2lvkpefDonT sr2lkreRecvT
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = l * (l * (l * l)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 2 ^ (g.FF + g.FO) := ⟨_, rfl⟩
  obtain ⟨nT, hnTd⟩ : ∃ x, x = 2 ^ g.nK := ⟨_, rfl⟩
  rw [← hQ, ← hs, ← hnTd]
  have hs1 : 1 ≤ s := by rw [hs]; exact Nat.one_le_two_pow
  have hnT : 1 ≤ nT := by rw [hnTd]; exact Nat.one_le_two_pow
  obtain ⟨K, hK⟩ : ∃ K, K = nT * (nT * s) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = A * B * nT := ⟨_, rfl⟩
  rw [← hK, ← hE]
  have l2 : l ≤ l * l := Nat.le_mul_of_pos_right _ hl
  have l3 : l * l ≤ l * (l * l) := Nat.le_mul_of_pos_left _ hl
  have l4 : l * (l * l) ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ hl
  have hK1 : 1 ≤ K := by rw [hK]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hE1 : 1 ≤ E := by rw [hE]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hQK : Q ≤ Q * (E + K) := Nat.le_mul_of_pos_right _ (by omega)
  have hlK : l * K ≤ Q * (E + K) := Nat.mul_le_mul (by omega) (by omega)
  have hlE : l * E ≤ Q * (E + K) := Nat.mul_le_mul (by omega) (by omega)
  have hKl : K ≤ l * K := Nat.le_mul_of_pos_left _ hl
  -- pairs
  have q1 : sr2lkreCntT g.NF + sr2lkreCntT g.NO + sr2lkrePairT s nb + 110 ≤ 300 * (l * s) := by
    unfold sr2lkreCntT sr2lkrePairT sr2lkreEntT sr2lkreCopyT
    have e1 : s * (20 * nb + 10 + 20 + 30) ≤ s * (80 * l) := Nat.mul_le_mul_left _ (by omega)
    have e2 : s * (80 * l) = 80 * (l * s) := by ring
    have e3 : l ≤ l * s := Nat.le_mul_of_pos_right _ hs1
    omega
  have q2 : nT * (nT * (sr2lkreCntT g.NF + sr2lkreCntT g.NO + sr2lkrePairT s nb + 110) + 38) + 8 ≤
      400 * (Q * (E + K)) := by
    have e1 : nT * (nT * (sr2lkreCntT g.NF + sr2lkreCntT g.NO + sr2lkrePairT s nb + 110)) ≤
        nT * (nT * (300 * (l * s))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ q1)
    have e2 : nT * (nT * (300 * (l * s))) = 300 * (l * K) := by rw [hK]; ring
    have e3 : nT * (nT * (sr2lkreCntT g.NF + sr2lkreCntT g.NO + sr2lkrePairT s nb + 110) + 38) =
        nT * (nT * (sr2lkreCntT g.NF + sr2lkreCntT g.NO + sr2lkrePairT s nb + 110)) + 38 * nT := by
      ring
    have e4 : nT ≤ K := by rw [hK]; exact Nat.le_mul_of_pos_right _ (by positivity)
    omega
  -- donors
  have d1 : 2 * sr2lkreBitsT Wb + sr2lkreLowT g.nK + sr2lkreLowT (g.nK + g.FF + g.FO) +
      sr2lkreLowT (g.MF + g.MO) + (nT * (sr2lkrePassT g.NF + sr2lkrePassT g.NO + 300 + 40) + 8) +
      200 ≤ 1500 * (l * nT) := by
    unfold sr2lkreBitsT sr2lkreLowT sr2lkrePassT
    have e1 : nT * (120 * g.NF + 60 + (120 * g.NO + 60) + 300 + 40) ≤ nT * (700 * l) :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : nT * (700 * l) = 700 * (l * nT) := by ring
    have e3 : l ≤ l * nT := Nat.le_mul_of_pos_right _ hnT
    omega
  have d2 : ∀ D, D ≤ 1500 * (l * nT) → A * (B * (D + 50) + 58) + 8 ≤ 1700 * (Q * (E + K)) := by
    intro D hD
    have e1 : B * (D + 50) ≤ B * (1550 * (l * nT)) :=
      Nat.mul_le_mul_left _ (by have : 1 ≤ l * nT := Nat.one_le_iff_ne_zero.mpr (by positivity); omega)
    have e2 : A * (B * (1550 * (l * nT))) = 1550 * (l * E) := by rw [hE]; ring
    have e3 : A * (B * (D + 50) + 58) ≤ A * (B * (1550 * (l * nT))) + 58 * A := by
      rw [Nat.mul_add, mul_comm A 58]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ e1) _
    have e4 : A ≤ E := by
      rw [hE]; exact (Nat.le_mul_of_pos_right _ hB).trans (Nat.le_mul_of_pos_right _ hnT)
    have e5 : E ≤ l * E := Nat.le_mul_of_pos_left _ hl
    omega
  have d3 := d2 _ d1
  have c1 : sr2lkreCopyT ((1 + nb) * K) ≤ 100 * (Q * (E + K)) := by
    unfold sr2lkreCopyT
    have e1 : (1 + nb) * K ≤ (2 * l) * K := Nat.mul_le_mul_right _ (by omega)
    have e2 : (2 * l) * K = 2 * (l * K) := by ring
    omega
  have p1 : sr2lkrePowT (2 * Wb + 3) ≤ 120 * Q := by unfold sr2lkrePowT; omega
  have hQ1 : 1 ≤ Q := by omega
  linarith

theorem sr2lvkpef_Lm (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    sr2lvkpgiLm L W ≤ sr2lvkpefCc L W := by
  unfold sr2lvkpgiLm sr2lvkpefCc
  have hB : 1 ≤ sr2lvkdB L W := by
    unfold sr2lvkdB sr2lvkdK; omega
  have h2 : ∑ g ∈ range L.nb, sr2lvkprpX L W 0 g ≤ ∑ x ∈ range 4, ∑ g ∈ range L.nb,
      sr2lvkprpX L W x g :=
    single_le_sum (f := fun x => ∑ g ∈ range L.nb, sr2lvkprpX L W x g)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by norm_num))
  calc _ ≤ ∑ x ∈ range 4, ∑ g ∈ range L.nb, sr2lvkprpX L W x g + L.nb := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ hB

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The time shape.** -/
theorem sr2lvkpef_T_shape (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) {l : ℕ} (hl : 1 ≤ l) (h1 : (sr2lvkpGd L W N es).nK ≤ l)
    (h2 : (sr2lvkpruList L W).length ≤ l) (h3 : L.nb ≤ l) (h4 : (sr2lvkpGd L W N es).Bt + 1 ≤ l)
    (h5 : (sr2lvkpGd L W N es).nc + 1 ≤ l) (h6 : sr2lvkpT L W η N es ≤ l)
    (h7 : sr2lvkpgiYm L W ≤ l) (h8 : sr2lvkpgiAm L W ≤ l) (h9 : sr2lvkpgiLm L W ≤ l)
    (h10 : sr2lvkpgiKm L W η N es ≤ l) (h11 : sr2lvkpgiW L W η N es ≤ l)
    (h12 : (sr2lvkpGd L W N es).NF ≤ l) (h13 : sr2lvkpgiNO L W η N es ≤ l)
    (h14 : (sr2lvkpgiD L W η N es).p0 L.nb ≤ l) (h15 : sr2lvkpefWb S L W η N es ≤ l)
    (h16 : (sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO ≤ l)
    (h17 : Nat.log2 (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2) ≤ l) :
    sr2lvkpefT S L W η N es ≤ 10000 * (l * (l * (l * l)) *
      (sr2lvkpefSA S η N es * sr2lvkpefSB S η N es * 2 ^ (sr2lvkpGd L W N es).nK +
        2 ^ (sr2lvkpGd L W N es).nK * (2 ^ (sr2lvkpGd L W N es).nK *
          2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO)))) := by
  have hNO : (sr2lvkpefG0 L W η N es).NO = sr2lvkpgiNO L W η N es :=
    (congrArg Sr2lvgPar.NO (sr2lvkpgi_par L W η N es (fun _ => 0))).symm
  have hA1 : 1 ≤ sr2lvkpefSA S η N es := Nat.one_le_two_pow
  have hB1 : 1 ≤ sr2lvkpefSB S η N es := Nat.one_le_two_pow
  have hnT : 1 ≤ 2 ^ (sr2lvkpGd L W N es).nK := Nat.one_le_two_pow
  have hg := sr2lvkpef_gpT_le hl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hnT
  have ha := sr2lvkpef_ATs_le (sr2lvkpefG0 L W η N es) L.nb (sr2lvkpefWb S L W η N es)
    (sr2lvkpefSA S η N es) (sr2lvkpefSB S η N es) l hl hA1 hB1 h3 h15 h1 h12 (hNO ▸ h13) h16
  have eK : (sr2lvkpefG0 L W η N es).nK = (sr2lvkpGd L W N es).nK := rfl
  rw [eK] at ha
  have egi : sr2lvkpgiT L W η N es = sr2lvkpgpT (sr2lvkpGd L W N es).nK (sr2lvkpruList L W).length
      L.nb (sr2lvkpGd L W N es).Bt (sr2lvkpGd L W N es).nc (sr2lvkpT L W η N es) (sr2lvkpgiYm L W)
      (sr2lvkpgiAm L W) (sr2lvkpgiLm L W) (sr2lvkpgiKm L W η N es) (sr2lvkpgiW L W η N es)
      (sr2lvkpGd L W N es).NF (sr2lvkpgiNO L W η N es) (2 ^ (sr2lvkpGd L W N es).nK)
      ((sr2lvkpGd L W N es).Bt + 1) ((sr2lvkpgiD L W η N es).p0 L.nb) := rfl
  unfold sr2lvkpefT
  rw [egi]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = l * (l * (l * l)) := ⟨_, rfl⟩
  obtain ⟨nT, hnTd⟩ : ∃ x, x = 2 ^ (sr2lvkpGd L W N es).nK := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ x, x = 2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO) :=
    ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ x, x = sr2lvkpefSA S η N es * sr2lvkpefSB S η N es * nT := ⟨_, rfl⟩
  rw [← hQ, ← hnTd] at hg
  rw [← hQ, ← hnTd, ← hs] at ha ⊢
  rw [← hnTd] at hnT
  rw [← hE] at ha ⊢
  have hs1 : 1 ≤ s := by rw [hs]; exact Nat.one_le_two_pow
  have hP : nT * nT ≤ nT * (nT * s) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hs1)
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hg' : Q * (nT * nT) ≤ Q * (E + nT * (nT * s)) := Nat.mul_le_mul_left _ (by omega)
  have hK1 : 1 ≤ nT * (nT * s) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hQK : Q ≤ Q * (E + nT * (nT * s)) := Nat.le_mul_of_pos_right _ (by omega)
  have hl4 : l ≤ Q := by
    rw [hQ]
    exact (Nat.le_mul_of_pos_right _ (Nat.one_le_iff_ne_zero.mpr (by positivity)))
  have hS : srLog2Steps (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2) ≤ 65 * Q := by
    unfold srLog2Steps; omega
  linarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lvkpa`. The wEdges package (`sr2lvkpa_ed_done`, ModSr2LayVisKindProjRamEdP) is the
core `sr2lvkpae_core` (ModSr2LayVisKindProjRamEdC) run under a restricted space `Sp`. What is
left is pure arithmetic (`Sr2lvkpaEdFits`):
* a polynomial need `need η` (`PolyNeedN`), output-bound constants `c0, d0`, a threshold `N0`;
* the fit: from the contract's hypotheses (with `(need ps).Ok lim (PB + np) dp`, `PB = EDG + bnd`)
  a restricted space `Sp ≤ lim.space` in which the core's hypotheses hold (depth, the edge-table
  end `sr2lkreEB ≤ PB`, `Sr2lvkpgiLim` at `{lim with space := Sp}`, the scratch extent, the word
  bound `(2Wb+3)·2^(2Wb+2) + Sp ≤ word`), and an instance-free time `T N es` bounding the core time
  `sr2lvkpaeT … φ`.
Stub `sr2lvkpa_edfit`: such data for all `η`, fitting at every `0 < η ≤ σ²/16`, with the cost
`T ≤ N^{F − d + kη η}` (polylog, `Sr2lvkpaCost`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The fit of the wEdges package** at `η`: under the contract's hypotheses, a restricted space
in which the core `sr2lvkpae_core` applies, within the time `T`. -/
def Sr2lvkpaEdFits (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (need : List ℕ → Need) (T : ℕ → List ℕ → ℕ) (c0 d0 N0 : ℕ) : Prop :=
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR OUTC EDG c d : ℕ)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2),
    c0 ≤ c → d0 ≤ d → N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC →
    (sr2lvkpFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lvkpFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    FR + 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es ≤ OUTC → OUTC < EDG →
    (need (sr2lkrwPs N numR numI numJ w)).Ok lim
      (EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkprpNp L.nb) dp →
    ∃ Sp : ℕ, Sp ≤ lim.space ∧ dp + 12 < lim.depth ∧
      sr2lkreEB inst π (sr2lvkpaeG L W η N es φ) L.nb EDG ≤
        EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
      Sr2lvkpgiLim { lim with space := Sp } L W η N es
        (EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) FR
        (EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkprpNp L.nb) ∧
      EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkprpNp L.nb +
        sr2lvkpgiLen L W η N es +
        sr2lkreCellsW (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkpaeWb L W η N es numR nP) ≤ Sp ∧
      (((2 * sr2lvkpaeWb L W η N es numR nP + 3) *
        2 ^ (2 * sr2lvkpaeWb L W η N es numR nP + 2) : ℕ) : ℤ) + (Sp : ℤ) ≤ lim.word ∧
      sr2lvkpaeT L W η N es numR numJ nP φ + 50 ≤ T N es

set_option linter.unusedVariables false in
def sr2lvkpa_edfit.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) (_ :
    ∃ (need : ℚ → List ℕ → Need) (T : ℚ → ℕ → List ℕ → ℕ) (c0 d0 N0 : ℚ → ℕ),
      (∀ η : ℚ, 0 < η → PolyNeedN (need η)) ∧
      (∀ η : ℚ, 0 < η → η ≤ sr2LSlack ^ 2 / 16 →
        Sr2lvkpaEdFits S L W η (need η) (T η) (c0 η) (d0 η) (N0 η)) ∧
      Sr2lvkpaCost S L W T) :
    Prop := True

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
# Dense visible kind RAM: polylog shapes of the edge and geometry times (`ModSr2LayVisKindDenseRamEcBP`)

Prefix `sr2lvkdecbp`. With `Λ = nb + Bt + nc + nK + log₂(A + B + (B+1)) + 2` (polylog) and
`M = A·B·nT + nT·nT·2^Sm` (the two exponent-carrying monomials):
* `sr2lvkdecbp_gp_le`: `sr2lvkdgpT G ≤ 2000 · Λg³ · nT²` (`Λg = nb + Bt + nc + 2`, no `A`, `B`);
* `sr2lvkdecbp_T_le`: `sr2lvkdecbT G A B ≤ 20000 · Λ³ · M` (`1 ≤ A`, `1 ≤ B`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The polylog size of the geometry procedure. -/
def sr2lvkdecbpLg {nb : ℕ} (G : Sr2lvkdGeo nb) : ℕ := nb + G.Bt + G.nc + 2

/-- The polylog size of the edge core. -/
def sr2lvkdecbpL {nb : ℕ} (G : Sr2lvkdGeo nb) (A B : ℕ) : ℕ :=
  sr2lvkdecbpLg G + G.nK + Nat.log2 (A + B + (B + 1))

theorem sr2lvkdecbp_nT_pos {nb : ℕ} (G : Sr2lvkdGeo nb) : 1 ≤ G.nT := Nat.one_le_two_pow

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem sr2lvkdecbp_gp_aux {l Bt nb nc nT : ℕ} (hBt : Bt + 1 ≤ l) (hnb : nb ≤ l) (hnc : nc + 1 ≤ l)
    (hnT : 1 ≤ nT) :
    sr2lvkdptT (Bt + 1) (Bt + 1) + sr2lvkdtlT nb Bt (nc + 1) nT + sr2lvkdslT nb Bt nT + 300 ≤
      2000 * (l ^ 3 * (nT * nT)) := by
  have hl1 : 1 ≤ l := by omega
  have hll : l ≤ l * l := Nat.le_mul_of_pos_right _ (by omega)
  have hlQ : l * l ≤ l * (l * l) := Nat.le_mul_of_pos_left _ (by omega)
  have hM1 : nT ≤ nT * nT := Nat.le_mul_of_pos_right _ hnT
  rw [pow_three]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = l * (l * l) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = nT * nT := ⟨_, rfl⟩
  rw [← hQ, ← hM]
  rw [← hQ] at hlQ
  rw [← hM] at hM1
  have hQM : Q ≤ Q * M := Nat.le_mul_of_pos_right _ (by omega)
  have hQnT : Q * nT ≤ Q * M := Nat.mul_le_mul_left _ hM1
  have p1 : sr2lvkdptT (Bt + 1) (Bt + 1) ≤ 65 * (Q * M) := by
    unfold sr2lvkdptT
    have : (Bt + 1) * (Bt + 1) ≤ l * l := Nat.mul_le_mul hBt hBt
    omega
  have t1 : (nc + 1) * (113 * Bt + 416) ≤ l * (529 * l) :=
    Nat.mul_le_mul hnc (show 113 * Bt + 416 ≤ 529 * l by omega)
  have t1' : l * (529 * l) = 529 * (l * l) := by ring
  have t2 : nb * ((nc + 1) * (113 * Bt + 416) + 128) ≤ l * (529 * (l * l) + 128) :=
    Nat.mul_le_mul hnb (by omega)
  have t3 : l * (529 * (l * l) + 128) = 529 * Q + 128 * l := by rw [hQ]; ring
  have t4 : sr2lvkdtT nb Bt (nc + 1) + 24 * Bt + 78 ≤ 800 * Q := by
    unfold sr2lvkdtT; omega
  have t5 : nT * (sr2lvkdtT nb Bt (nc + 1) + 24 * Bt + 78) ≤ 800 * (Q * M) := by
    calc _ ≤ nT * (800 * Q) := Nat.mul_le_mul_left _ t4
      _ = 800 * (Q * nT) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hQnT
  have p2 : sr2lvkdtlT nb Bt (nc + 1) nT ≤ 840 * (Q * M) := by
    unfold sr2lvkdtlT; omega
  have s1 : nb * (26 * Bt + 128) ≤ l * (154 * l) := Nat.mul_le_mul hnb (by omega)
  have s1' : l * (154 * l) = 154 * (l * l) := by ring
  have s2 : sr2lvkdsgT nb Bt + 40 ≤ 300 * Q := by unfold sr2lvkdsgT; omega
  have p3 : sr2lvkdslT nb Bt nT ≤ 330 * (Q * M) := by
    unfold sr2lvkdslT
    rw [← hM]
    have : M * (sr2lvkdsgT nb Bt + 40) ≤ 300 * (Q * M) := by
      calc _ ≤ M * (300 * Q) := Nat.mul_le_mul_left _ s2
        _ = 300 * (Q * M) := by ring
    omega
  omega

/-- **The geometry procedure** is `O(Λg³ nT²)`. -/
theorem sr2lvkdecbp_gp_le {nb : ℕ} (G : Sr2lvkdGeo nb) :
    sr2lvkdgpT G ≤ 2000 * (sr2lvkdecbpLg G ^ 3 * (G.nT * G.nT)) := by
  have h := sr2lvkdecbp_gp_aux (l := sr2lvkdecbpLg G) (Bt := G.Bt) (nb := nb) (nc := G.nc)
    (nT := G.nT) (by unfold sr2lvkdecbpLg; omega) (by unfold sr2lvkdecbpLg; omega)
    (by unfold sr2lvkdecbpLg; omega) (sr2lvkdecbp_nT_pos G)
  unfold sr2lvkdgpT
  exact h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem sr2lvkdecbp_T_aux {nb : ℕ} (G : Sr2lvkdGeo nb) {A B l : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hl : sr2lvkdecbpLg G + G.nK + Nat.log2 (A + B + (B + 1)) ≤ l) :
    sr2lvkdecbT G A B ≤
      10000 * (l ^ 3 * (A * B * G.nT + G.nT * (G.nT * 2 ^ sr2lvkdecbSm G))) := by
  have hgp := sr2lvkdecbp_gp_le G
  have hnT := sr2lvkdecbp_nT_pos G
  have hs : 1 ≤ 2 ^ sr2lvkdecbSm G := Nat.one_le_two_pow
  have hBt : G.Bt = G.NF + G.NO := rfl
  have hFF : G.FF ≤ G.NF := by
    unfold Sr2lvkdGeo.FF Sr2lvkdGeo.NF; exact sum_le_sum fun j _ => by unfold Sr2lvkdGeo.wF; omega
  have hFO : G.FO ≤ G.NO := by
    unfold Sr2lvkdGeo.FO Sr2lvkdGeo.NO; exact sum_le_sum fun j _ => by unfold Sr2lvkdGeo.wO; omega
  have hLg : sr2lvkdecbpLg G = nb + G.Bt + G.nc + 2 := rfl
  have hl1 : 2 ≤ l := by omega
  have hgl : sr2lvkdecbpLg G ≤ l := by omega
  have hll : l ≤ l * l := Nat.le_mul_of_pos_right _ (by omega)
  have hlQ : l * l ≤ l * (l * l) := Nat.le_mul_of_pos_left _ (by omega)
  have hgQ : sr2lvkdecbpLg G ^ 3 ≤ l ^ 3 := Nat.pow_le_pow_left hgl 3
  rw [pow_three]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = l * (l * l) := ⟨_, rfl⟩
  have hgQ' : sr2lvkdecbpLg G ^ 3 ≤ Q := by rw [hQ, ← pow_three]; exact hgQ
  have hlQ' : l * l ≤ Q := by rw [hQ]; exact hlQ
  clear hgQ hlQ
  obtain ⟨s, hsd⟩ : ∃ s, s = 2 ^ sr2lvkdecbSm G := ⟨_, rfl⟩
  obtain ⟨nT, hnTd⟩ : ∃ x, x = G.nT := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = nT * (nT * s) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = A * B * nT := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = E + K := ⟨_, rfl⟩
  rw [← hsd, ← hnTd, ← hK, ← hE, ← hM, ← hQ]
  rw [← hsd] at hs
  rw [← hnTd] at hnT hgp
  have hK1 : nT * nT ≤ K := by rw [hK]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hs)
  have hnK : nT ≤ nT * nT := Nat.le_mul_of_pos_right _ hnT
  have hAE : A ≤ E := by
    rw [hE]; exact (Nat.le_mul_of_pos_right _ hB).trans (Nat.le_mul_of_pos_right _ hnT)
  have hM1 : 1 ≤ M := by omega
  have hQM : Q ≤ Q * M := Nat.le_mul_of_pos_right _ hM1
  have hMQ : M ≤ Q * M := Nat.le_mul_of_pos_left M (by have := Nat.mul_le_mul hl1 hl1; omega)
  have hlE : l * E ≤ Q * M := Nat.mul_le_mul (hll.trans hlQ') (by omega)
  have hlK : l * K ≤ Q * M := Nat.mul_le_mul (hll.trans hlQ') (by omega)
  -- gp
  have g1 : sr2lvkdgpT G ≤ 2000 * (Q * M) := by
    refine hgp.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hgQ' (by omega)))
  -- pairs
  have q1 : sr2lkreCntT G.NF + sr2lkreCntT G.NO + sr2lkrePairT s nb + 110 ≤ 300 * (l * s) := by
    unfold sr2lkreCntT sr2lkrePairT sr2lkreEntT sr2lkreCopyT
    have e1 : s * (20 * nb + 10 + 20 + 30) ≤ s * (80 * l) := Nat.mul_le_mul_left _ (by omega)
    have e2 : s * (80 * l) = 80 * (l * s) := by ring
    have e3 : l ≤ l * s := Nat.le_mul_of_pos_right _ hs
    omega
  have q2 : sr2lvkdecbPairsT G ≤ 400 * (Q * M) := by
    unfold sr2lvkdecbPairsT
    rw [← hsd, ← hnTd]
    have e1 : nT * (nT * (sr2lkreCntT G.NF + sr2lkreCntT G.NO + sr2lkrePairT s nb + 110)) ≤
        nT * (nT * (300 * (l * s))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ q1)
    have e2 : nT * (nT * (300 * (l * s))) = 300 * (l * K) := by rw [hK]; ring
    have e3 : nT * (nT * (sr2lkreCntT G.NF + sr2lkreCntT G.NO + sr2lkrePairT s nb + 110) + 38) =
        nT * (nT * (sr2lkreCntT G.NF + sr2lkreCntT G.NO + sr2lkrePairT s nb + 110)) + 38 * nT := by
      ring
    omega
  -- donors
  have d1 : sr2lvkdecbDonT G (sr2lvkdecbWb G A B) ≤ 1000 * (l * nT) := by
    unfold sr2lvkdecbDonT sr2lvkdecbWb sr2lkreBitsT sr2lkreLowT sr2lkrePassT
    rw [← hnTd]
    have e1 : nT * (120 * G.NF + 60 + (120 * G.NO + 60) + 340) ≤ nT * (580 * l) :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : nT * (580 * l) = 580 * (l * nT) := by ring
    have e3 : l ≤ l * nT := Nat.le_mul_of_pos_right _ hnT
    omega
  have d2 : A * (B * (sr2lvkdecbDonT G (sr2lvkdecbWb G A B) + 50) + 58) + 8 ≤ 1200 * (Q * M) := by
    have e1 : B * (sr2lvkdecbDonT G (sr2lvkdecbWb G A B) + 50) ≤ B * (1050 * (l * nT)) :=
      Nat.mul_le_mul_left _ (by have : 1 ≤ l * nT := Nat.one_le_iff_ne_zero.mpr (by positivity); omega)
    have e2 : A * (B * (1050 * (l * nT))) = 1050 * (l * E) := by rw [hE]; ring
    have e3 : A * (B * (sr2lvkdecbDonT G (sr2lvkdecbWb G A B) + 50) + 58) ≤
        A * (B * (1050 * (l * nT))) + 58 * A := by
      rw [Nat.mul_add, mul_comm A 58]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ e1) _
    omega
  -- copy
  have c1 : sr2lkreCopyT ((1 + nb) * (nT * (nT * s))) ≤ 100 * (Q * M) := by
    unfold sr2lkreCopyT
    rw [← hK]
    have e1 : (1 + nb) * K ≤ (2 * l) * K := Nat.mul_le_mul_right _ (by omega)
    have e2 : (2 * l) * K = 2 * (l * K) := by ring
    omega
  have p1 : sr2lkrePowT (2 * sr2lvkdecbWb G A B + 3) ≤ 100 * Q := by
    unfold sr2lkrePowT sr2lvkdecbWb; omega
  have l1 : srLog2Steps (A + B + (B + 1)) ≤ 100 * Q := by unfold srLog2Steps; omega
  unfold sr2lvkdecbT sr2lvkdecbAT
  rw [← hsd, ← hnTd]
  omega

/-- **The core time** is `O(Λ³ (A·B·nT + nT²·2^Sm))`. -/
theorem sr2lvkdecbp_T_le {nb : ℕ} (G : Sr2lvkdGeo nb) {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    sr2lvkdecbT G A B ≤ 10000 * (sr2lvkdecbpL G A B ^ 3 *
      (A * B * G.nT + G.nT * (G.nT * 2 ^ sr2lvkdecbSm G))) :=
  sr2lvkdecbp_T_aux G hA hB le_rfl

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
# Dense visible kind RAM: the exponents of the wEdges cost (`ModSr2LayVisKindDenseRamEcCx`)

Prefix `sr2lvkdecx`. From the block invariants (`Sr2VisCoreOK.state`, `Sr2LaySpecOK.cross`, `hcap`),
mixed over the blocks (`λ ≥ 0`, `Σ λ = 1`), at `xs` in the domain:
* `sr2lvkdecx_don`: `R + (B − G) + k ≤ F − d` (the donor sweep `numR·numJ·nT`);
* `sr2lvkdecx_trip`: `2k + mix cap' ≤ F − d` (the pair sweep `nT²·2^σ`), where
  `cap'_j = min m f + [o ≠ 0] min (R − m) o` is the per-word crossing cap (`sr2lvkdecxCap`);
* nonnegativity of `R`, `B − G`, `k`, `mix cap'`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The per-word crossing cap. -/
def sr2lvkdecxCap (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (j : Fin L.nb) : ℚ :=
  min (W j).m (W j).f + (if (W j).o = 0 then 0 else min ((L.blk j).s.R - (W j).m) (W j).o)

section Mix

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {xs : List ℚ}
  (hdom : S.dom xs)
include hL hdom

theorem sr2lvkdecx_mix_nonneg {f : Fin L.nb → ℚ} (h : ∀ j, 0 ≤ f j) : 0 ≤ L.mix xs f := by
  unfold Sr2LaySpec.mix
  exact sum_nonneg fun j _ => mul_nonneg (hL.lam_nonneg xs hdom j) (h j)

theorem sr2lvkdecx_mix_le_abs (f : Fin L.nb → ℚ) : L.mix xs f ≤ ∑ j, |f j| := by
  unfold Sr2LaySpec.mix
  refine sum_le_sum fun j _ => ?_
  have h0 := hL.lam_nonneg xs hdom j
  have h1 : L.lam xs j ≤ 1 := by
    have hs := hL.lam_sum xs hdom
    have := single_le_sum (f := fun j => L.lam xs j) (fun i _ => hL.lam_nonneg xs hdom i)
      (mem_univ j)
    linarith
  have := le_abs_self (f j)
  have := abs_nonneg (f j)
  calc L.lam xs j * f j ≤ L.lam xs j * |f j| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
    _ ≤ 1 * |f j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |f j| := one_mul _

end Mix

section Exps

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {W : Fin L.nb → Sr2VisWord}
  (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {xs : List ℚ} (hdom : S.dom xs)
include hL hW hdom

theorem sr2lvkdecx_k_eq : L.k xs = L.mix xs (fun j => (W j).k) := by
  unfold Sr2LaySpec.k
  congr 1; funext j; exact (hW j).key

theorem sr2lvkdecx_R_nonneg : 0 ≤ (S.st xs).R := by
  rw [hL.st xs hdom]
  refine sr2lvkdecx_mix_nonneg hL hdom fun j => ?_
  have := (hW j).m_pos; have := (hW j).n_pos; have := sr2LSlack_pos; linarith

theorem sr2lvkdecx_BG_nonneg : 0 ≤ (S.st xs).B - (S.st xs).G := by
  rw [hL.st xs hdom]
  have h := sr2lvkdecx_mix_nonneg hL hdom (f := fun j => (L.blk j).s.B - (L.blk j).s.G) fun j => by
    have := (hW j).state.B_gt; have := (hW j).state.G_lt; have := (hW j).state.w_lt
    have := sr2LSlack_pos; linarith
  unfold Sr2LaySpec.st; unfold Sr2LaySpec.mix at h ⊢
  simp only [mul_sub, sum_sub_distrib] at h
  simpa using h

theorem sr2lvkdecx_k_nonneg : 0 ≤ L.k xs := by
  rw [sr2lvkdecx_k_eq hL hW hdom]
  refine sr2lvkdecx_mix_nonneg hL hdom fun j => ?_
  have := (hW j).state.k_pos; have := sr2LSlack_pos; linarith

theorem sr2lvkdecx_cap_nonneg (j : Fin L.nb) : 0 ≤ sr2lvkdecxCap L W j := by
  unfold sr2lvkdecxCap
  have := (hW j).m_pos; have := (hW j).f_pos; have := (hW j).n_pos; have := sr2LSlack_pos
  have h1 : 0 ≤ min (W j).m (W j).f := le_min (by linarith) (by linarith)
  split_ifs with ho
  · linarith
  · rcases (hW j).o_pos with h | h
    · exact absurd h ho
    · have : 0 ≤ min ((L.blk j).s.R - (W j).m) (W j).o := le_min (by linarith) (by linarith)
      linarith

/-- **The donor exponent**: `R + (B − G) + k ≤ F − d`. -/
theorem sr2lvkdecx_don :
    (S.st xs).R + ((S.st xs).B - (S.st xs).G) + L.k xs ≤ sr2fsF (S.st xs) - S.d xs := by
  have hd := hL.d xs hdom
  rw [sr2lvkdecx_k_eq hL hW hdom] at ⊢
  unfold sr2fsF
  rw [hL.st xs hdom]
  have h := sr2lvkdecx_mix_nonneg hL hdom
    (f := fun j => (L.blk j).s.A + (L.blk j).s.G - (W j).k - (L.blk j).d) fun j => by
      have := (hW j).state.dk; have := (hW j).state.w_lt; have := (hW j).state.A_gt
      have := (hW j).state.G_nonneg; have := sr2LSlack_pos; linarith
  unfold Sr2LaySpec.st; unfold Sr2LaySpec.mix at h hd ⊢
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at h ⊢
  linarith

/-- **The pair exponent**: `2k + mix cap' ≤ F − d`. -/
theorem sr2lvkdecx_trip
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j)) :
    2 * L.k xs + L.mix xs (sr2lvkdecxCap L W) ≤ sr2fsF (S.st xs) - S.d xs := by
  have hd := hL.d xs hdom
  rw [sr2lvkdecx_k_eq hL hW hdom] at ⊢
  unfold sr2fsF
  rw [hL.st xs hdom]
  have h := sr2lvkdecx_mix_nonneg hL hdom
    (f := fun j => (L.blk j).s.R + (L.blk j).s.A + (L.blk j).s.B - 2 * (W j).k -
      sr2lvkdecxCap L W j - (L.blk j).d) fun j => by
      have := (hW j).state.dk; have := (hW j).state.w_lt; have := (hW j).state.B_gt
      have := (hW j).state.d_pos; have := (hW j).state.G_nonneg; have := hL.cross j
      have := hcap j; have := (hW j).m_pos; have := (hW j).n_pos; have := sr2LSlack_pos
      unfold sr2lvkdecxCap; linarith
  unfold Sr2LaySpec.st; unfold Sr2LaySpec.mix at h hd ⊢
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at h ⊢
  have e : ∑ j, L.lam xs j * (2 * (W j).k) = 2 * ∑ j, L.lam xs j * (W j).k := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  linarith

end Exps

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
# Dense visible kind RAM: the wEdges consumer (`ModSr2LayVisKindDenseRamEcC`)

Prefix `sr2lvkdecc`. The dense `wEdges` consumer for an arbitrary program `Q` holding the code
block `sr2lvkdeccCode nb m b iDiv iLog` (32 procedures, entry `b`) and `srDivNat`, `srLog2` at
`iDiv`, `iLog`:
* the body calls the core `sr2lvkdec_meets` with `PB = EDG + bnd` (the param block), under the
  space restricted to `PB + X` (`sr2lvkdfw_restrict`; X = param tail, geometry, adapter scratch),
  so that all the word bounds come from the cells of the need;
* need `sr2lvkdeccNeed L W η` (`PolyNeedN`), time `sr2lvkdeccT S L W η` (φ-free, via
  `Sr2lcPre.size` and the crossing cap), output bound `c ≥ sr2lvkdecbC0 L`, `d ≥ sr2lvkdecbD0 L W`.
* `sr2lvkdecc_meets`: the core post (geometry form); `sr2lvkdecc_field`: the `Sr2lvkdamEdC`
  field (family form; the `N0 ≤ N` binder is ignored).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The consumer body: args `sr2lcArgs ++ [FR, OUTC, EDG] ++ es ++ [PB]`. -/
def sr2lvkdeccBody (m iCore : ℕ) : Stmt :=
  .call iCore [v (17 + m), v 14, v 15, v 16, v 12, v 9, v 1, v 3, v 11] 0

/-- The code block (entry `b`). -/
def sr2lvkdeccCode (nb m b iDiv iLog : ℕ) : List Stmt :=
  [sr2lvkdeccBody m (b + 1), sr2lvkdecBody nb (b + 2) iLog (b + 13)] ++
    sr2lvkdwfGLib nb (b + 2) iDiv ++ sr2lvkdecELib (b + 13)

theorem sr2lvkdecc_code_len (nb m b iDiv iLog : ℕ) :
    (sr2lvkdeccCode nb m b iDiv iLog).length = 32 := by
  simp [sr2lvkdeccCode, sr2lvkdwfGLib, sr2lvkdecELib]

/-- The need. -/
noncomputable def sr2lvkdeccNeed (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (ps : List ℕ) : Need :=
  ⟨0, polyBound (sr2lvkdecbS L W η) (sr2lvkdwbK L W) ps, 13⟩

theorem sr2lvkdecc_need_poly (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    PolyNeedN (sr2lvkdeccNeed L W η) := by
  refine ⟨sr2lvkdecbS L W η, sr2lvkdwbK L W, fun ps => ⟨Nat.zero_le _, le_rfl, ?_⟩⟩
  show 13 ≤ polyBound _ _ ps
  have h1 : 1 ≤ (ps.map (· + 1)).prod ^ sr2lvkdwbK L W := by
    have := Light.one_le_polyBound 0 (sr2lvkdwbK L W) ps; simpa [polyBound] using this
  have h2 : 13 ≤ 2 ^ sr2lvkdecbS L W η := by
    have : 21000 ≤ sr2lvkdecbS L W η := by unfold sr2lvkdecbS sr2lvkdwbS; omega
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 4 ≤ _ by omega))
  unfold polyBound
  nlinarith

/-- The time (depends only on `(N, es)`). -/
noncomputable def sr2lvkdeccT (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lvkdecbT (sr2lvkdGeoOf L W N es) (srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η))
    (srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η)) + 100

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
/-- **The dense wEdges consumer meets** its contract (geometry form of the post). -/
theorem sr2lvkdecc_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 < η) {m : ℕ} (har : Sr2Arity S m)
    {Q : Program} {b iDiv iLog c d : ℕ}
    (hQ : ∀ i < 32, Q[b + i]? = (sr2lvkdeccCode L.nb m b iDiv iLog)[i]?)
    (hdv : Q[iDiv]? = some srDivNatBody) (hlg : Q[iLog]? = some srLog2Body)
    (hc : sr2lvkdecbC0 L ≤ c) (hd : sr2lvkdecbD0 L W ≤ d)
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR OUTC EDG : ℕ)
    (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2)
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC)
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hFR : FR + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt ≤ OUTC)
    (hOE : OUTC < EDG)
    (hseg : Seg μ (EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (sr2lvkdqPar L W η N es))
    (hneed : (sr2lvkdeccNeed L W η (sr2lkrwPs N numR numI numJ w)).Ok lim
      (EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkdqNp L.nb) dp) :
    Meets lim Q b dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)])
      μ (sr2lvkdeccT S L W η N es)
      (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
        CLS ≤ END ∧ END ≤ EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
        Sr2lcEdgesLoc μ' EDG CLS L.nb END inst π
          (sr2lvgFrame ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) (sr2lvkdEnt L W η N es)
            (sr2lvkdT L W η N es) (numR := numR) π)
          (sr2lkreaEt ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))
            (fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)) π)
          (sr2lkreaCl ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))
            (fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂))
            numR numJ) ∧
        ∀ a < EDG, a ≠ OUTC → μ' a = μ a) := by
  have hm : es.length = m := by simpa using har _ hpre.dom
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  set bnd := sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) with hbnd
  set PB := EDG + bnd with hPB
  obtain ⟨hpa, -, -, hP0, hP1, -⟩ := hpre.pool
  have hPO := hpre.pool_below
  obtain ⟨hsR, -, hsJ, -, -⟩ := hpre.size
  have hT := sr2lvkdecb_T_le (sr2lvkdGeoOf L W N es) (sr2lveWordN φ) hsR hsJ
    (show nP ≤ _ + 1 by omega)
  -- the restricted space
  set X := sr2lvkdtLen L.nb + sr2lvkdgpLen (sr2lvkdGeoOf L W N es) +
    sr2lvkdecbCW (sr2lvkdGeoOf L W N es) (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) with hX
  have hcells := sr2lvkdecb_cells hL W hη.le hdom (numR := numR) (numI := numI) (numJ := numJ)
    (w := w) (nP := nP) hP0 hP1
  have hok := hneed.cells
  have hsw := hneed.space
  have hdep := hneed.depth
  simp only [sr2lvkdeccNeed] at hok hdep
  unfold sr2lvkdecbX at hcells
  have hok2 : PB + sr2lvkdqNp L.nb +
      polyBound (sr2lvkdecbS L W η) (sr2lvkdwbK L W) [N, numR, numI, numJ, 2 ^ w] ≤ lim.space := hok
  clear hok
  have hSp : PB + X ≤ lim.space := by omega
  have hXGF : PB + X + sr2lvkdwbXG (sr2lvkdGeoOf L W N es) +
      sr2lvkdwbXF (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) ≤ lim.space := by omega
  have hXG : ((PB + X + sr2lvkdwbXG (sr2lvkdGeoOf L W N es) +
      sr2lvkdwbXF (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hXGF) hsw
  have hEB := sr2lvkdecb_EB_le hL W hdom inst π (sr2lveWordN φ) EDG hc hd
  rw [← hbnd, ← hPB] at hEB
  have hCW := sr2lvkdecb_cellsW_le (sr2lvkdGeoOf L W N es) (sr2lveWordN φ) (nb := L.nb)
    (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP)
  have hLs : csr.L_OFF + numR * numJ < OUTC :=
    hpre.room.below _ (by unfold sr2stIn; right; right; right; right; left; omega)
  -- run under the restricted limits
  have hrun : Meets { lim with space := PB + X } Q b dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)])
      μ (sr2lvkdecT (sr2lvkdGeoOf L W N es) (sr2lveWordN φ) numR numJ nP + 100)
      (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
        CLS ≤ END ∧
        END ≤ sr2lkreEB inst π ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) L.nb EDG ∧
        Sr2lcEdgesLoc μ' EDG CLS L.nb END inst π
          (sr2lvgFrame ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) (sr2lvkdEnt L W η N es)
            (sr2lvkdT L W η N es) (numR := numR) π)
          (sr2lkreaEt ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))
            (fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)) π)
          (sr2lkreaCl ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))
            (fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂))
            numR numJ) ∧
        ∀ a < EDG, a ≠ OUTC → μ' a = μ a) := by
    have gQ : ∀ i (hi : i < 32), Q[b + i]? = some ((sr2lvkdeccCode L.nb m b iDiv iLog)[i]'(by
        rw [sr2lvkdecc_code_len]; exact hi)) :=
      fun i hi => by rw [hQ i hi, List.getElem?_eq_getElem]
    have q0 : Q[b]? = some (sr2lvkdeccBody m (b + 1)) := gQ 0 (by norm_num)
    have q1 : Q[b + 1]? = some (sr2lvkdecBody L.nb (b + 2) iLog (b + 13)) := gQ 1 (by norm_num)
    have hcd : sr2lvkdeccCode L.nb m b iDiv iLog =
        [sr2lvkdeccBody m (b + 1), sr2lvkdecBody L.nb (b + 2) iLog (b + 13)] ++
          (sr2lvkdwfGLib L.nb (b + 2) iDiv ++ sr2lvkdecELib (b + 13)) := by
      simp [sr2lvkdeccCode, List.append_assoc]
    have qG : ∀ i < 11, Q[b + 2 + i]? = (sr2lvkdwfGLib L.nb (b + 2) iDiv)[i]? := fun i hi => by
      rw [show b + 2 + i = b + (2 + i) by omega, hQ _ (by omega), hcd,
        List.getElem?_append_right (by simp), List.getElem?_append_left (by simp [sr2lvkdwfGLib]; omega)]
      congr 1; simp
    have qE : ∀ i < 19, Q[b + 13 + i]? = (sr2lvkdecELib (b + 13))[i]? := fun i hi => by
      rw [show b + 13 + i = b + (13 + i) by omega, hQ _ (by omega), hcd,
        List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp [sr2lvkdwfGLib]; omega)]
      congr 1; simp [sr2lvkdwfGLib]; omega
    have hcore := sr2lvkdec_meets hL W hη hdom (lim := { lim with space := PB + X }) (d := dp + 1)
      (iDiv := iDiv) q1 qG qE hdv hlg (by simp only; omega) (μ := μ) (PB := PB)
      (FR := FR) (OUTC := OUTC) (EDG := EDG) (POOL := POOL) (LOFF := csr.L_OFF)
      (numR := numR) (numJ := numJ) (nP := nP) inst φ π
      hseg hdig hFR
      (fun μ'' h'' => sr2lkrea_in csr hpre.room hpa hPO (fun a ha => h'' a (by omega)))
      hOE hP0 hP1 hEB (by simp only; omega) (by simp only; omega) (by simp only; omega)
      (by
        simp only
        have := hXG; unfold sr2lvkdwbXG at this; push_cast at this ⊢
        have : (0 : ℤ) ≤ ((sr2lvkdwbXF (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) : ℕ) : ℤ) := Nat.cast_nonneg _
        push_cast at this; linarith)
      (by
        simp only
        have := hXG; unfold sr2lvkdwbXF at this; push_cast at this ⊢
        have : (0 : ℤ) ≤ ((sr2lvkdwbXG (sr2lvkdGeoOf L W N es) : ℕ) : ℤ) := Nat.cast_nonneg _
        push_cast at this; linarith)
    refine Meets.of_body q0 ?_
    set vals := sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
      es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)] with hvals
    have h14 := sr2lkrw_args_len csr N nP POOL SLOTS
    have hF : vals[14]?.getD 0 = (FR : ℤ) := by
      rw [hvals, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
      simp
    have hO : vals[15]?.getD 0 = (OUTC : ℤ) := by
      rw [hvals, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
      simp
    have hE : vals[16]?.getD 0 = (EDG : ℤ) := by
      rw [hvals, List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
      simp
    have hP : vals[17 + m]?.getD 0 = (PB : ℤ) := by
      rw [hvals, List.getElem?_append_right (by simp [h14, hm]; omega)]
      simp [h14, hm, show 17 + m - (14 + (m + 1 + 1 + 1)) = 0 by omega]
    have hR : vals[1]?.getD 0 = (numR : ℤ) := by
      rw [hvals, List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
      simp [sr2lcArgs, sr2stCsrArgs]
    have hJ : vals[3]?.getD 0 = (numJ : ℤ) := by
      rw [hvals, List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
      simp [sr2lcArgs, sr2stCsrArgs]
    have hLO : vals[9]?.getD 0 = (csr.L_OFF : ℤ) := by
      rw [hvals, List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
      simp [sr2lcArgs, sr2stCsrArgs]
    have hN : vals[11]?.getD 0 = (nP : ℤ) := by
      rw [hvals, List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
      simp [sr2lcArgs, sr2stCsrArgs]
    have hPl : vals[12]?.getD 0 = (POOL : ℤ) := by
      rw [hvals, List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
      simp [sr2lcArgs, sr2stCsrArgs]
    unfold sr2lvkdeccBody
    have hdl : ({ lim with space := PB + X } : Limits).depth = lim.depth := rfl
    have hF' : frame vals 14 = (FR : ℤ) := by simp only [frame, List.getD_eq_getElem?_getD]; exact hF
    have hO' : frame vals 15 = (OUTC : ℤ) := by simp only [frame, List.getD_eq_getElem?_getD]; exact hO
    have hE' : frame vals 16 = (EDG : ℤ) := by simp only [frame, List.getD_eq_getElem?_getD]; exact hE
    have hP' : frame vals (17 + m) = (PB : ℤ) := by simp only [frame, List.getD_eq_getElem?_getD]; exact hP
    have hR' : frame vals 1 = (numR : ℤ) := by simp only [frame, List.getD_eq_getElem?_getD]; exact hR
    have hJ' : frame vals 3 = (numJ : ℤ) := by simp only [frame, List.getD_eq_getElem?_getD]; exact hJ
    have hLO' : frame vals 9 = (csr.L_OFF : ℤ) := by simp only [frame, List.getD_eq_getElem?_getD]; exact hLO
    have hN' : frame vals 11 = (nP : ℤ) := by simp only [frame, List.getD_eq_getElem?_getD]; exact hN
    have hPl' : frame vals 12 = (POOL : ℤ) := by simp only [frame, List.getD_eq_getElem?_getD]; exact hPl
    light_call hcore using hP, hF, hO, hE, hPl, hLO, hR, hJ, hN, hP', hF', hO', hE', hPl', hLO', hR', hJ', hN' with r μ' hpost
    exact hpost
  have hres := sr2lvkdfw_restrict hSp hrun
  have hres' := hres.mono_time (show sr2lvkdecT (sr2lvkdGeoOf L W N es) (sr2lveWordN φ) numR numJ nP + 100 ≤
      sr2lvkdeccT S L W η N es by unfold sr2lvkdeccT sr2lvkdXs; omega)
  obtain ⟨body, hb, σ', c', he, hc', ⟨CLS, END, h1, h2, h3, h4, h5, h6, h7⟩, -⟩ := hres'
  exact ⟨body, hb, σ', c', he, hc', CLS, END, h1, h2, h3, h4, h5.trans hEB, h6, h7⟩

theorem sr2lvkdecc_cls {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ}
    {N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2) :
    ((sr2lvkdFamAt S L W η N es inst π rd).tups φ sr2lcξ0).map (fun c => (c.pop, c.sig)) =
      sr2lkreaCl ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))
        (fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂))
        numR numJ := by
  simp only [sr2lvkdFamAt, sr2lkreaCl]
  split_ifs with h
  · exact sr2lkrea_cls inst π _ rd _ _ _ _ _
  · rfl

/-- **The `wEdges` field** of the dense kind (`Sr2lvkdamEdC`), for any `N0`. -/
theorem sr2lvkdecc_field {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 < η) {m : ℕ} (har : Sr2Arity S m)
    {Q : Program} {b iDiv iLog c d : ℕ}
    (hQ : ∀ i < 32, Q[b + i]? = (sr2lvkdeccCode L.nb m b iDiv iLog)[i]?)
    (hdv : Q[iDiv]? = some srDivNatBody) (hlg : Q[iLog]? = some srLog2Body)
    (hc : sr2lvkdecbC0 L ≤ c) (hd : sr2lvkdecbD0 L W ≤ d) (N0 : ℕ) :
    Sr2lvkdamEdC S L W η Q b c d (sr2lvkdeccNeed L W η) (sr2lvkdeccT S L W η) N0 := by
  intro lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG φ _hN0 hpre _hpe hdig
    hFR hOE hseg hneed
  have h := sr2lvkdecc_meets hL W hη har hQ hdv hlg hc hd lim dp N es numR numI numJ w nP inst μ
    csr π POOL SLOTS FR OUTC EDG φ hpre hdig hFR hOE hseg hneed
  obtain ⟨body, hb, σ', c', he, hc', ⟨CLS, END, h1, h2, h3, h4, h5, h6, h7⟩⟩ := h
  refine ⟨body, hb, σ', c', he, hc', CLS, END, h1, h2, h3, h4, h5, ?_, h7⟩
  have hpv : (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pv π = π := by
    funext j; rfl
  have hcl := sr2lvkdecc_cls (S := S) (η := η) inst π (Sr2lcRd.ofCsr csr) φ
  change Sr2lcEdgesLoc _ EDG CLS L.nb END inst
    ((sr2lvkdFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
    (sr2lvgFrame ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) (sr2lvkdEnt L W η N es)
      (sr2lvkdT L W η N es) (numR := numR) π)
    (sr2lkreaEt ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))
      (fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)) π)
    (((sr2lvkdFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map
      fun c => (c.pop, c.sig))
  rw [hcl]
  exact h6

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
# Dense visible kind RAM: the cost of the wEdges consumer (`ModSr2LayVisKindDenseRamEcCost`)

Prefix `sr2lvkdecs`. `sr2lvkdecs_cost`: `sr2lvkdeccT ≤ C (log N + 1)^3 N^{F − d + kη η}`.
From `sr2lvkdecbp_T_le` (`T ≤ 10⁴ Λ³ (A·B·nT + nT²·2^Sm) + 100`):
* `A ≤ N^{R+η}`, `B ≤ N^{B−G+η}` (`srExpSizeExact_le_rpow`), `nT ≤ N^k` (`sr2lvkdecs_nT`),
  `2^Sm ≤ N^{mix cap'}` (`sr2lvkdecs_sm`, the crossing cap);
* the exponents `sr2lvkdecx_don`, `sr2lvkdecx_trip` (ModSr2LayVisKindDenseRamEcCx), `2η ≤ kη η`;
* `Λ ≤ cΛ (log₂ N + 1)` (`sr2lvkdecs_lam`; the sizes `A, B ≤ N^{c₀}`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `2^j ≤ N^x` for `j ≤ x log₂ N`. -/
theorem sr2lvkdecs_two_pow {N j : ℕ} {x : ℝ} (hN : 1 ≤ N) (hx : 0 ≤ x)
    (hj : (j : ℝ) ≤ x * Nat.log2 N) : (2 : ℝ) ^ j ≤ (N : ℝ) ^ x := by
  have h2 : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.log2_self_le (by omega)
  calc (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
    _ ≤ (2 : ℝ) ^ ((Nat.log2 N : ℝ) * x) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [mul_comm]; exact hj)
    _ = ((2 : ℝ) ^ (Nat.log2 N : ℝ)) ^ x := Real.rpow_mul (by norm_num) _ _
    _ = (((2 ^ Nat.log2 N : ℕ) : ℝ)) ^ x := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ (N : ℝ) ^ x := Real.rpow_le_rpow (by positivity) h2 hx

section Geo

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {W : Fin L.nb → Sr2VisWord}
  (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {N : ℕ} {es : List ℕ}
  (hN : 1 ≤ N) (hdom : S.dom (sr2lvkdXs N es))
include hL hW hN hdom

/-- **`nT ≤ N^k`.** -/
theorem sr2lvkdecs_nT :
    ((sr2lvkdGeoOf L W N es).nT : ℝ) ≤ (N : ℝ) ^ ((L.k (sr2lvkdXs N es) : ℚ) : ℝ) := by
  have hk := sr2lvkdecx_k_nonneg hL hW hdom
  have hn : (0 : ℚ) ≤ Nat.log2 N := Nat.cast_nonneg _
  have h1 : ((sr2lvkdGeoOf L W N es).nK : ℚ) ≤ L.k (sr2lvkdXs N es) * Nat.log2 N :=
    Nat.floor_le (mul_nonneg hk hn)
  have h1' : ((sr2lvkdGeoOf L W N es).nK : ℝ) ≤ ((L.k (sr2lvkdXs N es) : ℚ) : ℝ) * Nat.log2 N := by
    exact_mod_cast h1
  have := sr2lvkdecs_two_pow hN (by exact_mod_cast hk) h1'
  have e : ((sr2lvkdGeoOf L W N es).nT : ℝ) = (2 : ℝ) ^ (sr2lvkdGeoOf L W N es).nK := by
    show (((2 : ℕ) ^ (sr2lvkdGeoOf L W N es).nK : ℕ) : ℝ) = _; push_cast; rfl
  rw [e]; exact this

omit hL hW hN hdom in
/-- `⌊λ a n⌋ ≤ λ a n`. -/
theorem sr2lvkdecs_fl {lam a : ℚ} (n : ℕ) (h0 : 0 ≤ lam) (ha : 0 ≤ a) :
    ((⌊lam * a * (n : ℚ)⌋₊ : ℕ) : ℚ) ≤ lam * a * n :=
  Nat.floor_le (mul_nonneg (mul_nonneg h0 ha) (Nat.cast_nonneg _))

omit hN in
/-- **The crossing cap in bits**: `Sm ≤ mix cap' · log₂ N`. -/
theorem sr2lvkdecs_sm_q :
    (sr2lvkdecbSm (sr2lvkdGeoOf L W N es) : ℚ) ≤
      L.mix (sr2lvkdXs N es) (sr2lvkdecxCap L W) * Nat.log2 N := by
  unfold sr2lvkdecbSm Sr2LaySpec.mix
  rw [sum_mul]
  push_cast
  refine sum_le_sum fun j _ => ?_
  have hl := hL.lam_nonneg _ hdom j
  have hm := (hW j).m_pos; have hf := (hW j).f_pos; have hr := (hW j).n_pos
  have hσ := sr2LSlack_pos
  have hn : (0 : ℚ) ≤ Nat.log2 N := Nat.cast_nonneg _
  simp only [sr2lvkdGeoOf]
  set lam := L.lam (sr2lvkdXs N es) j
  have a1 := sr2lvkdecs_fl (Nat.log2 N) hl (show 0 ≤ (W j).m by linarith)
  have a2 := sr2lvkdecs_fl (Nat.log2 N) hl (show 0 ≤ (W j).f by linarith)
  have b1 : (min ((⌊lam * (W j).m * (Nat.log2 N : ℚ)⌋₊ : ℕ) : ℚ)
      ((⌊lam * (W j).f * (Nat.log2 N : ℚ)⌋₊ : ℕ) : ℚ)) ≤ lam * min (W j).m (W j).f * Nat.log2 N := by
    rcases min_choice (W j).m (W j).f with h | h <;> rw [h]
    · exact (min_le_left _ _).trans a1
    · exact (min_le_right _ _).trans a2
  have b2 : (min ((⌊lam * ((L.blk j).s.R - (W j).m) * (Nat.log2 N : ℚ)⌋₊ : ℕ) : ℚ)
      ((⌊lam * (W j).o * (Nat.log2 N : ℚ)⌋₊ : ℕ) : ℚ)) ≤
      lam * (if (W j).o = 0 then 0 else min ((L.blk j).s.R - (W j).m) (W j).o) * Nat.log2 N := by
    split_ifs with ho
    · rw [ho]; simp
    · have ho' : 0 ≤ (W j).o := by
        rcases (hW j).o_pos with h | h
        · exact absurd h ho
        · linarith
      have a3 := sr2lvkdecs_fl (Nat.log2 N) hl (show 0 ≤ (L.blk j).s.R - (W j).m by linarith)
      have a4 := sr2lvkdecs_fl (Nat.log2 N) hl ho'
      rcases min_choice ((L.blk j).s.R - (W j).m) (W j).o with h | h <;> rw [h]
      · exact (min_le_left _ _).trans a3
      · exact (min_le_right _ _).trans a4
  unfold sr2lvkdecxCap
  have e : lam * (min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o)) * (Nat.log2 N : ℚ) =
      lam * min (W j).m (W j).f * Nat.log2 N + lam * (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) * Nat.log2 N := by ring
  rw [e]
  exact add_le_add b1 b2

/-- **`2^Sm ≤ N^{mix cap'}`.** -/
theorem sr2lvkdecs_sm :
    ((2 ^ sr2lvkdecbSm (sr2lvkdGeoOf L W N es) : ℕ) : ℝ) ≤
      (N : ℝ) ^ ((L.mix (sr2lvkdXs N es) (sr2lvkdecxCap L W) : ℚ) : ℝ) := by
  have h := sr2lvkdecs_sm_q hL hW hdom
  have h0 := sr2lvkdecx_mix_nonneg hL hdom (f := sr2lvkdecxCap L W)
    (sr2lvkdecx_cap_nonneg hL hW hdom)
  push_cast
  exact sr2lvkdecs_two_pow hN (by exact_mod_cast h0) (by exact_mod_cast h)

end Geo

/-! ## Sizes and the polylog factor -/

/-- The size constant `c₀` (every rate `R + η`, `B − G + η` is at most `c₀` for `η ≤ 1`). -/
noncomputable def sr2lvkdecsC0 (L : Sr2LaySpec) : ℕ :=
  ⌈∑ j, (|(L.blk j).s.R| + |(L.blk j).s.B| + |(L.blk j).s.G|)⌉₊ + 1

/-- The polylog constant. -/
noncomputable def sr2lvkdecsCL (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  L.nb + sr2lvkdszB L W + sr2lvkdszK L + sr2lvkdecsC0 L + 6

theorem sr2lvkdecs_size_le {N : ℕ} (hN : 1 ≤ N) {r : ℚ} {c : ℕ} (h0 : 0 ≤ r) (hc : r ≤ c) :
    srExpSizeExact N r ≤ N ^ c := by
  have h := srExpSizeExact_le_rpow hN h0
  have h2 : (N : ℝ) ^ (r : ℝ) ≤ (N : ℝ) ^ (c : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by exact_mod_cast hc)
  rw [Real.rpow_natCast] at h2
  exact_mod_cast h.trans h2

section Rates

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {W : Fin L.nb → Sr2VisWord}
  (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {xs : List ℚ} (hdom : S.dom xs)
  {η : ℚ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
include hL hW hdom hη0 hη1

theorem sr2lvkdecs_rates :
    0 ≤ (S.st xs).R + η ∧ (S.st xs).R + η ≤ sr2lvkdecsC0 L ∧
    0 ≤ (S.st xs).B - (S.st xs).G + η ∧ (S.st xs).B - (S.st xs).G + η ≤ sr2lvkdecsC0 L := by
  have hR0 := sr2lvkdecx_R_nonneg hL hW hdom
  have hBG0 := sr2lvkdecx_BG_nonneg hL hW hdom
  have hR : (S.st xs).R ≤ ∑ j, |(L.blk j).s.R| := by
    rw [hL.st xs hdom]; exact sr2lvkdecx_mix_le_abs hL hdom _
  have hBG : (S.st xs).B - (S.st xs).G ≤ ∑ j, |(L.blk j).s.B - (L.blk j).s.G| := by
    rw [hL.st xs hdom]
    have h := sr2lvkdecx_mix_le_abs hL hdom (fun j => (L.blk j).s.B - (L.blk j).s.G)
    unfold Sr2LaySpec.st; unfold Sr2LaySpec.mix at h ⊢
    simp only [mul_sub, sum_sub_distrib] at h
    simpa using h
  have h1 : ∑ j, |(L.blk j).s.R| ≤ ∑ j, (|(L.blk j).s.R| + |(L.blk j).s.B| + |(L.blk j).s.G|) :=
    sum_le_sum fun j _ => by
      have := abs_nonneg (L.blk j).s.B; have := abs_nonneg (L.blk j).s.G; linarith
  have h2 : ∑ j, |(L.blk j).s.B - (L.blk j).s.G| ≤
      ∑ j, (|(L.blk j).s.R| + |(L.blk j).s.B| + |(L.blk j).s.G|) :=
    sum_le_sum fun j _ => by
      have := abs_sub ((L.blk j).s.B) ((L.blk j).s.G); have := abs_nonneg (L.blk j).s.R; linarith
  have h3 := Nat.le_ceil (∑ j, (|(L.blk j).s.R| + |(L.blk j).s.B| + |(L.blk j).s.G|))
  have e : ((sr2lvkdecsC0 L : ℕ) : ℚ) =
      (⌈∑ j, (|(L.blk j).s.R| + |(L.blk j).s.B| + |(L.blk j).s.G|)⌉₊ : ℚ) + 1 := by
    unfold sr2lvkdecsC0; push_cast; ring
  rw [e]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Rates

/-- `log₂ N + 1 ≤ 4 (log N + 1)`. -/
theorem sr2lvkdecs_log2 {N : ℕ} (hN : 1 ≤ N) :
    ((Nat.log2 N : ℕ) : ℝ) + 1 ≤ 4 * (Real.log (N : ℝ) + 1) := by
  have h := sr2so_log2_le hN
  have h1 : ((Nat.log2 N : ℕ) : ℝ) ≤ ((max 1 (Nat.log2 N) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  have h2 : (1 : ℝ) ≤ ((max 1 (Nat.log2 N) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  linarith

set_option maxHeartbeats 4000000 in
/-- **The polylog factor** `Λ ≤ cΛ (log₂ N + 1)`. -/
theorem sr2lvkdecs_lam {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {N : ℕ} {es : List ℕ} (hN : 1 ≤ N) (hdom : S.dom (sr2lvkdXs N es)) {η : ℚ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) :
    sr2lvkdecbpL (sr2lvkdGeoOf L W N es)
        (srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η))
        (srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η)) ≤
      sr2lvkdecsCL L W * (Nat.log2 N + 1) := by
  obtain ⟨r1, r2, r3, r4⟩ := sr2lvkdecs_rates hL hW hdom hη0 hη1
  have hA := sr2lvkdecs_size_le hN r1 r2
  have hB := sr2lvkdecs_size_le hN r3 r4
  obtain ⟨A, hAd⟩ : ∃ x, x = srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η) := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ x, x = srExpSizeExact N ((S.st (sr2lvkdXs N es)).B -
    (S.st (sr2lvkdXs N es)).G + η) := ⟨_, rfl⟩
  rw [← hAd, ← hBd]
  rw [← hAd] at hA; rw [← hBd] at hB
  obtain ⟨n, hn⟩ : ∃ x, x = Nat.log2 N := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ x, x = sr2lvkdecsC0 L := ⟨_, rfl⟩
  rw [← hc0] at hA hB
  have hN2 : N < 2 ^ (n + 1) := hn ▸ Nat.lt_log2_self
  have hP : N ^ c0 ≤ 2 ^ ((n + 1) * c0) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hN2.le _
  have hP1 : 1 ≤ 2 ^ ((n + 1) * c0) := Nat.one_le_two_pow
  have hsum : A + B + (B + 1) < 2 ^ ((n + 1) * c0 + 3) := by
    rw [pow_add]; omega
  have hlg : Nat.log2 (A + B + (B + 1)) < (n + 1) * c0 + 3 := (Nat.log2_lt (by omega)).2 hsum
  have hBt := sr2lvkdsz_Bt hL W hdom
  have hK := sr2lvkdsz_nK hL W hdom
  have hnc := sr2lvkdsz_nc L W N es
  rw [← hn] at hBt hK hnc
  rw [← hn]
  have e : sr2lvkdecsCL L W * (n + 1) = L.nb * (n + 1) + sr2lvkdszB L W * (n + 1) +
      sr2lvkdszK L * (n + 1) + c0 * (n + 1) + 6 * (n + 1) := by
    unfold sr2lvkdecsCL; rw [← hc0]; ring
  have f1 : L.nb ≤ L.nb * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have f2 : sr2lvkdszB L W * n ≤ sr2lvkdszB L W * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  have f3 : sr2lvkdszK L * n ≤ sr2lvkdszK L * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  have f4 : (n + 1) * c0 = c0 * (n + 1) := mul_comm _ _
  unfold sr2lvkdecbpL sr2lvkdecbpLg
  omega

/-! ## The cost -/

theorem sr2lvkdecs_rpow_mul {N : ℕ} (hN : 1 ≤ N) (a b : ℚ) :
    (N : ℝ) ^ ((a : ℚ) : ℝ) * (N : ℝ) ^ ((b : ℚ) : ℝ) = (N : ℝ) ^ (((a + b : ℚ)) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [Rat.cast_add, Real.rpow_add hN0]

theorem sr2lvkdecs_rpow_le {N : ℕ} (hN : 1 ≤ N) {a b : ℚ} (h : a ≤ b) :
    (N : ℝ) ^ ((a : ℚ) : ℝ) ≤ (N : ℝ) ^ ((b : ℚ) : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by exact_mod_cast h)

set_option maxHeartbeats 8000000 in
/-- **The cost of the dense wEdges consumer.** -/
theorem sr2lvkdecs_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    {η : ℚ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
      ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
        ((sr2lvkdeccT S L W η N es : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2lvkdamE S L W η N es) := by
  refine ⟨1, 20000 * (4 * (sr2lvkdecsCL L W : ℝ)) ^ 3 + 100, 3, by positivity,
    fun N es hN hdom => ?_⟩
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  -- the nat shape
  have hA1 : 1 ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η) := Nat.one_le_two_pow
  have hB1 : 1 ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η) :=
    Nat.one_le_two_pow
  have hT := sr2lvkdecbp_T_le (sr2lvkdGeoOf L W N es) hA1 hB1
  have hΛ := sr2lvkdecs_lam hL hW hN hdom' hη.le hη1
  -- the factors
  obtain ⟨r1, -, r3, -⟩ := sr2lvkdecs_rates hL hW hdom' hη.le hη1
  have fA := srExpSizeExact_le_rpow hN r1
  have fB := srExpSizeExact_le_rpow hN r3
  have fT := sr2lvkdecs_nT hL hW hN hdom'
  have fS := sr2lvkdecs_sm hL hW hN hdom'
  -- the exponents
  have hk0 := sr2lvkdecx_k_nonneg hL hW hdom'
  have hR0 := sr2lvkdecx_R_nonneg hL hW hdom'
  have hBG0 := sr2lvkdecx_BG_nonneg hL hW hdom'
  have hdon := sr2lvkdecx_don hL hW hdom'
  have htrip := sr2lvkdecx_trip hL hW hdom' hcap
  have hKe : (16 : ℚ) ≤ sr2lvkdKeta L W := by
    have : 16 ≤ sr2lvkdKeta L W := by unfold sr2lvkdKeta; omega
    exact_mod_cast this
  have hE1 : (S.st (sr2lvkdXs N es)).R + η +
      ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η) + L.k (sr2lvkdXs N es) ≤
      sr2lvkdamE S L W η N es := by
    unfold sr2lvkdamE; change _ ≤ sr2fsF (S.st (sr2lvkdXs N es)) - S.d (sr2lvkdXs N es) + _
    nlinarith
  have hE2 : L.k (sr2lvkdXs N es) + L.k (sr2lvkdXs N es) +
      L.mix (sr2lvkdXs N es) (sr2lvkdecxCap L W) ≤ sr2lvkdamE S L W η N es := by
    unfold sr2lvkdamE; change _ ≤ sr2fsF (S.st (sr2lvkdXs N es)) - S.d (sr2lvkdXs N es) + _
    nlinarith
  have hE0 : 0 ≤ sr2lvkdamE S L W η N es := by
    unfold sr2lvkdamE; change 0 ≤ sr2fsF (S.st (sr2lvkdXs N es)) - S.d (sr2lvkdXs N es) + _
    nlinarith
  -- abstract
  obtain ⟨A, hAd⟩ : ∃ x, x = srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η) := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ x, x = srExpSizeExact N ((S.st (sr2lvkdXs N es)).B -
    (S.st (sr2lvkdXs N es)).G + η) := ⟨_, rfl⟩
  obtain ⟨nT, hnTd⟩ : ∃ x, x = (sr2lvkdGeoOf L W N es).nT := ⟨_, rfl⟩
  obtain ⟨sm, hsd⟩ : ∃ x, x = 2 ^ sr2lvkdecbSm (sr2lvkdGeoOf L W N es) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛd⟩ : ∃ x, x = sr2lvkdecbpL (sr2lvkdGeoOf L W N es)
      (srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η))
      (srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η)) := ⟨_, rfl⟩
  rw [← hΛd, ← hAd, ← hBd, ← hnTd, ← hsd] at hT
  rw [← hΛd] at hΛ
  rw [← hAd] at fA; rw [← hBd] at fB; rw [← hnTd] at fT; rw [← hsd] at fS
  have hTe : sr2lvkdeccT S L W η N es = sr2lvkdecbT (sr2lvkdGeoOf L W N es) A B + 100 := by
    rw [hAd, hBd]; rfl
  rw [hTe]
  -- real bounds
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = (N : ℝ) ^ ((sr2lvkdamE S L W η N es : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ x : ℝ, x = Real.log (N : ℝ) + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hLr1 : 1 ≤ Lr := by have := Real.log_nonneg hN1; rw [hLr]; linarith
  have hP1 : 1 ≤ P := by rw [hP]; exact Real.one_le_rpow hN1 (by exact_mod_cast hE0)
  have hX1 : ((A * B * nT : ℕ) : ℝ) ≤ P := by
    push_cast
    have := mul_le_mul (mul_le_mul fA fB (by positivity) (by positivity)) fT (by positivity)
      (by positivity)
    rw [sr2lvkdecs_rpow_mul hN, sr2lvkdecs_rpow_mul hN] at this
    rw [hP]; exact this.trans (sr2lvkdecs_rpow_le hN hE1)
  have hX2 : ((nT * (nT * sm) : ℕ) : ℝ) ≤ P := by
    push_cast
    have fS' : (sm : ℝ) ≤ (N : ℝ) ^ ((L.mix (sr2lvkdXs N es) (sr2lvkdecxCap L W) : ℚ) : ℝ) := by
      exact_mod_cast fS
    have := mul_le_mul fT (mul_le_mul fT fS' (by positivity) (by positivity)) (by positivity)
      (by positivity)
    rw [sr2lvkdecs_rpow_mul hN, sr2lvkdecs_rpow_mul hN, ← add_assoc] at this
    rw [hP]; exact this.trans (sr2lvkdecs_rpow_le hN hE2)
  have hΛr : (Λ : ℝ) ≤ 4 * (sr2lvkdecsCL L W : ℝ) * Lr := by
    have h1 : (Λ : ℝ) ≤ (sr2lvkdecsCL L W : ℝ) * ((Nat.log2 N : ℕ) + 1) := by exact_mod_cast hΛ
    have h2 := sr2lvkdecs_log2 hN
    have h3 : (0 : ℝ) ≤ sr2lvkdecsCL L W := Nat.cast_nonneg _
    refine h1.trans ?_
    rw [show 4 * (sr2lvkdecsCL L W : ℝ) * Lr = (sr2lvkdecsCL L W : ℝ) * (4 * Lr) by ring]
    exact mul_le_mul_of_nonneg_left (by rw [hLr]; exact h2) h3
  have hΛ3 : (Λ : ℝ) ^ 3 ≤ (4 * (sr2lvkdecsCL L W : ℝ)) ^ 3 * Lr ^ 3 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 3
  have hTr : ((sr2lvkdecbT (sr2lvkdGeoOf L W N es) A B + 100 : ℕ) : ℝ) ≤
      10000 * ((Λ : ℝ) ^ 3 * (((A * B * nT : ℕ) : ℝ) + ((nT * (nT * sm) : ℕ) : ℝ))) + 100 := by
    have : ((sr2lvkdecbT (sr2lvkdGeoOf L W N es) A B + 100 : ℕ) : ℝ) ≤
        ((10000 * (Λ ^ 3 * (A * B * nT + nT * (nT * sm))) + 100 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hT 100
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  have hL3 : 1 ≤ Lr ^ 3 := one_le_pow₀ hLr1
  have hc3 : (0 : ℝ) ≤ (4 * (sr2lvkdecsCL L W : ℝ)) ^ 3 := by positivity
  have hm1 : (Λ : ℝ) ^ 3 * (((A * B * nT : ℕ) : ℝ) + ((nT * (nT * sm) : ℕ) : ℝ)) ≤
      (4 * (sr2lvkdecsCL L W : ℝ)) ^ 3 * Lr ^ 3 * (2 * P) :=
    mul_le_mul hΛ3 (by linarith) (by positivity) (by positivity)
  have hm2 : (100 : ℝ) ≤ 100 * Lr ^ 3 * P := by
    have h := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hL3 hP1)
      (by norm_num : (0 : ℝ) ≤ 100)
    rw [mul_one, ← mul_assoc] at h; exact h
  refine hTr.trans ?_
  unfold sr2lcPow
  rw [← hP, ← hLr]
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
# Projected visible kind RAM: the cost of the wEdges time (`ModSr2LayVisKindProjRamEdFitH`)

Prefix `sr2lvkpef`. `sr2lvkpef_cost : Sr2lvkpaCost S L W (sr2lvkpefT S L W)`: with
`l = lc (log₂ N + 1)` (`sr2lvkpef_l`), `sr2lvkpefT ≤ 10⁴ l⁴ (A·B·nT + nT²·2^{FF+FO})`
(`sr2lvkpef_T_shape`), `A ≤ N^{R+η}`, `B ≤ N^{B−G+η}`, `nT ≤ N^k`,
`2^{FF+FO} ≤ N^{B−w−k}` (`sr2lvkprc_FFO`, for `log₂ N ≥ m0`), and the exponent margins from the
setup invariant (`Sr2StateInv`): `A + G − d − k ≥ 0`, `R + A + w − d − k ≥ 0`, `kη ≥ 2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The polylog slope. -/
noncomputable def sr2lvkpefLc (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  sr2lvkpefCd L W + 4 * sr2lvkpefA L W η + sr2lvkdecsC0 L + 8

set_option maxHeartbeats 4000000 in
/-- **Every count is at most `l = lc (log₂ N + 1)`.** -/
theorem sr2lvkpef_l {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {η : ℚ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {N : ℕ} {es : List ℕ} (hN : 1 ≤ N)
    (hdom : S.dom (sr2lvkdXs N es)) :
    sr2lvkpefT S L W η N es ≤ 10000 *
      (sr2lvkpefLc L W η * (Nat.log2 N + 1) * (sr2lvkpefLc L W η * (Nat.log2 N + 1) *
        (sr2lvkpefLc L W η * (Nat.log2 N + 1) * (sr2lvkpefLc L W η * (Nat.log2 N + 1)))) *
      (sr2lvkpefSA S η N es * sr2lvkpefSB S η N es * 2 ^ (sr2lvkpGd L W N es).nK +
        2 ^ (sr2lvkpGd L W N es).nK * (2 ^ (sr2lvkpGd L W N es).nK *
          2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO)))) := by
  obtain ⟨hK, hNF, hNO, hW', hB, hc, ht, -, hFFO, hp0, -, -, hKm⟩ := sr2lvkpef_lin2 hL W hη0 hdom
  obtain ⟨hCc, cR, -, -, cY, cA, cN⟩ := sr2lvkpef_Cd L W
  have hLm := sr2lvkpef_Lm L W
  obtain ⟨r1, r2, r3, r4⟩ := sr2lvkdecs_rates hL hW hdom hη0 hη1
  have hA := sr2lvkdecs_size_le hN r1 r2
  have hBs := sr2lvkdecs_size_le hN r3 r4
  have hY : sr2lvkpgiYm L W ≤ 2 ^ sr2lvkpgiYm L W := (Nat.lt_two_pow_self).le
  have hAm : sr2lvkpgiAm L W ≤ 2 ^ sr2lvkpgiAm L W := (Nat.lt_two_pow_self).le
  have eWb : sr2lvkpefWb S L W η N es = (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF +
      sr2lvkpgiNO L W η N es + Nat.log2 (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2) + 1 :=
    rfl
  change sr2lvkpefSA S η N es ≤ _ at hA
  change sr2lvkpefSB S η N es ≤ _ at hBs
  obtain ⟨n, hn⟩ : ∃ x, x = Nat.log2 N := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ x, x = sr2lvkdecsC0 L := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ x, x = sr2lvkpefA L W η := ⟨_, rfl⟩
  obtain ⟨Cd, hCd⟩ : ∃ x, x = sr2lvkpefCd L W := ⟨_, rfl⟩
  have hlc : sr2lvkpefLc L W η = Cd + 4 * a + c0 + 8 := by
    unfold sr2lvkpefLc; rw [← hCd, ← ha, ← hc0]
  rw [← hc0] at hA hBs
  rw [← ha, ← hn] at hK hNF hNO hW' hB hc ht hFFO
  rw [← hCd] at hCc cR cY cA cN
  have hN2 : N < 2 ^ (n + 1) := hn ▸ Nat.lt_log2_self
  have hP : N ^ c0 ≤ 2 ^ ((n + 1) * c0) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hN2.le _
  have hP1 : 1 ≤ 2 ^ ((n + 1) * c0) := Nat.one_le_two_pow
  have hsum : sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2 < 2 ^ ((n + 1) * c0 + 3) := by
    rw [pow_add]; omega
  have hlg : Nat.log2 (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2) < (n + 1) * c0 + 3 :=
    (Nat.log2_lt (by omega)).2 hsum
  rw [hlc, ← hn]
  obtain ⟨l, hl⟩ : ∃ x, x = (Cd + 4 * a + c0 + 8) * (n + 1) := ⟨_, rfl⟩
  rw [← hl]
  have e : l = Cd * (n + 1) + a * (n + 1) + a * (n + 1) + a * (n + 1) + a * (n + 1) +
      c0 * (n + 1) + 8 * (n + 1) := by rw [hl]; ring
  have f1 : Cd ≤ Cd * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have f4 : (n + 1) * c0 = c0 * (n + 1) := mul_comm _ _
  have hl1 : 1 ≤ l := by omega
  refine sr2lvkpef_T_shape S L W η N es hl1 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) ?_ (by omega) ?_
  · rw [eWb]; omega
  · omega

set_option maxHeartbeats 8000000 in
/-- **The cost of the projected wEdges time.** -/
theorem sr2lvkpef_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) :
    Sr2lvkpaCost S L W (sr2lvkpefT S L W) := by
  intro η hη hηm
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hη1 : η ≤ 1 := by
    have : sr2LSlack ^ 2 / 16 ≤ 1 := by sr2_slack
    linarith
  obtain ⟨T2, hT2⟩ : ∃ x : ℚ, x = 16 * (3 * ((2 * L.nb + 4) / sr2LSlack) +
      (L.nb * sr2lvkpMB L W : ℚ) * sr2LSlack / 8) / (3 * sr2LSlack) := ⟨_, rfl⟩
  obtain ⟨lc, hlc⟩ : ∃ x, x = sr2lvkpefLc L W η := ⟨_, rfl⟩
  refine ⟨2 ^ (⌈T2⌉₊ + 1), 20000 * (4 * (lc : ℝ)) ^ 4, 4, by positivity, fun N es hN hdom => ?_⟩
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := ⌈T2⌉₊ + 1); omega
  have hlog : ⌈T2⌉₊ + 1 ≤ Nat.log2 N := (Nat.le_log2 hN0).2 hN
  have hN1 : 1 ≤ N := by omega
  have hn2 : T2 ≤ (Nat.log2 N : ℚ) :=
    (Nat.le_ceil T2).trans (by exact_mod_cast (by omega : ⌈T2⌉₊ ≤ Nat.log2 N))
  have hn : 16 * (3 * (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) +
      (L.nb * sr2lvkpMB L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 8) ≤
        3 * ((sr2LSlack : ℚ) : ℝ) * (Nat.log2 N : ℝ) := by
    have h3 : (0 : ℚ) < 3 * sr2LSlack := by positivity
    rw [hT2] at hn2
    have := (div_le_iff₀ h3).1 hn2
    have h' : 16 * (3 * ((2 * L.nb + 4) / sr2LSlack) +
        (L.nb * sr2lvkpMB L W : ℚ) * sr2LSlack / 8) ≤ 3 * sr2LSlack * (Nat.log2 N : ℚ) := by
      linarith
    exact_mod_cast h'
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  have hBig := sr2lvkpb_big L W hW
  have hFFO := sr2lvkprc_FFO hL hset hW hdom' hF hη.le hBig hηm hn (fun _ => 0)
  obtain ⟨parent, t, -, inv⟩ := hset _ hdom'
  have hTn := sr2lvkpef_l hL hW hη.le hη1 hN1 hdom'
  rw [← hlc] at hTn
  obtain ⟨r1, -, r3, -⟩ := sr2lvkdecs_rates hL hW hdom' hη.le hη1
  have fA := srExpSizeExact_le_rpow hN1 r1
  have fB := srExpSizeExact_le_rpow hN1 r3
  have fT := sr2lvkdecs_nT hL hW hN1 hdom'
  set xs := sr2lvkdXs N es with hxs
  set st := S.st xs with hst
  have hk0 : 0 ≤ L.k xs := by have := inv.k_pos; linarith
  have hx0 : 0 ≤ st.B - S.w xs - L.k xs := by
    have := inv.B_gt; have := inv.dk; have := inv.w_lt; have := inv.d_pos; linarith
  have fS : ((2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO) : ℕ) : ℝ) ≤
      (N : ℝ) ^ (((st.B - S.w xs - L.k xs : ℚ)) : ℝ) := by
    push_cast
    exact sr2lvkdecs_two_pow hN1 (by exact_mod_cast hx0)
      (by have h := hFFO; push_cast at h ⊢; linarith)
  -- the exponents
  have hKe : (16 : ℚ) ≤ sr2lvkpKη L W := by
    have : 16 ≤ sr2lvkpKη L W := by unfold sr2lvkpKη; omega
    exact_mod_cast this
  obtain ⟨E, hEd⟩ : ∃ x : ℚ, x = sr2fsF st - S.d xs + (sr2lvkpKη L W : ℚ) * η := ⟨_, rfl⟩
  have hKη : 2 * η ≤ (sr2lvkpKη L W : ℚ) * η := by nlinarith
  have hE1 : st.R + η + (st.B - st.G + η) + L.k xs ≤ E := by
    rw [hEd]; unfold sr2fsF
    have := inv.A_gt; have := inv.dk; have := inv.w_lt; have := inv.G_nonneg; linarith
  have hE2 : L.k xs + L.k xs + (st.B - S.w xs - L.k xs) ≤ E := by
    rw [hEd]; unfold sr2fsF
    have := inv.A_gt; have := inv.dk; have := inv.w_lt; have := inv.RXG; have := inv.X_le
    have := inv.G_lt; linarith
  have hE0 : 0 ≤ E := by
    rw [hEd]; unfold sr2fsF
    have := inv.A_gt; have := inv.dk; have := inv.w_lt; have := inv.RXG; have := inv.X_le
    have := inv.G_lt; have := inv.B_gt; nlinarith
  have hgoal : sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
      (sr2lvkpKη L W : ℚ) * η = E := hEd.symm
  rw [hgoal]
  -- abstract
  obtain ⟨A, hAd⟩ : ∃ x, x = sr2lvkpefSA S η N es := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ x, x = sr2lvkpefSB S η N es := ⟨_, rfl⟩
  obtain ⟨nT, hnTd⟩ : ∃ x, x = 2 ^ (sr2lvkpGd L W N es).nK := ⟨_, rfl⟩
  obtain ⟨sm, hsd⟩ : ∃ x, x = 2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO) :=
    ⟨_, rfl⟩
  obtain ⟨Λ, hΛd⟩ : ∃ x, x = lc * (Nat.log2 N + 1) := ⟨_, rfl⟩
  rw [← hΛd, ← hAd, ← hBd, ← hnTd, ← hsd] at hTn
  replace fA : (A : ℝ) ≤ (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) := by rw [hAd]; exact fA
  replace fB : (B : ℝ) ≤ (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ) := by rw [hBd]; exact fB
  have fT' : (nT : ℝ) ≤ (N : ℝ) ^ ((L.k xs : ℚ) : ℝ) := by rw [hnTd]; exact_mod_cast fT
  rw [← hsd] at fS
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = (N : ℝ) ^ ((E : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ x : ℝ, x = Real.log (N : ℝ) + 1 := ⟨_, rfl⟩
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hLr1 : 1 ≤ Lr := by have := Real.log_nonneg hN1r; rw [hLr]; linarith
  have hX1 : ((A * B * nT : ℕ) : ℝ) ≤ P := by
    push_cast
    have := mul_le_mul (mul_le_mul fA fB (by positivity) (by positivity)) fT' (by positivity)
      (by positivity)
    rw [sr2lvkdecs_rpow_mul hN1, sr2lvkdecs_rpow_mul hN1] at this
    rw [hP]; exact this.trans (sr2lvkdecs_rpow_le hN1 hE1)
  have hX2 : ((nT * (nT * sm) : ℕ) : ℝ) ≤ P := by
    push_cast
    have fS' : (sm : ℝ) ≤ (N : ℝ) ^ (((st.B - S.w xs - L.k xs : ℚ)) : ℝ) := by exact_mod_cast fS
    have := mul_le_mul fT' (mul_le_mul fT' fS' (by positivity) (by positivity)) (by positivity)
      (by positivity)
    rw [sr2lvkdecs_rpow_mul hN1, sr2lvkdecs_rpow_mul hN1, ← add_assoc] at this
    rw [hP]; exact this.trans (sr2lvkdecs_rpow_le hN1 hE2)
  have hΛr : (Λ : ℝ) ≤ 4 * (lc : ℝ) * Lr := by
    have h1 : (Λ : ℝ) = (lc : ℝ) * ((Nat.log2 N : ℕ) + 1) := by rw [hΛd]; push_cast; ring
    have h2 := sr2lvkdecs_log2 hN1
    have h3 : (0 : ℝ) ≤ lc := Nat.cast_nonneg _
    rw [h1, show 4 * (lc : ℝ) * Lr = (lc : ℝ) * (4 * Lr) by ring]
    exact mul_le_mul_of_nonneg_left (by rw [hLr]; exact h2) h3
  have hΛ4 : (Λ : ℝ) * ((Λ : ℝ) * ((Λ : ℝ) * (Λ : ℝ))) ≤ (4 * (lc : ℝ)) ^ 4 * Lr ^ 4 := by
    have h0 : (0 : ℝ) ≤ Λ := Nat.cast_nonneg _
    have := pow_le_pow_left₀ h0 hΛr 4
    rw [mul_pow] at this
    calc (Λ : ℝ) * ((Λ : ℝ) * ((Λ : ℝ) * (Λ : ℝ))) = (Λ : ℝ) ^ 4 := by ring
      _ ≤ _ := this
  have hTr : ((sr2lvkpefT S L W η N es : ℕ) : ℝ) ≤
      10000 * (((Λ : ℝ) * ((Λ : ℝ) * ((Λ : ℝ) * (Λ : ℝ)))) *
        (((A * B * nT : ℕ) : ℝ) + ((nT * (nT * sm) : ℕ) : ℝ))) := by
    have : ((sr2lvkpefT S L W η N es : ℕ) : ℝ) ≤
        ((10000 * (Λ * (Λ * (Λ * Λ)) * (A * B * nT + nT * (nT * sm))) : ℕ) : ℝ) := by
      exact_mod_cast hTn
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  have hL4 : 1 ≤ Lr ^ 4 := one_le_pow₀ hLr1
  have hc4 : (0 : ℝ) ≤ (4 * (lc : ℝ)) ^ 4 := by positivity
  have hm1 : (((Λ : ℝ) * ((Λ : ℝ) * ((Λ : ℝ) * (Λ : ℝ))))) *
      (((A * B * nT : ℕ) : ℝ) + ((nT * (nT * sm) : ℕ) : ℝ)) ≤
      (4 * (lc : ℝ)) ^ 4 * Lr ^ 4 * (2 * P) :=
    mul_le_mul hΛ4 (by linarith) (by positivity) (by positivity)
  refine hTr.trans ?_
  unfold sr2lcPow
  rw [← hP, ← hLr]
  nlinarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lvkptf`. The only open fact of the projected wTups package is the **adapter data**
`sr2lvkptf_adapter`: the relocatable code `adc` of the generic tuple adapter (`sr2lkrta_meets`,
ModSr2LayKindRamLibTupsAd*, placed at `base + 28`), its statement `Sr2lvkptuSpec` (with time `TA`,
end bound `EB`, scratch `Scr`), the polynomial bound `Sr2lvkptfPoly` of `EB + Scr`, an
instance-free bound `TAu` of `TA` at the contract's instances, and the polylog shape of `TAu`
(`cA · Λ^e · (A·B·nT + nT²·2^{FF+FO})`, `Λ = lc (log₂ N + 1)`).
Everything else (`sr2lvkpa_turun`, ModSr2LayVisKindProjRamTuM) is proved from it.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedVariables false in
def sr2lvkptf_adapter.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) (_ :
    ∃ (adc : ℕ → List Stmt) (TA EB Scr : Sr2lvgPar → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
      (cE kE : ℕ) (TAu : ℚ → ℕ → List ℕ → ℕ),
      (∀ (Q : Program) (base : ℕ),
        (∀ j < (adc base).length, Q[base + 28 + j]? = (adc base)[j]?) →
        ∀ (lim : Limits) (d : ℕ), Sr2lvkptuSpec lim Q (base + 28) d TA EB Scr) ∧
      Sr2lvkptfPoly EB Scr cE kE ∧
      (∀ (η : ℚ), 0 ≤ η → η ≤ 1 → ∀ (N : ℕ) (es : List ℕ)
        (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
        (numR numI numJ w nP capA capB : ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
        numR ≤ sr2lvkpefSA S η N es →
        numI ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A -
          (S.st (es.map (srExchRate N))).X + η) →
        numJ ≤ sr2lvkpefSB S η N es → nP ≤ numJ + 1 →
        capA ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η) →
        capB ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B + η) →
        2 ^ w ≤ 32 * srExpSizeExact N (S.w (es.map (srExchRate N))) →
        numJ ≤ nP * srExpSizeExact N ((S.w (es.map (srExchRate N))) -
          (S.st (es.map (srExchRate N))).G + η) →
        TA (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkptuWb L W η N es numR numJ nP) numR numI numJ
          nP w capA capB ≤ TAu η N es) ∧
      (∀ η : ℚ, 0 < η → η ≤ sr2LSlack ^ 2 / 16 → ∃ cA N1 : ℕ, ∀ (N : ℕ) (es : List ℕ),
        N1 ≤ N → S.dom (es.map (srExchRate N)) →
        ((TAu η N es : ℕ) : ℝ) ≤ (cA : ℝ) * ((sr2lvkpefLc L W η * (Nat.log2 N + 1) : ℕ) : ℝ) ^ 4 *
          (N : ℝ) ^ ((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
            (sr2lvkpKη L W : ℚ) * η : ℚ) : ℝ))) :
    Prop := True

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
# Projected visible kind RAM: the wEdges fit (`ModSr2LayVisKindProjRamEdFitF`)

Prefix `sr2lvkpef`. The need `sr2lvkpefNeed` (`⟨0, polyBound S K ps, 13⟩`) and
`sr2lvkpef_fits`: `Sr2lvkpaEdFits S L W η need (sr2lvkpefT S L W η) C0 D0 0` for `0 ≤ η`, with
the restricted space `Sp = EDG + bnd + np + XS` (`XS + XW ≤ polyBound`, `sr2lvkpef_cells`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The need. -/
noncomputable def sr2lvkpefNeed (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (ps : List ℕ) : Need :=
  ⟨0, polyBound (sr2lvkpefS L W η) (sr2lvkpefK L W η) ps, 13⟩

theorem sr2lvkpef_need_poly (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    PolyNeedN (sr2lvkpefNeed L W η) := by
  refine ⟨sr2lvkpefS L W η + 4, sr2lvkpefK L W η, fun ps => ⟨Nat.zero_le _, ?_, ?_⟩⟩
  · show polyBound _ _ ps ≤ polyBound _ _ ps
    unfold polyBound
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  · show 13 ≤ polyBound _ _ ps
    have := Light.one_le_polyBound 0 (sr2lvkpefK L W η) ps
    unfold polyBound at this ⊢
    rw [pow_add]
    have h1 : 1 ≤ 2 ^ sr2lvkpefS L W η := Nat.one_le_two_pow
    simp only [pow_zero, one_mul] at this
    nlinarith

theorem sr2lvkpef_PW_parts (Wb P2W PB nc Bt PY PA PW nT nK ru : ℕ) :
    (2 * Wb + 3) * P2W ≤ sr2lvkpefPW Wb P2W PB nc Bt PY PA PW nT nK ru ∧
    2 * PB + (nc + 1) * Bt + (nc + 1) + 1 ≤ sr2lvkpefPW Wb P2W PB nc Bt PY PA PW nT nK ru ∧
    2 * PY ≤ sr2lvkpefPW Wb P2W PB nc Bt PY PA PW nT nK ru ∧
    2 * PA ≤ sr2lvkpefPW Wb P2W PB nc Bt PY PA PW nT nK ru ∧
    PW ≤ sr2lvkpefPW Wb P2W PB nc Bt PY PA PW nT nK ru ∧
    nT + nK + 1 ≤ sr2lvkpefPW Wb P2W PB nc Bt PY PA PW nT nK ru ∧
    ru ≤ sr2lvkpefPW Wb P2W PB nc Bt PY PA PW nT nK ru := by
  unfold sr2lvkpefPW
  generalize (2 * Wb + 3) * P2W = x1
  generalize (nc + 1) * Bt = x2
  omega

set_option maxHeartbeats 8000000 in
/-- **The fit.** -/
theorem sr2lvkpef_fits {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) :
    Sr2lvkpaEdFits S L W η (sr2lvkpefNeed L W η) (sr2lvkpefT S L W η) (sr2lvkpefC0 L)
      (sr2lvkpefD0 L W η) 0 := by
  intro lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG c d φ hc hd _ hpre _
    hFR hOE hok
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  obtain ⟨hR, -, hJ, -, -⟩ := hpre.size
  obtain ⟨-, -, -, -, hP1, -, -, -⟩ := hpre.pool
  have hcl := sr2lvkpef_cells hL W hη hdom (numR := numR) (numI := numI) (w := w) hP1
  have hEB := sr2lvkpef_EB_le hL W hη hdom inst π φ EDG hc hd
  have hcw := sr2lvkpef_cellsW_le L W η N es φ (sr2lvkpaeWb L W η N es numR nP)
  have hT := sr2lvkpef_T_le S L W η N es φ hR hJ hP1
  have hc1 : EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkprpNp L.nb +
      polyBound (sr2lvkpefS L W η) (sr2lvkpefK L W η) [N, numR, numI, numJ, 2 ^ w] ≤
      lim.space := hok.cells
  have hsw : (lim.space : ℤ) ≤ lim.word := hok.space
  have hdp : dp + 13 ≤ lim.depth := hok.depth
  obtain ⟨PB, hPB⟩ : ∃ x, x = EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := ⟨_, rfl⟩
  rw [← hPB] at hc1 hEB ⊢
  have hnp : sr2lvkprpNp L.nb = 32 + 16 * L.nb := rfl
  rw [hnp] at hc1 ⊢
  obtain ⟨XS, hXS⟩ : ∃ x, x = sr2lvkpefXS L W η N es numR nP := ⟨_, rfl⟩
  obtain ⟨XW, hXW⟩ : ∃ x, x = sr2lvkpefXW L W η N es numR nP := ⟨_, rfl⟩
  have hPS := hXS; have hPW := hXW
  unfold sr2lvkpefXS sr2lvkpefPS at hPS
  unfold sr2lvkpefXW sr2lvkpefPW at hPW
  rw [← hXS, ← hXW] at hcl
  have hlen : sr2lvkpgiLen L W η N es = 11 + (2 * (2 ^ (sr2lvkpGd L W N es).nK *
      (sr2lvkpGd L W N es).NF) + 2 * (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es)) +
      sr2lvkpgiW L W η N es + 2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK * L.nb +
      (sr2lvkpruList L W).length + sr2lvkpraLen L.nb +
      ((sr2lvkpGd L W N es).Bt + 1) * ((sr2lvkpGd L W N es).Bt + 1) + sr2lvkpgiW L W η N es := rfl
  have hBO : PB + (32 + 16 * L.nb) ≤ PB + (32 + 16 * L.nb) := le_rfl
  have hwd : ∀ x : ℕ, PB + (32 + 16 * L.nb) + XS + x ≤ lim.space →
      ((PB + (32 + 16 * L.nb) + XS : ℕ) : ℤ) + (x : ℤ) ≤ lim.word := fun x hx => by
    have := (Nat.cast_le (α := ℤ)).2 hx
    push_cast at this ⊢
    linarith
  have hFO0 : (sr2lvkpPar L W η N es fun _ => 0).FO = (sr2lvkpefG0 L W η N es).FO := rfl
  have hroom : PB + (32 + 16 * L.nb) + XS + XW ≤ lim.space := by omega
  have hXWe : sr2lvkpefPW (sr2lvkpaeWb L W η N es numR nP)
      (2 ^ (2 * sr2lvkpaeWb L W η N es numR nP + 2)) (2 ^ ((sr2lvkpGd L W N es).Bt + 1))
      (sr2lvkpGd L W N es).nc (sr2lvkpGd L W N es).Bt (2 ^ sr2lvkpgiYm L W) (2 ^ sr2lvkpgiAm L W)
      (2 ^ sr2lvkpgiW L W η N es) (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).nK
      (sr2lvkpruMax L W) = XW := hXW.symm
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := sr2lvkpef_PW_parts (sr2lvkpaeWb L W η N es numR nP)
      (2 ^ (2 * sr2lvkpaeWb L W η N es numR nP + 2)) (2 ^ ((sr2lvkpGd L W N es).Bt + 1))
      (sr2lvkpGd L W N es).nc (sr2lvkpGd L W N es).Bt (2 ^ sr2lvkpgiYm L W) (2 ^ sr2lvkpgiAm L W)
      (2 ^ sr2lvkpgiW L W η N es) (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).nK
      (sr2lvkpruMax L W)
  rw [hXWe] at w1 w2 w3 w4 w5 w6 w7
  clear hPW
  refine ⟨PB + (32 + 16 * L.nb) + XS, by omega, by omega, hEB, ?_, by omega, ?_, hT⟩
  · refine ⟨Or.inl hBO, Or.inl (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hru : sr2lvkpruMax L W ≤ XW := by
        rw [hXW]; unfold sr2lvkpefXW sr2lvkpefPW; exact Nat.le_add_left _ _
      have := hwd (sr2lvkpruMax L W) (by omega)
      have h0 : (0 : ℤ) ≤ ((PB + (32 + 16 * L.nb) + XS : ℕ) : ℤ) := Nat.cast_nonneg _
      linarith
    · have := hwd (2 * 2 ^ ((sr2lvkpGd L W N es).Bt + 1) +
        ((sr2lvkpGd L W N es).nc + 1) * (sr2lvkpGd L W N es).Bt + ((sr2lvkpGd L W N es).nc + 1) +
          1) (by omega)
      push_cast at this ⊢; linarith
    · have := hwd (2 * 2 ^ sr2lvkpgiYm L W) (by omega)
      push_cast at this ⊢; linarith
    · have := hwd (2 * 2 ^ sr2lvkpgiAm L W) (by omega)
      push_cast at this ⊢; linarith
    · have := hwd (2 ^ sr2lvkpgiW L W η N es) (by omega)
      push_cast at this ⊢; linarith
    · have := hwd (2 ^ (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).nK + 1) (by omega)
      have h0 : (0 : ℤ) ≤ ((PB + (32 + 16 * L.nb) + XS : ℕ) : ℤ) := Nat.cast_nonneg _
      push_cast at this ⊢; linarith
  · have := hwd ((2 * sr2lvkpaeWb L W η N es numR nP + 3) *
      2 ^ (2 * sr2lvkpaeWb L W η N es numR nP + 2)) (by omega)
    push_cast at this ⊢; linarith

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
# Projected wTups: the G-procedure limits at the restricted space (`ModSr2LayVisKindProjRamTuH`)

Prefix `sr2lvkptf`. `sr2lvkptf_gilim`: `Sr2lvkpgiLim` at any space `Sp' ≥ PB + np + XS` for
which the tail `XW` also fits below the word (`Sp' + XW ≤ word`); generalises the proof of
`sr2lvkpef_fits` (EdFitF), where `Sp' = PB + np + XS`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 8000000 in
/-- **The G limits** at a restricted space `Sp'`. -/
theorem sr2lvkptf_gilim {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {numR numI numJ w nP : ℕ} (hP1 : nP ≤ numJ + 1)
    (lim : Limits) (PB FR Sp' : ℕ)
    (hFR : FR + 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es ≤ PB)
    (hSp : PB + (32 + 16 * L.nb) + sr2lvkpefXS L W η N es numR nP ≤ Sp')
    (hws : (Sp' : ℤ) + (sr2lvkpefXW L W η N es numR nP : ℤ) ≤ lim.word) :
    Sr2lvkpgiLim { lim with space := Sp' } L W η N es PB FR (PB + (32 + 16 * L.nb)) := by
  obtain ⟨XS, hXS⟩ : ∃ x, x = sr2lvkpefXS L W η N es numR nP := ⟨_, rfl⟩
  obtain ⟨XW, hXW⟩ : ∃ x, x = sr2lvkpefXW L W η N es numR nP := ⟨_, rfl⟩
  have hPS := hXS; have hPW := hXW
  unfold sr2lvkpefXS sr2lvkpefPS at hPS
  unfold sr2lvkpefXW sr2lvkpefPW at hPW
  rw [← hXS] at hSp
  rw [← hXW] at hws
  have hlen : sr2lvkpgiLen L W η N es = 11 + (2 * (2 ^ (sr2lvkpGd L W N es).nK *
      (sr2lvkpGd L W N es).NF) + 2 * (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es)) +
      sr2lvkpgiW L W η N es + 2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK * L.nb +
      (sr2lvkpruList L W).length + sr2lvkpraLen L.nb +
      ((sr2lvkpGd L W N es).Bt + 1) * ((sr2lvkpGd L W N es).Bt + 1) + sr2lvkpgiW L W η N es := rfl
  have hwd : ∀ x : ℕ, x ≤ XW → (Sp' : ℤ) + (x : ℤ) ≤ lim.word := fun x hx => by
    have := (Nat.cast_le (α := ℤ)).2 hx
    linarith
  have hFO0 : (sr2lvkpPar L W η N es fun _ => 0).FO = (sr2lvkpefG0 L W η N es).FO := rfl
  have hXWe : sr2lvkpefPW (sr2lvkpaeWb L W η N es numR nP)
      (2 ^ (2 * sr2lvkpaeWb L W η N es numR nP + 2)) (2 ^ ((sr2lvkpGd L W N es).Bt + 1))
      (sr2lvkpGd L W N es).nc (sr2lvkpGd L W N es).Bt (2 ^ sr2lvkpgiYm L W) (2 ^ sr2lvkpgiAm L W)
      (2 ^ sr2lvkpgiW L W η N es) (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).nK
      (sr2lvkpruMax L W) = XW := hXW.symm
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := sr2lvkpef_PW_parts (sr2lvkpaeWb L W η N es numR nP)
      (2 ^ (2 * sr2lvkpaeWb L W η N es numR nP + 2)) (2 ^ ((sr2lvkpGd L W N es).Bt + 1))
      (sr2lvkpGd L W N es).nc (sr2lvkpGd L W N es).Bt (2 ^ sr2lvkpgiYm L W) (2 ^ sr2lvkpgiAm L W)
      (2 ^ sr2lvkpgiW L W η N es) (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).nK
      (sr2lvkpruMax L W)
  rw [hXWe] at w1 w2 w3 w4 w5 w6 w7
  clear hPW
  refine ⟨Or.inl le_rfl, Or.inl (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hru : sr2lvkpruMax L W ≤ XW := by
      rw [hXW]; unfold sr2lvkpefXW sr2lvkpefPW; exact Nat.le_add_left _ _
    have := hwd (sr2lvkpruMax L W) (by omega)
    have h0 : (0 : ℤ) ≤ (Sp' : ℤ) := Nat.cast_nonneg _
    linarith
  · have := hwd (2 * 2 ^ ((sr2lvkpGd L W N es).Bt + 1) +
      ((sr2lvkpGd L W N es).nc + 1) * (sr2lvkpGd L W N es).Bt + ((sr2lvkpGd L W N es).nc + 1) +
        1) (by omega)
    push_cast at this ⊢; linarith
  · have := hwd (2 * 2 ^ sr2lvkpgiYm L W) (by omega)
    push_cast at this ⊢; linarith
  · have := hwd (2 * 2 ^ sr2lvkpgiAm L W) (by omega)
    push_cast at this ⊢; linarith
  · have := hwd (2 ^ sr2lvkpgiW L W η N es) (by omega)
    push_cast at this ⊢; linarith
  · have := hwd (2 ^ (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).nK + 1) (by omega)
    have h0 : (0 : ℤ) ≤ (Sp' : ℤ) := Nat.cast_nonneg _
    push_cast at this ⊢; linarith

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
# Projected wTups: the polynomial arithmetic of the run (`ModSr2LayVisKindProjRamTuI`)

Prefix `sr2lvkptf`. `sr2lvkptf_EB_le`: the end bound and scratch fit in `c·T^d`;
`sr2lvkptf_X2_poly`: the excesses fit in `polyBound S2 K2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lvkptf_EB_le {X M T c d a nb cE kE : ℕ} (hX : X ≤ cE * M ^ kE)
    (hM : M ≤ 4 * (nb + 1) * T ^ (6 * a + 3)) (hT : 1 ≤ T)
    (hc : cE * (4 * (nb + 1)) ^ kE ≤ c) (hd : (6 * a + 3) * kE ≤ d) : X ≤ c * T ^ d := by
  have h1 : M ^ kE ≤ (4 * (nb + 1) * T ^ (6 * a + 3)) ^ kE := Nat.pow_le_pow_left hM _
  have h2 : (4 * (nb + 1) * T ^ (6 * a + 3)) ^ kE =
      (4 * (nb + 1)) ^ kE * T ^ ((6 * a + 3) * kE) := by rw [mul_pow, ← pow_mul]
  have h3 : T ^ ((6 * a + 3) * kE) ≤ T ^ d := Nat.pow_le_pow_right hT hd
  calc X ≤ cE * M ^ kE := hX
    _ ≤ cE * ((4 * (nb + 1)) ^ kE * T ^ ((6 * a + 3) * kE)) := by
        rw [← h2]; exact Nat.mul_le_mul_left _ h1
    _ = cE * (4 * (nb + 1)) ^ kE * T ^ ((6 * a + 3) * kE) := by ring
    _ ≤ c * T ^ d := Nat.mul_le_mul hc h3

theorem sr2lvkptf_X2_poly {X M T Cx nb kE a N numR numI numJ w : ℕ}
    (hX : X ≤ Cx * M ^ (kE + 8)) (hM : M ≤ 4 * (nb + 1) * T ^ (6 * a + 3))
    (hT : T ≤ (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))))) :
    X ≤ polyBound (Cx * (4 * (nb + 1)) ^ (kE + 8)) ((6 * a + 3) * (kE + 8))
      [N, numR, numI, numJ, 2 ^ w] := by
  have h1 : M ^ (kE + 8) ≤ (4 * (nb + 1) * T ^ (6 * a + 3)) ^ (kE + 8) :=
    Nat.pow_le_pow_left hM _
  have h2 : (4 * (nb + 1) * T ^ (6 * a + 3)) ^ (kE + 8) =
      (4 * (nb + 1)) ^ (kE + 8) * T ^ ((6 * a + 3) * (kE + 8)) := by rw [mul_pow, ← pow_mul]
  refine sr2lvkptf_polyB (X := X) (C := Cx * (4 * (nb + 1)) ^ (kE + 8)) (T := T) ?_ hT
  calc X ≤ Cx * M ^ (kE + 8) := hX
    _ ≤ Cx * ((4 * (nb + 1)) ^ (kE + 8) * T ^ ((6 * a + 3) * (kE + 8))) := by
        rw [← h2]; exact Nat.mul_le_mul_left _ h1
    _ = _ := by ring

theorem sr2lvkptf_len_le (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (numR nP : ℕ) :
    sr2lvkpgiLen L W η N es ≤ sr2lvkpefXS L W η N es numR nP := by
  have hlen : sr2lvkpgiLen L W η N es = 11 + (2 * (2 ^ (sr2lvkpGd L W N es).nK *
      (sr2lvkpGd L W N es).NF) + 2 * (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es)) +
      sr2lvkpgiW L W η N es + 2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK * L.nb +
      (sr2lvkpruList L W).length + sr2lvkpraLen L.nb +
      ((sr2lvkpGd L W N es).Bt + 1) * ((sr2lvkpGd L W N es).Bt + 1) + sr2lvkpgiW L W η N es := rfl
  rw [hlen]
  unfold sr2lvkpefXS sr2lvkpefPS
  omega

/-- The space bookkeeping, abstractly (powers generalised to avoid nonnegativity pitfalls). -/
theorem sr2lvkptf_space_parts {PB Np XS XW Y P8 Zw q nR nJ nI sp p1 p2 : ℕ}
    (hc1 : PB + Np + (p1 + p2) ≤ sp) (hcl : XS + XW ≤ p1)
    (hX : Y + P8 + Zw + 2 * q + (nR + nJ + nI + q) ≤ p2) :
    PB + Np + XS + Y ≤ sp ∧ Zw + (PB + Np + XS + Y) ≤ sp ∧ P8 + (PB + Np + XS + Y) ≤ sp ∧
      2 * q + (PB + Np + XS + Y) ≤ sp ∧ (nR + nJ + nI + q) + (PB + Np + XS + Y) ≤ sp ∧
      (PB + Np + XS + Y) + XW ≤ sp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem sr2lvkptf_log2_two (y : ℕ) (hy : 1 ≤ y) : Nat.log2 (2 * y) = Nat.log2 y + 1 := by
  rw [Nat.log2_def]
  rw [if_pos (by omega)]
  congr 2
  omega

theorem sr2lvkptf_log_le {a b : ℕ} (h : a ≤ 2 * b) (hb : 1 ≤ b) :
    srLog2Steps a ≤ srLog2Steps b + 30 := by
  have h1 := sr2lvkpef_log2_mono h
  rw [sr2lvkptf_log2_two b hb] at h1
  unfold srLog2Steps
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
# Projected visible kind RAM: the wEdges package (`ModSr2LayVisKindProjRamEdP`)

Prefix `sr2lvkpa`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A run in a smaller space is a run in the full space (and keeps the cells above it). -/
theorem sr2lvkpae_restrict {lim : Limits} {P : Program} {p d S T : ℕ} {vals : List ℤ}
    {μ : ℕ → ℤ} {R : ℤ → (ℕ → ℤ) → Prop} (hS : S ≤ lim.space)
    (h : Meets { lim with space := S } P p d vals μ T R) :
    Meets lim P p d vals μ T fun r μ' => R r μ' ∧ ∀ a, S ≤ a → μ' a = μ a := by
  obtain ⟨body, hb, σ', c, he, hc, hR, hk⟩ := Frontier.Meets.space_frame hS h
  exact ⟨body, hb, σ', c, he, hc, hR, hk⟩

set_option maxHeartbeats 4000000 in
/-- **The wEdges contract** from an arithmetic bundle. -/
theorem sr2lvkpa_ed_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {m : ℕ} (har : Sr2Arity S m)
    {η : ℚ} {need : List ℕ → Need} {T : ℕ → List ℕ → ℕ} {c0 d0 N0 : ℕ}
    (X : Sr2lvkpaEdFits S L W η need T c0 d0 N0) (P : Program) (base : ℕ)
    (hP : ∀ j < (sr2lvkpaeCode L W m base).length,
      P[base + j]? = (sr2lvkpaeCode L W m base)[j]?) (c d : ℕ) (hc : c0 ≤ c) (hd : d0 ≤ d) :
    Sr2lvkpaWEdges S L W η P base (sr2lvkprpNp L.nb) c d (sr2lvkpRamPar S L W η) need T N0 := by
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG φ hN0 hpre hpe hdig
    hFR hOE hseg hneed
  have hm : es.length = m := by simpa using har _ hpre.dom
  obtain ⟨hpa, -⟩ := hpre.pool
  obtain ⟨Sp, hSp, hdep, hEB, hlimG, hsp, hword, hT⟩ :=
    X lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG c d φ hc hd hN0
      hpre hpe hFR hOE hneed
  set PB := EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) with hPB
  have hQ : ∀ i < 47, (P ++ R)[base + i]? = (sr2lvkpaeCode L W m base)[i]? := fun i hi => by
    have hl := sr2lvkpae_code_len L W m base
    have hPi := hP i (by omega)
    have hlt : base + i < P.length := by
      by_contra hc'
      push_neg at hc'
      rw [List.getElem?_eq_none hc', List.getElem?_eq_getElem (by omega)] at hPi
      simp at hPi
    rw [List.getElem?_append_left hlt, hPi]
  have hcore := sr2lvkpae_core (S := S) hW (lim := { lim with space := Sp }) (Q := P ++ R)
    (SLOTS := SLOTS) (N := N)
    (b := base) (dp := dp) (m := m) hQ (by simpa using hdep) csr es hm φ hpre.room hpa
    hpre.pool_below hdig hFR hOE hseg hEB hlimG hsp hword
  refine (sr2lvkpae_restrict hSp hcore).mono hT ?_
  rintro r μ' ⟨⟨CLS, END, h1, h2, h3, h4, h5, h6, h7⟩, -⟩
  refine ⟨CLS, END, h1, h2, h3, h4, h5, ?_, h7⟩
  have hpv : (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pv π = π := by
    funext j; rfl
  have het := sr2lvkpeb_etup (S := S) inst π (Sr2lcRd.ofCsr csr) φ
  have hcl := sr2lvkpeb_cls (S := S) inst π (Sr2lcRd.ofCsr csr) φ
  change Sr2lcEdgesLoc _ EDG CLS L.nb END inst
    ((sr2lvkpFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
    (sr2lvkpFrameOf L W η N es π φ)
    ((sr2lvkpFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
    (((sr2lvkpFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map
      fun c => (c.pop, c.sig))
  rw [het, hcl]
  exact h6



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
# Projected visible kind RAM: the wTups package from a run bundle (`ModSr2LayVisKindProjRamTuP`)

Prefix `sr2lvkpa`. The wTups package has code `sr2lvkptuCodeA L W m base ++ adc base`: the front
block (ModSr2LayVisKindProjRamTuC) and the tuple adapter's code `adc base` at `base + 28`.
`sr2lvkpa_tu_meets` gives the wTups contract from a **run bundle** `Sr2lvkpaTuRun`: under the
contract's hypotheses, a restricted space `Sp` in which the core `sr2lvkptu_core` applies, and the
adapter hypothesis `Sr2lvkptuAd` (at `Sp`) for any program holding `adc base` at `base + 28`, with
an instance-free time `T`. `sr2lvkpa_tu_of_run`: such a bundle with a polynomial need and the
cost gives the package.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The run bundle of the wTups package** at `η`, for the adapter code `adc`. -/
def Sr2lvkpaTuRun (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (adc : ℕ → List Stmt) (need : List ℕ → Need) (T : ℕ → List ℕ → ℕ) (c0 d0 N0 : ℕ) : Prop :=
  ∀ (Q : Program) (base : ℕ), (∀ j < (adc base).length, Q[base + 28 + j]? = (adc base)[j]?) →
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR PH TUP c d : ℕ)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (ξ : ℕ → ZMod (2 ^ w)),
    c0 ≤ c → d0 ≤ d → N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP →
    (sr2lvkpFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lvkpFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
    FR + 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es ≤ TUP →
    Sr2lcPhasesAt μ PH (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nCls ξ →
    PH + (sr2lvkpFrameOf L W η N es (numR := numR) π φ).nCls ≤ TUP →
    Seg μ (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (sr2lvkpRamPar S L W η N es) →
    (need (sr2lkrwPs N numR numI numJ w)).Ok lim
      (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkprpNp L.nb) dp →
    ∃ (Sp TA : ℕ), Sp ≤ lim.space ∧ dp + 12 < lim.depth ∧
      Sr2lvkpgiLim { lim with space := Sp } L W η N es
        (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) FR
        (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkprpNp L.nb) ∧
      TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkprpNp L.nb +
        sr2lvkpgiLen L W η N es ≤ Sp ∧
      (((2 * sr2lvkptuWb L W η N es numR numJ nP + 3) *
        2 ^ (2 * sr2lvkptuWb L W η N es numR numJ nP + 2) : ℕ) : ℤ) + (Sp : ℤ) ≤ lim.word ∧
      Sr2lvkptuAd L W η N es { lim with space := Sp } Q (base + 28) (dp + 2) csr POOL SLOTS PH
        TUP (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) φ
        ((sr2lvkpFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ) TA ∧
      sr2lvkptuT L W η N es numR numJ nP TA + 50 ≤ T N es

set_option maxHeartbeats 4000000 in
/-- **The wTups contract** from a run bundle. -/
theorem sr2lvkpa_tu_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    {m : ℕ} (har : Sr2Arity S m) {η : ℚ} {adc : ℕ → List Stmt} {need : List ℕ → Need}
    {T : ℕ → List ℕ → ℕ} {c0 d0 N0 : ℕ} (X : Sr2lvkpaTuRun S L W η adc need T c0 d0 N0)
    (P : Program) (base : ℕ)
    (hP : ∀ j < (sr2lvkptuCodeA L W m base ++ adc base).length,
      P[base + j]? = (sr2lvkptuCodeA L W m base ++ adc base)[j]?) (c d : ℕ) (hc : c0 ≤ c)
    (hd : d0 ≤ d) :
    Sr2lvkpaWTups S L W η P base (sr2lvkprpNp L.nb) c d (sr2lvkpRamPar S L W η) need T N0 := by
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ hN0 hpre hpe hdig
    hFR hph hPH hseg hneed
  have hm : es.length = m := by simpa using har _ hpre.dom
  have hl := sr2lvkptu_codeA_len L W m base
  have hPR : ∀ j < (sr2lvkptuCodeA L W m base ++ adc base).length,
      (P ++ R)[base + j]? = (sr2lvkptuCodeA L W m base ++ adc base)[j]? := fun j hj => by
    have hPi := hP j hj
    have hlt : base + j < P.length := by
      by_contra hc'
      push Not at hc'
      rw [List.getElem?_eq_none hc', List.getElem?_eq_getElem hj] at hPi
      simp at hPi
    rw [List.getElem?_append_left hlt, hPi]
  have hQ : ∀ i < 28, (P ++ R)[base + i]? = (sr2lvkptuCodeA L W m base)[i]? := fun i hi => by
    rw [hPR i (by simp; omega), List.getElem?_append_left (by omega)]
  have hQA : ∀ j < (adc base).length, (P ++ R)[base + 28 + j]? = (adc base)[j]? := fun j hj => by
    rw [show base + 28 + j = base + (28 + j) by omega, hPR _ (by simp; omega),
      List.getElem?_append_right (by omega), hl]
    congr 1; omega
  obtain ⟨Sp, TA, hSp, hdep, hlimG, hsp, hword, hA, hT⟩ :=
    X (P ++ R) base hQA lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP c d φ ξ
      hc hd hN0 hpre hpe hdig hFR hph hPH hseg hneed
  have hcore := sr2lvkptu_core (S := S) (lim := { lim with space := Sp }) (Q := P ++ R)
    (b := base) (dp := dp) (m := m) hQ (by simpa using hdep) csr es hm φ hdig
    (by omega) hseg hlimG hsp hword hA
  refine (sr2lvkpae_restrict hSp hcore).mono hT ?_
  rintro r μ' ⟨⟨TEND, h1, h2, h3, h4, h5⟩, -⟩
  exact ⟨TEND, h1, h2, by omega, h4, h5⟩

/-- **The wTups package from a run bundle.** -/
theorem sr2lvkpa_tu_of_run {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    {m : ℕ} (har : Sr2Arity S m) (adc : ℚ → ℕ → List Stmt) (need : ℚ → List ℕ → Need)
    (T : ℚ → ℕ → List ℕ → ℕ) (c0 d0 N0 : ℚ → ℕ)
    (hneed : ∀ η : ℚ, 0 < η → PolyNeedN (need η))
    (hrun : ∀ η : ℚ, 0 < η → η ≤ sr2LSlack ^ 2 / 16 →
      Sr2lvkpaTuRun S L W η (adc η) (need η) (T η) (c0 η) (d0 η) (N0 η))
    (hcost : Sr2lvkpaCost S L W T) :
    Nonempty (Sr2lvkpaPkg S L W (sr2lvkpaTuF S L W) (Sr2lvkpaCost S L W)) :=
  ⟨{ code := fun η base => sr2lvkptuCodeA L W m base ++ adc η base
     c0 := c0, d0 := d0, T := T, need := need, hneed := hneed, cost := hcost, N0 := N0
     meets := fun η P base hη hηm hP c d hc hd =>
       sr2lvkpa_tu_meets har (hrun η hη hηm) P base hP c d hc hd }⟩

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
# Projected wTups: the run bundle (`ModSr2LayVisKindProjRamTuJ`)

Prefix `sr2lvkptf`. **`sr2lvkptf_run`**: `Sr2lvkpaTuRun S L W η adc (sr2lvkptfNeed …) T c0 d0 0`
from the adapter statement `hS`, the polynomial bound `hP` and the time bound `hTA`; see TuF.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 100000 in
/-- **The run bundle** of the projected wTups package. -/
theorem sr2lvkptf_run {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} (hη : 0 ≤ η)
    (hη1 : η ≤ 1)
    {adc : ℕ → List Stmt} {TA EB Scr : Sr2lvgPar → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    {cE kE : ℕ}
    (hS : ∀ (Q : Program) (base : ℕ),
      (∀ j < (adc base).length, Q[base + 28 + j]? = (adc base)[j]?) →
      ∀ (lim : Limits) (d : ℕ), Sr2lvkptuSpec lim Q (base + 28) d TA EB Scr)
    (hP : Sr2lvkptfPoly EB Scr cE kE) (TAu : ℕ → List ℕ → ℕ)
    (hTA : ∀ (N : ℕ) (es : List ℕ)
      (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
      (numR numI numJ w nP capA capB : ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
        numR ≤ sr2lvkpefSA S η N es →
      numI ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A - (S.st (es.map (srExchRate N))).X + η) →
      numJ ≤ sr2lvkpefSB S η N es → nP ≤ numJ + 1 →
      capA ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η) →
      capB ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B + η) →
      2 ^ w ≤ 32 * srExpSizeExact N (S.w (es.map (srExchRate N))) →
      numJ ≤ nP * srExpSizeExact N ((S.w (es.map (srExchRate N))) -
        (S.st (es.map (srExchRate N))).G + η) →
      TA (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkptuWb L W η N es numR numJ nP) numR numI numJ nP w
        capA capB ≤ TAu N es) :
    Sr2lvkpaTuRun S L W η adc (sr2lvkptfNeed L W η cE kE)
      (fun N es => sr2lvkpefT S L W η N es + TAu N es + 30) (sr2lvkptfC0 L cE kE)
      (sr2lvkptfD0 L W η kE) 1 := by
  intro Q base hQ lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP c d φ ξ hc hd
    hN0 hpre hpe hdig hFR hph hPH hseg hneed
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  have hN1 : 1 ≤ N := hN0
  obtain ⟨hR, hI, hJ, hCA, hCB⟩ := hpre.size
  have hord := hpre.ord.2
  obtain ⟨-, -, hJs, -, hP1, -, -, hSl⟩ := hpre.pool
  have hOK : (sr2lvkpaeG L W η N es φ).OK := sr2lvkpi_par_ok L W η N es _
  obtain ⟨hwb, hn⟩ := sr2lvkptu_wb L W η N es numR numJ nP φ
  have hT1 : 1 ≤ N + numR + numI + numJ + 2 ^ w + 1 := Nat.le_add_left _ _
  have hM := sr2lvkptf_M hL W hη hdom (numR := numR) (numI := numI) (numJ := numJ) (w := w)
    (nP := nP) hP1
  have hPo := hP (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkptuWb L W η N es numR numJ nP) numR numI
    numJ nP w inst.capA inst.capB hOK (by omega) (by omega) (by omega) (by omega)
  have hEBc := sr2lvkptf_EB_le hPo hM hT1 hc hd
  have hsum : sr2lkrwSum (sr2lkrwPs N numR numI numJ w) = N + numR + numI + numJ + 2 ^ w + 1 := by
    simp [sr2lkrwSum]
  have hbnd : sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) =
      c * (N + numR + numI + numJ + 2 ^ w + 1) ^ d := by
    unfold sr2lkrwBnd; rw [hsum]
  have hEBb : TUP + (EB (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkptuWb L W η N es numR numJ nP) numR numI
      numJ nP w inst.capA inst.capB + Scr (sr2lvkpaeG L W η N es φ) L.nb
      (sr2lvkptuWb L W η N es numR numJ nP) numR numI numJ nP w inst.capA inst.capB) ≤
      TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := by
    rw [hbnd]; exact Nat.add_le_add_left hEBc _
  have hX2 := sr2lvkptf_X2_le cE kE (sr2lvkptuWb L W η N es numR numJ nP) L.nb numR numI numJ w
    (by omega) (by omega)
  have hX2p : sr2lvkptfX2 cE kE (sr2lvkptuWb L W η N es numR numJ nP) L.nb numR numI numJ w ≤
      polyBound (sr2lvkptfS2 L cE kE) (sr2lvkptfK2 L W η kE) [N, numR, numI, numJ, 2 ^ w] :=
    sr2lvkptf_X2_poly hX2 hM (sr2lvkptf_T_le_U N numR numI numJ w)
  have hc1 : TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkprpNp L.nb +
      (polyBound (sr2lvkpefS L W η) (sr2lvkpefK L W η) [N, numR, numI, numJ, 2 ^ w] +
        polyBound (sr2lvkptfS2 L cE kE) (sr2lvkptfK2 L W η kE) [N, numR, numI, numJ, 2 ^ w]) ≤
      lim.space := hneed.cells
  have hsw : (lim.space : ℤ) ≤ lim.word := hneed.space
  have hdp : dp + 15 ≤ lim.depth := hneed.depth
  have hcl := sr2lvkpef_cells hL W hη hdom (numR := numR) (numI := numI) (w := w) hP1
  have hlenXS := sr2lvkptf_len_le L W η N es numR nP
  have hnp : sr2lvkprpNp L.nb = 32 + 16 * L.nb := rfl
  have hX2e : sr2lvkptfX2 cE kE (sr2lvkptuWb L W η N es numR numJ nP) L.nb numR numI numJ w =
      (cE * (2 ^ sr2lvkptuWb L W η N es numR numJ nP * (L.nb + 1) * (numI + 1) * 2 ^ w) ^ kE +
        2 ^ (w + 1)) + 2 ^ (8 * sr2lvkptuWb L W η N es numR numJ nP + 2 * L.nb + 32) +
      (2 * sr2lvkptuWb L W η N es numR numJ nP + 3) *
        2 ^ (2 * sr2lvkptuWb L W η N es numR numJ nP + 2) + 2 * 2 ^ w +
      (numR + numJ + numI + 2 ^ w) := by
    unfold sr2lvkptfX2; ring
  obtain ⟨Y, hY⟩ : ∃ Y, Y = cE * (2 ^ sr2lvkptuWb L W η N es numR numJ nP * (L.nb + 1) *
      (numI + 1) * 2 ^ w) ^ kE + 2 ^ (w + 1) := ⟨_, rfl⟩
  rw [← hY] at hX2e
  have hScr : Scr (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkptuWb L W η N es numR numJ nP) numR numI
      numJ nP w inst.capA inst.capB ≤ Y := by
    have := hPo; rw [hY]; omega
  obtain ⟨PB, hPB⟩ : ∃ x, x = TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := ⟨_, rfl⟩
  rw [← hPB] at hc1 hEBb ⊢
  obtain ⟨XS, hXS⟩ : ∃ x, x = sr2lvkpefXS L W η N es numR nP := ⟨_, rfl⟩
  obtain ⟨XW, hXW⟩ : ∃ x, x = sr2lvkpefXW L W η N es numR nP := ⟨_, rfl⟩
  rw [← hXS, ← hXW] at hcl
  rw [← hXS] at hlenXS
  rw [hX2e] at hX2p
  obtain ⟨Zw, hZw⟩ : ∃ x, x = (2 * sr2lvkptuWb L W η N es numR numJ nP + 3) *
      2 ^ (2 * sr2lvkptuWb L W η N es numR numJ nP + 2) := ⟨_, rfl⟩
  rw [← hZw] at hX2p
  have hX2q : Y + 2 ^ (8 * sr2lvkptuWb L W η N es numR numJ nP + 2 * L.nb + 32) + Zw +
      2 * 2 ^ w + (numR + numJ + numI + 2 ^ w) ≤
      polyBound (sr2lvkptfS2 L cE kE) (sr2lvkptfK2 L W η kE) [N, numR, numI, numJ, 2 ^ w] := hX2p
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := sr2lvkptf_space_parts hc1 hcl hX2q
  obtain ⟨Sp, hSp⟩ : ∃ x, x = PB + sr2lvkprpNp L.nb + XS + Y := ⟨_, rfl⟩
  have hnW : ∀ x : ℕ, x + Sp ≤ lim.space → (x : ℤ) + (Sp : ℤ) ≤ lim.word := fun x hx => by
    have := (Nat.cast_le (α := ℤ)).2 hx
    push_cast at this
    linarith
  rw [← hSp] at r1 r2 r3 r4 r5 r6
  refine ⟨Sp, TA (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkptuWb L W η N es numR numJ nP) numR numI
    numJ nP w inst.capA inst.capB, r1, by omega, ?_, by omega, ?_, ?_, ?_⟩
  · have := sr2lvkptf_gilim hL W hη hdom hP1 (numI := numI) (w := w) lim PB FR Sp
      (by omega) (by rw [← hXS]; omega) (by
        rw [← hXW]
        have h : Sp + XW ≤ lim.space := r6
        have := (Nat.cast_le (α := ℤ)).2 h
        push_cast at this
        linarith)
    rw [hnp]; exact this
  · rw [← hZw]; exact hnW Zw r2
  · have hSp' := hS Q base hQ { lim with space := Sp } (dp + 2)
    refine sr2lvkptu_ad hW hSp' csr φ ξ hpre hph hPH ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · omega
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only
      have := hnW _ r3
      push_cast at this ⊢; linarith
    · dsimp only
      have := hnW _ r4
      push_cast at this ⊢; linarith
    · dsimp only
      have := hnW _ r5
      push_cast at this ⊢; linarith
    · dsimp only; omega
  · have hR' : numR ≤ sr2lvkpefSA S η N es := hR
    have hJ' : numJ ≤ sr2lvkpefSB S η N es := hJ
    have hl := sr2lvkptf_log_le (a := numR + numJ + nP + 1)
      (b := sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2) (by omega) (by omega)
    have hta := hTA N es φ numR numI numJ w nP inst.capA inst.capB hN1 hdom hR' hI hJ' hP1 hCA hCB hord (hJs.trans (Nat.mul_le_mul_left _ hSl))
    unfold sr2lvkptuT sr2lvkpefT
    dsimp only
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
# Projected wTups: the cost budget (`ModSr2LayVisKindProjRamTuK`)

Prefix `sr2lvkptf`. `sr2lvkptf_budget`: for large `N`, `A·B·nT + nT²·2^{FF+FO} ≤ 2 N^E` with
`E = F − d + kη η` (the exponent of `Sr2lvkpaCost`); the preamble of `sr2lvkpef_cost` (EdFitH),
split off so that any time of the shape `c · Λ^e · (A·B·nT + nT²·2^{FF+FO})` has its cost
(`sr2lvkptf_cost_gen`, TuL).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 8000000 in
/-- **The size budget.** -/
theorem sr2lvkptf_budget {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2LSlack ^ 2 / 16) :
    ∃ N0 : ℕ, ∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
      1 ≤ N ∧ ((sr2lvkpefSA S η N es * sr2lvkpefSB S η N es * 2 ^ (sr2lvkpGd L W N es).nK +
        2 ^ (sr2lvkpGd L W N es).nK * (2 ^ (sr2lvkpGd L W N es).nK *
          2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO)) : ℕ) : ℝ) ≤
        2 * (N : ℝ) ^ ((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          (sr2lvkpKη L W : ℚ) * η : ℚ) : ℝ) := by
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hη1 : η ≤ 1 := by
    have : sr2LSlack ^ 2 / 16 ≤ 1 := by sr2_slack
    linarith
  obtain ⟨T2, hT2⟩ : ∃ x : ℚ, x = 16 * (3 * ((2 * L.nb + 4) / sr2LSlack) +
      (L.nb * sr2lvkpMB L W : ℚ) * sr2LSlack / 8) / (3 * sr2LSlack) := ⟨_, rfl⟩
  refine ⟨2 ^ (⌈T2⌉₊ + 1), fun N es hN hdom => ?_⟩
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := ⌈T2⌉₊ + 1); omega
  have hlog : ⌈T2⌉₊ + 1 ≤ Nat.log2 N := (Nat.le_log2 hN0).2 hN
  have hN1 : 1 ≤ N := by omega
  have hn2 : T2 ≤ (Nat.log2 N : ℚ) :=
    (Nat.le_ceil T2).trans (by exact_mod_cast (by omega : ⌈T2⌉₊ ≤ Nat.log2 N))
  have hn : 16 * (3 * (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) +
      (L.nb * sr2lvkpMB L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 8) ≤
        3 * ((sr2LSlack : ℚ) : ℝ) * (Nat.log2 N : ℝ) := by
    have h3 : (0 : ℚ) < 3 * sr2LSlack := by positivity
    rw [hT2] at hn2
    have := (div_le_iff₀ h3).1 hn2
    have h' : 16 * (3 * ((2 * L.nb + 4) / sr2LSlack) +
        (L.nb * sr2lvkpMB L W : ℚ) * sr2LSlack / 8) ≤ 3 * sr2LSlack * (Nat.log2 N : ℚ) := by
      linarith
    exact_mod_cast h'
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  have hBig := sr2lvkpb_big L W hW
  have hFFO := sr2lvkprc_FFO hL hset hW hdom' hF hη.le hBig hηm hn (fun _ => 0)
  obtain ⟨parent, t, -, inv⟩ := hset _ hdom'
  obtain ⟨r1, -, r3, -⟩ := sr2lvkdecs_rates hL hW hdom' hη.le hη1
  have fA := srExpSizeExact_le_rpow hN1 r1
  have fB := srExpSizeExact_le_rpow hN1 r3
  have fT := sr2lvkdecs_nT hL hW hN1 hdom'
  set xs := sr2lvkdXs N es with hxs
  set st := S.st xs with hst
  have hk0 : 0 ≤ L.k xs := by have := inv.k_pos; linarith
  have hx0 : 0 ≤ st.B - S.w xs - L.k xs := by
    have := inv.B_gt; have := inv.dk; have := inv.w_lt; have := inv.d_pos; linarith
  have fS : ((2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO) : ℕ) : ℝ) ≤
      (N : ℝ) ^ (((st.B - S.w xs - L.k xs : ℚ)) : ℝ) := by
    push_cast
    exact sr2lvkdecs_two_pow hN1 (by exact_mod_cast hx0)
      (by have h := hFFO; push_cast at h ⊢; linarith)
  -- the exponents
  have hKe : (16 : ℚ) ≤ sr2lvkpKη L W := by
    have : 16 ≤ sr2lvkpKη L W := by unfold sr2lvkpKη; omega
    exact_mod_cast this
  obtain ⟨E, hEd⟩ : ∃ x : ℚ, x = sr2fsF st - S.d xs + (sr2lvkpKη L W : ℚ) * η := ⟨_, rfl⟩
  have hKη : 2 * η ≤ (sr2lvkpKη L W : ℚ) * η := by nlinarith
  have hE1 : st.R + η + (st.B - st.G + η) + L.k xs ≤ E := by
    rw [hEd]; unfold sr2fsF
    have := inv.A_gt; have := inv.dk; have := inv.w_lt; have := inv.G_nonneg; linarith
  have hE2 : L.k xs + L.k xs + (st.B - S.w xs - L.k xs) ≤ E := by
    rw [hEd]; unfold sr2fsF
    have := inv.A_gt; have := inv.dk; have := inv.w_lt; have := inv.RXG; have := inv.X_le
    have := inv.G_lt; linarith
  have hE0 : 0 ≤ E := by
    rw [hEd]; unfold sr2fsF
    have := inv.A_gt; have := inv.dk; have := inv.w_lt; have := inv.RXG; have := inv.X_le
    have := inv.G_lt; have := inv.B_gt; nlinarith
  have hgoal : sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
      (sr2lvkpKη L W : ℚ) * η = E := hEd.symm
  rw [hgoal]
  -- abstract
  obtain ⟨A, hAd⟩ : ∃ x, x = sr2lvkpefSA S η N es := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ x, x = sr2lvkpefSB S η N es := ⟨_, rfl⟩
  obtain ⟨nT, hnTd⟩ : ∃ x, x = 2 ^ (sr2lvkpGd L W N es).nK := ⟨_, rfl⟩
  obtain ⟨sm, hsd⟩ : ∃ x, x = 2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO) :=
    ⟨_, rfl⟩
  replace fA : (A : ℝ) ≤ (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) := by rw [hAd]; exact fA
  replace fB : (B : ℝ) ≤ (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ) := by rw [hBd]; exact fB
  have fT' : (nT : ℝ) ≤ (N : ℝ) ^ ((L.k xs : ℚ) : ℝ) := by rw [hnTd]; exact_mod_cast fT
  rw [← hsd] at fS
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = (N : ℝ) ^ ((E : ℚ) : ℝ) := ⟨_, rfl⟩
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hX1 : ((A * B * nT : ℕ) : ℝ) ≤ P := by
    push_cast
    have := mul_le_mul (mul_le_mul fA fB (by positivity) (by positivity)) fT' (by positivity)
      (by positivity)
    rw [sr2lvkdecs_rpow_mul hN1, sr2lvkdecs_rpow_mul hN1] at this
    rw [hP]; exact this.trans (sr2lvkdecs_rpow_le hN1 hE1)
  have hX2 : ((nT * (nT * sm) : ℕ) : ℝ) ≤ P := by
    push_cast
    have fS' : (sm : ℝ) ≤ (N : ℝ) ^ (((st.B - S.w xs - L.k xs : ℚ)) : ℝ) := by exact_mod_cast fS
    have := mul_le_mul fT' (mul_le_mul fT' fS' (by positivity) (by positivity)) (by positivity)
      (by positivity)
    rw [sr2lvkdecs_rpow_mul hN1, sr2lvkdecs_rpow_mul hN1, ← add_assoc] at this
    rw [hP]; exact this.trans (sr2lvkdecs_rpow_le hN1 hE2)
  refine ⟨hN1, ?_⟩
  rw [← hAd, ← hBd, ← hnTd, ← hsd]
  push_cast
  rw [hP] at hX1 hX2
  push_cast at hX1 hX2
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
# Projected wTups: the cost of a time of polylog shape (`ModSr2LayVisKindProjRamTuL`)

Prefix `sr2lvkptf`. `sr2lvkptf_cost_gen`: a time `T η N es ≤ cT · Λ^e · (A·B·nT + nT²·2^{FF+FO})`
with `Λ = lc (log₂ N + 1)` has `Sr2lvkpaCost` (budget `sr2lvkptf_budget`, TuK).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- **The cost of a time of polylog shape.** -/
theorem sr2lvkptf_cost_gen {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (T : ℚ → ℕ → List ℕ → ℕ)
    (hT : ∀ η : ℚ, 0 < η → η ≤ sr2LSlack ^ 2 / 16 → ∃ cT e N1 : ℕ, ∀ (N : ℕ) (es : List ℕ),
      N1 ≤ N → S.dom (es.map (srExchRate N)) →
      T η N es ≤ cT * (sr2lvkpefLc L W η * (Nat.log2 N + 1)) ^ e *
        (sr2lvkpefSA S η N es * sr2lvkpefSB S η N es * 2 ^ (sr2lvkpGd L W N es).nK +
          2 ^ (sr2lvkpGd L W N es).nK * (2 ^ (sr2lvkpGd L W N es).nK *
            2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO)))) :
    Sr2lvkpaCost S L W T := by
  intro η hη hηm
  obtain ⟨N0, hb⟩ := sr2lvkptf_budget hL hset hF hW hη hηm
  obtain ⟨cT, e, N1, hT'⟩ := hT η hη hηm
  refine ⟨max N0 N1, 2 * (cT : ℝ) * (4 * (sr2lvkpefLc L W η : ℝ)) ^ e, e, by positivity,
    fun N es hN hdom => ?_⟩
  obtain ⟨hN1, hsh⟩ := hb N es (le_of_max_le_left hN) hdom
  have hTn := hT' N es (le_of_max_le_right hN) hdom
  obtain ⟨Sh, hSh⟩ : ∃ x : ℕ, x = sr2lvkpefSA S η N es * sr2lvkpefSB S η N es *
      2 ^ (sr2lvkpGd L W N es).nK + 2 ^ (sr2lvkpGd L W N es).nK * (2 ^ (sr2lvkpGd L W N es).nK *
        2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO)) := ⟨_, rfl⟩
  rw [← hSh] at hTn hsh
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = (N : ℝ) ^ ((sr2fsF (S.st (es.map (srExchRate N))) -
    S.d (es.map (srExchRate N)) + (sr2lvkpKη L W : ℚ) * η : ℚ) : ℝ) := ⟨_, rfl⟩
  rw [← hP] at hsh
  obtain ⟨Λ, hΛd⟩ : ∃ x : ℕ, x = sr2lvkpefLc L W η * (Nat.log2 N + 1) := ⟨_, rfl⟩
  rw [← hΛd] at hTn
  obtain ⟨lc, hlc⟩ : ∃ x : ℕ, x = sr2lvkpefLc L W η := ⟨_, rfl⟩
  rw [← hlc] at hΛd
  rw [← hlc]
  obtain ⟨Lr, hLr⟩ : ∃ x : ℝ, x = Real.log (N : ℝ) + 1 := ⟨_, rfl⟩
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hLr1 : 1 ≤ Lr := by have := Real.log_nonneg hN1r; rw [hLr]; linarith
  have hΛr : (Λ : ℝ) ≤ 4 * (lc : ℝ) * Lr := by
    have h1 : (Λ : ℝ) = (lc : ℝ) * ((Nat.log2 N : ℕ) + 1) := by rw [hΛd]; push_cast; ring
    have h2 := sr2lvkdecs_log2 hN1
    have h3 : (0 : ℝ) ≤ lc := Nat.cast_nonneg _
    rw [h1, show 4 * (lc : ℝ) * Lr = (lc : ℝ) * (4 * Lr) by ring]
    exact mul_le_mul_of_nonneg_left (by rw [hLr]; exact h2) h3
  have hTr : ((T η N es : ℕ) : ℝ) ≤ (cT : ℝ) * (Λ : ℝ) ^ e * (Sh : ℝ) := by
    exact_mod_cast hTn
  have h0 : (0 : ℝ) ≤ Λ := Nat.cast_nonneg _
  have hΛe : (Λ : ℝ) ^ e ≤ (4 * (lc : ℝ)) ^ e * Lr ^ e := by
    rw [← mul_pow]; exact pow_le_pow_left₀ h0 hΛr e
  have hc0 : (0 : ℝ) ≤ cT := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ Sh := Nat.cast_nonneg _
  have hm : (cT : ℝ) * (Λ : ℝ) ^ e * (Sh : ℝ) ≤
      (cT : ℝ) * ((4 * (lc : ℝ)) ^ e * Lr ^ e) * (2 * P) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hΛe hc0) hsh hS0 (by positivity)
  refine hTr.trans (hm.trans (le_of_eq ?_))
  unfold sr2lcPow
  rw [← hP, ← hLr]
  ring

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
# Projected wTups: the run-bundle theorem (`ModSr2LayVisKindProjRamTuM`)

Prefix `sr2lvkptf`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The shape of the total time. -/
theorem sr2lvkptf_T_shape {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2LSlack ^ 2 / 16) (TAu : ℚ → ℕ → List ℕ → ℕ) (cA e N1 : ℕ)
    (hA : ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
        TAu η N es ≤ cA * (sr2lvkpefLc L W η * (Nat.log2 N + 1)) ^ e *
          (sr2lvkpefSA S η N es * sr2lvkpefSB S η N es * 2 ^ (sr2lvkpGd L W N es).nK +
            2 ^ (sr2lvkpGd L W N es).nK * (2 ^ (sr2lvkpGd L W N es).nK *
              2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO)))) :
    ∃ cT e' N2 : ℕ, ∀ (N : ℕ) (es : List ℕ), N2 ≤ N → S.dom (es.map (srExchRate N)) →
      sr2lvkpefT S L W η N es + TAu η N es + 30 ≤
        cT * (sr2lvkpefLc L W η * (Nat.log2 N + 1)) ^ e' *
          (sr2lvkpefSA S η N es * sr2lvkpefSB S η N es * 2 ^ (sr2lvkpGd L W N es).nK +
            2 ^ (sr2lvkpGd L W N es).nK * (2 ^ (sr2lvkpGd L W N es).nK *
              2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO))) := by
  have hη1 : η ≤ 1 := by
    have : sr2LSlack ^ 2 / 16 ≤ 1 := by sr2_slack
    linarith
  refine ⟨10000 + cA + 30, e + 4, max N1 1, fun N es hN hdom => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  have hE := sr2lvkpef_l hL hW hη.le hη1 hN1 hdom'
  have hAu := hA N es (le_of_max_le_left hN) hdom
  obtain ⟨Sh, hSh⟩ : ∃ x : ℕ, x = sr2lvkpefSA S η N es * sr2lvkpefSB S η N es *
      2 ^ (sr2lvkpGd L W N es).nK + 2 ^ (sr2lvkpGd L W N es).nK * (2 ^ (sr2lvkpGd L W N es).nK *
        2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO)) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ x : ℕ, x = sr2lvkpefLc L W η * (Nat.log2 N + 1) := ⟨_, rfl⟩
  rw [← hSh, ← hΛ] at hAu ⊢
  rw [← hΛ, ← hSh] at hE
  have hSh1 : 1 ≤ Sh := by
    rw [hSh]
    have h1 : 1 ≤ 2 ^ (sr2lvkpGd L W N es).nK := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO) :=
      Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ (sr2lvkpGd L W N es).nK * (2 ^ (sr2lvkpGd L W N es).nK *
        2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO)) :=
      Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    omega
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ]
    have : 1 ≤ sr2lvkpefLc L W η := by unfold sr2lvkpefLc; omega
    exact Nat.mul_pos (by omega) (by omega)
  have p4 : Λ ^ 4 ≤ Λ ^ (e + 4) := Nat.pow_le_pow_right hΛ1 (by omega)
  have pe : Λ ^ e ≤ Λ ^ (e + 4) := Nat.pow_le_pow_right hΛ1 (by omega)
  have q0 : 1 ≤ Λ ^ (e + 4) := Nat.one_le_pow _ _ hΛ1
  have hE' : sr2lvkpefT S L W η N es ≤ 10000 * (Λ ^ (e + 4) * Sh) := by
    refine hE.trans ?_
    have : Λ * (Λ * (Λ * Λ)) = Λ ^ 4 := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p4)
  have hA' : TAu η N es ≤ cA * (Λ ^ (e + 4) * Sh) := by
    refine hAu.trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pe)
  have h30 : 30 ≤ 30 * (Λ ^ (e + 4) * Sh) := Nat.le_mul_of_pos_right _ (Nat.mul_pos q0 hSh1)
  calc _ ≤ 10000 * (Λ ^ (e + 4) * Sh) + cA * (Λ ^ (e + 4) * Sh) + 30 * (Λ ^ (e + 4) * Sh) := by
        omega
    _ = _ := by ring

/-- **Adding a time of real-exponent shape**: `Sr2lvkpaCost` is stable under adding `T2` with
`T2 ≤ cA · (lc (log₂ N + 1))⁴ · N^E`. -/
theorem sr2lvkptf_cost_add {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    {T1 T2 : ℚ → ℕ → List ℕ → ℕ} (h1 : Sr2lvkpaCost S L W T1)
    (h2 : ∀ η : ℚ, 0 < η → η ≤ sr2LSlack ^ 2 / 16 → ∃ cA N1 : ℕ, ∀ (N : ℕ) (es : List ℕ),
      N1 ≤ N → S.dom (es.map (srExchRate N)) →
        ((T2 η N es : ℕ) : ℝ) ≤ (cA : ℝ) * ((sr2lvkpefLc L W η * (Nat.log2 N + 1) : ℕ) : ℝ) ^ 4 *
          (N : ℝ) ^ ((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
            (sr2lvkpKη L W : ℚ) * η : ℚ) : ℝ)) :
    Sr2lvkpaCost S L W (fun η N es => T1 η N es + T2 η N es) := by
  intro η hη hηm
  obtain ⟨N0, C, K, hC, h⟩ := h1 η hη hηm
  obtain ⟨cA, N1, h2'⟩ := h2 η hη hηm
  refine ⟨max (max N0 N1) 1, C + (cA : ℝ) * (4 * (sr2lvkpefLc L W η : ℝ)) ^ 4, max K 4,
    by positivity, fun N es hN hdom => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hA := h N es (le_of_max_le_left (le_of_max_le_left hN)) hdom
  have hB := h2' N es (le_of_max_le_right (le_of_max_le_left hN)) hdom
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨Lr, hLr⟩ : ∃ x : ℝ, x = Real.log (N : ℝ) + 1 := ⟨_, rfl⟩
  have hLr1 : 1 ≤ Lr := by have := Real.log_nonneg hN1r; rw [hLr]; linarith
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = (N : ℝ) ^ ((sr2fsF (S.st (es.map (srExchRate N))) -
    S.d (es.map (srExchRate N)) + (sr2lvkpKη L W : ℚ) * η : ℚ) : ℝ) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold sr2lcPow at hA ⊢
  rw [← hP, ← hLr] at hA ⊢
  rw [← hP] at hB
  obtain ⟨lc, hlc⟩ : ∃ x : ℕ, x = sr2lvkpefLc L W η := ⟨_, rfl⟩
  rw [← hlc] at hB ⊢
  have hΛr : (((lc * (Nat.log2 N + 1) : ℕ)) : ℝ) ≤ 4 * (lc : ℝ) * Lr := by
    have h1 : (((lc * (Nat.log2 N + 1) : ℕ)) : ℝ) = (lc : ℝ) * ((Nat.log2 N : ℕ) + 1) := by
      push_cast; ring
    have h2 := sr2lvkdecs_log2 hN1
    have h3 : (0 : ℝ) ≤ lc := Nat.cast_nonneg _
    rw [h1, show 4 * (lc : ℝ) * Lr = (lc : ℝ) * (4 * Lr) by ring]
    exact mul_le_mul_of_nonneg_left (by rw [hLr]; exact h2) h3
  have h0 : (0 : ℝ) ≤ (((lc * (Nat.log2 N + 1) : ℕ)) : ℝ) := Nat.cast_nonneg _
  have hΛ4 : (((lc * (Nat.log2 N + 1) : ℕ)) : ℝ) ^ 4 ≤ (4 * (lc : ℝ)) ^ 4 * Lr ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ h0 (by linarith) 4
  have hK1 : Lr ^ K ≤ Lr ^ (max K 4) := pow_le_pow_right₀ hLr1 (le_max_left _ _)
  have hK2 : Lr ^ 4 ≤ Lr ^ (max K 4) := pow_le_pow_right₀ hLr1 (le_max_right _ _)
  have hcA : (0 : ℝ) ≤ cA := Nat.cast_nonneg _
  have hT : ((T1 η N es + T2 η N es : ℕ) : ℝ) = (T1 η N es : ℝ) + (T2 η N es : ℝ) := by push_cast; ring
  rw [hT]
  have e1 : C * Lr ^ K * P ≤ C * Lr ^ (max K 4) * P :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1 hC) hP0
  have e2 : (cA : ℝ) * (((lc * (Nat.log2 N + 1) : ℕ)) : ℝ) ^ 4 * P ≤
      (cA : ℝ) * ((4 * (lc : ℝ)) ^ 4 * Lr ^ (max K 4)) * P := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΛ4.trans ?_) hcA) hP0
    exact mul_le_mul_of_nonneg_left hK2 (by positivity)
  nlinarith [e1, e2, hA, hB]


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
# Dense visible kind RAM: the wTups core (`ModSr2LayVisKindDenseRamTuC`)

Prefix `sr2lvkdtu`. The dense wTups front block `sr2lvkdtuCodeA nb m b iDiv` (13 procedures,
entry `b`): the top body (forwarder), the core body, the dense G library `sr2lvkdwfGLib` (at
`b + 2`). `srLog2` sits at `iLog`, `srDivNat` at `iDiv`; the tuple adapter is called at `b + 13`.

The core body (args: the 14 `sr2lcArgs`, then `PB, FR, PH, TUP`; locals `18 PG, 19 SCR, 20 Wb`):
the G procedure at `PG = PB + sr2lvkdtLen nb` (as in `sr2lvkdec_meets`), `Wb = nK + Bt +
log₂(numR + numJ + nP) + 1` (`sr2lvkdwfWb`), then the adapter with `sr2lcArgs ++ [PH, TUP, PG,
Wb, SCR]` (`sr2lvkptuAArgs`).

**`sr2lvkdtu_core`** takes the adapter as the hypothesis `Sr2lvkdtuAd`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The core body. -/
def sr2lvkdtuBody (nb iGp iLog iA : ℕ) : Stmt :=
  .set 18 (v 14 +' k (sr2lvkdtLen nb)) ;;
  .call iGp [v 14, v 15, v 18] 19 ;;
  .call iLog [v 1 +' v 3 +' v 11] 20 ;;
  .set 20 (M (v 14 +' k 4) +' M (v 14 +' k (sr2lvkdtE nb)) +' v 20 +' k 1) ;;
  .call iA [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13,
    v 16, v 17, v 18, v 20, v 19] 0

/-- **The dense wTups front block** (entry `b`, 13 procedures; the adapter goes at `b + 13`). -/
def sr2lvkdtuCodeA (nb m b iDiv iLog : ℕ) : List Stmt :=
  [sr2lvkptuTop m (b + 1), sr2lvkdtuBody nb (b + 2) iLog (b + 13)] ++ sr2lvkdwfGLib nb (b + 2) iDiv

theorem sr2lvkdtu_codeA_len (nb m b iDiv iLog : ℕ) :
    (sr2lvkdtuCodeA nb m b iDiv iLog).length = 13 := by
  simp [sr2lvkdtuCodeA, sr2lvkdwfGLib]

/-- **The dense adapter hypothesis**: from any memory `μ'` that agrees with `μ` outside
`[PG, PG + len)` and holds the geometry at `PG = PB + sr2lvkdtLen nb`, the procedure at `iA`
writes `tups` in `[TUP, TEND)`, `TEND ≤ PB`, within time `TA`, keeping the cells below `TUP`. -/
def Sr2lvkdtuAd (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ)
    (lim : Limits) (Q : Program) (iA d : ℕ) {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (POOL SLOTS PH TUP PB : ℕ)
    (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2)
    (tups : List (Sr2Tup numR numJ w nP)) (TA : ℕ) : Prop :=
  ∀ μ' : ℕ → ℤ,
    (∀ a, a < PB + sr2lvkdtLen L.nb ∨
        PB + sr2lvkdtLen L.nb + sr2lvkdgpLen (sr2lvkdGeoOf L W N es) ≤ a → μ' a = μ a) →
    Sr2lkrlParLoc μ' (PB + sr2lvkdtLen L.nb)
      (PB + sr2lvkdtLen L.nb + sr2lvkdgpLen (sr2lvkdGeoOf L W N es))
      ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))
      (fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)) L.nb →
    Sr2lvkdgpTabs μ' (PB + sr2lvkdtLen L.nb) (sr2lvkdGeoOf L W N es) →
    Meets lim Q iA d
      (sr2lvkptuAArgs csr N nP POOL SLOTS PH TUP (PB + sr2lvkdtLen L.nb)
        (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP)
        (PB + sr2lvkdtLen L.nb + sr2lvkdgpLen (sr2lvkdGeoOf L W N es))) μ' TA
      (fun res μ'' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ PB ∧
        Sr2TupMemLoc μ'' TUP TEND tups ∧ ∀ a < TUP, μ'' a = μ' a)

/-- The time of the core body. -/
def sr2lvkdtuT {nb : ℕ} (G : Sr2lvkdGeo nb) (numR numJ nP TA : ℕ) : ℕ :=
  sr2lvkdgpT G + srLog2Steps (numR + numJ + nP) + TA + 100

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
/-- The dense wTups core body. -/
theorem sr2lvkdtu_inner {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es))
    {lim : Limits} {Q : Program} {b dp m iDiv iLog : ℕ}
    (hQ : ∀ i < 13, Q[b + i]? = (sr2lvkdtuCodeA L.nb m b iDiv iLog)[i]?)
    (hdv : Q[iDiv]? = some srDivNatBody) (hlg : Q[iLog]? = some srLog2Body)
    (hd : dp + 11 < lim.depth)
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {POOL SLOTS FR PH TUP PB TA : ℕ}
    (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2)
    {tups : List (Sr2Tup numR numJ w nP)}
    (hseg : Seg μ PB (sr2lvkdqPar L W η N es))
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hFR : FR + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt ≤ PB)
    (hTP : TUP ≤ PB) (hP0 : 0 < nP)
    (hsp : PB + sr2lvkdtLen L.nb + sr2lvkdgpLen (sr2lvkdGeoOf L W N es) ≤ lim.space)
    (hwG : (lim.space : ℤ) + 2 * 2 ^ ((sr2lvkdGeoOf L W N es).Bt + 1) +
      ((sr2lvkdGeoOf L W N es).nc + 1) * (sr2lvkdGeoOf L W N es).Bt +
      ((sr2lvkdGeoOf L W N es).nc + 1) + 1 ≤ lim.word)
    (hwF : (((2 * sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP + 3) *
      2 ^ (2 * sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP + 2) : ℕ) : ℤ) +
      (lim.space : ℤ) ≤ lim.word)
    (hA : Sr2lvkdtuAd L W N es lim Q (b + 13) (dp + 1) csr POOL SLOTS PH TUP PB φ tups TA) :
    Meets lim Q (b + 1) dp
      [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), (csr.T_TAB : ℤ),
        (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (csr.L_OFF : ℤ), (csr.L_VAL : ℤ),
        (nP : ℤ), (POOL : ℤ), (SLOTS : ℤ), (PB : ℤ), (FR : ℤ), (PH : ℤ), (TUP : ℤ)] μ
      (sr2lvkdtuT (sr2lvkdGeoOf L W N es) numR numJ nP TA)
      (fun res μ' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ PB ∧
        Sr2TupMemLoc μ' TUP TEND tups ∧ ∀ a < TUP, μ' a = μ a) := by
  have gQ : ∀ i (hi : i < 13), Q[b + i]? = some ((sr2lvkdtuCodeA L.nb m b iDiv iLog)[i]'(by
      rw [sr2lvkdtu_codeA_len]; exact hi)) :=
    fun i hi => by rw [hQ i hi, List.getElem?_eq_getElem]
  have hp : Q[b + 1]? = some (sr2lvkdtuBody L.nb (b + 2) iLog (b + 13)) := gQ 1 (by norm_num)
  have gG : ∀ i (hi : i < 11), Q[b + 2 + i]? =
      some ((sr2lvkdwfGLib L.nb (b + 2) iDiv)[i]'(by simp [sr2lvkdwfGLib]; omega)) :=
    fun i hi => by
      rw [show b + 2 + i = b + (2 + i) by omega, gQ (2 + i) (by omega)]
      simp [sr2lvkdtuCodeA, Nat.add_comm 2 i]
  have q0 : Q[b + 2]? = some (sr2lvkdgpBody L.nb (b + 2 + 1) (b + 2 + 2) (b + 2 + 3)) :=
    gG 0 (by norm_num)
  have q1 := gG 1 (by norm_num); have q2 := gG 2 (by norm_num); have q3 := gG 3 (by norm_num)
  have q4 := gG 4 (by norm_num); have q5 := gG 5 (by norm_num); have q6 := gG 6 (by norm_num)
  have q7 := gG 7 (by norm_num); have q8 := gG 8 (by norm_num); have q9 := gG 9 (by norm_num)
  have q10 := gG 10 (by norm_num)
  simp only [sr2lvkdwfGLib, List.getElem_cons_succ, List.getElem_cons_zero] at q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
  refine Meets.of_body hp ?_
  unfold sr2lvkdtuBody sr2lvkdtuT
  unfold Sr2lvkdtuAd at hA
  have V := sr2lvkdpa_vals hL W hη hdom hseg
  have hgeo := sr2lvkdpa_at hL W hη hdom hseg
  have hnb := hL.nb_pos
  have hbits := sr2lvkdbt_bits φ hdig
  set X := sr2lveWordN φ with hX
  have hsp0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hwF
  obtain ⟨PG, hPG⟩ : ∃ x, x = PB + sr2lvkdtLen L.nb := ⟨_, rfl⟩
  have hPGz : (PG : ℤ) = PB + ((sr2lvkdtLen L.nb : ℕ) : ℤ) := by rw [hPG]; push_cast; ring
  rw [← hPG] at hsp hA
  have hPGs : (PG : ℤ) ≤ lim.space := by
    exact_mod_cast (show PG ≤ lim.space by omega)
  light_set (PG : ℤ) using hPGz
  -- the geometry
  have hLen : sr2lvkdgpLen (sr2lvkdGeoOf L W N es) = 11 + sr2lvkdtlTT (sr2lvkdGeoOf L W N es).nT
      (sr2lvkdGeoOf L W N es).NF (sr2lvkdGeoOf L W N es).NO +
      (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).nT * L.nb +
      ((sr2lvkdGeoOf L W N es).Bt + 1) * ((sr2lvkdGeoOf L W N es).Bt + 1) := rfl
  have hnn : (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).nT ≤
      (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).nT * L.nb :=
    Nat.le_mul_of_pos_right _ hnb
  have hGp := sr2lvkdgp_meets (lim := lim) (P := Q) (d := dp + 1) q0 q1 q2 q3 q4 q5 q6 hdv q7 q8
    q9 q10 (by omega) (μ := μ) (G := sr2lvkdGeoOf L W N es) (X := X) (PB := PB) (FR := FR)
    (PG := PG) hgeo hbits (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (by omega)
    (by omega) (by rw [hLen] at hsp; omega) hwG
  light_call hGp with r1 μ1 ⟨rfl, hPL, hk1, hTabs⟩
  have hk1' : ∀ a < PG, μ1 a = μ a := fun a ha => hk1 a (Or.inl ha)
  -- Wb
  obtain ⟨n0, hn0⟩ : ∃ x, x = numR + numJ + nP := ⟨_, rfl⟩
  obtain ⟨Wb, hWb⟩ : ∃ x, x = sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP := ⟨_, rfl⟩
  rw [← hWb] at hwF hA
  have eWb : Wb = (sr2lvkdGeoOf L W N es).nK + (sr2lvkdGeoOf L W N es).Bt + Nat.log2 n0 + 1 := by
    rw [hWb, hn0]; rfl
  have hn0lt : n0 < 2 ^ (Nat.log2 n0 + 1) := Nat.lt_log2_self
  have h2W : 2 ^ (Nat.log2 n0 + 1) ≤ 2 ^ Wb := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn0z : ((2 * n0 + 2 : ℕ) : ℤ) ≤ lim.word := by
    have e1 : 2 * n0 + 2 ≤ 2 ^ (Wb + 1) := by rw [pow_succ]; omega
    have e2 : 2 ^ (Wb + 1) ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have : ((2 * n0 + 2 : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast e1.trans e2
    linarith
  have hLg := srLog2_meets (lim := lim) (P := Q) (d := dp + 1) (n := n0) (μ := μ1) hlg
    (by rw [hn0]; omega) hn0z
  have hn0e : ((numR : ℤ) + numJ + nP) = (n0 : ℤ) := by rw [hn0]; push_cast; ring
  rw [← hn0]
  light_call hLg using hn0e with r2 μ2 ⟨rfl, rfl⟩
  have hEl : sr2lvkdtE L.nb + 18 ≤ sr2lvkdtLen L.nb := by unfold sr2lvkdtLen; omega
  have nK1 : μ2 (PB + 4) = ((sr2lvkdGeoOf L W N es).nK : ℤ) := by
    rw [hk1' _ (by omega)]; exact V.nK
  have nK2 := sr2lvkdfp_ld (μ := μ2) (a := (PB : ℤ) + 4) (b := PB + 4) (by push_cast; ring) nK1
  have bt1 : μ2 (PB + sr2lvkdtE L.nb) = ((sr2lvkdGeoOf L W N es).Bt : ℤ) := by
    rw [hk1' _ (by omega)]; exact V.bt
  have bt2 := sr2lvkdfp_ld (μ := μ2) (a := (PB : ℤ) + ((sr2lvkdtE L.nb : ℕ) : ℤ))
    (b := PB + sr2lvkdtE L.nb) (by push_cast; ring) bt1
  have hWbz : (Wb : ℤ) = ((sr2lvkdGeoOf L W N es).nK : ℤ) + (sr2lvkdGeoOf L W N es).Bt +
      (Nat.log2 n0 : ℤ) + 1 := by rw [eWb]; push_cast; ring
  have hWbw : (Wb : ℤ) ≤ lim.word := by
    have : Wb < 2 ^ Wb := Nat.lt_two_pow_self
    have e2 : 2 ^ Wb ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    have : (Wb : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast (this.le.trans e2)
    linarith
  light_set (Wb : ℤ) using nK2, nK1, bt2, bt1, hWbz
  -- the adapter
  have hAd := hA μ2 hk1 hPL hTabs
  unfold sr2lvkptuAArgs at hAd
  light_call hAd with r3 μ3 ⟨TEND, hr3, hT1, hT2, hloc, hk3⟩
  exact ⟨TEND, hr3, hT1, hT2, hloc, fun a ha => (hk3 a ha).trans (hk1' a (by omega))⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The top forwarder** `sr2lvkptuTop`: a run of the inner body at `b + 1` on the explicit
argument list is a run of the top at `b` on `sr2lcArgs ++ [FR, PH, TUP] ++ es ++ [PB]`. -/
theorem sr2lvkdtu_fwd {lim : Limits} {Q : Program} {b dp m : ℕ}
    (q0 : Q[b]? = some (sr2lvkptuTop m (b + 1))) (hd : dp < lim.depth)
    {numR numI numJ w nP N : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {POOL SLOTS FR PH TUP PB T : ℕ} (es : List ℕ) (hm : es.length = m)
    {R : ℤ → (ℕ → ℤ) → Prop}
    (hin : Meets lim Q (b + 1) (dp + 1)
      [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), (csr.T_TAB : ℤ),
        (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (csr.L_OFF : ℤ), (csr.L_VAL : ℤ),
        (nP : ℤ), (POOL : ℤ), (SLOTS : ℤ), (PB : ℤ), (FR : ℤ), (PH : ℤ), (TUP : ℤ)] μ T R) :
    Meets lim Q b dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)]) μ (T + 50) R := by
  refine Meets.of_body q0 ?_
  unfold sr2lvkptuTop
  set vals := sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
    es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)] with hvals
  have h14 := sr2lkrw_args_len csr N nP POOL SLOTS
  have fA : ∀ i < 14, frame vals i = (sr2lcArgs csr N nP POOL SLOTS).getD i 0 := fun i hi => by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
  have hFR' : frame vals 14 = (FR : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
    simp
  have hPH : frame vals 15 = (PH : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
    simp
  have hTU : frame vals 16 = (TUP : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
    simp
  have hPBv : frame vals (17 + m) = (PB : ℤ) := by
    simp only [frame, List.getD_eq_getElem?_getD]
    rw [hvals, List.getElem?_append_right (by simp [h14, hm]; omega)]
    simp [h14, hm]
    rw [show 17 + m - (14 + (m + 1 + 1 + 1)) = 0 by omega]; rfl
  have f0 : frame vals 0 = (N : ℤ) := by rw [fA 0 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g0 : vals[0]?.getD 0 = (N : ℤ) := by simpa [frame] using f0
  have f1 : frame vals 1 = (numR : ℤ) := by rw [fA 1 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g1 : vals[1]?.getD 0 = (numR : ℤ) := by simpa [frame] using f1
  have f2 : frame vals 2 = (numI : ℤ) := by rw [fA 2 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g2 : vals[2]?.getD 0 = (numI : ℤ) := by simpa [frame] using f2
  have f3 : frame vals 3 = (numJ : ℤ) := by rw [fA 3 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g3 : vals[3]?.getD 0 = (numJ : ℤ) := by simpa [frame] using f3
  have f4 : frame vals 4 = ((2 ^ w : ℕ) : ℤ) := by rw [fA 4 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g4 : vals[4]?.getD 0 = ((2 ^ w : ℕ) : ℤ) := by simpa [frame] using f4
  have f5 : frame vals 5 = (csr.T_TAB : ℤ) := by rw [fA 5 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g5 : vals[5]?.getD 0 = (csr.T_TAB : ℤ) := by simpa [frame] using f5
  have f6 : frame vals 6 = (csr.E_OFF : ℤ) := by rw [fA 6 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g6 : vals[6]?.getD 0 = (csr.E_OFF : ℤ) := by simpa [frame] using f6
  have f7 : frame vals 7 = (csr.E_I : ℤ) := by rw [fA 7 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g7 : vals[7]?.getD 0 = (csr.E_I : ℤ) := by simpa [frame] using f7
  have f8 : frame vals 8 = (csr.E_D : ℤ) := by rw [fA 8 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g8 : vals[8]?.getD 0 = (csr.E_D : ℤ) := by simpa [frame] using f8
  have f9 : frame vals 9 = (csr.L_OFF : ℤ) := by rw [fA 9 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g9 : vals[9]?.getD 0 = (csr.L_OFF : ℤ) := by simpa [frame] using f9
  have f10 : frame vals 10 = (csr.L_VAL : ℤ) := by rw [fA 10 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g10 : vals[10]?.getD 0 = (csr.L_VAL : ℤ) := by simpa [frame] using f10
  have f11 : frame vals 11 = (nP : ℤ) := by rw [fA 11 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g11 : vals[11]?.getD 0 = (nP : ℤ) := by simpa [frame] using f11
  have f12 : frame vals 12 = (POOL : ℤ) := by rw [fA 12 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g12 : vals[12]?.getD 0 = (POOL : ℤ) := by simpa [frame] using f12
  have f13 : frame vals 13 = (SLOTS : ℤ) := by rw [fA 13 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g13 : vals[13]?.getD 0 = (SLOTS : ℤ) := by simpa [frame] using f13
  have hPBv2 : vals[17 + m]?.getD 0 = (PB : ℤ) := by simpa [frame] using hPBv
  have ghFR : vals[14]?.getD 0 = (FR : ℤ) := by simpa [frame] using hFR'
  have ghPH : vals[15]?.getD 0 = (PH : ℤ) := by simpa [frame] using hPH
  have ghTU : vals[16]?.getD 0 = (TUP : ℤ) := by simpa [frame] using hTU
  light_head
  refine Ends.callToThen hin ?_ ?_ ?_ ?_
  · rintro r μ' hpost; light_skip; exact hpost
  · light_side [hPBv, hPBv2, hFR', hPH, hTU, ghFR, ghPH, ghTU, f0, g0, f1, g1, f2, g2, f3, g3, f4, g4, f5, g5, f6, g6, f7, g7, f8, g8, f9, g9, f10, g10, f11, g11, f12, g12, f13, g13]
  · omega
  · light_time [hPBv, hPBv2, hFR', hPH, hTU, ghFR, ghPH, ghTU, f0, g0, f1, g1, f2, g2, f3, g3, f4, g4, f5, g5, f6, g6, f7, g7, f8, g8, f9, g9, f10, g10, f11, g11, f12, g12, f13, g13]


/-- **The dense wTups core** (top + body). -/
theorem sr2lvkdtu_core {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es))
    {lim : Limits} {Q : Program} {b dp m iDiv iLog : ℕ}
    (hQ : ∀ i < 13, Q[b + i]? = (sr2lvkdtuCodeA L.nb m b iDiv iLog)[i]?)
    (hdv : Q[iDiv]? = some srDivNatBody) (hlg : Q[iLog]? = some srLog2Body)
    (hd : dp + 12 < lim.depth) (hm : es.length = m)
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {POOL SLOTS FR PH TUP PB TA : ℕ}
    (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2)
    {tups : List (Sr2Tup numR numJ w nP)}
    (hseg : Seg μ PB (sr2lvkdqPar L W η N es))
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hFR : FR + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt ≤ PB)
    (hTP : TUP ≤ PB) (hP0 : 0 < nP)
    (hsp : PB + sr2lvkdtLen L.nb + sr2lvkdgpLen (sr2lvkdGeoOf L W N es) ≤ lim.space)
    (hwG : (lim.space : ℤ) + 2 * 2 ^ ((sr2lvkdGeoOf L W N es).Bt + 1) +
      ((sr2lvkdGeoOf L W N es).nc + 1) * (sr2lvkdGeoOf L W N es).Bt +
      ((sr2lvkdGeoOf L W N es).nc + 1) + 1 ≤ lim.word)
    (hwF : (((2 * sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP + 3) *
      2 ^ (2 * sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP + 2) : ℕ) : ℤ) +
      (lim.space : ℤ) ≤ lim.word)
    (hA : Sr2lvkdtuAd L W N es lim Q (b + 13) (dp + 2) csr POOL SLOTS PH TUP PB φ tups TA) :
    Meets lim Q b dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)]) μ
      (sr2lvkdtuT (sr2lvkdGeoOf L W N es) numR numJ nP TA + 50)
      (fun res μ' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ PB ∧
        Sr2TupMemLoc μ' TUP TEND tups ∧ ∀ a < TUP, μ' a = μ a) := by
  have q0 : Q[b]? = some (sr2lvkptuTop m (b + 1)) := by
    have h0 := hQ 0 (by norm_num)
    simpa [sr2lvkdtuCodeA] using h0
  exact sr2lvkdtu_fwd q0 (by omega) csr es hm
    (sr2lvkdtu_inner hL W hη hdom hQ hdv hlg (by omega) csr φ hseg hdig hFR hTP hP0 hsp hwG hwF
      hA)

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
# Dense visible kind RAM: the wTups package from a run bundle (`ModSr2LayVisKindDenseRamTuP`)

Prefix `sr2lvkdtu`. The dense wTups package has code
`sr2lvkdtuCodeA L.nb m b (nl + 1) nl ++ adc nl b`: the front block (ModSr2LayVisKindDenseRamTuC;
`srLog2` at `nl`, `srDivNat` at `nl + 1`) and the tuple adapter's code at `b + 13`.
`sr2lvkdtu_field` gives the `Sr2lvkdamTuC` field from a **run bundle** `Sr2lvkdtuRun` (a
restricted space `Sp` in which `sr2lvkdtu_core` applies, and the adapter hypothesis
`Sr2lvkdtuAd` at `Sp`); `sr2lvkdtu_of_run` gives the package.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The run bundle of the dense wTups package** at `η`, for the adapter code `adc nl b`. -/
def Sr2lvkdtuRun (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (adc : ℕ → ℕ → List Stmt) (need : List ℕ → Need) (T : ℕ → List ℕ → ℕ) (c0 d0 : ℕ) :
    Prop :=
  ∀ (Q : Program) (nl base : ℕ), Sr2lvkdamAt Q nl (base + 13) (adc nl base) →
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR PH TUP c d : ℕ)
    (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2)
    (ξ : ℕ → ZMod (2 ^ w)),
    c0 ≤ c → d0 ≤ d → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP →
    (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
    FR + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt ≤ TUP →
    Sr2lcPhasesAt μ PH ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ξ →
    PH + ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ≤ TUP →
    Seg μ (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (sr2lvkdqPar L W η N es) →
    (need (sr2lkrwPs N numR numI numJ w)).Ok lim
      (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkdqNp L.nb) dp →
    ∃ (Sp TA : ℕ), Sp ≤ lim.space ∧ dp + 12 < lim.depth ∧
      TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkdtLen L.nb +
        sr2lvkdgpLen (sr2lvkdGeoOf L W N es) ≤ Sp ∧
      (Sp : ℤ) + 2 * 2 ^ ((sr2lvkdGeoOf L W N es).Bt + 1) +
        ((sr2lvkdGeoOf L W N es).nc + 1) * (sr2lvkdGeoOf L W N es).Bt +
        ((sr2lvkdGeoOf L W N es).nc + 1) + 1 ≤ lim.word ∧
      (((2 * sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP + 3) *
        2 ^ (2 * sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP + 2) : ℕ) : ℤ) +
        (Sp : ℤ) ≤ lim.word ∧
      Sr2lvkdtuAd L W N es { lim with space := Sp } Q (base + 13) (dp + 2) csr POOL SLOTS PH TUP
        (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) φ
        ((sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ) TA ∧
      sr2lvkdtuT (sr2lvkdGeoOf L W N es) numR numJ nP TA + 50 ≤ T N es

set_option maxHeartbeats 4000000 in
/-- **The dense wTups field** from a run bundle. -/
theorem sr2lvkdtu_field {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 < η) {m : ℕ} (har : Sr2Arity S m)
    {adc : ℕ → ℕ → List Stmt} {need : List ℕ → Need} {T : ℕ → List ℕ → ℕ} {c0 d0 : ℕ}
    (X : Sr2lvkdtuRun S L W η adc need T c0 d0) (Q : Program) (nl b : ℕ)
    (hAt : Sr2lvkdamAt Q nl b (sr2lvkdtuCodeA L.nb m b (nl + 1) nl ++ adc nl b)) (c d : ℕ)
    (hc : c0 ≤ c) (hd : d0 ≤ d) (N0 : ℕ) :
    Sr2lvkdamTuC S L W η Q b c d need T N0 := by
  intro lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ _hN0 hpre hpe hdig
    hFR hph hPH hseg hneed
  have hm : es.length = m := by simpa using har _ hpre.dom
  obtain ⟨hlg, hdv, hpw, hQ⟩ := hAt
  have hl := sr2lvkdtu_codeA_len L.nb m b (nl + 1) nl
  have hQ1 : ∀ i < 13, Q[b + i]? = (sr2lvkdtuCodeA L.nb m b (nl + 1) nl)[i]? := fun i hi => by
    rw [hQ i (by simp; omega), List.getElem?_append_left (by omega)]
  have hQA : Sr2lvkdamAt Q nl (b + 13) (adc nl b) := ⟨hlg, hdv, hpw, fun j hj => by
    rw [show b + 13 + j = b + (13 + j) by omega, hQ _ (by simp; omega),
      List.getElem?_append_right (by omega), hl]
    congr 1; omega⟩
  obtain ⟨Sp, TA, hSp, hdep, hsp, hwG, hwF, hA, hT⟩ :=
    X Q nl b hQA lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP c d φ ξ
      hc hd hpre hpe hdig hFR hph hPH hseg hneed
  have hP0 : 0 < nP := hpre.pool.2.2.2.1
  have hFR' : FR + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt ≤ TUP := hFR
  have hcore := sr2lvkdtu_core (S := S) hL W hη hpre.dom (lim := { lim with space := Sp })
    (Q := Q) (b := b) (dp := dp) hQ1 hdv hlg (by simpa using hdep) hm csr φ hseg hdig
    (by omega) (by omega) hP0 hsp hwG hwF hA
  refine (sr2lvkpae_restrict hSp hcore).mono hT ?_
  rintro r μ' ⟨⟨TEND, h1, h2, h3, h4, h5⟩, -⟩
  exact ⟨TEND, h1, h2, by omega, h4, h5⟩

/-- **The dense wTups package from a run bundle.** -/
theorem sr2lvkdtu_of_run {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {m : ℕ} (har : Sr2Arity S m) (adc : ℚ → ℕ → ℕ → List Stmt)
    (need : ℚ → List ℕ → Need) (T : ℚ → ℕ → List ℕ → ℕ) (c0 d0 : ℚ → ℕ)
    (hneed : ∀ η : ℚ, 0 < η → PolyNeedN (need η))
    (hrun : ∀ η : ℚ, 0 < η → η ≤ 1 → Sr2lvkdtuRun S L W η (adc η) (need η) (T η) (c0 η) (d0 η))
    (hcost : ∀ η : ℚ, 0 < η → η ≤ 1 → ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
      ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
        ((T η N es : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2lvkdamE S L W η N es)) :
    Nonempty (Sr2lvkdamPkg S L W (Sr2lvkdamTuC S L W)) :=
  ⟨{ code := fun η nl b => sr2lvkdtuCodeA L.nb m b (nl + 1) nl ++ adc η nl b
     c0 := c0, d0 := d0, T := T, need := need, hneed := hneed, N0 := fun _ => 0
     cost := hcost
     meets := fun η Q nl b hη hη1 hAt c d hc hd =>
       sr2lvkdtu_field hL W hη har (hrun η hη hη1) Q nl b hAt c d hc hd 0 }⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedVariables false in
def sr2lvkdtu_run.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hlam : Sr2LamImpl S L m)
    (hbd : Sr2DomBd S) (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hdense : ∀ j, (W j).proj = none) (_ :
    ∃ (adc : ℚ → ℕ → ℕ → List Stmt) (need : ℚ → List ℕ → Need)
      (T : ℚ → ℕ → List ℕ → ℕ) (c0 d0 : ℚ → ℕ),
      (∀ η : ℚ, 0 < η → PolyNeedN (need η)) ∧
      (∀ η : ℚ, 0 < η → η ≤ 1 → Sr2lvkdtuRun S L W η (adc η) (need η) (T η) (c0 η) (d0 η)) ∧
      (∀ η : ℚ, 0 < η → η ≤ 1 → ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
        ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
          ((T η N es : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2lvkdamE S L W η N es))) :
    Prop := True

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
# Projected wTups: the adapter width `u` (`ModSr2LayVisKindProjRamTuAd1`)

Prefix `sr2lvkptad`. The widths of the adapter call are polylogarithmic:
`sr2lvkptad_u`: `4 Wb + nb + 14 ≤ (nb + 22) Λ` and `w ≤ (nb + 22) Λ`, `Λ = lc (log₂ N + 1)`,
for `numR ≤ SA`, `numJ ≤ SB`, `nP ≤ numJ + 1`, `2^w ≤ 32 · size wo`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 4000000 in
/-- **The instance-free edge-writer width is at most `Λ`.** -/
theorem sr2lvkptad_Wb_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} {η : ℚ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {N : ℕ} {es : List ℕ}
    (hN : 1 ≤ N) (hdom : S.dom (sr2lvkdXs N es))
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) :
    sr2lvkpefWb S L W η N es ≤ sr2lvkpefLc L W η * (Nat.log2 N + 1) := by
  obtain ⟨hK, hNF, hNO, -⟩ := sr2lvkpef_lin2 hL W hη0 hdom
  obtain ⟨r1, r2, r3, r4⟩ := sr2lvkdecs_rates hL hW hdom hη0 hη1
  have hA := sr2lvkdecs_size_le hN r1 r2
  have hBs := sr2lvkdecs_size_le hN r3 r4
  have eWb : sr2lvkpefWb S L W η N es = (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF +
      sr2lvkpgiNO L W η N es + Nat.log2 (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2) + 1 :=
    rfl
  change sr2lvkpefSA S η N es ≤ _ at hA
  change sr2lvkpefSB S η N es ≤ _ at hBs
  obtain ⟨n, hn⟩ : ∃ x, x = Nat.log2 N := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ x, x = sr2lvkdecsC0 L := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ x, x = sr2lvkpefA L W η := ⟨_, rfl⟩
  obtain ⟨Cd, hCd⟩ : ∃ x, x = sr2lvkpefCd L W := ⟨_, rfl⟩
  have hlc : sr2lvkpefLc L W η = Cd + 4 * a + c0 + 8 := by
    unfold sr2lvkpefLc; rw [← hCd, ← ha, ← hc0]
  rw [← hc0] at hA hBs
  rw [← ha, ← hn] at hK hNF hNO
  have hN2 : N < 2 ^ (n + 1) := hn ▸ Nat.lt_log2_self
  have hP : N ^ c0 ≤ 2 ^ ((n + 1) * c0) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hN2.le _
  have hP1 : 1 ≤ 2 ^ ((n + 1) * c0) := Nat.one_le_two_pow
  have hsum : sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2 < 2 ^ ((n + 1) * c0 + 3) := by
    rw [pow_add]; omega
  have hlg : Nat.log2 (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2) < (n + 1) * c0 + 3 :=
    (Nat.log2_lt (by omega)).2 hsum
  rw [hlc, ← hn, eWb]
  have e : (Cd + 4 * a + c0 + 8) * (n + 1) = Cd * (n + 1) + a * (n + 1) + a * (n + 1) +
      a * (n + 1) + a * (n + 1) + c0 * (n + 1) + 8 * (n + 1) := by ring
  have f4 : (n + 1) * c0 = c0 * (n + 1) := mul_comm _ _
  rw [e]
  omega

/-- The adapter width is at most the edge-writer width plus one. -/
theorem sr2lvkptad_tuWb_le {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    {η : ℚ} {N : ℕ} {es : List ℕ} {numR numJ nP : ℕ} (hR : numR ≤ sr2lvkpefSA S η N es)
    (hJ : numJ ≤ sr2lvkpefSB S η N es) (hP : nP ≤ numJ + 1) :
    sr2lvkptuWb L W η N es numR numJ nP ≤ sr2lvkpefWb S L W η N es + 1 := by
  unfold sr2lvkptuWb sr2lvkpefWb
  have h1 : Nat.log2 (numR + numJ + nP + 1) ≤
      Nat.log2 (2 * (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2)) :=
    sr2lvkpef_log2_mono (by omega)
  have h2 : Nat.log2 (2 * (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2)) =
      Nat.log2 (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + 2) + 1 := by
    exact Nat.log2_two_mul (by omega)
  omega

set_option maxHeartbeats 4000000 in
/-- **The width `u`**: `4 Wb + nb + 14 ≤ (nb + 22) Λ` and `w ≤ (nb + 22) Λ`. -/
theorem sr2lvkptad_u {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) {N : ℕ} {es : List ℕ} (hN : 1 ≤ N) (hdom : S.dom (es.map (srExchRate N)))
    {numR numJ nP w : ℕ} (hR : numR ≤ sr2lvkpefSA S η N es) (hJ : numJ ≤ sr2lvkpefSB S η N es)
    (hP : nP ≤ numJ + 1) (hw : 2 ^ w ≤ 32 * srExpSizeExact N (S.w (es.map (srExchRate N)))) :
    4 * sr2lvkptuWb L W η N es numR numJ nP + L.nb + 14 ≤
        (L.nb + 22) * (sr2lvkpefLc L W η * (Nat.log2 N + 1)) ∧
      w ≤ (L.nb + 22) * (sr2lvkpefLc L W η * (Nat.log2 N + 1)) := by
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  have h1 := sr2lvkptad_Wb_le hL hη0 hη1 hN hdom' hW
  have h2 := sr2lvkptad_tuWb_le (S := S) (L := L) (W := W) (η := η) (N := N) (es := es) hR hJ hP
  have hLc : 8 ≤ sr2lvkpefLc L W η := by unfold sr2lvkpefLc; omega
  obtain ⟨n, hn⟩ : ∃ x, x = Nat.log2 N := ⟨_, rfl⟩
  rw [← hn] at h1 ⊢
  obtain ⟨Λ, hΛ⟩ : ∃ x, x = sr2lvkpefLc L W η * (n + 1) := ⟨_, rfl⟩
  rw [← hΛ] at h1 ⊢
  have hΛ8 : 8 * (n + 1) ≤ Λ := by rw [hΛ]; exact Nat.mul_le_mul_right _ hLc
  -- w
  obtain ⟨parent, t, -, inv⟩ := hset _ hdom'
  have hX0 := inv.X_nonneg; have hXw := inv.X_le; have hwl := inv.w_lt
  have hσ := sr2LSlack_pos
  have hw0 : (0 : ℚ) ≤ S.w (es.map (srExchRate N)) := by
    change 0 ≤ S.w (sr2lvkdXs N es); linarith
  have hw1 : S.w (es.map (srExchRate N)) ≤ ((1 : ℕ) : ℚ) := by
    change S.w (sr2lvkdXs N es) ≤ _; push_cast; linarith
  have hsz := sr2lvkdecs_size_le (c := 1) hN (r := S.w (es.map (srExchRate N))) hw0 hw1
  have hw2 : 2 ^ w < 2 ^ (n + 6) := by
    have hN2 : N < 2 ^ (n + 1) := hn ▸ Nat.lt_log2_self
    calc 2 ^ w ≤ 32 * srExpSizeExact N (S.w (es.map (srExchRate N))) := hw
      _ ≤ 32 * N ^ 1 := Nat.mul_le_mul_left _ hsz
      _ < 32 * 2 ^ (n + 1) := by rw [pow_one]; omega
      _ = 2 ^ (n + 6) := by rw [pow_add, pow_add]; ring
  have hwn : w < n + 6 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hw2
  constructor
  · nlinarith
  · nlinarith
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
# Shared-rows 2.8532298: per-template cost facts of the projected family (`ModSr2LayVisKindProjRestCostBlk`)

Prefix `sr2lvkprk`. For the templates `sr2lvkdTy L W j` of the projected route:
* `sr2lvkprk_dense`: an unprojected block's product passes the dense test;
* `sr2lvkprk_lam_price`: `lam_j · price(ty_j) = λ_j · π_j`, `π_j = sr2LPrice (product j)` (a
  projected template is the product's axes divided by `c = A − X`, and `lam_j = λ_j c`);
* `sr2lvkprk_mix`: the mixed ledger `mix(b + w + π) + σ ≤ F − d` (`Sr2ProductOK.budget_le`);
* `sr2lvkprk_legs`: every template's dims are powers of two whose three legs (and the `U`
  corner) have exponents at most `M · price` (Valid axes, resp. the dense ordering);
* `sr2lvkprk_fc_ge`, `sr2lvkprk_tgt_ge`: one projected copy has at least `M (o − σ/4)/c` source
  slots and at least `M (R − m)/c` target slots (`sr2lvkpBig`: `δ + 2 ≤ M σ/(4c)`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Blk

variable {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
  (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
include hW

/-- An unprojected block's product passes the dense test. -/
theorem sr2lvkprk_dense (j : Fin L.nb) (h : sr2lvkpIsP L W j.val = false) :
    (sr2lvkdProd L W j).isDense = true ∧
      srDenseValid (sr2lvkdProd L W j).l (sr2lvkdProd L W j).u (sr2lvkdProd L W j).c = true := by
  rcases (hW j).product.kind with hk | ⟨hd, g, hg, -⟩
  · exact hk
  · exfalso
    have hP : sr2lvkpIsP L W j.val = true := by
      unfold sr2lvkpIsP
      rw [dif_pos j.2]
      simp [sr2lvkdTy, sr2lvcFactor, hd, hg, sr2lvkpIsPF]
    rw [h] at hP; exact absurd hP (by decide)

/-- The price of an unprojected template is its product's price. -/
theorem sr2lvkprk_price_D (j : Fin L.nb) (h : sr2lvkpIsP L W j.val = false) :
    (sr2lvkdTy L W j).price = ((sr2LPrice (sr2lvkdProd L W j) : ℚ) : ℝ) := by
  have hd := sr2lvkprk_dense hW j h
  rw [sr2lvkprd_ty_dense L W j h]
  simp only [IncFactor.price, Nat.cast_one, one_mul, sr2LPrice, hd.1, ite_true,
    Sr2ProductRec.dense]
  exact ((srDense_eq_matrixCurve hd.2).1).symm

/-- A projected template is the product's axes (one copy), and they are valid. -/
theorem sr2lvkprk_axes_P (j : Fin L.nb) (h : sr2lvkpIsP L W j.val = true) :
    ∃ g : Sr2Gate, sr2lvkdTy L W j = .sparse ((sr2lvkdProd L W j).axes g) 1 ∧
      ((sr2lvkdProd L W j).axes g).Valid ∧ (sr2lvkdProd L W j).isDense = false := by
  obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W j.2 h
  simp only [Fin.eta] at hb hd
  have hT : sr2lvkdTy L W j = .sparse ((sr2lvkdProd L W j).axes
      ⟨(L.blk j).s.R - (W j).m + (W j).o, (W j).o + b.y, (W j).o - b.extra, b.fan⟩) 1 :=
    sr2lvkpd_factor (W j) (L.blk j).s (L.blk j).w (L.blk j).d 1 hb hd
  have hgate := sr2lvkpd_gate (W j) (L.blk j).s (L.blk j).w (L.blk j).d hb
  refine ⟨_, hT, ?_, hd⟩
  rcases (hW j).product.kind with ⟨hd', -⟩ | ⟨-, g, hg, hv, -⟩
  · exact absurd ((show (sr2lvkdProd L W j).isDense = true from hd').symm.trans hd)
      (by decide)
  · have : g = ⟨(L.blk j).s.R - (W j).m + (W j).o, (W j).o + b.y, (W j).o - b.extra,
        b.fan⟩ := Option.some_injective _ (hg.symm.trans hgate)
    rw [← this]; exact hv

/-- The price of a projected template times `c = A − X` is its product's price. -/
theorem sr2lvkprk_price_P (j : Fin L.nb) (h : sr2lvkpIsP L W j.val = true) :
    (((L.blk j).s.A - (L.blk j).s.X : ℚ) : ℝ) * (sr2lvkdTy L W j).price =
      ((sr2LPrice (sr2lvkdProd L W j) : ℚ) : ℝ) := by
  obtain ⟨g, hT, -, hd⟩ := sr2lvkprk_axes_P hW j h
  rw [hT]
  have hc : (0 : ℚ) < (L.blk j).s.A - (L.blk j).s.X :=
    sr2LSlack_pos.trans_le (sr2lvkprf_c_ge hW j)
  simp only [IncFactor.price, Nat.cast_one, one_mul, Sr2ProductRec.axes, sr2LPrice, hd,
    Bool.false_eq_true, ite_false]
  have e : ((sr2lvkdProd L W j).c : ℚ) = (L.blk j).s.A - (L.blk j).s.X := rfl
  rw [e]
  have hcR : ((L.blk j).s.A : ℝ) - (L.blk j).s.X ≠ 0 := by
    have : (0 : ℝ) < ((L.blk j).s.A - (L.blk j).s.X : ℚ) := by exact_mod_cast hc
    push_cast at this; exact this.ne'
  push_cast
  rw [mul_div_cancel₀ _ hcR]

/-- **`lam_j · price(ty_j) = λ_j π_j`.** -/
theorem sr2lvkprk_lam_price (N : ℕ) (es : List ℕ) (j : Fin L.nb) :
    ((sr2lvkpLam L W N es j : ℚ) : ℝ) * (sr2lvkdTy L W j).price =
      ((L.lam (sr2lvkdXs N es) j * sr2LPrice (sr2lvkdProd L W j) : ℚ) : ℝ) := by
  unfold sr2lvkpLam
  cases h : sr2lvkpIsP L W j.val
  · simp only [Bool.false_eq_true, ite_false, mul_one]
    rw [sr2lvkprk_price_D hW j h]; push_cast; ring
  · simp only [ite_true]
    have := sr2lvkprk_price_P hW j h
    push_cast at this ⊢
    rw [mul_assoc, this]


end Blk

/-- **The mixed ledger** `mix(b + w + π) + σ ≤ F − d`. -/
theorem sr2lvkprk_mix {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {xs : List ℚ} (hxs : S.dom xs) :
    L.mix xs (fun j => (sr2lvkdProd L W j).b + (L.blk j).w + sr2LPrice (sr2lvkdProd L W j)) +
      sr2LSlack ≤ sr2fsF (S.st xs) - S.d xs := by
  have hlam := hL.lam_sum xs hxs
  have hd := hL.d xs hxs
  rw [hL.st xs hxs]
  have hF : sr2fsF (L.st xs) = L.mix xs fun j => sr2fsF (L.blk j).s := by
    simp only [sr2fsF, Sr2LaySpec.st, Sr2LaySpec.mix, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hσ : sr2LSlack = L.mix xs fun _ => sr2LSlack := by
    simp only [Sr2LaySpec.mix, ← Finset.sum_mul, hlam, one_mul]
  have hle : L.mix xs (fun j => (sr2lvkdProd L W j).b + (L.blk j).w +
        sr2LPrice (sr2lvkdProd L W j)) + L.mix xs (fun _ => sr2LSlack) ≤
      L.mix xs (fun j => sr2fsF (L.blk j).s) - L.mix xs (fun j => (L.blk j).d) := by
    rw [sr2lvkdd_mix_add, sr2lvkdd_mix_sub]
    unfold Sr2LaySpec.mix
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hL.lam_nonneg xs hxs j)
    have hb := (hW j).product.budget_le
    change (sr2lvkdProd L W j).b + (sr2lvkdProd L W j).w + sr2LPrice (sr2lvkdProd L W j) +
      sr2LSlack ≤ (sr2lvkdProd L W j).F - (sr2lvkdProd L W j).d at hb
    have e1 : (sr2lvkdProd L W j).w = (L.blk j).w := rfl
    have e2 : (sr2lvkdProd L W j).F = sr2fsF (L.blk j).s := by
      simp [Sr2ProductRec.F, sr2fsF, sr2lvkdProd, Sr2VisWord.prod]
    have e3 : (sr2lvkdProd L W j).d = (L.blk j).d := rfl
    rw [e1, e2, e3] at hb
    linarith
  rw [hF]
  rw [← hσ] at hle
  linarith

/-! ## Legs of a template -/

/-- The four exponent sums of `incSize` for a sparse factor with valid axes. -/
theorem sr2lvkprk_legs_sparse (a : IncAxes) (hV : a.Valid) (M : ℕ) :
    ∃ bc ab ac acu abu cu : ℕ, ShareDims.ofAxes a M = ⟨2 ^ bc, 2 ^ ab, 2 ^ ac, 2 ^ acu, 2 ^ abu,
        2 ^ cu⟩ ∧
      ((ab + ac + acu + abu : ℕ) : ℚ) ≤ M * a.price ∧ ((bc + ab + abu : ℕ) : ℚ) ≤ M * a.price ∧
      ((bc + ac + acu + cu : ℕ) : ℚ) ≤ M * a.price ∧ ((acu + abu + cu : ℕ) : ℚ) ≤ M * a.price := by
  obtain ⟨hd, hdrm, hrl, hmw, hwl, hpr⟩ := hV
  have hdr : a.d < a.r := lt_of_lt_of_le hdrm (min_le_left _ _)
  have hdm : a.d < a.m := lt_of_lt_of_le hdrm (min_le_right _ _)
  have hw1 : a.w ≤ 1 := hwl.trans (min_le_right _ _)
  have hp1 := (le_max_left _ _).trans hpr
  have hp2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hpr
  have hp3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hpr
  have hM : (0 : ℚ) ≤ M := Nat.cast_nonneg _
  have f : ∀ x : ℚ, 0 ≤ x → ((⌊(M : ℚ) * x⌋₊ : ℕ) : ℚ) ≤ M * x := fun x hx =>
    Nat.floor_le (mul_nonneg hM hx)
  have f1 := f (a.w - a.m) (by linarith)
  have f2 := f (a.l - a.r) (by linarith)
  have f3 := f (a.r - a.d) (by linarith)
  have f4 := f a.m (by linarith)
  have f5 := f a.d hd.le
  refine ⟨M, _, _, _, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> nlinarith

/-- **Legs of a template**: dims are powers of two, legs `≤ M · price`. -/
theorem sr2lvkprk_legs {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) (M : ℕ) (j : Fin L.nb) :
    ∃ bc ab ac acu abu cu : ℕ, (sr2lvkdTy L W j).dims1 M =
        ⟨2 ^ bc, 2 ^ ab, 2 ^ ac, 2 ^ acu, 2 ^ abu, 2 ^ cu⟩ ∧
      ((ab + ac + acu + abu : ℕ) : ℝ) ≤ M * (sr2lvkdTy L W j).price ∧
      ((bc + ab + abu : ℕ) : ℝ) ≤ M * (sr2lvkdTy L W j).price ∧
      ((bc + ac + acu + cu : ℕ) : ℝ) ≤ M * (sr2lvkdTy L W j).price ∧
      ((acu + abu + cu : ℕ) : ℝ) ≤ M * (sr2lvkdTy L W j).price := by
  cases h : sr2lvkpIsP L W j.val
  · rw [sr2lvkprk_price_D hW j h, sr2lvkprd_ty_dense L W j h]
    have hl := sr2lvkdd_l hW j; have hu := sr2lvkdd_u hW j; have hc := sr2lvkdd_c hW j
    have hq := sr2lvkdp_Q_ge hW j
    have hul : sr2LSlack ≤ (sr2lvkdProd L W j).l - (sr2lvkdProd L W j).u :=
      (hW j).product.u_lt_l
    have huc : sr2LSlack ≤ (sr2lvkdProd L W j).c - (sr2lvkdProd L W j).u :=
      (hW j).product.u_lt_c
    have hσ := sr2LSlack_pos
    have hd := (sr2lvkprk_dense hW j h).1
    have hπ : sr2LPrice (sr2lvkdProd L W j) = sr2lvkdpQ L W j := by
      simp [sr2LPrice, hd, Sr2ProductRec.dense, sr2lvkdpQ]
    rw [hπ]
    have hM : (0 : ℚ) ≤ M := Nat.cast_nonneg _
    have f : ∀ x : ℚ, 0 ≤ x → ((⌊(M : ℚ) * x⌋₊ : ℕ) : ℚ) ≤ M * x := fun x hx =>
      Nat.floor_le (mul_nonneg hM hx)
    have f1 := f (sr2lvkdProd L W j).c (by linarith)
    have f2 := f (sr2lvkdProd L W j).u (by linarith)
    have f3 := f (sr2lvkdProd L W j).l (by linarith)
    refine ⟨⌊(M : ℚ) * (sr2lvkdProd L W j).c⌋₊, ⌊(M : ℚ) * (sr2lvkdProd L W j).u⌋₊,
      ⌊(M : ℚ) * (sr2lvkdProd L W j).l⌋₊, 0, 0, 0, rfl, ?_, ?_, ?_, ?_⟩
    all_goals
      rw [show (M : ℝ) * ((sr2lvkdpQ L W j : ℚ) : ℝ) = ((M * sr2lvkdpQ L W j : ℚ) : ℝ) by
        push_cast; ring]
      exact_mod_cast (by push_cast; nlinarith)
  · obtain ⟨g, hT, hV, -⟩ := sr2lvkprk_axes_P hW j h
    rw [hT]
    obtain ⟨bc, ab, ac, acu, abu, cu, hd, h1, h2, h3, h4⟩ := sr2lvkprk_legs_sparse _ hV M
    refine ⟨bc, ab, ac, acu, abu, cu, hd, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [IncFactor.price, Nat.cast_one, one_mul]
      rw [show (M : ℝ) * (((sr2lvkdProd L W j).axes g).price : ℝ) =
        ((M * ((sr2lvkdProd L W j).axes g).price : ℚ) : ℝ) by push_cast; ring]
      exact_mod_cast (by assumption)

/-! ## One projected copy -/

section Copy

variable {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
  (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {g : ℕ} (h : g < L.nb)
  (hP : sr2lvkpIsP L W g = true)
include hW hBig hP

/-- The string bits of a projected copy: `ac + δ = ⌊M a/c⌋`. -/
theorem sr2lvkprk_ac {b : Sr2Projection} (hb : (W ⟨g, h⟩).proj = some b)
    (hd : ((W ⟨g, h⟩).prod (L.blk ⟨g, h⟩).s (L.blk ⟨g, h⟩).w (L.blk ⟨g, h⟩).d).isDense = false) :
    sr2lvkpAc L W g + sr2lvkpDelta L W g =
      ⌊(sr2lvkpMB L W : ℚ) * (b.extra / sr2lvkpCq L g)⌋₊ := by
  have hc := sr2lvkpl_cq_pos L W hBig h hP
  have hLAB : sr2lvkpLAB L W g = _ := sr2lvkpl_lab L W h hb hd (sr2lvkpMB L W)
  have hbits : sr2lvkpBits L W g (sr2lvkpProjYA L W g).2 =
      ⌊(sr2lvkpMB L W : ℚ) * (b.extra / sr2lvkpCq L g)⌋₊ := by
    unfold sr2lvkpBits; rw [sr2lvkpl_ya L W h hb, sr2lvkpl_bits L h]
  have hB1 := (hBig g h hP).1
  change sr2lvkpDelta L W g ≤ sr2lvkpBits L W g (sr2lvkpProjYA L W g).2 at hB1
  rw [hbits] at hB1
  have hRm : 0 ≤ (L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m := by
    linarith [(hW ⟨g, h⟩).n_pos, sr2LSlack_pos]
  have hmono : ⌊(sr2lvkpMB L W : ℚ) * (b.extra / sr2lvkpCq L g)⌋₊ ≤
      ⌊(sr2lvkpMB L W : ℚ) * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m + b.extra) /
        sr2lvkpCq L g)⌋₊ := by
    apply Nat.floor_le_floor
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_right (by linarith) hc.le
  unfold sr2lvkpAc
  rw [hbits, hLAB]
  simp only
  rw [min_eq_right (by omega)]
  omega

/-- **Source slots of a projected copy**: `fc ≥ M (o − σ/4)/c`. -/
theorem sr2lvkprk_fc_ge :
    (sr2lvkpMB L W : ℚ) * (((W ⟨g, h⟩).o - sr2LSlack / 4) / sr2lvkpCq L g) ≤
      ((sr2lvkpFc L W g : ℕ) : ℚ) := by
  obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W h hP
  have hc := sr2lvkpl_cq_pos L W hBig h hP
  obtain ⟨-, -, he, hoe, -, -⟩ := (hW ⟨g, h⟩).menu b hb
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hLAB : sr2lvkpLAB L W g = _ := sr2lvkpl_lab L W h hb hd (sr2lvkpMB L W)
  have hac := sr2lvkprk_ac hW hBig h hP hb hd
  set M : ℚ := (sr2lvkpMB L W : ℚ)
  set cq := sr2lvkpCq L g
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hLB := Nat.lt_floor_add_one (M * (((W ⟨g, h⟩).o - b.extra) / cq))
  have hE := Nat.lt_floor_add_one (M * (b.extra / cq))
  have hFc : sr2lvkpFc L W g + sr2lvkpDelta L W g =
      ⌊M * (((W ⟨g, h⟩).o - b.extra) / cq)⌋₊ + ⌊M * (b.extra / cq)⌋₊ := by
    unfold sr2lvkpFc
    rw [hLAB]; simp only
    omega
  have hFc' : ((sr2lvkpFc L W g : ℕ) : ℚ) + (sr2lvkpDelta L W g : ℚ) =
      (⌊M * (((W ⟨g, h⟩).o - b.extra) / cq)⌋₊ : ℚ) + (⌊M * (b.extra / cq)⌋₊ : ℚ) := by
    exact_mod_cast hFc
  have hB2 := sr2lvkp_big_four hBig g h hP
  change (4 * (sr2lvkpDelta L W g : ℚ) + 2 * Nat.log 2 (L.na 0 + 1) + 64 : ℚ) ≤
    M * (sr2LSlack / cq) at hB2
  have hl : (0 : ℚ) ≤ Nat.log 2 (L.na 0 + 1) := Nat.cast_nonneg _
  have e : M * (((W ⟨g, h⟩).o - sr2LSlack / 4) / cq) =
      M * (((W ⟨g, h⟩).o - b.extra) / cq) + M * (b.extra / cq) - M * (sr2LSlack / cq) / 4 := by
    ring
  rw [e]
  linarith

/-- **Target slots of a projected copy**: `LA − ac ≥ M (R − m)/c`. -/
theorem sr2lvkprk_tgt_ge :
    (sr2lvkpMB L W : ℚ) * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m) / sr2lvkpCq L g) ≤
      (((sr2lvkpLAB L W g).1 - sr2lvkpAc L W g : ℕ) : ℚ) := by
  obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W h hP
  have hc := sr2lvkpl_cq_pos L W hBig h hP
  have hLAB : sr2lvkpLAB L W g = _ := sr2lvkpl_lab L W h hb hd (sr2lvkpMB L W)
  have hac := sr2lvkprk_ac hW hBig h hP hb hd
  have hle : sr2lvkpAc L W g ≤ (sr2lvkpLAB L W g).1 := by
    unfold sr2lvkpAc; exact min_le_left _ _
  rw [Nat.cast_sub hle]
  set M : ℚ := (sr2lvkpMB L W : ℚ)
  set cq := sr2lvkpCq L g
  have hLA := Nat.lt_floor_add_one
    (M * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m + b.extra) / cq))
  have hE := Nat.floor_le (show 0 ≤ M * (b.extra / cq) from
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by
      obtain ⟨-, -, he, -, -, -⟩ := (hW ⟨g, h⟩).menu b hb
      linarith [sr2LSlack_pos]) hc.le))
  have hac' : (sr2lvkpAc L W g : ℚ) + (sr2lvkpDelta L W g : ℚ) =
      (⌊M * (b.extra / cq)⌋₊ : ℚ) := by exact_mod_cast hac
  have hδ : (2 : ℚ) ≤ sr2lvkpDelta L W g := by
    have : 2 ≤ sr2lvkpDelta L W g := by unfold sr2lvkpDelta sr2lvkpDeltaAt; omega
    exact_mod_cast this
  have h1 : ((sr2lvkpLAB L W g).1 : ℚ) =
      (⌊M * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m + b.extra) / cq)⌋₊ : ℚ) := by rw [hLAB]
  have e : M * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m + b.extra) / cq) =
      M * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m) / cq) + M * (b.extra / cq) := by ring
  rw [e] at hLA h1
  linarith

end Copy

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
# Shared-rows 2.8532298: the price field of the projected family (`ModSr2LayVisKindProjRestCostPrice`)

Prefix `sr2lvkprp`. The outer bins are `nOut = 2^{NF} (⌊nP/2^{nK+FF+FO}⌋ + 1)(⌊numR/2^{MF+MO}⌋ + 1)`.
* `sr2lvkprp_FO_ge`: `FO ≥ n mix o − nb − n σ/4` (one projected copy has `fc ≥ M (o − σ/4)/c`
  source slots, and the copies cover `λ c Lr`);
* `sr2lvkprp_MO_ge`: `MO ≥ n mix (R − m) − nb` (target slots `LA − ac ≥ M (R − m)/c`);
* `sr2lvkprp_nOut`: `nOut ≤ 2^X`, `X ≤ n (mix b + 2η + σ/4) + 2 nb + 3`;
* `sr2lvkprp_bits`: `M t · price ≤ Lr (mix π + 3σ/4) + M (1 + nb) Σ price` (`Σ lam ≤ 3`);
* `sr2lvkprp_price`: the field, from the ledger `mix (b + w + π) + σ ≤ F − d`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Arithmetic -/

/-- A truncated difference below a real gap. -/
theorem sr2lvkprp_tsub_le {a b : ℕ} {y z : ℝ} (ha : (a : ℝ) ≤ y) (hb : z ≤ (b : ℝ))
    (hz : z ≤ y) : ((a - b : ℕ) : ℝ) ≤ y - z := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]; linarith
  · rw [Nat.sub_eq_zero_of_le h]; simp; linarith

/-- A truncated difference above the real difference. -/
theorem sr2lvkprp_tsub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    simp; linarith

/-- `⌊x/2^s⌋ + 1 ≤ 2^{E − s + 1}` for `x ≤ 2^E`. -/
theorem sr2lvkprp_div_succ {x E : ℕ} (s : ℕ) (h : x ≤ 2 ^ E) : x / 2 ^ s + 1 ≤ 2 ^ (E - s + 1) := by
  have h1 : x ≤ 2 ^ s * 2 ^ (E - s) := by
    rw [← pow_add]; exact h.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 := Nat.div_le_of_le_mul h1
  have h3 : 1 ≤ 2 ^ (E - s) := Nat.one_le_two_pow
  rw [pow_succ]; omega

/-- One projected block: `λ n x ≤ t k f` when the copies cover `λ c Lr` and one copy has at
least `M x/c` slots. -/
theorem sr2lvkprp_cell {lam c Lr tk M x f n : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam) (htk : 0 ≤ tk)
    (hf : 0 ≤ f) (hn : 0 ≤ n) (hnL : n ≤ Lr) (hcov : lam * c * Lr ≤ tk * M)
    (hfx : M * (x / c) ≤ f) : lam * n * x ≤ tk * f := by
  by_cases hx : 0 ≤ x
  · have h1 : lam * c * Lr * (x / c) ≤ tk * M * (x / c) :=
      mul_le_mul_of_nonneg_right hcov (div_nonneg hx hc.le)
    have h2 : tk * M * (x / c) ≤ tk * f := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfx htk
    have e : lam * c * Lr * (x / c) = lam * Lr * x := by field_simp
    have h3 : lam * n * x ≤ lam * Lr * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnL hlam) hx
    linarith
  · push_neg at hx
    have : lam * n * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam hn) hx.le
    have : 0 ≤ tk * f := mul_nonneg htk hf
    linarith

/-! ## Repetition widths -/

/-- `t · RepW x` as a sum over the projected blocks. -/
theorem sr2lvkprp_repW (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (x : ℕ → ℕ) :
    ((sr2lvkpT L W η N es * sr2lvkpRepW L W η N es x : ℕ) : ℝ) =
      ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((sr2lvkpT L W η N es : ℝ) * (sr2lvkpKs L W η N es j : ℝ)) * (x j.val : ℝ) else 0) := by
  unfold sr2lvkpRepW
  rw [Finset.sum_range (fun g => if sr2lvkpIsP L W g then
    sr2lvkpKk L W η N es g * x g else 0), mul_sum]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  have hk : sr2lvkpKk L W η N es j.val = sr2lvkpKs L W η N es j := by
    simp [sr2lvkpKk, j.2]
  split
  · rw [hk]; ring
  · simp

section Geo

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
  (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ))
  (hBig : sr2lvkpBig L W (sr2lvkpMB L W))
include hL hW hη hdom hN hBig

/-- The covering of one projected block, in the cell form. -/
theorem sr2lvkprp_cov (j : Fin L.nb) (hP : sr2lvkpIsP L W j.val = true) :
    ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) * ((sr2lvkpCq L j.val : ℚ) : ℝ) * sr2lvkdLr L η N ≤
      ((sr2lvkpT L W η N es : ℝ) * (sr2lvkpKs L W η N es j : ℝ)) * (sr2lvkpMB L W : ℝ) := by
  obtain ⟨-, -, hcov, -⟩ := sr2lvkprf_group hL hW hη hdom hN (fun _ => 0) (fun _ => le_rfl)
  have h := hcov j
  have hl : sr2lvkpLam L W N es j = L.lam (sr2lvkdXs N es) j * sr2lvkpCq L j.val := by
    simp [sr2lvkpLam, sr2lvkpCq, hP, j.2]
  rw [hl] at h
  push_cast at h ⊢
  linarith

/-- **The source widths**: `FO ≥ n mix o − nb − n σ/4`. -/
theorem sr2lvkprp_FO_ge :
    (Nat.log2 N : ℝ) * ((L.mix (sr2lvkdXs N es) fun j => (W j).o : ℚ) : ℝ) - L.nb -
        (Nat.log2 N : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4 ≤
      (((sr2lvkpGd L W N es).FO + sr2lvkpT L W η N es *
        sr2lvkpRepW L W η N es (sr2lvkpFc L W) : ℕ) : ℝ) := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  have hGd : (((sr2lvkpGd L W N es).FO : ℕ) : ℝ) = ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
      (0 : ℝ) else ((⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊ : ℕ) : ℝ)) := by
    change ((∑ j, (if sr2lvkpIsP L W j.val then 0 else
      ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊) : ℕ) : ℝ) = _
    push_cast
    refine sum_congr rfl fun j _ => ?_
    split <;> simp
  rw [Nat.cast_add, hGd, sr2lvkprp_repW, ← sum_add_distrib]
  have hlhs : (n : ℝ) * ((L.mix xs fun j => (W j).o : ℚ) : ℝ) - L.nb -
      (n : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4 = ∑ j : Fin L.nb,
        (((L.lam xs j : ℚ) : ℝ) * (n : ℝ) * (((W j).o : ℚ) : ℝ) - 1 -
          ((L.lam xs j : ℚ) : ℝ) * (n : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4) := by
    have hs : ∑ j, ((L.lam xs j : ℚ) : ℝ) = 1 := by
      have := hL.lam_sum xs hdom; exact_mod_cast this
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h1 : ∑ j, ((L.lam xs j : ℚ) : ℝ) * (n : ℝ) * (((W j).o : ℚ) : ℝ) =
        (n : ℝ) * ((L.mix xs fun j => (W j).o : ℚ) : ℝ) := by
      unfold Sr2LaySpec.mix; push_cast; rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have h2 : ∑ j, ((L.lam xs j : ℚ) : ℝ) * (n : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4 =
        (n : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4 := by
      rw [← sum_div, ← sum_mul, ← sum_mul, hs]; ring
    rw [h1, h2]
  rw [hlhs]
  refine sum_le_sum fun j _ => ?_
  have hl : (0 : ℝ) ≤ ((L.lam xs j : ℚ) : ℝ) := by exact_mod_cast hL.lam_nonneg xs hdom j
  have hσ : (0 : ℝ) ≤ ((sr2LSlack : ℚ) : ℝ) := by exact_mod_cast sr2LSlack_pos.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hσt : 0 ≤ ((L.lam xs j : ℚ) : ℝ) * (n : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4 := by positivity
  cases hP : sr2lvkpIsP L W j.val
  · simp only [Bool.false_eq_true, if_false, add_zero]
    have ho : 0 ≤ (W j).o := by
      rcases (hW j).o_pos with h | h
      · rw [h]
      · linarith [sr2LSlack_pos]
    have := Nat.lt_floor_add_one (L.lam xs j * (W j).o * (n : ℚ))
    have h' : ((L.lam xs j * (W j).o * (n : ℚ) : ℚ) : ℝ) <
        ((⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast this
    push_cast at h'
    nlinarith
  · simp only [ite_true, zero_add]
    have hc := sr2lvkpl_cq_pos L W hBig j.2 hP
    have hfc := sr2lvkprk_fc_ge hW hBig j.2 hP
    simp only [Fin.eta] at hfc
    have hfcR : ((sr2lvkpMB L W : ℚ) : ℝ) * ((((W j).o - sr2LSlack / 4 : ℚ) : ℝ) /
        ((sr2lvkpCq L j.val : ℚ) : ℝ)) ≤ ((sr2lvkpFc L W j.val : ℕ) : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hfc
      push_cast at this ⊢; exact this
    have hcell := sr2lvkprp_cell (n := (n : ℝ)) (by exact_mod_cast hc) hl
      (by positivity) (Nat.cast_nonneg _) hn0 (sr2lvkprf_Lr_ge L hη N)
      (sr2lvkprp_cov hL hW hη hdom hN hBig j hP) (by push_cast at hfcR ⊢; exact hfcR)
    push_cast at hcell
    nlinarith

/-- **The target widths**: `MO ≥ n mix (R − m) − nb`. -/
theorem sr2lvkprp_MO_ge :
    (Nat.log2 N : ℝ) * ((L.mix (sr2lvkdXs N es) fun j => (L.blk j).s.R - (W j).m : ℚ) : ℝ) -
        L.nb ≤
      (((sr2lvkpGd L W N es).NO + sr2lvkpT L W η N es * sr2lvkpRepW L W η N es
          (fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1) -
        ((sr2lvkpGd L W N es).FO + sr2lvkpT L W η N es *
          sr2lvkpRepW L W η N es (sr2lvkpFc L W)) : ℕ) : ℝ) := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  refine le_trans ?_ (sr2lvkprp_tsub_ge _ _)
  have hGd : (((sr2lvkpGd L W N es).NO : ℕ) : ℝ) - (((sr2lvkpGd L W N es).FO : ℕ) : ℝ) =
      ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then (0 : ℝ) else
        ((⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ : ℕ) : ℝ)) := by
    change ((∑ j, ((if sr2lvkpIsP L W j.val then 0 else
        ⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊) +
        (if sr2lvkpIsP L W j.val then 0 else ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊)) : ℕ) : ℝ) -
      ((∑ j, (if sr2lvkpIsP L W j.val then 0 else
        ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊) : ℕ) : ℝ) = _
    simp only [Nat.cast_sum, Nat.cast_add, sum_add_distrib, add_sub_cancel_right]
    refine sum_congr rfl fun j _ => ?_
    split <;> simp
  have e : ((((sr2lvkpGd L W N es).NO + sr2lvkpT L W η N es * sr2lvkpRepW L W η N es
          (fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1) : ℕ) : ℝ) -
        ((((sr2lvkpGd L W N es).FO + sr2lvkpT L W η N es *
          sr2lvkpRepW L W η N es (sr2lvkpFc L W)) : ℕ) : ℝ)) =
      ∑ j : Fin L.nb, ((if sr2lvkpIsP L W j.val then (0 : ℝ) else
        ((⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ : ℕ) : ℝ)) +
        (if sr2lvkpIsP L W j.val then ((sr2lvkpT L W η N es : ℝ) * (sr2lvkpKs L W η N es j : ℝ)) *
          (((sr2lvkpLAB L W j.val).1 - sr2lvkpAc L W j.val : ℕ) : ℝ) else 0)) := by
    rw [Nat.cast_add, Nat.cast_add, sr2lvkprp_repW, sr2lvkprp_repW, sum_add_distrib, ← hGd]
    have : ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((sr2lvkpT L W η N es : ℝ) * (sr2lvkpKs L W η N es j : ℝ)) *
          (((sr2lvkpLAB L W j.val).1 + (sr2lvkpLAB L W j.val).2.1 : ℕ) : ℝ) else 0) -
        ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((sr2lvkpT L W η N es : ℝ) * (sr2lvkpKs L W η N es j : ℝ)) *
          ((sr2lvkpFc L W j.val : ℕ) : ℝ) else 0) =
        ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
          ((sr2lvkpT L W η N es : ℝ) * (sr2lvkpKs L W η N es j : ℝ)) *
          (((sr2lvkpLAB L W j.val).1 - sr2lvkpAc L W j.val : ℕ) : ℝ) else 0) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      split
      · have hle : sr2lvkpAc L W j.val ≤ (sr2lvkpLAB L W j.val).1 := by
          unfold sr2lvkpAc; exact min_le_left _ _
        rw [Nat.cast_sub hle]
        unfold sr2lvkpFc
        push_cast; ring
      · simp
    push_cast at this ⊢
    linarith
  rw [e]
  have hlhs : (n : ℝ) * ((L.mix xs fun j => (L.blk j).s.R - (W j).m : ℚ) : ℝ) - L.nb =
      ∑ j : Fin L.nb, (((L.lam xs j : ℚ) : ℝ) * (n : ℝ) *
        ((((L.blk j).s.R - (W j).m : ℚ)) : ℝ) - 1) := by
    simp only [Sr2LaySpec.mix, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    rw [mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => by ring
  rw [hlhs]
  refine sum_le_sum fun j _ => ?_
  have hl : (0 : ℝ) ≤ ((L.lam xs j : ℚ) : ℝ) := by exact_mod_cast hL.lam_nonneg xs hdom j
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hRm : 0 ≤ (L.blk j).s.R - (W j).m := by linarith [(hW j).n_pos, sr2LSlack_pos]
  cases hP : sr2lvkpIsP L W j.val
  · simp only [Bool.false_eq_true, if_false, add_zero]
    have := Nat.lt_floor_add_one (L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ))
    have h' : ((L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ) : ℚ) : ℝ) <
        ((⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ : ℕ) : ℝ) + 1 := by
      exact_mod_cast this
    push_cast at h' ⊢
    nlinarith
  · simp only [ite_true, zero_add]
    have hc := sr2lvkpl_cq_pos L W hBig j.2 hP
    have htg := sr2lvkprk_tgt_ge hW hBig j.2 hP
    simp only [Fin.eta] at htg
    have htgR : ((sr2lvkpMB L W : ℚ) : ℝ) * (((((L.blk j).s.R - (W j).m) : ℚ) : ℝ) /
        ((sr2lvkpCq L j.val : ℚ) : ℝ)) ≤
          (((sr2lvkpLAB L W j.val).1 - sr2lvkpAc L W j.val : ℕ) : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr htg
      push_cast at this ⊢; exact this
    have hcell := sr2lvkprp_cell (n := (n : ℝ)) (by exact_mod_cast hc) hl
      (by positivity) (Nat.cast_nonneg _) hn0 (sr2lvkprf_Lr_ge L hη N)
      (sr2lvkprp_cov hL hW hη hdom hN hBig j hP) (by push_cast at htgR ⊢; exact htgR)
    push_cast at hcell ⊢
    linarith

end Geo

/-! ## The price field -/

/-- The price constant `C_q = 4 (2nb + 4)/σ + M (1 + nb) Σ price + 2 nb + 3`. -/
noncomputable def sr2lvkprpCq (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℝ :=
  4 * (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) +
    sr2lvkpMB L W * (1 + L.nb) * ∑ j, (sr2lvkdTy L W j).price + 2 * L.nb + 3

/-- The price constant of the field: `C = 32 · 2^{C_q}`. -/
noncomputable def sr2lvkprpC (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℝ :=
  32 * (2 : ℝ) ^ sr2lvkprpCq L W

section Price

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  (hF : Sr2StepFBound S)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) (hηm : η ≤ sr2LSlack ^ 2 / 16) {N : ℕ} {es : List ℕ}
  (hdom : S.dom (sr2lvkdXs N es))
  (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ))
  (hBig : sr2lvkpBig L W (sr2lvkpMB L W))
  (hn : 16 * (3 * (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) +
      (L.nb * sr2lvkpMB L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 8) ≤
        3 * ((sr2LSlack : ℚ) : ℝ) * (Nat.log2 N : ℝ))
include hL hset hF hW hη hηm hdom hN hBig hn

/-- **Outer bins**: `nOut ≤ 2^X`, `X ≤ n (mix b + 2η + σ/4) + 2 nb + 3`. -/
theorem sr2lvkprp_nOut {numR nP : ℕ}
    (hP : nP ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) + η))
    (hR : numR ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η)) (word : ℕ → ℕ) :
    ∃ X : ℕ, 2 ^ (sr2lvkpPar L W η N es word).NF * ((sr2lvkpPar L W η N es word).unS nP + 1) *
        ((sr2lvkpPar L W η N es word).unT numR + 1) ≤ 2 ^ X ∧
      (X : ℝ) ≤ (Nat.log2 N : ℝ) *
          ((L.mix (sr2lvkdXs N es) fun j => (sr2lvkdProd L W j).b : ℚ) : ℝ) +
        2 * (Nat.log2 N : ℝ) * (η : ℝ) + (Nat.log2 N : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4 +
          2 * L.nb + 3 := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set g := sr2lvkpPar L W η N es word
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  set EB := srDyadicExpExact n ((S.st xs).B - S.w xs + η)
  set ER := srDyadicExpExact n ((S.st xs).R + η)
  set s := g.nK + g.FF + g.FO
  set T := g.MF + g.MO
  refine ⟨g.NF + (EB - s) + (ER - T) + 2, ?_, ?_⟩
  · have h1 := sr2lvkprp_div_succ s (show nP ≤ 2 ^ EB from hP)
    have h2 := sr2lvkprp_div_succ T (show numR ≤ 2 ^ ER from hR)
    calc 2 ^ g.NF * (g.unS nP + 1) * (g.unT numR + 1)
        ≤ 2 ^ g.NF * 2 ^ (EB - s + 1) * 2 ^ (ER - T + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = 2 ^ (g.NF + (EB - s) + (ER - T) + 2) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hB0 : (0 : ℚ) ≤ (S.st xs).B - S.w xs + η := by
    have := hinv.B_gt; have := hinv.w_lt; linarith
  have hR0 : (0 : ℚ) ≤ (S.st xs).R + η := by
    have := hinv.RXG; have := hinv.X_le; have := hinv.w_lt; have := hinv.G_lt; linarith
  have hEB : (EB : ℝ) ≤ (n : ℝ) * (((S.st xs).B - S.w xs + η : ℚ) : ℝ) :=
    srDyadicExpExact_le_mul n hB0
  have hER : (ER : ℝ) ≤ (n : ℝ) * (((S.st xs).R + η : ℚ) : ℝ) :=
    srDyadicExpExact_le_mul n hR0
  have hFFO : ((g.FF + g.FO : ℕ) : ℝ) ≤ (n : ℝ) * (((S.st xs).B - S.w xs - L.k xs : ℚ) : ℝ) :=
    sr2lvkprc_FFO hL hset hW hdom hF hη hBig hηm hn word
  have hk0 : (0 : ℚ) ≤ L.k xs := by have := hinv.k_pos; linarith
  have hnK0 : (g.nK : ℝ) = ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
  have hnK1 : (g.nK : ℝ) ≤ (n : ℝ) * ((L.k xs : ℚ) : ℝ) := by
    have h := Nat.floor_le (mul_nonneg hk0 (Nat.cast_nonneg n : (0 : ℚ) ≤ n))
    have h' : ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℝ) ≤ ((L.k xs * (n : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'; rw [hnK0]; linarith
  have hnK2 : (n : ℝ) * ((L.k xs : ℚ) : ℝ) - 1 ≤ (g.nK : ℝ) := by
    have := Nat.lt_floor_add_one (L.k xs * (n : ℚ))
    have h' : ((L.k xs * (n : ℚ) : ℚ) : ℝ) < ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℝ) + 1 := by
      exact_mod_cast this
    push_cast at h'; rw [hnK0]; linarith
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hηR : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη
  have hs : (s : ℝ) ≤ (n : ℝ) * (((S.st xs).B - S.w xs + η : ℚ) : ℝ) := by
    have e : (s : ℝ) = (g.nK : ℝ) + ((g.FF + g.FO : ℕ) : ℝ) := by
      simp only [s]; push_cast; ring
    rw [e]
    push_cast at hFFO ⊢
    nlinarith
  have hEBs := sr2lvkprp_tsub_le hEB le_rfl hs
  -- the fixed widths
  have hm : ∀ j, 0 ≤ (W j).m := fun j => by linarith [(hW j).m_pos]
  have hMFe : g.MF = ∑ j, ⌊L.lam xs j * (W j).m * (n : ℚ)⌋₊ := by
    change (∑ j, (⌊L.lam xs j * (W j).m * (n : ℚ)⌋₊ + ⌊L.lam xs j * (W j).f * (n : ℚ)⌋₊)) -
      ∑ j, ⌊L.lam xs j * (W j).f * (n : ℚ)⌋₊ = _
    rw [sum_add_distrib, Nat.add_sub_cancel]
  have hNF : (g.NF : ℝ) = (g.MF : ℝ) + (g.FF : ℝ) := by
    have : g.FF ≤ g.NF := by
      change ∑ j, ⌊L.lam xs j * (W j).f * (n : ℚ)⌋₊ ≤
        ∑ j, (⌊L.lam xs j * (W j).m * (n : ℚ)⌋₊ + ⌊L.lam xs j * (W j).f * (n : ℚ)⌋₊)
      exact sum_le_sum fun j _ => Nat.le_add_left _ _
    have e : g.MF = g.NF - g.FF := rfl
    rw [e, Nat.cast_sub this]; ring
  have hMF : (g.MF : ℝ) ≤ (n : ℝ) * ((L.mix xs fun j => (W j).m : ℚ) : ℝ) := by
    rw [hMFe]; exact sr2lvkdd_floor_sum_le hL hdom n _ hm
  have hMO : (n : ℝ) * ((L.mix xs fun j => (L.blk j).s.R - (W j).m : ℚ) : ℝ) - L.nb ≤
      (g.MO : ℝ) := sr2lvkprp_MO_ge hL hW hη hdom hN hBig
  have hmixR : L.mix xs (fun j => (L.blk j).s.R - (W j).m) =
      (S.st xs).R - L.mix xs (fun j => (W j).m) := by
    rw [← sr2lvkdd_mix_sub, hL.st _ hdom]; rfl
  rw [hmixR] at hMO
  have hnb : (0 : ℝ) ≤ L.nb := Nat.cast_nonneg _
  have hT : (g.MF : ℝ) + (n : ℝ) * ((((S.st xs).R - L.mix xs (fun j => (W j).m)) : ℚ) : ℝ) -
      L.nb ≤ (T : ℝ) := by
    simp only [T]; push_cast at hMO ⊢; linarith
  have hTz : (g.MF : ℝ) + (n : ℝ) * ((((S.st xs).R - L.mix xs (fun j => (W j).m)) : ℚ) : ℝ) -
      L.nb ≤ (n : ℝ) * (((S.st xs).R + η : ℚ) : ℝ) := by
    push_cast at hMF ⊢
    nlinarith
  have hERT := sr2lvkprp_tsub_le hER hT hTz
  -- the omitted sources
  have hFO : (n : ℝ) * ((L.mix xs fun j => (W j).o : ℚ) : ℝ) - L.nb -
      (n : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4 ≤ (g.FO : ℝ) := sr2lvkprp_FO_ge hL hW hη hdom hN hBig
  have hbmix : L.mix xs (fun j => (sr2lvkdProd L W j).b) = (S.st xs).B - S.w xs - L.k xs +
      L.mix xs (fun j => (W j).m) - L.mix xs (fun j => (W j).o) := by
    rw [sr2lvkdd_k hW, hL.w _ hdom, hL.st _ hdom]
    simp only [Sr2LaySpec.mix, Sr2LaySpec.st, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sr2lvkdProd, Sr2VisWord.prod, Sr2ProductRec.b]
    ring
  have hbR := congrArg (Rat.cast (K := ℝ)) hbmix
  have hsE : (s : ℝ) = (g.nK : ℝ) + (g.FF : ℝ) + (g.FO : ℝ) := by simp only [s]; push_cast; ring
  push_cast at hEBs hERT hbR hFO hsE hnK2 ⊢
  rw [hNF]
  nlinarith

/-- **Price bits of the entry**: `M t · price ≤ Lr (mix π + 3σ/4) + M (1 + nb) Σ price`. -/
theorem sr2lvkprp_bits :
    (((sr2lvkpEnt L W η N es).2 * sr2lvkpT L W η N es : ℕ) : ℝ) *
        incMixPrice (sr2lvkpEnt L W η N es).1 ≤
      sr2lvkdLr L η N * (∑ j, ((L.lam (sr2lvkdXs N es) j * sr2LPrice (sr2lvkdProd L W j) : ℚ) : ℝ) +
        3 * ((sr2LSlack : ℚ) : ℝ) / 4) +
      sr2lvkpMB L W * (1 + L.nb) * ∑ j, (sr2lvkdTy L W j).price := by
  have hc : ∀ j, 0 ≤ (sr2lvkdTy L W j).price := sr2lvkprx_price_nonneg hW
  obtain ⟨-, -, -, hcost⟩ := sr2lvkprf_group hL hW hη hdom hN _ hc
  have hprice : incMixPrice (sr2lvkpEnt L W η N es).1 =
      ∑ j, (sr2lvkpKs L W η N es j : ℝ) * (sr2lvkdTy L W j).price := by
    simp only [sr2lvkpEnt, sr2itFactors_price]
  rw [hprice]
  have hlp : ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) * (sr2lvkdTy L W j).price =
      ∑ j, ((L.lam (sr2lvkdXs N es) j * sr2LPrice (sr2lvkdProd L W j) : ℚ) : ℝ) :=
    sum_congr rfl fun j _ => sr2lvkprk_lam_price hW N es j
  rw [hlp] at hcost
  set Q := ∑ j, (sr2lvkdTy L W j).price
  have hQ0 : 0 ≤ Q := sum_nonneg fun j _ => hc j
  have hQK := sr2lvkprx_sum_price L W
  have hK1 : (1 : ℝ) ≤ sr2lvkdK L W := by exact_mod_cast sr2lvkdm_K_pos L W
  set Λ := ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ)
  have hΛ3 : Λ ≤ 3 := by
    have := sr2lvkprg_lam_le hL hset hF hW hdom
    have h' : ((∑ j, sr2lvkpLam L W N es j : ℚ) : ℝ) ≤ 3 := by exact_mod_cast this
    push_cast at h'; exact h'
  have hΛ0 : 0 ≤ Λ := sum_nonneg fun j _ => by
    exact_mod_cast sr2lvkprf_lam_nonneg hL hW hdom j
  have hLr0 : 0 ≤ sr2lvkdLr L η N := (Nat.cast_nonneg _).trans (sr2lvkprf_Lr_ge L hη N)
  have hσ : (0 : ℝ) ≤ ((sr2LSlack : ℚ) : ℝ) := by exact_mod_cast sr2LSlack_pos.le
  have h2 : Λ * sr2lvkdLr L η N / sr2lvkdK L W * Q ≤
      sr2lvkdLr L η N * (3 * ((sr2LSlack : ℚ) : ℝ) / 4) := by
    have hK0 : (0 : ℝ) < sr2lvkdK L W := by linarith
    have e : Λ * sr2lvkdLr L η N / sr2lvkdK L W * Q =
        Λ * sr2lvkdLr L η N * (Q / sr2lvkdK L W) := by ring
    have hq : Q / sr2lvkdK L W ≤ ((sr2LSlack : ℚ) : ℝ) / 4 := by
      rw [div_le_iff₀ hK0]; linarith
    rw [e]
    calc Λ * sr2lvkdLr L η N * (Q / sr2lvkdK L W)
        ≤ Λ * sr2lvkdLr L η N * (((sr2LSlack : ℚ) : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hq (mul_nonneg hΛ0 hLr0)
      _ ≤ 3 * sr2lvkdLr L η N * (((sr2LSlack : ℚ) : ℝ) / 4) := by
          gcongr
      _ = _ := by ring
  have h3 : (sr2lvkpMB L W : ℝ) * (1 + L.nb / sr2lvkdK L W) * Q ≤
      sr2lvkpMB L W * (1 + L.nb) * Q := by
    have : (L.nb : ℝ) / sr2lvkdK L W ≤ L.nb := div_le_self (Nat.cast_nonneg _) hK1
    have : (0 : ℝ) ≤ sr2lvkpMB L W := Nat.cast_nonneg _
    gcongr
  have e : (((sr2lvkpEnt L W η N es).2 * sr2lvkpT L W η N es : ℕ) : ℝ) *
      ∑ j, (sr2lvkpKs L W η N es j : ℝ) * (sr2lvkdTy L W j).price =
      (sr2lvkpMB L W : ℝ) * (sr2lvkpT L W η N es * ∑ j, (sr2lvkpKs L W η N es j : ℝ) *
        (sr2lvkdTy L W j).price) := by
    simp only [sr2lvkpEnt]; push_cast; ring
  rw [e]
  nlinarith

/-- **The price field** of the projected family. -/
theorem sr2lvkprp_price (hN1 : 1 ≤ N) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (hP : nP ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) + η))
    (hR : numR ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η))
    (hord : Sr2TightOrd N (S.w (sr2lvkdXs N es)) w) (K0 : ℕ) (φ) :
    (((sr2lvkpFamAt S L W η N es inst π rd).frame φ).nOut : ℝ) *
        (2 : ℝ) ^ (((((sr2lvkpFamAt S L W η N es inst π rd).frame φ).ent.2 *
          ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).t : ℕ) : ℝ) *
          incMixPrice ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).ent.1) * (2 : ℝ) ^ w ≤
      sr2lcPow (sr2lvkprpC L W) K0 N (sr2fsF (S.st (sr2lvkdXs N es)) - S.d (sr2lvkdXs N es) +
        (sr2lvkpKη L W : ℚ) * η) := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set g := sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ)
  obtain ⟨X, hX, hXb⟩ := sr2lvkprp_nOut hL hset hF hW hη hηm hdom hN hBig hn hP hR
    (sr2lvkpWord L W η N es φ)
  have hbits := sr2lvkprp_bits hL hset hF hW hη hηm hdom hN hBig hn
  change ((2 ^ g.NF * (g.unS nP + 1) * (g.unT numR + 1) : ℕ) : ℝ) *
      (2 : ℝ) ^ ((((sr2lvkpEnt L W η N es).2 * sr2lvkpT L W η N es : ℕ) : ℝ) *
        incMixPrice (sr2lvkpEnt L W η N es).1) * (2 : ℝ) ^ w ≤ _
  have hOut : ((2 ^ g.NF * (g.unS nP + 1) * (g.unT numR + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (X : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hX
  set P := (((sr2lvkpEnt L W η N es).2 * sr2lvkpT L W η N es : ℕ) : ℝ) *
    incMixPrice (sr2lvkpEnt L W η N es).1
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hw0 : (0 : ℚ) ≤ S.w xs := by have := hinv.X_le; have := hinv.X_nonneg; linarith
  have hEw := srDyadicExpExact_le_mul n hw0
  have h2w : (2 : ℝ) ^ w ≤ 32 * (2 : ℝ) ^ ((n : ℝ) * (S.w xs : ℝ)) := by
    have h := hord.2
    have h' : ((2 ^ w : ℕ) : ℝ) ≤ 32 * ((2 ^ srDyadicExpExact n (S.w xs) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hEw
  -- the ledger
  have hσq : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hled := sr2lvkprk_mix hL hW hdom
  have hsplit : L.mix xs (fun j => (sr2lvkdProd L W j).b + (L.blk j).w +
      sr2LPrice (sr2lvkdProd L W j)) = L.mix xs (fun j => (sr2lvkdProd L W j).b) + S.w xs +
        ∑ j, L.lam xs j * sr2LPrice (sr2lvkdProd L W j) := by
    rw [hL.w _ hdom]; unfold Sr2LaySpec.mix
    rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [hsplit] at hled
  have hledR : ((L.mix xs (fun j => (sr2lvkdProd L W j).b) : ℚ) : ℝ) + ((S.w xs : ℚ) : ℝ) +
      ∑ j, ((L.lam xs j * sr2LPrice (sr2lvkdProd L W j) : ℚ) : ℝ) + ((sr2LSlack : ℚ) : ℝ) ≤
      ((sr2fsF (S.st xs) : ℚ) : ℝ) - ((S.d xs : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hled
    push_cast at this ⊢; linarith
  have hπ0 : (0 : ℝ) ≤ ∑ j, ((L.lam xs j * sr2LPrice (sr2lvkdProd L W j) : ℚ) : ℝ) := by
    refine sum_nonneg fun j _ => ?_
    rw [← sr2lvkprk_lam_price hW N es j]
    exact mul_nonneg (by exact_mod_cast sr2lvkprf_lam_nonneg hL hW hdom j)
      (sr2lvkprx_price_nonneg hW j)
  have hb0 : (0 : ℝ) ≤ ((L.mix xs (fun j => (sr2lvkdProd L W j).b) : ℚ) : ℝ) := by
    have : sr2LSlack ≤ L.mix xs (fun j => (sr2lvkdProd L W j).b) :=
      sr2lvkdd_mix_ge hL hdom _ (fun j => (hW j).product.b_pos)
    exact_mod_cast (by linarith : (0 : ℚ) ≤ L.mix xs (fun j => (sr2lvkdProd L W j).b))
  have hwR : (0 : ℝ) ≤ (S.w xs : ℝ) := by exact_mod_cast hw0
  have hF3 : ((sr2fsF (S.st xs) : ℚ) : ℝ) ≤ 3 := by exact_mod_cast hF xs hdom
  have hd0 : (0 : ℝ) ≤ ((S.d xs : ℚ) : ℝ) := by
    have := hinv.d_pos; exact_mod_cast (by linarith : (0 : ℚ) ≤ S.d xs)
  set mπ := ∑ j, ((L.lam xs j * sr2LPrice (sr2lvkdProd L W j) : ℚ) : ℝ)
  have hσv : ((sr2LSlack : ℚ) : ℝ) = 1 / 10 ^ 9 := by rw [sr2LSlack_eq]; norm_num
  have hπ3 : mπ ≤ 3 := by rw [hσv] at hledR; linarith
  -- kη
  have hKη : 8 / ((sr2LSlack : ℚ) : ℝ) ≤ (sr2lvkpKη L W : ℝ) := by
    unfold sr2lvkpKη
    push_cast
    have h1 := Nat.le_ceil ((∑ j, |(sr2lvkdTy L W j).price| + 8) / (sr2LSlack : ℝ))
    have h2 : (0 : ℝ) ≤ ∑ j, |(sr2lvkdTy L W j).price| := sum_nonneg fun j _ => abs_nonneg _
    have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by exact_mod_cast hσq
    have h3 : 8 / (sr2LSlack : ℝ) ≤ (∑ j, |(sr2lvkdTy L W j).price| + 8) / (sr2LSlack : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hσ.le
    have : (sr2LSlack : ℝ) = ((sr2LSlack : ℚ) : ℝ) := rfl
    rw [← this]; linarith
  rw [hσv] at hKη
  -- exponent arithmetic
  have hηR : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hLr : sr2lvkdLr L η N = (n : ℝ) * (1 + (η : ℝ) * 10 ^ 9) +
      (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by
    unfold sr2lvkdLr; push_cast; rw [hσv]; ring
  rw [hLr, hσv] at hbits
  have hc0 : (0 : ℝ) ≤ (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ (2 * L.nb + 4) / sr2LSlack := by positivity
    exact_mod_cast this
  set c0 := (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ)
  set r : ℝ := ((sr2fsF (S.st xs) - S.d xs + (sr2lvkpKη L W : ℚ) * η : ℚ) : ℝ)
  have hnη : 0 ≤ (n : ℝ) * (η : ℝ) := mul_nonneg hnn hηR
  have hA : (n : ℝ) * (1 + (η : ℝ) * 10 ^ 9) * (mπ + 3 * (1 / 10 ^ 9) / 4) ≤
      (n : ℝ) * (mπ + 3 * (1 / 10 ^ 9) / 4) + (n * η) * (3 * 10 ^ 9 + 3 / 4) := by
    have : (n * η) * 10 ^ 9 * (mπ + 3 * (1 / 10 ^ 9) / 4) ≤ (n * η) * 10 ^ 9 *
        (3 + 3 * (1 / 10 ^ 9) / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hB : c0 * (mπ + 3 * (1 / 10 ^ 9) / 4) ≤ 4 * c0 :=
    by nlinarith
  have hC : (n * η) * (2 + 3 * 10 ^ 9 + 3 / 4) ≤ (n * η) * (sr2lvkpKη L W : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hnη
  have hr : (n : ℝ) * r = (n : ℝ) * (((sr2fsF (S.st xs) : ℚ) : ℝ) - ((S.d xs : ℚ) : ℝ)) +
      (n * η) * (sr2lvkpKη L W : ℝ) := by
    simp only [r]; push_cast; ring
  have hr0 : 0 ≤ r := by
    simp only [r]; push_cast
    have := mul_nonneg (Nat.cast_nonneg (sr2lvkpKη L W) : (0 : ℝ) ≤ _) hηR
    rw [hσv] at hledR
    linarith
  have hexp : (X : ℝ) + P + (n : ℝ) * (S.w xs : ℝ) ≤ sr2lvkprpCq L W + (n : ℝ) * r := by
    rw [hr]
    unfold sr2lvkprpCq
    rw [hσv] at hXb hledR
    have hled' := mul_le_mul_of_nonneg_left hledR hnn
    nlinarith
  calc ((2 ^ g.NF * (g.unS nP + 1) * (g.unT numR + 1) : ℕ) : ℝ) * (2 : ℝ) ^ P * (2 : ℝ) ^ w
      ≤ (2 : ℝ) ^ (X : ℝ) * (2 : ℝ) ^ P * (32 * (2 : ℝ) ^ ((n : ℝ) * (S.w xs : ℝ))) := by
        gcongr
    _ = 32 * (2 : ℝ) ^ ((X : ℝ) + P + (n : ℝ) * (S.w xs : ℝ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]; ring
    _ ≤ 32 * (2 : ℝ) ^ (sr2lvkprpCq L W + (n : ℝ) * r) := by
        gcongr; norm_num
    _ = sr2lvkprpC L W * (2 : ℝ) ^ ((n : ℝ) * r) := by
        rw [Real.rpow_add (by norm_num)]; unfold sr2lvkprpC; ring
    _ ≤ sr2lvkprpC L W * (N : ℝ) ^ r := by
        gcongr
        · unfold sr2lvkprpC; positivity
        · exact sr2lvkdp_two_rpow_le hN1 hr0
    _ ≤ sr2lcPow (sr2lvkprpC L W) K0 N (sr2fsF (S.st xs) - S.d xs + (sr2lvkpKη L W : ℚ) * η) := by
        unfold sr2lcPow
        have hC : 0 ≤ sr2lvkprpC L W := by unfold sr2lvkprpC; positivity
        have hlog : (1 : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ K0 := one_le_pow₀ (by
          have := Real.log_nonneg (by exact_mod_cast hN1 : (1 : ℝ) ≤ N); linarith)
        have hNr : 0 ≤ (N : ℝ) ^ r := by positivity
        calc sr2lvkprpC L W * (N : ℝ) ^ r = sr2lvkprpC L W * 1 * (N : ℝ) ^ r := by ring
          _ ≤ _ := by gcongr

end Price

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
# Shared-rows 2.8532298: the dense visible moment against the test (`ModSr2LayVisKindDensePeMom`)

Prefix `sr2lvkdz`. Step 1 of the `sr2lvkd_pe_final` plan: the moment of population `0` and
alternative `α` of the tuples of a dense visible frame is at most `N^A` times the estimator's test
`Σ_{l₁ ≠ l₂} wt(l₁, l₂) T_α(X_{l₁}, X_{l₂})` (`sr2lvkdz_moment`).
* per tag pair, the `2^σ` tuples have `2^σ N^{R − σ/n} ≤ N^R` rows and `2^σ cR = 2^{MF+MO}(⌊numR /
  2^{MF+MO}⌋ + 1)` padding rows (`sr2lvkdz_rows`);
* the installed masses of all tuples of a pair sum to at most the donor tag's mass: each donor
  has at most one receiver per tag (`Sr2lvgPar.point_eq`);
* `N^{−Σ u σ/n} ≤ 2^{−Σ u σ} ≤ T` (`sr2lvkdz_T_ge`), `N^r ≤ sr2lvkdPw N r` (`sr2lvkdz_pw`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Scalar facts -/

theorem sr2lvkdz_pw {N : ℕ} (hN : 1 ≤ N) (r : ℚ) : (N : ℝ) ^ (r : ℝ) ≤ (sr2lvkdPw N r : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold sr2lvkdPw
  rcases le_or_gt r 0 with hr | hr
  · have : (N : ℝ) ^ (r : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by exact_mod_cast hr)
    push_cast
    exact this.trans (one_le_pow₀ (by norm_num))
  · have hlt : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    have hNle : (N : ℝ) ≤ (2 : ℝ) ^ ((Nat.log2 N : ℝ) + 1) := by
      have : ((N : ℕ) : ℝ) ≤ ((2 ^ (Nat.log2 N + 1) : ℕ) : ℝ) := by exact_mod_cast hlt.le
      push_cast at this
      rw [← Real.rpow_natCast] at this
      push_cast at this
      exact this
    have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.le
    calc (N : ℝ) ^ (r : ℝ) ≤ ((2 : ℝ) ^ ((Nat.log2 N : ℝ) + 1)) ^ (r : ℝ) :=
          Real.rpow_le_rpow (by positivity) hNle hrR
      _ = (2 : ℝ) ^ (((r * ((Nat.log2 N : ℚ) + 1) : ℚ)) : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; push_cast; ring_nf
      _ ≤ (2 : ℝ) ^ ((⌈r * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have := Nat.le_ceil (r * ((Nat.log2 N : ℚ) + 1))
            exact_mod_cast this)
      _ = _ := by rw [Real.rpow_natCast]; push_cast; rfl

theorem sr2lvkdz_rate {N : ℕ} (hN : 2 ≤ N) (σ : ℕ) :
    (srExchRate N σ : ℝ) = (σ : ℝ) / (Nat.log2 N : ℝ) := by
  have h1 : 1 ≤ Nat.log2 N := (Nat.le_log2 (by omega)).2 (by simpa using hN)
  unfold srExchRate
  rw [max_eq_right (by exact_mod_cast h1)]
  push_cast; rfl

/-- `2^{x n} ≤ N^x` for `x ≥ 0`, `n = log₂ N`. -/
theorem sr2lvkdz_two_rpow {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    (2 : ℝ) ^ ((Nat.log2 N : ℝ) * x) ≤ (N : ℝ) ^ x := by
  have h2 : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.log2_self_le (by omega)
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  push_cast at h2
  exact Real.rpow_le_rpow (by positivity) h2 hx

/-- `2^σ N^{−σ/n} ≤ 1`. -/
theorem sr2lvkdz_two_pow_le {N : ℕ} (hN : 2 ≤ N) (σ : ℕ) :
    (2 : ℝ) ^ σ ≤ (N : ℝ) ^ ((srExchRate N σ : ℚ) : ℝ) := by
  have h1 : 1 ≤ Nat.log2 N := (Nat.le_log2 (by omega)).2 (by simpa using hN)
  have hn : (0 : ℝ) < Nat.log2 N := by exact_mod_cast h1
  rw [sr2lvkdz_rate hN]
  have := sr2lvkdz_two_rpow (N := N) (by omega) (x := (σ : ℝ) / Nat.log2 N) (by positivity)
  rw [show (Nat.log2 N : ℝ) * ((σ : ℝ) / Nat.log2 N) = σ by field_simp, Real.rpow_natCast] at this
  exact this

/-- **The local factor dominates the moment weight**: `N^{−Σ_j u_j σ_j / n} ≤ T`. -/
theorem sr2lvkdz_T_ge (L : Sr2LaySpec) (G : Sr2lvkdGeo L.nb) {N : ℕ} (hN : 2 ≤ N) (α X₁ X₂ : ℕ)
    (hu : ∀ j, 0 ≤ (L.alt j 0 α).u) :
    (N : ℝ) ^ (-((L.usig N 0 α (G.sig X₁ X₂) : ℚ) : ℝ)) ≤ sr2lvkdT0 L G N α X₁ X₂ := by
  have h1 : 1 ≤ Nat.log2 N := (Nat.le_log2 (by omega)).2 (by simpa using hN)
  have hn : (0 : ℝ) < Nat.log2 N := by exact_mod_cast h1
  set x : ℝ := ∑ j, ((L.alt j 0 α).u : ℝ) * (G.sigJ X₁ X₂ j : ℝ)
  have hx0 : 0 ≤ x := sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast hu j) (Nat.cast_nonneg _)
  have hus : ((L.usig N 0 α (G.sig X₁ X₂) : ℚ) : ℝ) = x / Nat.log2 N := by
    unfold Sr2LaySpec.usig
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    have : (G.sig X₁ X₂).getD j 0 = G.sigJ X₁ X₂ j := by
      unfold Sr2lvkdGeo.sig
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
    rw [this, sr2lvkdz_rate hN]; ring
  rw [hus]
  have hstep : (N : ℝ) ^ (-(x / Nat.log2 N)) ≤ (2 : ℝ) ^ (-x) := by
    have := sr2lvkdz_two_rpow (N := N) (by omega) (x := x / Nat.log2 N) (by positivity)
    rw [show (Nat.log2 N : ℝ) * (x / Nat.log2 N) = x by field_simp] at this
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
    exact inv_anti₀ (by positivity) this
  refine hstep.trans ?_
  -- 2^{−x} = Π_j Π_c 2^{−u σ_c} ≤ Π_j Π_c 2^{−⌊u σ_c⌋}
  have hsplit : x = ∑ j, ∑ c : Fin (G.nc + 1), ((L.alt j 0 α).u : ℝ) * (G.sigC X₁ X₂ j c : ℝ) := by
    simp only [x, ← mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← G.sigC_sum X₁ X₂ j]; push_cast; rfl
  rw [hsplit, ← sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num)]
  unfold sr2lvkdT0 sr2lvkdTq
  simp only [Rat.cast_prod]
  refine prod_le_prod (fun j _ => by positivity) fun j _ => ?_
  rw [← sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num)]
  refine prod_le_prod (fun c _ => by positivity) fun c _ => ?_
  rw [Rat.cast_zpow, Rat.cast_ofNat, ← Real.rpow_intCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have := Int.floor_le ((L.alt j 0 α).u * (G.sigC X₁ X₂ j c : ℚ))
  have h' : (((⌊(L.alt j 0 α).u * (G.sigC X₁ X₂ j c : ℚ)⌋ : ℤ) : ℚ) : ℝ) ≤
      (((L.alt j 0 α).u * (G.sigC X₁ X₂ j c : ℚ) : ℚ) : ℝ) := by exact_mod_cast this
  push_cast at h' ⊢
  linarith

/-! ## 2. Rows of a tag pair -/

/-- `2^σ · cR = 2^{MF + MO} (⌊numR / 2^{MF+MO}⌋ + 1)`. -/
theorem sr2lvkdz_rows (g : Sr2lvgPar) (hOK : g.OK) (numR l₁ l₂ : ℕ) :
    2 ^ g.sigma l₁ l₂ * g.nRowP numR l₁ l₂ = 2 ^ (g.MF + g.MO) * (g.unT numR + 1) := by
  obtain ⟨hF1, -, hO1, -⟩ := hOK l₁
  obtain ⟨hF2, hF2c, hO2, hO2c⟩ := hOK l₂
  have hcF : (g.cF l₁ l₂).card + (g.xF l₁ l₂).card = g.MF := by
    unfold Sr2lvgPar.cF Sr2lvgPar.xF Sr2lvgPar.MF
    have hu := card_sdiff_add_card (g.SF l₁) (g.SF l₂)
    have hs := card_sdiff_of_subset (union_subset hF1 hF2)
    have hle := card_le_card (union_subset hF1 hF2)
    rw [card_range] at hs hle
    omega
  have hcO : (g.cO l₁ l₂).card + (g.xO l₁ l₂).card = g.MO := by
    unfold Sr2lvgPar.cO Sr2lvgPar.xO Sr2lvgPar.MO
    have hu := card_sdiff_add_card (g.SO l₁) (g.SO l₂)
    have hs := card_sdiff_of_subset (union_subset hO1 hO2)
    have hle := card_le_card (union_subset hO1 hO2)
    rw [card_range] at hs hle
    omega
  unfold Sr2lvgPar.sigma Sr2lvgPar.nRowP
  rw [← hcF, ← hcO]
  ring

/-! ## 3. Sums over the tuples of a frame -/

theorem sr2lvkdz_erase_sum (s : Finset ℕ) (l₁ : ℕ) (f : ℕ → ℝ) :
    ∑ l₂ ∈ s, (if l₁ = l₂ then 0 else f l₂) = ∑ l₂ ∈ s.erase l₁, f l₂ := by
  rw [sum_ite, sum_const_zero, zero_add]
  congr 1
  ext x; simp [eq_comm, and_comm]

theorem sr2lvkdz_sum_getD {β : Type*} (l : List β) (d : β) (F : β → ℝ) :
    ∑ τ ∈ range l.length, F (l.getD τ d) = (l.map F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.map_cons, List.sum_cons]
    ring

theorem sr2lvkdz_sum_flatMap {β γ : Type*} (l : List β) (F : β → List γ) (h : γ → ℝ) :
    ((l.flatMap F).map h).sum = (l.map fun a => ((F a).map h).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem sr2lvkdz_range_sum (n : ℕ) (F : ℕ → ℝ) : ((List.range n).map F).sum = ∑ i ∈ range n, F i :=
  by intros; rfl

/-- Sums over the tuple indices of a frame are sums over tag pairs with `2^σ` crossing words. -/
theorem sr2lvkdz_trips_sum (g : Sr2lvgPar) (f : ℕ → ℕ → ℝ) :
    ∑ τ ∈ range g.trips.length, f (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 =
      ∑ l₁ ∈ range (2 ^ g.nK), ∑ l₂ ∈ range (2 ^ g.nK),
        if l₁ = l₂ then 0 else (2 : ℝ) ^ g.sigma l₁ l₂ * f l₁ l₂ := by
  have h1 := sr2lvkdz_sum_getD g.trips (0, 0, 0) (fun e => f e.1 e.2.1)
  unfold sr2lvlTrip
  rw [h1]
  unfold Sr2lvgPar.trips
  rw [sr2lvkdz_sum_flatMap, ← sr2lvkdz_range_sum]
  congr 1
  refine List.map_congr_left fun l₁ _ => ?_
  rw [sr2lvkdz_sum_flatMap, ← sr2lvkdz_range_sum]
  congr 1
  refine List.map_congr_left fun l₂ _ => ?_
  split_ifs with h
  · simp
  · simp [Function.comp_def, List.map_const', List.sum_replicate, nsmul_eq_mul]

/-- The tuple of an edge is its tag pair and crossing word. -/
theorem sr2lvkdz_trip_etup (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ) (x : Sr2lcEdge numR numJ nP)
    (h : (sr2lvlLab g sigOf π v₀ j₀).etup x < (sr2lvlLab g sigOf π v₀ j₀).nT) :
    sr2lvlTrip g ((sr2lvlLab g sigOf π v₀ j₀).etup x) =
      (g.tag (π x.2.1).val, g.tag x.2.2.2.val,
        g.zOf (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) x.2.2.1.val x.2.2.2.val) := by
  simp only [sr2lvlLab] at h ⊢
  unfold sr2lvlTrip
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_idxOf h

/-- **Donor masses**: summing over the edges of a dense visible frame a weight of the edge's
donor and receiver tags, each donor counts at most once per receiver tag, never its own. -/
theorem sr2lvkdz_donor_sum {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (g : Sr2lvgPar) (hOK : g.OK) (ent : List IncFactor × ℕ) (t : ℕ)
    (Q : ℕ → ℕ → ℝ) (hQ : ∀ l₁ l₂, 0 ≤ Q l₁ l₂) :
    ∑ x ∈ sr2lcEdges inst π (sr2lvgFrame g ent t (numR := numR) π),
        ((inst.L x.1 x.2.1).card : ℝ) * Q (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) ≤
      ∑ l₁ ∈ range (2 ^ g.nK), ∑ l₂ ∈ range (2 ^ g.nK),
        if l₁ = l₂ then 0 else (sr2lvkdMass inst π g.nK l₁ : ℝ) * Q l₁ l₂ := by
  set E := sr2lcEdges inst π (sr2lvgFrame g ent t (numR := numR) π)
  set Sf : ℕ → ℝ := fun l₁ => ∑ l₂ ∈ (range (2 ^ g.nK)).erase l₁, Q l₁ l₂
  -- group by donor
  have hgrp : ∑ x ∈ E, ((inst.L x.1 x.2.1).card : ℝ) * Q (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) =
      ∑ d : Fin numR × Fin numJ, ∑ x ∈ E.filter (fun x => (x.1, x.2.1) = d),
        ((inst.L x.1 x.2.1).card : ℝ) * Q (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) :=
    (sum_fiberwise_of_maps_to (fun x _ => mem_univ _) _).symm
  have hdon : ∀ d : Fin numR × Fin numJ, ∑ x ∈ E.filter (fun x => (x.1, x.2.1) = d),
      ((inst.L x.1 x.2.1).card : ℝ) * Q (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) ≤
        ((inst.L d.1 d.2).card : ℝ) * Sf (g.tag (π d.2).val) := by
    intro d
    set Ed := E.filter (fun x => (x.1, x.2.1) = d)
    have e1 : ∑ x ∈ Ed, ((inst.L x.1 x.2.1).card : ℝ) * Q (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) =
        ((inst.L d.1 d.2).card : ℝ) * ∑ x ∈ Ed, Q (g.tag (π d.2).val) (g.tag x.2.2.2.val) := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx => ?_
      have := (mem_filter.1 hx).2
      rw [← this]
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    -- receivers of one donor have distinct tags, all different from the donor's
    have hedge : ∀ x ∈ Ed, g.binN x.1.val (π x.2.1).val = g.binN x.2.2.1.val x.2.2.2.val ∧
        g.rowN x.1.val (π x.2.1).val = g.rowN x.2.2.1.val x.2.2.2.val ∧
        (x.1, π x.2.1) ≠ (x.2.2.1, x.2.2.2) ∧ (x.1, x.2.1) = d := by
      intro x hx
      obtain ⟨hxE, hxd⟩ := mem_filter.1 hx
      obtain ⟨-, hne, hb, hr⟩ := (mem_filter.1 hxE).2
      exact ⟨congrArg Fin.val hb, congrArg Fin.val hr, hne, hxd⟩
    have hinj : Set.InjOn (fun x : Sr2lcEdge numR numJ nP => g.tag x.2.2.2.val) (Ed : Set _) := by
      intro x hx y hy hxy
      obtain ⟨hbx, hrx, -, hdx⟩ := hedge x hx
      obtain ⟨hby, hry, -, hdy⟩ := hedge y hy
      have hd : (x.1, x.2.1) = (y.1, y.2.1) := hdx.trans hdy.symm
      simp only [Prod.mk.injEq] at hd
      obtain ⟨hd1, hd2⟩ := hd
      rw [hd1, hd2] at hbx hrx
      obtain ⟨ha, hv⟩ := g.point_eq hOK (hbx.symm.trans hby) (hrx.symm.trans hry) hxy
      obtain ⟨x1, x2, x3, x4⟩ := x
      obtain ⟨y1, y2, y3, y4⟩ := y
      simp only at hd1 hd2 ha hv
      subst hd1 hd2
      rw [Fin.ext ha, Fin.ext hv]
    have himg : Ed.image (fun x : Sr2lcEdge numR numJ nP => g.tag x.2.2.2.val) ⊆
        (range (2 ^ g.nK)).erase (g.tag (π d.2).val) := by
      intro l hl
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hl
      obtain ⟨hbx, hrx, hne, hdx⟩ := hedge x hx
      refine mem_erase.2 ⟨fun heq => hne ?_, mem_range.2 (g.tag_lt _)⟩
      have hd2 : x.2.1 = d.2 := by rw [← hdx]
      rw [← hd2] at heq
      obtain ⟨ha, hv⟩ := g.point_eq hOK hbx hrx heq.symm
      exact Prod.ext (Fin.ext hv) (Fin.ext ha)
    calc ∑ x ∈ Ed, Q (g.tag (π d.2).val) (g.tag x.2.2.2.val)
        = ∑ l ∈ Ed.image (fun x : Sr2lcEdge numR numJ nP => g.tag x.2.2.2.val),
            Q (g.tag (π d.2).val) l := (sum_image hinj).symm
      _ ≤ Sf (g.tag (π d.2).val) :=
          sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => hQ _ _
  rw [hgrp]
  refine (sum_le_sum fun d _ => hdon d).trans (le_of_eq ?_)
  -- regroup donors by tag
  have hR : ∀ l₁, (∑ l₂ ∈ range (2 ^ g.nK),
      if l₁ = l₂ then 0 else (sr2lvkdMass inst π g.nK l₁ : ℝ) * Q l₁ l₂) =
        (sr2lvkdMass inst π g.nK l₁ : ℝ) * Sf l₁ := fun l₁ => by
    rw [sr2lvkdz_erase_sum (range (2 ^ g.nK)) l₁ (fun l₂ => (sr2lvkdMass inst π g.nK l₁ : ℝ) * Q l₁ l₂),
      ← mul_sum]
  simp_rw [hR]
  symm
  calc ∑ l₁ ∈ range (2 ^ g.nK), (sr2lvkdMass inst π g.nK l₁ : ℝ) * Sf l₁
      = ∑ l₁ ∈ range (2 ^ g.nK), ∑ v : Fin numR, ∑ j : Fin numJ,
          if (π j).val % 2 ^ g.nK = l₁ then ((inst.L v j).card : ℝ) * Sf l₁ else 0 := by
        unfold sr2lvkdMass
        simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, sum_mul, ite_mul, zero_mul]
    _ = ∑ v : Fin numR, ∑ j : Fin numJ, ∑ l₁ ∈ range (2 ^ g.nK),
          if (π j).val % 2 ^ g.nK = l₁ then ((inst.L v j).card : ℝ) * Sf l₁ else 0 := by
        rw [sum_comm]; exact sum_congr rfl fun v _ => sum_comm
    _ = ∑ v : Fin numR, ∑ j : Fin numJ, ((inst.L v j).card : ℝ) * Sf ((π j).val % 2 ^ g.nK) := by
        refine sum_congr rfl fun v _ => sum_congr rfl fun j _ => ?_
        rw [sum_ite_eq, if_pos (mem_range.2 (Nat.mod_lt _ (by positivity)))]
    _ = _ := by
        rw [Fintype.sum_prod_type]
        rfl

/-! ## 4. The moment against the test -/

/-- One tuple's term against its pair weight. -/
theorem sr2lvkdz_term_le {N : ℝ} (hN : 0 < N) (a ρ b r : ℝ) {σ : ℕ} {cR lM e t P1 P2 : ℝ}
    (hσ : (2 : ℝ) ^ σ ≤ N ^ r) (hP1 : N ^ (ρ + b) ≤ P1) (hP2 : N ^ b ≤ P2) (hcR : 0 ≤ cR)
    (hlM : 0 ≤ lM) (he0 : 0 ≤ e) (het : e ≤ t) :
    (N ^ (ρ - r) + cR + lM / N ^ b) * N ^ (a + b) * e ≤
      N ^ a * ((P1 * ((2 : ℝ) ^ σ)⁻¹ + cR * P2) * t + lM * t) := by
  have hNb : 0 < N ^ b := Real.rpow_pos_of_pos hN b
  have hNr : 0 < N ^ r := Real.rpow_pos_of_pos hN r
  have h1 : (N ^ (ρ - r) + cR + lM / N ^ b) * N ^ (a + b) =
      N ^ a * (N ^ (ρ + b) / N ^ r + cR * N ^ b + lM) := by
    rw [Real.rpow_add hN, Real.rpow_sub hN, Real.rpow_add hN]
    field_simp
  have h2 : N ^ (ρ + b) / N ^ r ≤ P1 * ((2 : ℝ) ^ σ)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hP1 (inv_anti₀ (by positivity) hσ) (inv_nonneg.2 hNr.le)
      ((Real.rpow_nonneg hN.le _).trans hP1)
  have h3 : cR * N ^ b ≤ cR * P2 := mul_le_mul_of_nonneg_left hP2 hcR
  have hin : 0 ≤ N ^ (ρ + b) / N ^ r + cR * N ^ b + lM := by positivity
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hN.le _)
  calc (N ^ (ρ + b) / N ^ r + cR * N ^ b + lM) * e
      ≤ (P1 * ((2 : ℝ) ^ σ)⁻¹ + cR * P2 + lM) * t :=
        mul_le_mul (by linarith) het he0 (by linarith)
    _ = _ := by ring

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}

/-- **Step 1: the moment against the test.** At population `0` and alternative `α`,
`moment ≤ N^A · test_α(φ)`. -/
theorem sr2lvkdz_moment (hL : Sr2LaySpecOK S L)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {N : ℕ} (hN : 2 ≤ N)
    (es : List ℕ) (η : ℚ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2)
    (ξ : ℕ → ZMod (2 ^ w)) {α : ℕ} (hα : α < L.na 0) :
    sr2lcMoment S L N es ((sr2lvkdFamAt S L W η N es inst π rd).tups φ ξ) 0 α ≤
      (N : ℝ) ^ (((S.st (sr2lvkdXs N es)).A : ℚ) : ℝ) *
        sr2lveTest id (sr2lvkdWt S L (sr2lvkdGeoOf L W N es) N es inst π)
          (sr2lvkdT0 L (sr2lvkdGeoOf L W N es) N) α φ := by
  set wt := sr2lvkdWt S L (sr2lvkdGeoOf L W N es) N es inst π
  set T := sr2lvkdT0 L (sr2lvkdGeoOf L W N es) N
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hT0 : ∀ α X₁ X₂, 0 ≤ T α X₁ X₂ := fun α X₁ X₂ => by
    simp only [T, sr2lvkdT0, sr2lvkdTq]; push_cast; positivity
  have hwt0 : ∀ l₁ l₂, 0 ≤ wt l₁ l₂ := fun _ _ => Nat.cast_nonneg _
  have htest0 : 0 ≤ sr2lveTest id wt T α φ := by
    unfold sr2lveTest
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hwt0 _ _) (hT0 _ _ _)
  by_cases h : 0 < numR ∧ 0 < numJ
  swap
  · have : (sr2lvkdFamAt S L W η N es inst π rd).tups φ ξ = [] := dif_neg h
    rw [this]
    simp only [sr2lcMoment, List.filter_nil, List.map_nil, List.sum_nil]
    exact mul_nonneg (Real.rpow_nonneg hNR.le _) htest0
  set g := (sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)
  have hOK : g.OK := (sr2lvkdGeoOf L W N es).par_ok _
  set lab := sr2lvlLab g (fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)) π
    ⟨0, h.1⟩ ⟨0, h.2⟩
  set F := sr2lvgFrame g (sr2lvkdEnt L W η N es) (sr2lvkdT L W η N es) (numR := numR) π
  have htups : (sr2lvkdFamAt S L W η N es inst π rd).tups φ ξ = sr2lvtTups inst π F rd ξ lab :=
    dif_pos h
  obtain ⟨hl, hr⟩ := sr2lvl_lab_ok inst π g hOK (sr2lvkdEnt L W η N es) (sr2lvkdT L W η N es)
    (fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)) ⟨0, h.1⟩ ⟨0, h.2⟩ hdec
  rw [htups]
  -- notation
  set xs := sr2lvkdXs N es
  set s := S.st xs
  set k := L.k xs
  set P1 : ℝ := (sr2lvkdPw N (s.R + s.B - k) : ℝ)
  set P2 : ℝ := (sr2lvkdPw N (s.B - k) : ℝ)
  set t : ℕ → ℕ → ℝ := fun l₁ l₂ => T α (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)
  set f : ℕ → ℕ → ℝ := fun l₁ l₂ =>
    (P1 * ((2 : ℝ) ^ g.sigma l₁ l₂)⁻¹ + (g.nRowP numR l₁ l₂ : ℝ) * P2) * t l₁ l₂
  have hu : ∀ j, 0 ≤ (L.alt j 0 α).u := fun j =>
    ((hW j).alt _ (by
      have hlt := hL.na j 0 (sr2lvkdc_np hL hW) α hα
      have hp := sr2lvkdc_pop hW j
      unfold Sr2LaySpec.alt
      rw [hp] at hlt ⊢
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem hlt)).1
  -- every tuple has population 0
  have hfilt : (sr2lvtTups inst π F rd ξ lab).filter (fun c => c.pop = 0) =
      sr2lvtTups inst π F rd ξ lab := by
    refine List.filter_eq_self.2 fun c hc => ?_
    obtain ⟨τ, -, rfl⟩ := sr2lvt_mem inst π F rd ξ lab hc
    simp [sr2lvtTup, lab, sr2lvlLab]
  -- the per-tuple bound
  have hterm : ∀ τ, sr2stOmega N (sr2stChild S L N es (sr2lvtTup inst π F rd ξ lab τ).sig
      (sr2lvtTup inst π F rd ξ lab τ).pop false) (sr2lvtTup inst π F rd ξ lab τ) *
        (N : ℝ) ^ (-((L.usig N 0 α (sr2lvtTup inst π F rd ξ lab τ).sig : ℚ) : ℝ)) ≤
      (N : ℝ) ^ ((s.A : ℚ) : ℝ) * (f (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 +
        ((sr2lvtTup inst π F rd ξ lab τ).lMass : ℝ) *
          t (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) := by
    intro τ
    set l₁ := (sr2lvlTrip g τ).1
    set l₂ := (sr2lvlTrip g τ).2.1
    have hsig : (sr2lvtTup inst π F rd ξ lab τ).sig = (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂) :=
      rfl
    have hpop : (sr2lvtTup inst π F rd ξ lab τ).pop = 0 := rfl
    have hcR : (sr2lvtTup inst π F rd ξ lab τ).cR = g.nRowP numR l₁ l₂ := rfl
    have hsum : ((sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)).sum = g.sigma l₁ l₂ :=
      ((sr2lvkdGeoOf L W N es).sigma_eq _ l₁ l₂).symm
    obtain ⟨hR, hA, hB, -, -⟩ := sr2lvkdc_child (S := S) hW N es
      ((sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂))
    rw [hsum] at hR
    rw [hpop, hsig]
    unfold sr2stOmega
    rw [hR, hA, hB, hcR]
    have e1 : ((((S.st (List.map (srExchRate N) es)).R - srExchRate N (g.sigma l₁ l₂) : ℚ)) : ℝ) =
        ((S.st (List.map (srExchRate N) es)).R : ℝ) - (srExchRate N (g.sigma l₁ l₂) : ℝ) := by
      push_cast; ring
    have e2 : ((((S.st (List.map (srExchRate N) es)).A + ((S.st (List.map (srExchRate N) es)).B -
        L.k (List.map (srExchRate N) es)) : ℚ)) : ℝ) = ((S.st (List.map (srExchRate N) es)).A : ℝ) +
          (((S.st (List.map (srExchRate N) es)).B - L.k (List.map (srExchRate N) es) : ℚ) : ℝ) := by
      push_cast; ring
    have hP1 : (N : ℝ) ^ ((s.R : ℝ) + ((s.B - k : ℚ) : ℝ)) ≤ P1 := by
      have := sr2lvkdz_pw (N := N) (by omega) (s.R + s.B - k)
      have e : (((s.R + s.B - k : ℚ)) : ℝ) = (s.R : ℝ) + ((s.B - k : ℚ) : ℝ) := by push_cast; ring
      rw [e] at this; exact this
    have hP2 : (N : ℝ) ^ (((s.B - k : ℚ)) : ℝ) ≤ P2 := sr2lvkdz_pw (by omega) _
    rw [e1, e2]
    exact sr2lvkdz_term_le hNR (s.A : ℝ) (s.R : ℝ) ((s.B - k : ℚ) : ℝ) _
      (sr2lvkdz_two_pow_le hN (g.sigma l₁ l₂)) hP1 hP2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Real.rpow_nonneg hNR.le _) (sr2lvkdz_T_ge L (sr2lvkdGeoOf L W N es) hN α _ _ hu)
  -- sum the tuples
  unfold sr2lcMoment
  rw [hfilt]
  unfold sr2lvtTups
  rw [List.map_map, sr2lvkdz_range_sum]
  refine (sum_le_sum fun τ _ => hterm τ).trans ?_
  rw [← mul_sum, sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNR.le _)
  -- rows and padding
  have hrows : ∑ τ ∈ range lab.nT, f (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 =
      ∑ l₁ ∈ range (2 ^ g.nK), ∑ l₂ ∈ range (2 ^ g.nK), if l₁ = l₂ then 0 else
        (P1 + ((2 ^ ((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF + ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) * (numR / 2 ^ ((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF + ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) + 1)
          : ℕ) : ℝ) * P2) * t l₁ l₂ :=
    (sr2lvkdz_trips_sum g f).trans (sum_congr rfl fun l₁ _ => sum_congr rfl fun l₂ _ => by
      split_ifs
      · rfl
      · have hr := sr2lvkdz_rows g hOK numR l₁ l₂
        have hr' : (2 : ℝ) ^ g.sigma l₁ l₂ * (g.nRowP numR l₁ l₂ : ℝ) =
            ((2 ^ ((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF + ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) * (numR / 2 ^ ((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF + ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) + 1)
              : ℕ) : ℝ) := by
          exact_mod_cast hr
        simp only [f]
        rw [← hr']
        field_simp)
  -- donor masses
  have hmass : ∑ τ ∈ range lab.nT, ((sr2lvtTup inst π F rd ξ lab τ).lMass : ℝ) *
      t (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 ≤
        ∑ l₁ ∈ range (2 ^ g.nK), ∑ l₂ ∈ range (2 ^ g.nK),
          if l₁ = l₂ then 0 else (sr2lvkdMass inst π g.nK l₁ : ℝ) * t l₁ l₂ := by
    have e1 : ∀ τ, ((sr2lvtTup inst π F rd ξ lab τ).lMass : ℝ) *
        t (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 =
          ∑ x ∈ (sr2lcEdges inst π F).filter (fun x => lab.etup x = τ),
            ((inst.L x.1 x.2.1).card : ℝ) * t (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) := by
      intro τ
      rw [sr2lvkdt_lMass inst π F rd ξ lab hl hr τ]
      push_cast
      rw [sum_mul]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hxE, hxτ⟩ := mem_filter.1 hx
      have htr := sr2lvkdz_trip_etup g _ π ⟨0, h.1⟩ ⟨0, h.2⟩ x (hl x hxE).1
      change sr2lvlTrip g (lab.etup x) = _ at htr
      rw [hxτ] at htr
      rw [htr]
    simp_rw [e1]
    rw [sum_fiberwise_of_maps_to (fun x hx => mem_range.2 (hl x hx).1)]
    exact sr2lvkdz_donor_sum inst π g hOK _ _ t fun _ _ => hT0 _ _ _
  refine (add_le_add (le_of_eq hrows) hmass).trans (le_of_eq ?_)
  rw [← sum_add_distrib]
  unfold sr2lveTest
  refine sum_congr rfl fun l₁ _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l₂ _ => ?_
  split_ifs
  · simp
  · have hnK : g.nK = (sr2lvkdGeoOf L W N es).nK := rfl
    simp only [wt, sr2lvkdWt, sr2lvkdWq, id, t, P1, P2, s, k, xs, hnK]
    push_cast
    ring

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
# Shared-rows 2.8532298: per-cell pair means of cut sections (`ModSr2LayVisKindCellMean`)

Generic lemmas (prefix `sr2lvcm`), shared by the dense (`sr2lvkd_pe_final`) and projected visible
kinds. A section of `M` targets and `F` sources is cut into cells; each cell's forbidden subset is
the subset of rank `(cell bits) mod C(w, F_c)`. This file bounds the pair mean of
`b^{|S₁ \ S₂|}` (`b = 2^{−u}`) per cell and per section.

* §1 entropy: `sr2lvcmH` (nats), the Gibbs inequality `sr2lvcm_gibbs`, the rounding bound
  `sr2lvcm_H_round` (`H(X, Y) ≤ H(x, y) + 4 log(x + y + 2) + 3 log 2` for `X ≤ x + 2`, `Y ≤ y + 2`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Real

/-! ## 1. Entropy in nats -/

/-- Binary entropy (unnormalized, nats): `(X+Y) log (X+Y) − X log X − Y log Y`. -/
noncomputable def sr2lvcmH (X Y : ℝ) : ℝ := (X + Y) * log (X + Y) - X * log X - Y * log Y

theorem sr2lvcm_entE_eq (m f : ℝ) : entE m f = sr2lvcmH m f / log 2 := by
  unfold entE sr2lvcmH Real.logb; ring

/-- `−log t ≤ 1/t − 1`. -/
theorem sr2lvcm_neg_log_le {t : ℝ} (ht : 0 < t) : -log t ≤ 1 / t - 1 := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr ht)
  rw [one_div, Real.log_inv] at h
  rw [one_div]; linarith

/-- **Gibbs**: entropy is at most cross entropy against any positive proportions `(p, q)`. -/
theorem sr2lvcm_gibbs {X Y p q : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hp : 0 < p) (hq : 0 < q) :
    sr2lvcmH X Y ≤ X * log ((p + q) / p) + Y * log ((p + q) / q) := by
  have hA : 0 ≤ log ((p + q) / p) :=
    Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith)
  have hB : 0 ≤ log ((p + q) / q) :=
    Real.log_nonneg (by rw [le_div_iff₀ hq]; linarith)
  rcases hX.lt_or_eq with hX | rfl
  · rcases hY.lt_or_eq with hY | rfl
    · have hS : 0 < X + Y := by linarith
      have hpq : 0 < p + q := by linarith
      -- log ((p+q) X / (p (X+Y))) ≥ 1 − p (X+Y) / ((p+q) X)
      have h1 := sr2lvcm_neg_log_le (t := (p + q) * X / (p * (X + Y))) (by positivity)
      have h2 := sr2lvcm_neg_log_le (t := (p + q) * Y / (q * (X + Y))) (by positivity)
      have e1 : log ((p + q) * X / (p * (X + Y))) =
          log ((p + q) / p) + log X - log (X + Y) := by
        rw [show (p + q) * X / (p * (X + Y)) = (p + q) / p * X / (X + Y) by
          field_simp]
        rw [Real.log_div (by positivity) hS.ne', Real.log_mul (by positivity) hX.ne']
      have e2 : log ((p + q) * Y / (q * (X + Y))) =
          log ((p + q) / q) + log Y - log (X + Y) := by
        rw [show (p + q) * Y / (q * (X + Y)) = (p + q) / q * Y / (X + Y) by
          field_simp]
        rw [Real.log_div (by positivity) hS.ne', Real.log_mul (by positivity) hY.ne']
      rw [e1] at h1; rw [e2] at h2
      have f1 : 1 / ((p + q) * X / (p * (X + Y))) = p * (X + Y) / ((p + q) * X) := by
        field_simp
      have f2 : 1 / ((p + q) * Y / (q * (X + Y))) = q * (X + Y) / ((p + q) * Y) := by
        field_simp
      rw [f1] at h1; rw [f2] at h2
      have k1 := mul_le_mul_of_nonneg_left h1 hX.le
      have k2 := mul_le_mul_of_nonneg_left h2 hY.le
      have g1 : X * (p * (X + Y) / ((p + q) * X) - 1) = p * (X + Y) / (p + q) - X := by
        field_simp
      have g2 : Y * (q * (X + Y) / ((p + q) * Y) - 1) = q * (X + Y) / (p + q) - Y := by
        field_simp
      have g3 : p * (X + Y) / (p + q) + q * (X + Y) / (p + q) = X + Y := by
        field_simp
      rw [g1] at k1; rw [g2] at k2
      unfold sr2lvcmH
      nlinarith
    · unfold sr2lvcmH; simp; nlinarith
  · unfold sr2lvcmH; simp; nlinarith

/-- Entropy as self cross entropy. -/
theorem sr2lvcm_H_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    sr2lvcmH a b = a * log ((a + b) / a) + b * log ((a + b) / b) := by
  unfold sr2lvcmH
  rw [Real.log_div (by linarith) ha.ne', Real.log_div (by linarith) hb.ne']
  ring

theorem sr2lvcm_mul_log_mono (x : ℕ) : (x : ℝ) * log x ≤ ((x : ℝ) + 1) * log ((x : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have hl : log (x : ℝ) ≤ log ((x : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
    have h0 : 0 ≤ log (x : ℝ) := Real.log_nonneg hx1
    nlinarith

/-- `H(x + 1, y + 1) ≤ H(x, y) + 2 log(x + y + 2) + 2`. -/
theorem sr2lvcm_H_succ (x y : ℕ) :
    sr2lvcmH ((x : ℝ) + 1) ((y : ℝ) + 1) ≤
      sr2lvcmH x y + 2 * log ((x : ℝ) + y + 2) + 2 := by
  have hx := sr2lvcm_mul_log_mono x
  have hy := sr2lvcm_mul_log_mono y
  set s : ℝ := (x : ℝ) + y
  have hs0 : 0 ≤ s := by positivity
  have key : (s + 2) * log (s + 2) - s * log s ≤ 2 * log (s + 2) + 2 := by
    rcases hs0.lt_or_eq with hs | hs
    · have hl := Real.log_le_sub_one_of_pos (x := (s + 2) / s) (by positivity)
      rw [Real.log_div (by linarith) hs.ne'] at hl
      have : s * (log (s + 2) - log s) ≤ s * ((s + 2) / s - 1) :=
        mul_le_mul_of_nonneg_left hl hs.le
      have e : s * ((s + 2) / s - 1) = 2 := by field_simp; ring
      nlinarith
    · rw [← hs]; simp
  unfold sr2lvcmH
  have e : (x : ℝ) + 1 + ((y : ℝ) + 1) = s + 2 := by simp only [s]; ring
  rw [e]
  have e2 : (x : ℝ) + y + 2 = s + 2 := rfl
  rw [e2]
  linarith

/-- **Entropy rounding**: `H(X, Y) ≤ H(x, y) + 4 log(x + y + 2) + 2` for `0 ≤ X ≤ x + 2`,
`0 ≤ Y ≤ y + 2`. -/
theorem sr2lvcm_H_round (x y : ℕ) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXx : X ≤ x + 2)
    (hYy : Y ≤ y + 2) :
    sr2lvcmH X Y ≤ sr2lvcmH x y + 4 * log ((x : ℝ) + y + 2) + 2 := by
  have hp : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hq : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  have hg := sr2lvcm_gibbs hX hY hp hq
  have e : (x : ℝ) + 1 + ((y : ℝ) + 1) = (x : ℝ) + y + 2 := by ring
  rw [e] at hg
  have hs : (1 : ℝ) ≤ (x : ℝ) + y + 2 := by
    linarith [(x.cast_nonneg : (0 : ℝ) ≤ x), (y.cast_nonneg : (0 : ℝ) ≤ y)]
  have hA : 0 ≤ log (((x : ℝ) + y + 2) / ((x : ℝ) + 1)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hp]; linarith [(y.cast_nonneg : (0 : ℝ) ≤ y)])
  have hB : 0 ≤ log (((x : ℝ) + y + 2) / ((y : ℝ) + 1)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hq]; linarith [(x.cast_nonneg : (0 : ℝ) ≤ x)])
  have hA' : log (((x : ℝ) + y + 2) / ((x : ℝ) + 1)) ≤ log ((x : ℝ) + y + 2) := by
    rw [Real.log_div (by linarith) hp.ne']
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (x : ℝ) + 1 by linarith [(x.cast_nonneg : (0 : ℝ) ≤ x)])]
  have hB' : log (((x : ℝ) + y + 2) / ((y : ℝ) + 1)) ≤ log ((x : ℝ) + y + 2) := by
    rw [Real.log_div (by linarith) hq.ne']
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (y : ℝ) + 1 by linarith [(y.cast_nonneg : (0 : ℝ) ≤ y)])]
  have hself := sr2lvcm_H_eq hp hq
  rw [e] at hself
  have hsucc := sr2lvcm_H_succ x y
  have k1 : X * log (((x : ℝ) + y + 2) / ((x : ℝ) + 1)) ≤
      ((x : ℝ) + 2) * log (((x : ℝ) + y + 2) / ((x : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right hXx hA
  have k2 : Y * log (((x : ℝ) + y + 2) / ((y : ℝ) + 1)) ≤
      ((y : ℝ) + 2) * log (((x : ℝ) + y + 2) / ((y : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right hYy hB
  nlinarith

/-! ## 2. One cell -/

/-- The `F`-subsets of `range w`. -/
def sr2lvcmP (w F : ℕ) : Finset (Finset ℕ) := (range w).powersetCard F

theorem sr2lvcm_powerset_sum (a : ℝ) (s : Finset ℕ) :
    ∑ t ∈ s.powerset, a ^ t.card = (a + 1) ^ s.card := by
  rw [← sum_pow_mul_eq_add_pow a 1 s]
  simp

/-- **One receiver set**: `z^F Σ_{S₁} b^{|S₁ \ S₂|} ≤ (1 + b z)^M (1 + z)^F`. -/
theorem sr2lvcm_pair_one (M F : ℕ) {b z : ℝ} (hb : 0 ≤ b) (hz : 0 ≤ z) {S₂ : Finset ℕ}
    (hS₂ : S₂ ∈ sr2lvcmP (M + F) F) :
    z ^ F * ∑ S₁ ∈ sr2lvcmP (M + F) F, b ^ (S₁ \ S₂).card ≤ (1 + b * z) ^ M * (1 + z) ^ F := by
  obtain ⟨hS₂r, hS₂c⟩ := mem_powersetCard.1 hS₂
  set C := range (M + F) \ S₂
  have hC : C.card = M := by
    rw [card_sdiff_of_subset hS₂r, card_range, hS₂c]; omega
  let f : Finset ℕ → Finset ℕ × Finset ℕ := fun S => (S \ S₂, S ∩ S₂)
  let g : Finset ℕ × Finset ℕ → ℝ := fun p => (b * z) ^ p.1.card * z ^ p.2.card
  have h1 : z ^ F * ∑ S₁ ∈ sr2lvcmP (M + F) F, b ^ (S₁ \ S₂).card =
      ∑ S₁ ∈ sr2lvcmP (M + F) F, g (f S₁) := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have hc := card_sdiff_add_card_inter S S₂
    rw [(mem_powersetCard.1 hS).2] at hc
    simp only [g, f, mul_pow]
    rw [← hc, pow_add]; ring
  have hinj : Set.InjOn f (sr2lvcmP (M + F) F : Set (Finset ℕ)) := by
    intro S hS T hT h
    simp only [f, Prod.mk.injEq] at h
    rw [← sdiff_union_inter S S₂, ← sdiff_union_inter T S₂, h.1, h.2]
  have hsub : (sr2lvcmP (M + F) F).image f ⊆ C.powerset ×ˢ S₂.powerset := by
    intro p hp
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hp
    have hSr := (mem_powersetCard.1 hS).1
    simp only [f, mem_product, mem_powerset]
    exact ⟨sdiff_subset_sdiff hSr le_rfl, inter_subset_right⟩
  rw [h1, ← sum_image hinj]
  calc ∑ p ∈ (sr2lvcmP (M + F) F).image f, g p ≤ ∑ p ∈ C.powerset ×ˢ S₂.powerset, g p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by simp only [g]; positivity
    _ = (∑ A ∈ C.powerset, (b * z) ^ A.card) * ∑ B ∈ S₂.powerset, z ^ B.card := by
        rw [sum_product, sum_mul_sum]
    _ = (1 + b * z) ^ M * (1 + z) ^ F := by
        rw [sr2lvcm_powerset_sum, sr2lvcm_powerset_sum, hC, hS₂c, add_comm _ (1 : ℝ),
          add_comm z]

theorem sr2lvcm_P_card (w F : ℕ) : (sr2lvcmP w F).card = w.choose F := by
  simp [sr2lvcmP]

/-- **Pair sum of a cell** over uniform subsets. -/
theorem sr2lvcm_pair_le (M F : ℕ) {b z : ℝ} (hb : 0 ≤ b) (hz : 0 < z) :
    z ^ F * ∑ S₁ ∈ sr2lvcmP (M + F) F, ∑ S₂ ∈ sr2lvcmP (M + F) F, b ^ (S₁ \ S₂).card ≤
      ((M + F).choose F : ℝ) * ((1 + b * z) ^ M * (1 + z) ^ F) := by
  rw [sum_comm, mul_sum]
  refine (sum_le_sum fun S₂ hS₂ => sr2lvcm_pair_one M F hb hz.le hS₂).trans ?_
  rw [sum_const, nsmul_eq_mul, sr2lvcm_P_card]

/-- Sums of a function of `y mod C` over `C k` consecutive values. -/
theorem sr2lvcm_sum_mod (f : ℕ → ℝ) (C : ℕ) : ∀ k : ℕ,
    ∑ y ∈ range (C * k), f (y % C) = k * ∑ r ∈ range C, f r
  | 0 => by simp
  | k + 1 => by
    rw [show C * (k + 1) = C * k + C by ring, sum_range_add, sr2lvcm_sum_mod f C k]
    have : ∑ x ∈ range C, f ((C * k + x) % C) = ∑ r ∈ range C, f r :=
      sum_congr rfl fun x hx => by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 hx)]
    rw [this]; push_cast; ring

/-- **Rank non-uniformity**: `Σ_{y < 2^w} h(unrank y) ≤ (2·2^w/C(w,F)) Σ_S h S`. -/
theorem sr2lvcm_unrank_sum {w F : ℕ} (hF : F ≤ w) (h : Finset ℕ → ℝ) (hh : ∀ S, 0 ≤ h S) :
    ∑ y ∈ range (2 ^ w), h (sr2lvkdUnrank w F y) ≤
      2 * 2 ^ w / (w.choose F : ℝ) * ∑ S ∈ sr2lvcmP w F, h S := by
  set C := w.choose F
  have hC : 0 < C := Nat.choose_pos hF
  have hCw : C ≤ 2 ^ w := Nat.choose_le_two_pow w F
  set k := 2 ^ w / C + 1
  have hk : 2 ^ w ≤ C * k := by
    have := Nat.lt_div_mul_add (a := 2 ^ w) hC
    simp only [k]; nlinarith [Nat.div_add_mod (2 ^ w) C, Nat.mod_lt (2 ^ w) hC]
  set L := sr2lvkdSubs w F
  have hL : L.length = C := sr2lvkd_subs_length w F
  let f : ℕ → ℝ := fun r => h (L.getD r ∅)
  have e1 : ∀ y, h (sr2lvkdUnrank w F y) = f (y % C) := fun y => rfl
  simp_rw [e1]
  have hsum : ∑ r ∈ range C, f r = ∑ S ∈ sr2lvcmP w F, h S := by
    have hnd := sr2lvkd_subs_nodup w F
    have hfin : L.toFinset = sr2lvcmP w F := by
      ext S; simp [L, sr2lvcmP, sr2lvkd_mem_subs, mem_powersetCard]
    rw [← hfin, List.sum_toFinset _ hnd, ← hL]
    simp only [f]
    rw [← Fin.sum_univ_eq_sum_range (fun r => h (L.getD r ∅)), ← List.sum_ofFn]
    congr 1
    apply List.ext_get (by simp; rfl)
    intro i h1 h2
    simp
    rfl
  calc ∑ y ∈ range (2 ^ w), f (y % C) ≤ ∑ y ∈ range (C * k), f (y % C) :=
        sum_le_sum_of_subset_of_nonneg (range_mono hk) fun _ _ _ => hh _
    _ = k * ∑ r ∈ range C, f r := sr2lvcm_sum_mod f C k
    _ ≤ 2 * 2 ^ w / (C : ℝ) * ∑ r ∈ range C, f r := by
        refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => hh _)
        have hCR : (0 : ℝ) < C := by exact_mod_cast hC
        rw [le_div_iff₀ hCR]
        have h1 : ((2 ^ w / C : ℕ) : ℝ) * C ≤ (2 : ℝ) ^ w := by
          exact_mod_cast Nat.div_mul_le_self _ _
        have h2 : (C : ℝ) ≤ 2 ^ w := by exact_mod_cast hCw
        simp only [k]; push_cast; nlinarith
    _ = _ := by rw [hsum]

/-- The pair sum of a cell over its bit words. -/
noncomputable def sr2lvcmCS (w F : ℕ) (b : ℝ) : ℝ :=
  ∑ y₁ ∈ range (2 ^ w), ∑ y₂ ∈ range (2 ^ w),
    b ^ (sr2lvkdUnrank w F y₁ \ sr2lvkdUnrank w F y₂).card

/-- **The cell bound**: `CS · z^F · e^{H(M,F)} ≤ 4^{w} · 4 (w + 1) (1 + b z)^M (1 + z)^F`. -/
theorem sr2lvcm_cell_le (M F : ℕ) {b z : ℝ} (hb : 0 ≤ b) (hz : 0 < z) :
    sr2lvcmCS (M + F) F b * z ^ F * Real.exp (sr2lvcmH M F) ≤
      4 ^ (M + F) * (4 * ((M + F + 1 : ℕ) : ℝ) * ((1 + b * z) ^ M * (1 + z) ^ F)) := by
  set w := M + F
  set C := w.choose F
  have hC : 0 < C := Nat.choose_pos (by omega)
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hF : F ≤ w := by omega
  set κ : ℝ := 2 * 2 ^ w / (C : ℝ)
  have hκ : 0 ≤ κ := by positivity
  -- inner sums
  have hin : ∀ y₁, ∑ y₂ ∈ range (2 ^ w), b ^ (sr2lvkdUnrank w F y₁ \ sr2lvkdUnrank w F y₂).card ≤
      κ * ∑ S₂ ∈ sr2lvcmP w F, b ^ (sr2lvkdUnrank w F y₁ \ S₂).card := fun y₁ =>
    sr2lvcm_unrank_sum hF (fun S => b ^ (sr2lvkdUnrank w F y₁ \ S).card) fun _ => by positivity
  have hout : sr2lvcmCS w F b ≤ κ * (κ * ∑ S₁ ∈ sr2lvcmP w F, ∑ S₂ ∈ sr2lvcmP w F,
      b ^ (S₁ \ S₂).card) := by
    unfold sr2lvcmCS
    calc _ ≤ ∑ y₁ ∈ range (2 ^ w), κ * ∑ S₂ ∈ sr2lvcmP w F,
          b ^ (sr2lvkdUnrank w F y₁ \ S₂).card := sum_le_sum fun y₁ _ => hin y₁
      _ = κ * ∑ y₁ ∈ range (2 ^ w), ∑ S₂ ∈ sr2lvcmP w F,
          b ^ (sr2lvkdUnrank w F y₁ \ S₂).card := by rw [mul_sum]
      _ ≤ κ * (κ * ∑ S₁ ∈ sr2lvcmP w F, ∑ S₂ ∈ sr2lvcmP w F, b ^ (S₁ \ S₂).card) :=
          mul_le_mul_of_nonneg_left (sr2lvcm_unrank_sum hF
            (fun S => ∑ S₂ ∈ sr2lvcmP w F, b ^ (S \ S₂).card)
            fun _ => sum_nonneg fun _ _ => by positivity) hκ
  have hpair := sr2lvcm_pair_le M F hb hz
  -- entropy
  have hent : Real.exp (sr2lvcmH M F) ≤ ((w + 1 : ℕ) : ℝ) * C := by
    have h := modA_binom_entropy_done M F
    rw [sr2lvcm_entE_eq, Real.rpow_def_of_pos (by norm_num)] at h
    have e : Real.log 2 * (sr2lvcmH M F / Real.log 2) = sr2lvcmH M F := by
      field_simp
    rw [e] at h
    simpa [w, C] using h
  set P := ∑ S₁ ∈ sr2lvcmP w F, ∑ S₂ ∈ sr2lvcmP w F, b ^ (S₁ \ S₂).card
  have hP : 0 ≤ P := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hzF : 0 ≤ z ^ F := by positivity
  have hE : 0 ≤ Real.exp (sr2lvcmH M F) := (Real.exp_pos _).le
  have hCS : 0 ≤ sr2lvcmCS w F b :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  set Q := (1 + b * z) ^ M * (1 + z) ^ F
  calc sr2lvcmCS w F b * z ^ F * Real.exp (sr2lvcmH M F)
      ≤ κ * (κ * P) * z ^ F * Real.exp (sr2lvcmH M F) := by gcongr
    _ = κ * κ * (z ^ F * P) * Real.exp (sr2lvcmH M F) := by ring
    _ ≤ κ * κ * (C * Q) * (((w + 1 : ℕ) : ℝ) * C) := by gcongr
    _ = 4 ^ w * (4 * ((w + 1 : ℕ) : ℝ) * Q) := by
        simp only [κ]
        rw [show (4 : ℝ) ^ w = 2 ^ w * 2 ^ w by rw [← mul_pow]; norm_num]
        field_simp; ring

/-! ## 3. A cut section -/

theorem sr2lvcm_mul_log_smul {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (a * t) * log (a * t) = a * t * log a + a * (t * log t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [Real.log_mul ha.ne' ht]; ring

/-- Homogeneity of the entropy. -/
theorem sr2lvcm_H_smul {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    sr2lvcmH (a * x) (a * y) = a * sr2lvcmH x y := by
  rcases ha.lt_or_eq with ha | rfl
  · unfold sr2lvcmH
    rw [show a * x + a * y = a * (x + y) by ring, sr2lvcm_mul_log_smul ha,
      sr2lvcm_mul_log_smul ha, sr2lvcm_mul_log_smul ha]
    ring
  · simp [sr2lvcmH]

/-- A near-equal share is at least the mean minus one. -/
theorem sr2lvcm_part_ge (M c i : ℕ) (hc : 0 < c) :
    (M : ℝ) / c ≤ (sr2lvkdPart M c i : ℝ) + 1 := by
  unfold sr2lvkdPart
  have h1 := Nat.div_add_mod ((i + 1) * M) c
  have h2 := Nat.div_add_mod (i * M) c
  have h3 := Nat.mod_lt ((i + 1) * M) hc
  have hle : i * M / c ≤ (i + 1) * M / c := Nat.div_le_div_right (by nlinarith)
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  rw [div_le_iff₀ hcR, Nat.cast_sub hle]
  have e1 : ((c * ((i + 1) * M / c) + (i + 1) * M % c : ℕ) : ℝ) = (((i + 1) * M : ℕ) : ℝ) := by
    rw [h1]
  have e2 : ((c * (i * M / c) + i * M % c : ℕ) : ℝ) = ((i * M : ℕ) : ℝ) := by rw [h2]
  push_cast at e1 e2
  have h3' : (((i + 1) * M % c : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast h3
  have h4 : (0 : ℝ) ≤ ((i * M % c : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The loss factor of a cell of width `w`. -/
noncomputable def sr2lvcmLoss (w : ℕ) : ℝ := 30 * ((w : ℝ) + 2) ^ 5

theorem sr2lvcm_loss_pos (w : ℕ) : 0 < sr2lvcmLoss w := by unfold sr2lvcmLoss; positivity

/-- **A cut section**: the product of its cell pair sums is at most
`4^{M+F} Π_i 30 (w_i + 2)^5 · exp(−a (H(m, f) − m log(1 + b z) − f log((1 + z)/z)))`
for `M = ⌊a m⌋`, `F = ⌊a f⌋` (as bounds) and any `z > 0`. -/
theorem sr2lvcm_sec_le (M F c : ℕ) (hc : 0 < c) {a m f b z : ℝ} (ha : 0 ≤ a) (hm : 0 < m)
    (hf : 0 < f) (hb : 0 ≤ b) (hz : 0 < z) (hM1 : (M : ℝ) ≤ a * m) (hM2 : a * m < M + 1)
    (hF1 : (F : ℝ) ≤ a * f) (hF2 : a * f < F + 1) :
    ∏ i : Fin c, sr2lvcmCS (sr2lvkdCw M F c i) (sr2lvkdPart F c i) b ≤
      4 ^ (M + F) * (∏ i : Fin c, sr2lvcmLoss (sr2lvkdCw M F c i)) *
        Real.exp (-(a * (sr2lvcmH m f - m * log (1 + b * z) - f * log ((1 + z) / z)))) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  set H0 := sr2lvcmH m f
  -- per cell
  have hcell : ∀ i : Fin c, sr2lvcmCS (sr2lvkdCw M F c i) (sr2lvkdPart F c i) b ≤
      4 ^ (sr2lvkdCw M F c i) * sr2lvcmLoss (sr2lvkdCw M F c i) *
        ((1 + b * z) ^ (sr2lvkdPart M c i) * ((1 + z) / z) ^ (sr2lvkdPart F c i) *
          Real.exp (-(a * H0 / c))) := by
    intro i
    set Mi := sr2lvkdPart M c i
    set Fi := sr2lvkdPart F c i
    have hw : sr2lvkdCw M F c i = Mi + Fi := rfl
    rw [hw]
    have h := sr2lvcm_cell_le Mi Fi hb hz
    -- entropy of the cell
    have hX : a * m / c ≤ (Mi : ℝ) + 2 := by
      have := sr2lvcm_part_ge M c i hc
      have : a * m / c ≤ ((M : ℝ) + 1) / c := div_le_div_of_nonneg_right hM2.le hcR.le
      have : ((M : ℝ) + 1) / c ≤ (M : ℝ) / c + 1 := by
        rw [add_div]; gcongr; rw [div_le_one hcR]; exact_mod_cast hc
      linarith
    have hY : a * f / c ≤ (Fi : ℝ) + 2 := by
      have := sr2lvcm_part_ge F c i hc
      have : a * f / c ≤ ((F : ℝ) + 1) / c := div_le_div_of_nonneg_right hF2.le hcR.le
      have : ((F : ℝ) + 1) / c ≤ (F : ℝ) / c + 1 := by
        rw [add_div]; gcongr; rw [div_le_one hcR]; exact_mod_cast hc
      linarith
    have hr := sr2lvcm_H_round Mi Fi (by positivity) (by positivity) hX hY
    have hhom : sr2lvcmH (a * m / c) (a * f / c) = a * H0 / c := by
      have := sr2lvcm_H_smul (a := a / c) (by positivity) m f
      rw [show a / c * m = a * m / c by ring, show a / c * f = a * f / c by ring] at this
      rw [this]; ring
    rw [hhom] at hr
    -- assemble the cell
    have hw2 : (0 : ℝ) < (Mi : ℝ) + Fi + 2 := by positivity
    have hEi := Real.exp_pos (sr2lvcmH Mi Fi)
    have hzF : (0 : ℝ) < z ^ Fi := by positivity
    have hloss : Real.exp (4 * log ((Mi : ℝ) + Fi + 2) + 2) =
        ((Mi : ℝ) + Fi + 2) ^ 4 * Real.exp 2 := by
      rw [Real.exp_add, show 4 * log ((Mi : ℝ) + Fi + 2) = ((4 : ℕ) : ℝ) * log ((Mi : ℝ) + Fi + 2)
        by norm_num, Real.exp_nat_mul, Real.exp_log hw2]
    have he2 : Real.exp 2 ≤ 15 / 2 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    -- e^{−H_i} ≤ e^{4 log + 2} e^{−aH0/c}
    have hHi : Real.exp (-(sr2lvcmH Mi Fi)) ≤
        Real.exp (4 * log ((Mi : ℝ) + Fi + 2) + 2) * Real.exp (-(a * H0 / c)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    set Q := (1 + b * z) ^ Mi * (1 + z) ^ Fi
    have hQ : 0 ≤ Q := by positivity
    have hCS : sr2lvcmCS (Mi + Fi) Fi b ≤
        4 ^ (Mi + Fi) * (4 * ((Mi + Fi + 1 : ℕ) : ℝ) * Q) / z ^ Fi *
          Real.exp (-(sr2lvcmH Mi Fi)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hEi, le_div_iff₀ hzF]
      linarith
    have hQe : Q / z ^ Fi = (1 + b * z) ^ Mi * ((1 + z) / z) ^ Fi := by
      simp only [Q]; rw [div_pow]; ring
    have hW : (4 : ℝ) * ((Mi + Fi + 1 : ℕ) : ℝ) * (((Mi : ℝ) + Fi + 2) ^ 4 * Real.exp 2) ≤
        30 * (((Mi + Fi : ℕ) : ℝ) + 2) ^ 5 := by
      push_cast
      have h4 : (0 : ℝ) ≤ ((Mi : ℝ) + Fi + 2) ^ 4 := by positivity
      have : (4 : ℝ) * ((Mi : ℝ) + Fi + 1) ≤ 4 * ((Mi : ℝ) + Fi + 2) := by linarith
      calc (4 : ℝ) * ((Mi : ℝ) + Fi + 1) * (((Mi : ℝ) + Fi + 2) ^ 4 * Real.exp 2)
          ≤ 4 * ((Mi : ℝ) + Fi + 2) * (((Mi : ℝ) + Fi + 2) ^ 4 * (15 / 2)) := by gcongr
        _ = 30 * ((Mi : ℝ) + Fi + 2) ^ 5 := by ring
    have hpos4 : (0 : ℝ) ≤ 4 ^ (Mi + Fi) := by positivity
    calc sr2lvcmCS (Mi + Fi) Fi b
        ≤ 4 ^ (Mi + Fi) * (4 * ((Mi + Fi + 1 : ℕ) : ℝ) * Q) / z ^ Fi *
          Real.exp (-(sr2lvcmH Mi Fi)) := hCS
      _ ≤ 4 ^ (Mi + Fi) * (4 * ((Mi + Fi + 1 : ℕ) : ℝ) * Q) / z ^ Fi *
          (Real.exp (4 * log ((Mi : ℝ) + Fi + 2) + 2) * Real.exp (-(a * H0 / c))) := by
          gcongr
      _ = 4 ^ (Mi + Fi) * (4 * ((Mi + Fi + 1 : ℕ) : ℝ) * (((Mi : ℝ) + Fi + 2) ^ 4 *
            Real.exp 2)) * (Q / z ^ Fi * Real.exp (-(a * H0 / c))) := by
          rw [hloss]; ring
      _ ≤ 4 ^ (Mi + Fi) * sr2lvcmLoss (Mi + Fi) *
            (Q / z ^ Fi * Real.exp (-(a * H0 / c))) := by
          unfold sr2lvcmLoss; gcongr
      _ = _ := by rw [hQe]
  -- product over cells
  have hprod := Finset.prod_le_prod (s := univ)
    (fun i _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => pow_nonneg hb _) fun i _ => hcell i
  refine hprod.trans ?_
  simp only [prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, card_univ, Fintype.card_fin]
  rw [sr2lvkd_cw_sum M F c hc, sr2lvkd_part_sum M c hc, sr2lvkd_part_sum F c hc,
    ← Real.exp_nat_mul]
  have hz1 : (1 : ℝ) ≤ (1 + z) / z := by rw [le_div_iff₀ hz]; linarith
  have hbz : (1 : ℝ) ≤ 1 + b * z := by nlinarith
  have k1 : (1 + b * z) ^ M ≤ Real.exp (a * m * log (1 + b * z)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (1 + b * z) ^ M), Real.log_pow]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hM1 (Real.log_nonneg hbz))
  have k2 : ((1 + z) / z) ^ F ≤ Real.exp (a * f * log ((1 + z) / z)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((1 + z) / z) ^ F), Real.log_pow]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hF1 (Real.log_nonneg hz1))
  have e3 : (c : ℝ) * -(a * H0 / c) = -(a * H0) := by field_simp
  rw [e3]
  have hP : (0 : ℝ) ≤ 4 ^ (M + F) * ∏ i : Fin c, sr2lvcmLoss (sr2lvkdCw M F c i) :=
    mul_nonneg (by positivity) (prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le)
  calc 4 ^ (M + F) * (∏ i : Fin c, sr2lvcmLoss (sr2lvkdCw M F c i)) *
        ((1 + b * z) ^ M * ((1 + z) / z) ^ F * Real.exp (-(a * H0)))
      ≤ 4 ^ (M + F) * (∏ i : Fin c, sr2lvcmLoss (sr2lvkdCw M F c i)) *
        (Real.exp (a * m * log (1 + b * z)) * Real.exp (a * f * log ((1 + z) / z)) *
          Real.exp (-(a * H0))) := by gcongr
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-! ## 4. Bit fields -/

/-- Sums over `range (a b)` split into `b` blocks of `a`. -/
theorem sr2lvcm_sum_range_mul (f : ℕ → ℝ) (a : ℕ) : ∀ b : ℕ,
    ∑ x ∈ range (a * b), f x = ∑ i ∈ range b, ∑ j ∈ range a, f (j + a * i)
  | 0 => by simp
  | b + 1 => by
    rw [show a * (b + 1) = a * b + a by ring, sum_range_add, sr2lvcm_sum_range_mul f a b,
      sum_range_succ]
    congr 1
    exact sum_congr rfl fun j _ => by rw [add_comm]

/-- A field inside the low `S` bits ignores the high part. -/
theorem sr2lvcm_field_low {x₀ S : ℕ} (x₁ : ℕ) {o v : ℕ} (h : o + v ≤ S) :
    (x₀ + 2 ^ S * x₁) / 2 ^ o % 2 ^ v = x₀ / 2 ^ o % 2 ^ v := by
  have e : 2 ^ S = 2 ^ o * (2 ^ v * 2 ^ (S - o - v)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e, show 2 ^ o * (2 ^ v * 2 ^ (S - o - v)) * x₁ = 2 ^ o * (2 ^ v * 2 ^ (S - o - v) * x₁) by
    ring, Nat.add_mul_div_left _ _ (by positivity), mul_assoc, Nat.add_mul_mod_self_left]

/-- A field of a field. -/
theorem sr2lvcm_field_field (x o W p v : ℕ) (h : p + v ≤ W) :
    x / 2 ^ o % 2 ^ W / 2 ^ p % 2 ^ v = x / 2 ^ o / 2 ^ p % 2 ^ v := by
  set y := x / 2 ^ o
  conv_rhs => rw [← Nat.mod_add_div y (2 ^ W)]
  rw [sr2lvcm_field_low _ h]

theorem sr2lvcm_off_castSucc {K : ℕ} (w : Fin (K + 1) → ℕ) (i : Fin K) :
    sr2lvkdOff w i.castSucc = sr2lvkdOff (fun j => w j.castSucc) i := by
  unfold sr2lvkdOff
  rw [sum_filter, sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_castSucc_iff, not_lt.2 (Fin.castSucc_lt_last i).le]

theorem sr2lvcm_off_last {K : ℕ} (w : Fin (K + 1) → ℕ) :
    sr2lvkdOff w (Fin.last K) = ∑ j : Fin K, w j.castSucc := by
  unfold sr2lvkdOff
  rw [sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_last]

/-- **Bit fields are independent**: the sum over `x < 2^{Σ w}` of a product of functions of
consecutive fields is the product of the field sums. -/
theorem sr2lvcm_digits : ∀ {K : ℕ} (w : Fin K → ℕ) (g : Fin K → ℕ → ℝ),
    ∑ x ∈ range (2 ^ ∑ k, w k), ∏ k, g k (x / 2 ^ sr2lvkdOff w k % 2 ^ w k) =
      ∏ k, ∑ a ∈ range (2 ^ w k), g k a
  | 0, w, g => by simp
  | K + 1, w, g => by
    set S := ∑ j : Fin K, w j.castSucc
    have hsum : ∑ k, w k = S + w (Fin.last K) := Fin.sum_univ_castSucc w
    rw [hsum, pow_add, sr2lvcm_sum_range_mul, Fin.prod_univ_castSucc, sum_comm]
    simp_rw [Fin.prod_univ_castSucc]
    have hlast : ∀ x₀ ∈ range (2 ^ S), ∀ x₁ ∈ range (2 ^ w (Fin.last K)),
        (x₀ + 2 ^ S * x₁) / 2 ^ sr2lvkdOff w (Fin.last K) % 2 ^ w (Fin.last K) = x₁ := by
      intro x₀ hx₀ x₁ hx₁
      rw [sr2lvcm_off_last, ← show S = ∑ j : Fin K, w j.castSucc from rfl,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (mem_range.1 hx₀), zero_add,
        Nat.mod_eq_of_lt (mem_range.1 hx₁)]
    have hlow : ∀ x₀ x₁ (k : Fin K),
        (x₀ + 2 ^ S * x₁) / 2 ^ sr2lvkdOff w k.castSucc % 2 ^ w k.castSucc =
          x₀ / 2 ^ sr2lvkdOff (fun j => w j.castSucc) k % 2 ^ w k.castSucc := by
      intro x₀ x₁ k
      rw [sr2lvcm_off_castSucc]
      exact sr2lvcm_field_low _ (sr2lvkd_off_add_le (w := fun j => w j.castSucc) k)
    have ih := sr2lvcm_digits (fun j => w j.castSucc) (fun j => g j.castSucc)
    calc ∑ x₀ ∈ range (2 ^ S), ∑ x₁ ∈ range (2 ^ w (Fin.last K)),
          (∏ k : Fin K, g k.castSucc
            ((x₀ + 2 ^ S * x₁) / 2 ^ sr2lvkdOff w k.castSucc % 2 ^ w k.castSucc)) *
          g (Fin.last K) ((x₀ + 2 ^ S * x₁) / 2 ^ sr2lvkdOff w (Fin.last K) % 2 ^ w (Fin.last K))
        = ∑ x₀ ∈ range (2 ^ S), (∏ k : Fin K, g k.castSucc
            (x₀ / 2 ^ sr2lvkdOff (fun j => w j.castSucc) k % 2 ^ w k.castSucc)) *
            ∑ x₁ ∈ range (2 ^ w (Fin.last K)), g (Fin.last K) x₁ := by
          refine sum_congr rfl fun x₀ hx₀ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun x₁ hx₁ => ?_
          rw [hlast x₀ hx₀ x₁ hx₁]
          simp_rw [hlow]
      _ = _ := by rw [← sum_mul, ih]

/-- **Pair version** of `sr2lvcm_digits`. -/
theorem sr2lvcm_digits2 {K : ℕ} (w : Fin K → ℕ) (g : Fin K → ℕ → ℕ → ℝ) :
    ∑ x ∈ range (2 ^ ∑ k, w k), ∑ y ∈ range (2 ^ ∑ k, w k),
      ∏ k, g k (x / 2 ^ sr2lvkdOff w k % 2 ^ w k) (y / 2 ^ sr2lvkdOff w k % 2 ^ w k) =
      ∏ k, ∑ a ∈ range (2 ^ w k), ∑ b ∈ range (2 ^ w k), g k a b := by
  rw [sum_congr rfl fun x _ =>
    sr2lvcm_digits w (fun k b => g k (x / 2 ^ sr2lvkdOff w k % 2 ^ w k) b)]
  exact sr2lvcm_digits w (fun k a => ∑ b ∈ range (2 ^ w k), g k a b)

/-! ## 5. Cell losses are subpolynomial -/

/-- `log t ≤ 2 √t`. -/
theorem sr2lvcm_log_le_sqrt {t : ℝ} (ht : 0 < t) : log t ≤ 2 * Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt ht.le] at h
  linarith

/-- Eventually `log κ + p log(L + 2) ≤ δ (L + 1)`. -/
theorem sr2lvcm_log_eventually (κ p δ : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ) :
    ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → log κ + p * log ((L : ℝ) + 2) ≤ δ * ((L : ℝ) + 1) := by
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * |log κ| / δ)
  obtain ⟨B, hB⟩ := exists_nat_gt ((8 * p / δ) ^ 2)
  refine ⟨A + B, fun L hL => ?_⟩
  have hLA : (A : ℝ) ≤ L := by exact_mod_cast (le_trans (Nat.le_add_right A B) hL)
  have hLB : (B : ℝ) ≤ L := by exact_mod_cast (le_trans (Nat.le_add_left B A) hL)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  -- log κ ≤ δ (L + 1) / 2
  have h1 : log κ ≤ δ * ((L : ℝ) + 1) / 2 := by
    have : 2 * |log κ| / δ < (L : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hδ] at this
    have := le_abs_self (log κ)
    nlinarith
  -- p log (L+2) ≤ δ (L + 1) / 2
  have h2 : p * log ((L : ℝ) + 2) ≤ δ * ((L : ℝ) + 1) / 2 := by
    have ht : (0 : ℝ) < (L : ℝ) + 2 := by linarith
    have hl := sr2lvcm_log_le_sqrt ht
    set r := Real.sqrt ((L : ℝ) + 2)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hrr : r * r = (L : ℝ) + 2 := Real.mul_self_sqrt ht.le
    have hr : 8 * p / δ ≤ r := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * p / δ)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hr' : 8 * p ≤ δ * r := by rw [div_le_iff₀ hδ] at hr; linarith
    have : p * log ((L : ℝ) + 2) ≤ p * (2 * r) := mul_le_mul_of_nonneg_left hl hp
    nlinarith
  linarith

/-- **Cell losses**: for `κ ≥ 1`, `p ≥ 0`, `ε > 0`, eventually in `n`
`(n / (⌊log₂ n⌋ + 1) + 1) (log κ + p log(⌊log₂ n⌋ + 2)) ≤ ε n`. -/
theorem sr2lvcm_loss_eventually (κ p ε : ℝ) (hp : 0 ≤ p) (hε : 0 < ε) :
    ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ((n / (Nat.log2 n + 1) + 1 : ℕ) : ℝ) * (log κ + p * log ((Nat.log2 n : ℝ) + 2)) ≤
        ε * n := by
  obtain ⟨L0, hL0⟩ := sr2lvcm_log_eventually κ p (ε / 2) hp (by positivity)
  refine ⟨2 ^ (L0 + 1), fun n hn => ?_⟩
  set L := Nat.log2 n
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := L0 + 1); omega
  have hLn : 2 ^ L ≤ n := Nat.log2_self_le hn0
  have hLL0 : L0 ≤ L := by
    have h1 : n < 2 ^ (L + 1) := Nat.lt_log2_self
    by_contra hc
    have : 2 ^ (L + 1) ≤ 2 ^ (L0 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hX := hL0 L hLL0
  set X := log κ + p * log ((L : ℝ) + 2)
  have hL1 : (L : ℝ) + 1 ≤ n := by
    have : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    exact_mod_cast this.trans hLn
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hc : ((n / (L + 1) + 1 : ℕ) : ℝ) ≤ (n : ℝ) / ((L : ℝ) + 1) + 1 := by
    push_cast
    have := Nat.cast_div_le (α := ℝ) (m := n) (n := L + 1)
    push_cast at this
    linarith
  rcases le_or_gt X 0 with hX0 | hX0
  · have : ((n / (L + 1) + 1 : ℕ) : ℝ) * X ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hX0
    have : (0 : ℝ) ≤ ε * n := by positivity
    linarith
  · calc ((n / (L + 1) + 1 : ℕ) : ℝ) * X ≤ ((n : ℝ) / ((L : ℝ) + 1) + 1) * X :=
          mul_le_mul_of_nonneg_right hc hX0.le
      _ = (n : ℝ) / ((L : ℝ) + 1) * X + X := by ring
      _ ≤ (n : ℝ) / ((L : ℝ) + 1) * (ε / 2 * ((L : ℝ) + 1)) + ε / 2 * ((L : ℝ) + 1) := by
          gcongr
      _ ≤ ε * n := by
          rw [show (n : ℝ) / ((L : ℝ) + 1) * (ε / 2 * ((L : ℝ) + 1)) = ε / 2 * n by
            field_simp]
          nlinarith

/-! ## 6. Sections against the χ score -/

theorem sr2lvcm_loss_one (w : ℕ) : 1 ≤ sr2lvcmLoss w := by
  unfold sr2lvcmLoss
  have : (1 : ℝ) ≤ ((w : ℝ) + 2) ^ 5 := one_le_pow₀ (by linarith [(w.cast_nonneg : (0 : ℝ) ≤ w)])
  linarith

theorem sr2lvcm_prod_loss_one {c : ℕ} (w : Fin c → ℕ) : 1 ≤ ∏ i, sr2lvcmLoss (w i) :=
  calc (1 : ℝ) = ∏ _i : Fin c, (1 : ℝ) := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) fun i _ => sr2lvcm_loss_one (w i)

/-- The trivial cell bound (`b ≤ 1`). -/
theorem sr2lvcm_CS_triv (w F : ℕ) {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    sr2lvcmCS w F b ≤ 4 ^ w := by
  unfold sr2lvcmCS
  calc _ ≤ ∑ _y₁ ∈ range (2 ^ w), ∑ _y₂ ∈ range (2 ^ w), (1 : ℝ) :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => pow_le_one₀ hb hb1
    _ = 4 ^ w := by
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast
        rw [← mul_pow]; norm_num

theorem sr2lvcm_CS_nonneg (w F : ℕ) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ sr2lvcmCS w F b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => pow_nonneg hb _

/-- The trivial section bound (`b ≤ 1`). -/
theorem sr2lvcm_sec_triv (M F c : ℕ) (hc : 0 < c) {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    ∏ i : Fin c, sr2lvcmCS (sr2lvkdCw M F c i) (sr2lvkdPart F c i) b ≤
      4 ^ (M + F) * ∏ i : Fin c, sr2lvcmLoss (sr2lvkdCw M F c i) := by
  calc _ ≤ ∏ i : Fin c, (4 : ℝ) ^ (sr2lvkdCw M F c i) :=
        prod_le_prod (fun i _ => sr2lvcm_CS_nonneg _ _ hb)
          fun i _ => sr2lvcm_CS_triv _ _ hb hb1
    _ = 4 ^ (M + F) * 1 := by rw [prod_pow_eq_pow_sum, sr2lvkd_cw_sum M F c hc, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sr2lvcm_prod_loss_one _) (by positivity)

/-- `srChi` in nats against the tilted entropy. -/
theorem sr2lvcm_chi_nat {m f u : ℚ} (hu : 0 < u) (hm : 0 < m) (hf : 0 < f)
    (hz : 0 < srChiZ m f u 0) :
    (srChi m f u 0 : ℝ) * log 2 ≤
      sr2lvcmH m f - m * log (1 + (2 : ℝ) ^ (-(u : ℝ)) * (srChiZ m f u 0 : ℝ)) -
        f * log ((1 + (srChiZ m f u 0 : ℝ)) / (srChiZ m f u 0 : ℝ)) := by
  have h := srChi_sound hu hm hf le_rfl hz
  simp only [add_zero] at h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf
  have hzR : (0 : ℝ) < (srChiZ m f u 0 : ℝ) := by exact_mod_cast hz
  have hl2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hE : srEntropyR (m : ℝ) (f : ℝ) * log 2 = sr2lvcmH m f := by
    rw [sr2lvcm_H_eq hmR hfR]; unfold srEntropyR Real.logb; field_simp
  set z := (srChiZ m f u 0 : ℝ)
  have h2 := mul_le_mul_of_nonneg_right h hl2.le
  rw [Real.log_div (by linarith) hzR.ne']
  unfold Real.logb at h2
  have e : (srEntropyR (m : ℝ) (f : ℝ) - (m : ℝ) * (log (1 + 2 ^ (-(u : ℝ)) * z) / log 2) -
      (f : ℝ) * (log (1 + z) / log 2) + (f : ℝ) * (log z / log 2)) * log 2 =
      srEntropyR (m : ℝ) (f : ℝ) * log 2 - m * log (1 + 2 ^ (-(u : ℝ)) * z) -
        f * log (1 + z) + f * log z := by field_simp
  rw [e, hE] at h2
  linarith

/-- **A cut section against `χ`**: for `M ≈ a m`, `F ≈ a f` and power `u ≥ 0` (χ
preconditions when `u > 0`), `Π_cells CS ≤ 4^{M+F} Π Loss · 2^{−a χ(m, f, u)}`. -/
theorem sr2lvcm_sec_chi (M F c : ℕ) (hc : 0 < c) {m f u : ℚ} {a : ℝ} (ha : 0 ≤ a) (hm : 0 < m)
    (hf : 0 < f) (hu : 0 ≤ u) (hpre : 0 < u → 0 < srChiZ m f u 0)
    (hM1 : (M : ℝ) ≤ a * m) (hM2 : a * m < M + 1) (hF1 : (F : ℝ) ≤ a * f) (hF2 : a * f < F + 1) :
    ∏ i : Fin c, sr2lvcmCS (sr2lvkdCw M F c i) (sr2lvkdPart F c i) ((2 : ℝ) ^ (-(u : ℝ))) ≤
      4 ^ (M + F) * (∏ i : Fin c, sr2lvcmLoss (sr2lvkdCw M F c i)) *
        Real.exp (-(a * (srChi m f u 0 : ℝ) * log 2)) := by
  have hb : (0 : ℝ) ≤ (2 : ℝ) ^ (-(u : ℝ)) := by positivity
  rcases hu.lt_or_eq with hu | rfl
  · have hz := hpre hu
    have hzR : (0 : ℝ) < (srChiZ m f u 0 : ℝ) := by exact_mod_cast hz
    refine (sr2lvcm_sec_le M F c hc ha (by exact_mod_cast hm) (by exact_mod_cast hf) hb hzR
      hM1 hM2 hF1 hF2).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (mul_nonneg (by positivity) (prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le))
    have := sr2lvcm_chi_nat hu hm hf hz
    nlinarith
  · have h0 : srChi m f 0 0 = 0 := by simp [srChi]
    rw [h0]
    simp only [Rat.cast_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    exact sr2lvcm_sec_triv M F c hc (by norm_num) (by norm_num)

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
# Shared-rows 2.8532298: sums over disjoint bit fields (`ModSr2LayVisKindProjRestPeFld`)

Prefix `sr2lvkpzf`. For pairwise disjoint bit fields `[o_k, o_k + w_k)` inside `[0, B)`, the sum over
`x < 2^B` of a product of functions of the fields is `2^{B − Σ w}` times the product of the field
sums (`sr2lvkpzf_sum`), with a pair version (`sr2lvkpzf_sum2`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The field `[o, o + w)` of `x`. -/
def sr2lvkpzfF (x o w : ℕ) : ℕ := x / 2 ^ o % 2 ^ w

/-- `x` with the field `[o, o + w)` cut out. -/
def sr2lvkpzfCut (x o w : ℕ) : ℕ := x % 2 ^ o + 2 ^ o * (x / 2 ^ (o + w))

/-- Insert `a` as the field `[o, o + w)` of `y`. -/
def sr2lvkpzfIns (y a o w : ℕ) : ℕ := y % 2 ^ o + 2 ^ o * a + 2 ^ (o + w) * (y / 2 ^ o)

/-- The shifted offset of another field after cutting `[o, o + w)`. -/
def sr2lvkpzfSh (o w o' : ℕ) : ℕ := if o + w ≤ o' then o' - w else o'

theorem sr2lvkpzf_ins_lt {B o w y a : ℕ} (h : o + w ≤ B) (hy : y < 2 ^ (B - w)) (ha : a < 2 ^ w) :
    sr2lvkpzfIns y a o w < 2 ^ B := by
  unfold sr2lvkpzfIns
  have h1 : y % 2 ^ o < 2 ^ o := Nat.mod_lt _ (by positivity)
  have h2 : y / 2 ^ o < 2 ^ (B - w - o) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    have : B - w - o + o = B - w := by omega
    rw [this]; exact hy
  have e : 2 ^ B = 2 ^ (o + w) * 2 ^ (B - w - o) := by rw [← pow_add]; congr 1; omega
  have e2 : 2 ^ (o + w) = 2 ^ o * 2 ^ w := pow_add _ _ _
  rw [e]
  have h3 : 2 ^ o * (a + 1) ≤ 2 ^ o * 2 ^ w := Nat.mul_le_mul_left _ ha
  have h4 : 2 ^ (o + w) * (y / 2 ^ o + 1) ≤ 2 ^ (o + w) * 2 ^ (B - w - o) :=
    Nat.mul_le_mul_left _ h2
  rw [e2] at h4 ⊢
  rw [mul_add] at h3 h4
  linarith

theorem sr2lvkpzf_cut_lt {B o w x : ℕ} (h : o + w ≤ B) (hx : x < 2 ^ B) :
    sr2lvkpzfCut x o w < 2 ^ (B - w) := by
  unfold sr2lvkpzfCut
  have h1 : x % 2 ^ o < 2 ^ o := Nat.mod_lt _ (by positivity)
  have h2 : x / 2 ^ (o + w) < 2 ^ (B - w - o) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    have : B - w - o + (o + w) = B := by omega
    rw [this]; exact hx
  have e : 2 ^ (B - w) = 2 ^ o * 2 ^ (B - w - o) := by rw [← pow_add]; congr 1; omega
  rw [e]
  have h3 : 2 ^ o * (x / 2 ^ (o + w) + 1) ≤ 2 ^ o * 2 ^ (B - w - o) := Nat.mul_le_mul_left _ h2
  rw [mul_add] at h3
  linarith

theorem sr2lvkpzf_cut_ins (y a o w : ℕ) (ha : a < 2 ^ w) :
    sr2lvkpzfCut (sr2lvkpzfIns y a o w) o w = y ∧ sr2lvkpzfF (sr2lvkpzfIns y a o w) o w = a := by
  unfold sr2lvkpzfCut sr2lvkpzfIns sr2lvkpzfF
  simp only [pow_add]
  have hp : 0 < 2 ^ o := by positivity
  have hq : 0 < 2 ^ w := by positivity
  have hr : y % 2 ^ o < 2 ^ o := Nat.mod_lt _ hp
  have e0 : y % 2 ^ o + 2 ^ o * a + 2 ^ o * 2 ^ w * (y / 2 ^ o) =
      y % 2 ^ o + 2 ^ o * (a + 2 ^ w * (y / 2 ^ o)) := by ring
  have hd : (y % 2 ^ o + 2 ^ o * a + 2 ^ o * 2 ^ w * (y / 2 ^ o)) / 2 ^ o =
      a + 2 ^ w * (y / 2 ^ o) := by
    rw [e0, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add]
  have hm : (y % 2 ^ o + 2 ^ o * a + 2 ^ o * 2 ^ w * (y / 2 ^ o)) % 2 ^ o = y % 2 ^ o := by
    rw [e0, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hd2 : (y % 2 ^ o + 2 ^ o * a + 2 ^ o * 2 ^ w * (y / 2 ^ o)) / (2 ^ o * 2 ^ w) =
      y / 2 ^ o := by
    rw [← Nat.div_div_eq_div_mul, hd, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt ha, zero_add]
  refine ⟨?_, ?_⟩
  · rw [hm, hd2]; exact Nat.mod_add_div y (2 ^ o)
  · rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem sr2lvkpzf_ins_cut (x o w : ℕ) :
    sr2lvkpzfIns (sr2lvkpzfCut x o w) (sr2lvkpzfF x o w) o w = x := by
  unfold sr2lvkpzfIns sr2lvkpzfCut sr2lvkpzfF
  have hp : 0 < 2 ^ o := by positivity
  have hr : x % 2 ^ o < 2 ^ o := Nat.mod_lt _ hp
  have h1 : (x % 2 ^ o + 2 ^ o * (x / 2 ^ (o + w))) % 2 ^ o = x % 2 ^ o := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  have h2 : (x % 2 ^ o + 2 ^ o * (x / 2 ^ (o + w))) / 2 ^ o = x / 2 ^ (o + w) := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add]
  rw [h1, h2]
  have e1 := Nat.mod_add_div x (2 ^ o)
  have e2 := Nat.mod_add_div (x / 2 ^ o) (2 ^ w)
  rw [Nat.div_div_eq_div_mul, ← pow_add] at e2
  have e3 : 2 ^ (o + w) = 2 ^ o * 2 ^ w := pow_add _ _ _
  rw [e3] at e2 ⊢
  calc x % 2 ^ o + 2 ^ o * (x / 2 ^ o % 2 ^ w) + 2 ^ o * 2 ^ w * (x / (2 ^ o * 2 ^ w))
      = x % 2 ^ o + 2 ^ o * (x / 2 ^ o % 2 ^ w + 2 ^ w * (x / (2 ^ o * 2 ^ w))) := by ring
    _ = x := by rw [e2, e1]

/-- Another field below the cut. -/
theorem sr2lvkpzf_F_cut_lo {x o w o' w' : ℕ} (h : o' + w' ≤ o) :
    sr2lvkpzfF (sr2lvkpzfCut x o w) o' w' = sr2lvkpzfF x o' w' := by
  unfold sr2lvkpzfF sr2lvkpzfCut
  have e : 2 ^ o = 2 ^ o' * (2 ^ w' * 2 ^ (o - o' - w')) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  -- both sides only see the low `o` bits
  have hlow : ∀ z : ℕ, z / 2 ^ o' % 2 ^ w' = z % 2 ^ o / 2 ^ o' % 2 ^ w' := by
    intro z
    conv_lhs => rw [← Nat.mod_add_div z (2 ^ o)]
    rw [e, show 2 ^ o' * (2 ^ w' * 2 ^ (o - o' - w')) * (z / (2 ^ o' * (2 ^ w' * 2 ^ (o - o' - w'))))
      = 2 ^ o' * (2 ^ w' * (2 ^ (o - o' - w') * (z / (2 ^ o' * (2 ^ w' * 2 ^ (o - o' - w')))))) by
        ring, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
  rw [hlow x, hlow (x % 2 ^ o + 2 ^ o * (x / 2 ^ (o + w))), Nat.add_mul_mod_self_left,
    Nat.mod_mod]

/-- Another field above the cut. -/
theorem sr2lvkpzf_F_cut_hi {x o w o' w' : ℕ} (h : o + w ≤ o') :
    sr2lvkpzfF (sr2lvkpzfCut x o w) (o' - w) w' = sr2lvkpzfF x o' w' := by
  unfold sr2lvkpzfF sr2lvkpzfCut
  have hp : 0 < 2 ^ o := by positivity
  have hr : x % 2 ^ o < 2 ^ o := Nat.mod_lt _ hp
  have e : 2 ^ (o' - w) = 2 ^ o * 2 ^ (o' - w - o) := by rw [← pow_add]; congr 1; omega
  rw [e, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add,
    Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  congr 1
  omega

/-- **Sums over disjoint bit fields.** -/
theorem sr2lvkpzf_sum {ι : Type*} [DecidableEq ι] (f : ι → ℕ → ℝ) (w : ι → ℕ) :
    ∀ (K : Finset ι) (o : ι → ℕ) (B : ℕ), (∀ k ∈ K, o k + w k ≤ B) →
      (∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → o k + w k ≤ o k' ∨ o k' + w k' ≤ o k) →
      ∑ x ∈ range (2 ^ B), ∏ k ∈ K, f k (sr2lvkpzfF x (o k) (w k)) =
        (2 : ℝ) ^ (B - ∑ k ∈ K, w k) * ∏ k ∈ K, ∑ a ∈ range (2 ^ w k), f k a := by
  intro K
  induction K using Finset.induction_on with
  | empty => intro o B _ _; simp
  | @insert k K hk ih =>
    intro o B hin hdisj
    have hkB : o k + w k ≤ B := hin k (mem_insert_self k K)
    -- the other fields, shifted
    set o' : ι → ℕ := fun k' => sr2lvkpzfSh (o k) (w k) (o k')
    have hside : ∀ k' ∈ K, o k' + w k' ≤ o k ∨ o k + w k ≤ o k' := fun k' hk' => by
      have hne : k ≠ k' := fun h => hk (h ▸ hk')
      rcases hdisj k (mem_insert_self k K) k' (mem_insert_of_mem hk') hne with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hF : ∀ x, ∀ k' ∈ K, sr2lvkpzfF (sr2lvkpzfCut x (o k) (w k)) (o' k') (w k') =
        sr2lvkpzfF x (o k') (w k') := fun x k' hk' => by
      by_cases hc : o k + w k ≤ o k'
      · simp only [o', sr2lvkpzfSh, if_pos hc]; exact sr2lvkpzf_F_cut_hi hc
      · simp only [o', sr2lvkpzfSh, if_neg hc]
        rcases hside k' hk' with h | h
        · exact sr2lvkpzf_F_cut_lo h
        · exact absurd h hc
    have hin' : ∀ k' ∈ K, o' k' + w k' ≤ B - w k := fun k' hk' => by
      have := hin k' (mem_insert_of_mem hk')
      rcases hside k' hk' with h | h
      · simp only [o', sr2lvkpzfSh]; split_ifs <;> omega
      · simp only [o', sr2lvkpzfSh]; split_ifs <;> omega
    have hdisj' : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → o' a + w a ≤ o' b ∨ o' b + w b ≤ o' a := by
      intro a ha b hb hab
      have := hdisj a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
      have sa := hside a ha
      have sb := hside b hb
      simp only [o', sr2lvkpzfSh]
      split_ifs <;> omega
    have ih' := ih o' (B - w k) hin' hdisj'
    -- the bijection `x ↔ (cut x, field x)`
    have hbij : ∑ x ∈ range (2 ^ B), ∏ k' ∈ insert k K, f k' (sr2lvkpzfF x (o k') (w k')) =
        ∑ y ∈ range (2 ^ (B - w k)), ∑ a ∈ range (2 ^ w k),
          f k a * ∏ k' ∈ K, f k' (sr2lvkpzfF y (o' k') (w k')) := by
      rw [← sum_product']
      refine sum_nbij' (fun x => (sr2lvkpzfCut x (o k) (w k), sr2lvkpzfF x (o k) (w k)))
        (fun p => sr2lvkpzfIns p.1 p.2 (o k) (w k)) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        have hx' : x < 2 ^ B := by simpa using hx
        simp only [mem_product, mem_range, coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
        exact ⟨sr2lvkpzf_cut_lt hkB hx', Nat.mod_lt _ (by positivity)⟩
      · intro p hp
        have hp' : p.1 < 2 ^ (B - w k) ∧ p.2 < 2 ^ w k := by simpa using hp
        simp only [mem_range, coe_range, Set.mem_Iio]
        exact sr2lvkpzf_ins_lt hkB hp'.1 hp'.2
      · intro x _
        exact sr2lvkpzf_ins_cut x (o k) (w k)
      · intro p hp
        have hp' : p.1 < 2 ^ (B - w k) ∧ p.2 < 2 ^ w k := by simpa using hp
        obtain ⟨h1, h2⟩ := sr2lvkpzf_cut_ins p.1 p.2 (o k) (w k) hp'.2
        exact Prod.ext h1 h2
      · intro x _
        rw [prod_insert hk]
        congr 1
        exact prod_congr rfl fun k' hk' => by rw [hF x k' hk']
    rw [hbij]
    simp_rw [← sum_mul]
    rw [← mul_sum, ih', prod_insert hk, sum_insert hk]
    have hsub : B - (w k + ∑ k' ∈ K, w k') = B - w k - ∑ k' ∈ K, w k' := by omega
    rw [hsub]
    ring

/-- **Pair version.** -/
theorem sr2lvkpzf_sum2 {ι : Type*} [DecidableEq ι] (f : ι → ℕ → ℕ → ℝ) (w : ι → ℕ)
    (K : Finset ι) (o : ι → ℕ) (B : ℕ) (hin : ∀ k ∈ K, o k + w k ≤ B)
    (hdisj : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → o k + w k ≤ o k' ∨ o k' + w k' ≤ o k) :
    ∑ x ∈ range (2 ^ B), ∑ y ∈ range (2 ^ B),
        ∏ k ∈ K, f k (sr2lvkpzfF x (o k) (w k)) (sr2lvkpzfF y (o k) (w k)) =
      ((2 : ℝ) ^ (B - ∑ k ∈ K, w k)) ^ 2 *
        ∏ k ∈ K, ∑ a ∈ range (2 ^ w k), ∑ b ∈ range (2 ^ w k), f k a b := by
  rw [sum_congr rfl fun x _ =>
    sr2lvkpzf_sum (fun k b => f k (sr2lvkpzfF x (o k) (w k)) b) w K o B hin hdisj]
  rw [← mul_sum, sr2lvkpzf_sum (fun k a => ∑ b ∈ range (2 ^ w k), f k a b) w K o B hin hdisj]
  ring

end APSPResearch.Modular.SharedRows

end
end

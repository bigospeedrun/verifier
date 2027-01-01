module

public import Submission.M109
public import Submission.M110
public import Submission.M111
public import Submission.M112
public import Submission.M114
public import Submission.M115
public import Submission.M117
public meta import Submission.M3
public import Submission.M34
public import Submission.M38
public import Submission.M50
public import Submission.M51
public import Submission.M54
public import Submission.M56
public import Submission.M65
public import Submission.M71
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Shared-Rows Light-RAM Compressed Child CSR Extractor Stages 1 & 2 (`ModSrChildCompressTE`)

- `srExtractedChildInst`: pure-math compressed child `SrListInst R_rect I_slab J_rect w`.
- `srExtractedLOff`: prefix offsets for the compressed child `L` array.
- `srExtractTStmt` / `srExtractT_ends`: Stage 1 (`T_OUT` extraction, `O(I_slab * J_rect + I_slab)`).
- `srExtractEStmt` / `srExtractE_ends`: Stage 2 (`E_OFF_OUT, E_I_OUT, E_D_OUT` extraction, `O(R_rect + totalE)`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Pure-Math Compressed Child Instance & Offset Prefix Sum -/

/-- Compressed child `SrListInst R_rect I_slab J_rect w` extracted by `srExtractCompressedCsrBody`. -/
def srExtractedChildInst {numR numI numJ w R_rect I_slab J_rect : ℕ}
    (inst : SrListInst numR numI numJ w)
    (vRMap : Fin R_rect → Fin numR)
    (iMap : Fin I_slab → Fin numI) (hiMap_inj : Function.Injective iMap)
    (jMap : Fin J_rect → Fin numJ)
    (vDMap : Fin R_rect → Fin J_rect → Fin numR)
    (pred : Fin R_rect → Fin J_rect → Bool)
    (delta : Fin R_rect → Fin J_rect → ZMod (2 ^ w))
    (capB_child : ℕ)
    (hcapB_child : ∀ r' : Fin R_rect,
      (∑ j' : Fin J_rect, if pred r' j' then (inst.L (vDMap r' j') (jMap j')).card else 0) ≤ capB_child) :
    SrListInst R_rect I_slab J_rect w where
  T i' j' := inst.T (iMap i') (jMap j')
  E r' i' := inst.E (vRMap r') (iMap i')
  L r' j' := if pred r' j' then (inst.L (vDMap r' j') (jMap j')).image (· + delta r' j') else ∅
  capA := inst.capA
  capB := capB_child
  hcapA r' := by
    calc ∑ i' : Fin I_slab, (inst.E (vRMap r') (iMap i')).card
        = ∑ i ∈ Finset.univ.image iMap, (inst.E (vRMap r') i).card :=
          (Finset.sum_image (f := fun i : Fin numI => (inst.E (vRMap r') i).card)
            fun _ _ _ _ h => hiMap_inj h).symm
      _ ≤ ∑ i : Fin numI, (inst.E (vRMap r') i).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ inst.capA := inst.hcapA (vRMap r')
  hcapB r' := by
    calc ∑ j' : Fin J_rect,
          (if pred r' j' then (inst.L (vDMap r' j') (jMap j')).image (· + delta r' j') else ∅).card
        ≤ ∑ j' : Fin J_rect, if pred r' j' then (inst.L (vDMap r' j') (jMap j')).card else 0 := by
          refine Finset.sum_le_sum fun j' _ => ?_
          split_ifs
          · exact Finset.card_image_le
          · simp
      _ ≤ capB_child := hcapB_child r'

/-- Prefix offsets `lOff'` for the extracted compressed child `L` array. -/
def srExtractedLOff {numR numJ R_rect J_rect : ℕ}
    (jMap : Fin J_rect → Fin numJ) (vDMap : Fin R_rect → Fin J_rect → Fin numR)
    (pred : Fin R_rect → Fin J_rect → Bool) (lOff : ℕ → ℕ) (idx : ℕ) : ℕ :=
  ∑ k ∈ Finset.range idx,
    if hk : k < R_rect * J_rect then
      let hJ : 0 < J_rect := Nat.pos_of_ne_zero fun h0 => by
        have := Nat.lt_of_lt_of_eq hk (by rw [h0, mul_zero]); omega
      let r' : Fin R_rect := ⟨k / J_rect, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hk (Nat.mul_comm _ _))⟩
      let j' : Fin J_rect := ⟨k % J_rect, Nat.mod_lt _ hJ⟩
      if pred r' j' then
        lOff ((vDMap r' j').val * numJ + (jMap j').val + 1) - lOff ((vDMap r' j').val * numJ + (jMap j').val)
      else 0
    else 0





/-! ## 2. Stage Statements -/



/-! ## 3. Stage 1 Verification (`srExtractT_ends`) -/


/-! ## 4. Stage 2 Verification (`srExtractE_ends`) -/






end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Light-RAM Compressed Child CSR Extractor & Debit Router (`ModSrChildCompress`)

- `srRootCompressChild`, `srRootCompress_sols_iff`
- `srNonRootCompressChild`, `srNonRootCompressChildTransposed`, `srNonRootCompress_sols_iff`,
  `srNonRootCompress_pieceCount_le`
- `srRootCompress_Iw_sum_le`, `srCompress_Iw_sum_le`, `srCompressTransposed_Iw_sum_le`

And implements and verifies Deliverable 2:
1. **`srExtractCompressedCsrBody` / `srExtractCompressedCsr_ends`**:
   Composes Stages 1–3 (`srExtractTStmt`, `srExtractEStmt`, `srExtractLStmt`) to materialize a
   complete, valid `SrListCsr (srExtractedChildInst ...) σ.mem` and preimage table (`PRE_VD`,
   `PRE_J`) in `O(I_slab * J_rect + R_rect * J_rect + totalE + totalL)` Light-RAM steps.
2. **`srExpandCompressedDebitsBody` / `srExpandCompressedDebits_ends`**:
   Expands emitted child solutions in `SOLS_OUT` through `PRE_OFF` to original `(v_R, i_orig, j_orig)`
   foreign debits and subtracts `(1, j_orig + 1)` from `(ACC_CNT, ACC_SUM)` in
   `O(nChildSols + nDebits)` Light-RAM steps.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Light-RAM Compressed Child CSR Extractor (`srExtractCompressedCsrBody`) -/



/-- Disjointness bundle for `srExtractCompressedCsr_ends`: the 8 output buffers
(`T_OUT, E_OFF_OUT, E_I_OUT, E_D_OUT, L_OFF_OUT, L_VAL_OUT, PRE_VD, PRE_J`) are pairwise disjoint
and disjoint from all input arrays. -/
structure SrExtractCompressedCsrDisj
    (numR numI numJ R_rect I_slab J_rect eLenIn lLenIn totalE totalL : ℕ)
    (T_IN E_OFF_IN E_I_IN E_D_IN L_OFF_IN L_VAL_IN VR_MAP I_MAP I_INV J_MAP VD_MAP PRED DELTA : ℕ)
    (T_OUT E_OFF_OUT E_I_OUT E_D_OUT L_OFF_OUT L_VAL_OUT PRE_VD PRE_J : ℕ) : Prop where
  hL_disj : L_VAL_IN + lLenIn ≤ L_VAL_OUT ∨ L_VAL_OUT + totalL ≤ L_VAL_IN
  hdisj : ∀ a,
    let inR :=
      (T_IN ≤ a ∧ a < T_IN + numI * numJ) ∨ (E_OFF_IN ≤ a ∧ a < E_OFF_IN + numR + 1) ∨
      (E_I_IN ≤ a ∧ a < E_I_IN + eLenIn) ∨ (E_D_IN ≤ a ∧ a < E_D_IN + eLenIn) ∨
      (L_OFF_IN ≤ a ∧ a < L_OFF_IN + numR * numJ + 1) ∨ (L_VAL_IN ≤ a ∧ a < L_VAL_IN + lLenIn) ∨
      (VR_MAP ≤ a ∧ a < VR_MAP + R_rect) ∨ (I_MAP ≤ a ∧ a < I_MAP + I_slab) ∨
      (I_INV ≤ a ∧ a < I_INV + numI) ∨ (J_MAP ≤ a ∧ a < J_MAP + J_rect) ∨
      (VD_MAP ≤ a ∧ a < VD_MAP + R_rect * J_rect) ∨ (PRED ≤ a ∧ a < PRED + R_rect * J_rect) ∨
      (DELTA ≤ a ∧ a < DELTA + R_rect * J_rect)
    let o1 := T_OUT ≤ a ∧ a < T_OUT + I_slab * J_rect
    let o2 := E_OFF_OUT ≤ a ∧ a < E_OFF_OUT + R_rect + 1
    let o3 := E_I_OUT ≤ a ∧ a < E_I_OUT + totalE
    let o4 := E_D_OUT ≤ a ∧ a < E_D_OUT + totalE
    let o5 := L_OFF_OUT ≤ a ∧ a < L_OFF_OUT + R_rect * J_rect + 1
    let o6 := L_VAL_OUT ≤ a ∧ a < L_VAL_OUT + totalL
    let o7 := PRE_VD ≤ a ∧ a < PRE_VD + R_rect * J_rect
    let o8 := PRE_J ≤ a ∧ a < PRE_J + R_rect * J_rect
    ¬ (inR ∧ (o1 ∨ o2 ∨ o3 ∨ o4 ∨ o5 ∨ o6 ∨ o7 ∨ o8)) ∧
    ¬ (o1 ∧ (o2 ∨ o3 ∨ o4 ∨ o5 ∨ o6 ∨ o7 ∨ o8)) ∧
    ¬ (o2 ∧ (o3 ∨ o4 ∨ o5 ∨ o6 ∨ o7 ∨ o8)) ∧
    ¬ (o3 ∧ (o4 ∨ o5 ∨ o6 ∨ o7 ∨ o8)) ∧
    ¬ (o4 ∧ (o5 ∨ o6 ∨ o7 ∨ o8)) ∧
    ¬ (o5 ∧ (o6 ∨ o7 ∨ o8)) ∧
    ¬ (o6 ∧ (o7 ∨ o8)) ∧
    ¬ (o7 ∧ o8)


/-! ## 2. Light-RAM Compressed Debit Expander & Accumulator Subtractor -/




end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Full `listTask` Driver & Top-Level Reduction (`ModSrFullDriver`)

1. Computes `eLo = ⌊Nat.log2 n · srP⌋` and `qLo = 2 ^ eLo` in `O(log₂ n)` steps using
   `srLog2Body`, `srDivNatBody`, and `srPow2ScalarBody`.
2. Branches on `(N₀ ≤ n ∧ qLo ≤ q ∧ q ≤ 16 * qLo)`:
   - **Fast path**: invokes `srRootPipelineBody` (`srPlanParamsBody` → `srEncodeRootCsrBody` →
     fast root CSR solver `iSolve` → `srDecodeSolsToListTaskBody`).
3. Proves:
   - `srFullListProg_solves : SolvesN listTask ...` (unconditional correctness for all `n, q, K`)
   - `srFullListProg_polyNeed : PolyNeedN ...` (polynomial word, cell, and depth bounds)
   - `srModList_solved_of_rootSolver`: reduces `SrModListSolved (31840987 / 10^8) (28536759 / 10^7)`
     to `SrFastRootSolverRate` (the concrete sub-cubic root CSR solver rate).
   - `apsp_target_28536759_of_rootSolver`: reduces `EndStatement.APSP.SolvedInTime (28536759 / 10^7)`
     to `SrFastRootSolverRate` via `apsp_target_28536759_of_srModList`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

/-! ## 1. Exact Integer `q`-Window Bounds -/

/-- Exact integer lower exponent `⌊Nat.log2 n · 31840987 / 10^8⌋` for the `q ≈ n^srP` window. -/
def srQWinExp (n : ℕ) : ℕ :=
  (Nat.log2 n * 31840987) / 100000000

/-- Lower bound `2 ^ srQWinExp n` of the integer `q`-window. -/
def srQWinLo (n : ℕ) : ℕ :=
  2 ^ srQWinExp n




/-! ## 2. Concrete Light-RAM Branching Driver (`srFullListBody`) -/




/-- Concrete `TaskN` resource need for `srFullListBody`:
max of fallback need, root-pipeline base need, and solver need. -/
def srFullListNeed (N0 M : ℕ) (solveNeed : List ℕ → Need) (ps : List ℕ) : Need :=
  let n := ps.getD 0 0
  let q := ps.getD 1 0
  let K := ps.getD 2 0
  let sN := solveNeed ps
  { word := max (max (srListTaskFallbackNeed ps).word sN.word)
      (srQScale * M + 3 * srQScale * (Nat.log2 n + 1) +
        4 * (n * n * K + 1) + 2 ^ (3 * Nat.log2 n) +
        100000000 * (Nat.log2 n + 2) + 16 * n + 2 * q + N0 + 256)
    cells := max (srListTaskFallbackCells n q) (srRootPipelineBaseCells n q K + sN.cells)
    depth := max 10 (sN.depth + 6) }



/-! ## 3. Complete `SolvesN listTask` & Top-Level Reduction Theorems -/








end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Root-to-Family Child List-Solver Rate Contract (`ModSrChildRateSpec`)
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light Filter

/-! ## 1. Exact Family Interval, Interpolated Saving `d_f(x)` and Order `w_f(x)` -/

/-- The `f`-th family (`0..5`) of `srContactCert`. -/
def srCertFam (f : Fin 6) : SrFamily :=
  match f with
  | ⟨0, _⟩ => srContactFam1
  | ⟨1, _⟩ => srContactFam2
  | ⟨2, _⟩ => srContactFam3
  | ⟨3, _⟩ => srContactFam4
  | ⟨4, _⟩ => srContactFam5
  | ⟨5, _⟩ => srContactFam6





/-- Exact rational exchange `x = e / max 1 (Nat.log2 N)` for integer exchange `e` at base `N`. -/
def srExchRate (N e : ℕ) : ℚ :=
  (e : ℚ) / (max 1 (Nat.log2 N) : ℚ)


/-! ## 2. Exact Light-RAM Child List-Solver Contract (`SrChildListRate`) -/

/-- Exact Light-RAM execution contract for a single compressed root-slab child call
on family `f : Fin 6` at base `N` and integer exchange `e`.
Args (`0..15`):
`0: N, 1: fam, 2: e, 3: numR, 4: numI, 5: numJ, 6: Q (= 2^w),`
`7: T_TAB, 8: E_OFF, 9: E_I, 10: E_D, 11: L_OFF, 12: L_VAL, 13: EY_MASK, 14: SOLS_OUT, 15: SCRATCH`. -/
def SrChildListCallSpec (lim : Limits) (Prog : Program) (dp iFam : ℕ)
    (N : ℕ) (f : Fin 6) (e numR numI numJ w : ℕ)
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    (T_TAB E_OFF E_I E_D L_OFF L_VAL EY_MASK SOLS_OUT SCRATCH : ℕ)
    (steps scratchCells : ℕ) (μ : ℕ → ℤ) : Prop :=
  Meets lim Prog iFam dp
    [(N : ℤ), (f.val : ℤ), (e : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ),
      (T_TAB : ℤ), (E_OFF : ℤ), (E_I : ℤ), (E_D : ℤ), (L_OFF : ℤ), (L_VAL : ℤ),
      (EY_MASK : ℤ), (SOLS_OUT : ℤ), (SCRATCH : ℤ)] μ steps
    fun res μ' =>
      ∃ outList : List (SrSol numR numI numJ w),
        outList.Nodup ∧
        outList.toFinset = srListSolsMasked inst eyMask ∧
        res = (outList.length : ℤ) ∧
        Seg μ' SOLS_OUT (outList.flatMap srSolWords) ∧
        (∀ a < SCRATCH, (a < SOLS_OUT ∨ SOLS_OUT + 5 * outList.length ≤ a) → μ' a = μ a)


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
# Shared-Rows Root Primary Prime-17 Block Witness, Suffix `Φ_block` & `t`-Block Routing (`ModSrRootPrimaryMask`)

1. **Exact Root Primary Rational Identities (`srRootPrimary_rat_ok`, `srRootPrimary_axes_eq`)**:
   Kernel-verified (`decide +kernel`) exact rational relations connecting `srContactPrimary`'s
   mask sections `(F, O)` to `srPrimaryAxes` (`L, W, R, M, D, B`).
2. **Single-Block Functional Suffix `Φ_block` (`srBuildSuffixPhiBlock`, `srBuildSuffixPhiBlock_spec`)**:
   From any prefix-balancing lookup table `lookup : Fin nKeys → Fin d.ACU → ℕ → ℕ` with
   `nKeys * hOrd ≤ d.ABU` and `lookup key a u ≤ d.CU`, builds the 0/1 single-block table
   `Φ_block : List ℤ` of length `d.ACU * d.ABU * d.CU`, proving `IncPhiSplit` and exact
   single-block functional suffix uniqueness.
3. **`t`-Block Suffix-Functional `incPhi` & Cyclic Decomposition (`srIncPhi_tBlock_unique_cu`,
   `srCyclicRawAnswer_eq_own_add_foreign_of_suffix`)**:
   Lifts single-block functional `Φ_block` to `t` blocks (`incPhi`) and proves the exact masked
   own + foreign-tuple decomposition for any `suffixRoute : Fin nBin → Fin nMid → Option (Fin nCU)`
   (allowing unshared row bits `ac = row / nCU` to carry free target bits `inv_T` and `K / K_0`
   cosets independently of `leftMiddle`!).
4. **Finite-Field Linear-Map Uniformity & Single-Block Witness (`srLinMap_zmod17_uniform`,
   `srRootBlk_TO_exists`)**:
   Proves exact uniformity of `M ↦ M x` for any nonzero `x : Fin k → ZMod 17` and constructs
   a single-block pure-shift homomorphism `T_O` with `b_{K_loc} < 1/2` (`|orbits_{K_loc}| ≤ 2 * 2^{17*mO} / |K_loc|`)
   and simultaneous `u_lo, u_hi` joint-shift moment bounds.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## 1. Exact Root Primary Rational Identities -/

/-- Fixed-section evaluation `F` of `srContactPrimary`. -/
def srRootF_eval : SrMaskEval :=
  srEvalMaskSection srContactPrimary.masks.prime srContactPrimary.masks.quotaF
    (srContactPrimary.masks.weights.map fun (pw, wf, _) => (pw, wf)) srContactPrimary.powers

/-- Omitted-section evaluation `O` of `srContactPrimary`. -/
def srRootO_eval : SrMaskEval :=
  srEvalMaskSection srContactPrimary.masks.prime srContactPrimary.masks.quotaO
    (srContactPrimary.masks.weights.map fun (pw, _, wo) => (pw, wo)) srContactPrimary.powers

/-- Lower moment power (`SK, DK`) of `srContactPrimary`. -/
def srRoot_uLo : ℚ := 18756292247 / 40000000000

/-- Upper moment power (`SN, DN, DS, DD`) of `srContactPrimary`. -/
def srRoot_uHi : ℚ := 679759711377 / 1000000000000



/-! ## 2. Single-Block Functional Suffix `Φ_block` & `IncPhiSplit` -/

/-- Builds a single-block 0/1 table `Φ_block : List ℤ` of length `d.ACU * d.ABU * d.CU`
encoding a functional suffix lookup table `lookup : Fin nKeys → Fin d.ACU → ℕ → ℕ` with
`nKeys * hOrd ≤ d.ABU`: entry `(acu, abu, cu)` is `1` iff `abu < nKeys * hOrd` and
`lookup (abu / hOrd) acu (abu % hOrd) = cu + 1`. -/
def srBuildSuffixPhiBlock (d : ShareDims) (nKeys hOrd : ℕ)
    (lookup : Fin nKeys → Fin d.ACU → ℕ → ℕ) : List ℤ :=
  (List.range (d.ACU * d.ABU * d.CU)).map fun idx =>
    let cu := idx % d.CU
    let r := idx / d.CU
    let abu := r % d.ABU
    let acu := r / d.ABU
    if h : acu < d.ACU ∧ abu < nKeys * hOrd ∧ 0 < hOrd then
      let key : Fin nKeys := ⟨abu / hOrd, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h.2.1)⟩
      if lookup key ⟨acu, h.1⟩ (abu % hOrd) = cu + 1 then 1 else 0
    else 0






/-! ## 3. `t`-Block Suffix-Functional `incPhi` & Cyclic Decomposition -/

/-- Base-`B` digit extensionality: if `u, v < B ^ t` have the same `incDigit B _ i` for all
`i < t`, then `u = v`. -/
lemma srIncDigit_ext {B t u v : ℕ} (hB : 0 < B) (hu : u < B ^ t) (hv : v < B ^ t)
    (hdig : ∀ i < t, incDigit B u i = incDigit B v i) : u = v := by
  induction t generalizing u v with
  | zero => simp at hu hv; omega
  | succ t ih =>
    have h0 : u % B = v % B := by simpa [incDigit] using hdig 0 (Nat.succ_pos t)
    have hdiv_u : u / B < B ^ t := by
      rw [Nat.div_lt_iff_lt_mul hB]; simpa [pow_succ, mul_comm] using hu
    have hdiv_v : v / B < B ^ t := by
      rw [Nat.div_lt_iff_lt_mul hB]; simpa [pow_succ, mul_comm] using hv
    have hq : u / B = v / B := ih hdiv_u hdiv_v fun i hi => by
      have hi' := hdig (i + 1) (Nat.succ_lt_succ hi)
      simpa [incDigit, pow_succ', Nat.div_div_eq_div_mul] using hi'
    rw [← Nat.div_add_mod u B, ← Nat.div_add_mod v B, hq, h0]

/-- **`t`-Block Suffix-Functional Uniqueness**: if single-block `x.Φ` has at most one nonzero
`cu < x.d.CU` for each `(acu, abu)`, then `incPhi x acu abu cu` has at most one nonzero
`cu < x.d.CU ^ x.t` for each `(acu, abu)`. -/
theorem srIncPhi_tBlock_unique_cu (x : IncProdInst)
    (hACU : 0 < x.d.ACU) (hABU : 0 < x.d.ABU) (hCU : 0 < x.d.CU)
    (huniq : ∀ acu < x.d.ACU, ∀ abu < x.d.ABU, ∀ cu₁ < x.d.CU, ∀ cu₂ < x.d.CU,
      x.Φ.getD ((acu * x.d.ABU + abu) * x.d.CU + cu₁) 0 ≠ 0 →
      x.Φ.getD ((acu * x.d.ABU + abu) * x.d.CU + cu₂) 0 ≠ 0 → cu₁ = cu₂)
    {acu abu cu₁ cu₂ : ℕ} (hcu₁ : cu₁ < x.d.CU ^ x.t) (hcu₂ : cu₂ < x.d.CU ^ x.t)
    (h1 : incPhi x acu abu cu₁ ≠ 0) (h2 : incPhi x acu abu cu₂ ≠ 0) :
    cu₁ = cu₂ := by
  refine srIncDigit_ext hCU hcu₁ hcu₂ fun i hi => ?_
  have hmem : i ∈ Finset.range x.t := Finset.mem_range.mpr hi
  have hf1 : x.Φ.getD ((incDigit x.d.ACU acu i * x.d.ABU + incDigit x.d.ABU abu i) * x.d.CU +
      incDigit x.d.CU cu₁ i) 0 ≠ 0 := by
    intro h0; exact h1 (Finset.prod_eq_zero hmem h0)
  have hf2 : x.Φ.getD ((incDigit x.d.ACU acu i * x.d.ABU + incDigit x.d.ABU abu i) * x.d.CU +
      incDigit x.d.CU cu₂ i) 0 ≠ 0 := by
    intro h0; exact h2 (Finset.prod_eq_zero hmem h0)
  exact huniq _ (Nat.mod_lt _ hACU) _ (Nat.mod_lt _ hABU) _ (Nat.mod_lt _ hCU) _ (Nat.mod_lt _ hCU) hf1 hf2

set_option maxHeartbeats 1200000 in
/-- **Suffix-Router Masked Own + Foreign Decomposition (`srCyclicRawAnswer_eq_own_add_foreign_of_suffix`)**:
replaces the full-row router `route : Fin nBin → Fin nMid → Option (Fin nRow)` of
`srCyclicRawAnswer_eq_own_add_foreign_masked` with a pure suffix router
`suffixRoute : Fin nBin → Fin nMid → Option (Fin (d.CU ^ t))`, allowing unshared row bits
`ac = row.val / nCU` to carry free target bits `inv_T` and `K / K_0` cosets independently of
`leftMiddle`! -/
theorem srCyclicRawAnswer_eq_own_add_foreign_of_suffix {nB numI nJ w nP nBin nRow nMid nR : ℕ}
    {X K U V Inv Lbl : Type*}
    [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder X]
    [AddCommGroup K] [Fintype K] [DecidableEq K] [LinearOrder K]
    [DecidableEq U] [LinearOrder U] [DecidableEq V] [LinearOrder V]
    [DecidableEq Inv] [DecidableEq Lbl] [Fintype Lbl]
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
    (inst : SrListInst nB numI nJ w)
    (eyMask : Fin numI → Fin nJ → Bool)
    (pool : Fin nJ → Fin nP) (p : ℕ → Fin nP) (hp : ∀ j : Fin nJ, p j.val = pool j)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (decodeMid : Fin nMid → Option (Fin nJ))
    (hdec_lm : ∀ b j, (inst.L b j).Nonempty → decodeMid (leftMiddle b j) = some j)
    (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ)
    (hnI : numI ≤ (incMixDims s.1 s.2).BC ^ t)
    (hnBin : nBin ≤ (incMixDims s.1 s.2).ACU ^ t)
    (hnMid : nMid ≤ (incMixDims s.1 s.2).AB ^ t * (incMixDims s.1 s.2).ABU ^ t)
    (hnRow : nRow ≤ (incMixDims s.1 s.2).AC ^ t * (incMixDims s.1 s.2).CU ^ t)
    (hnACU_pos : 0 < (incMixDims s.1 s.2).ACU)
    (hnABU_pos : 0 < (incMixDims s.1 s.2).ABU)
    (hnCU_pos : 0 < (incMixDims s.1 s.2).CU)
    (hΦ_hit :
      let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
      let nABU := (incMixDims s.1 s.2).ABU ^ t; let nCU := (incMixDims s.1 s.2).CU ^ t
      ∀ b j, (inst.L b j).Nonempty →
        incPhi x (pointBin (b, pool j)).val ((leftMiddle b j).val % nABU)
          ((pointFullRow (b, pool j)).val % nCU) = 1)
    (hΦ_uniq : ∀ acu < (incMixDims s.1 s.2).ACU, ∀ abu < (incMixDims s.1 s.2).ABU,
      ∀ cu₁ < (incMixDims s.1 s.2).CU, ∀ cu₂ < (incMixDims s.1 s.2).CU,
      Φ_block.getD ((acu * (incMixDims s.1 s.2).ABU + abu) * (incMixDims s.1 s.2).CU + cu₁) 0 ≠ 0 →
      Φ_block.getD ((acu * (incMixDims s.1 s.2).ABU + abu) * (incMixDims s.1 s.2).CU + cu₂) 0 ≠ 0 →
      cu₁ = cu₂)
    (A : TransporterAction X K U V) (toPhys : Fin nB × Fin nP → PhysPoint Inv Lbl U V)
    (h_inj : Function.Injective toPhys)
    (h_run_iff_key : ∀ p₁ p₂,
      (pointBin p₁ = pointBin p₂ ∧ pointFullRow p₁ = pointFullRow p₂) ↔
        sameKey A (toPhys p₁) (toPhys p₂))
    (r : Fin nR) (a : Fin nP) :
    let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
      leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
    srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD r a =
      ((bucketCount (srInstSolSetMasked inst eyMask readBlock readI readD) p r a : ℤ),
       (bucketSum (srInstSolSetMasked inst eyMask readBlock readI readD) p r a : ℤ)) +
      ∑ τ : TransporterTuple Lbl X K,
        srCyclicForeignTupleSumMasked inst eyMask pool pointPhase readBlock readI readD A toPhys τ r a := by
  dsimp only
  set x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
    leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
  set d := incMixDims s.1 s.2
  have hnABU_t : 0 < d.ABU ^ t := Nat.pow_pos hnABU_pos
  have hnCU_t : 0 < d.CU ^ t := Nat.pow_pos hnCU_pos
  -- Check that `hΦ_uniq` implies suffix uniqueness on `x`
  have hx_uniq : ∀ (bin : Fin nBin) (row : Fin nRow) (mid : Fin nMid),
      incPhi x bin.val (mid.val % d.ABU ^ t) (row.val % d.CU ^ t) ≠ 0 →
      ∀ b j, (inst.L b j).Nonempty → pointBin (b, pool j) = bin → leftMiddle b j = mid →
        (pointFullRow (b, pool j)).val / d.CU ^ t = row.val / d.CU ^ t →
        pointFullRow (b, pool j) = row := by
    intro bin row mid hnz b j hen hpb hlm hdiv
    have hhit := hΦ_hit b j hen
    rw [hpb, hlm] at hhit
    have hmod_eq : (pointFullRow (b, pool j)).val % d.CU ^ t = row.val % d.CU ^ t :=
      srIncPhi_tBlock_unique_cu x hnACU_pos hnABU_pos hnCU_pos hΦ_uniq
        (Nat.mod_lt _ hnCU_t) (Nat.mod_lt _ hnCU_t) (by rw [hhit]; decide) hnz
    exact Fin.ext (by
      rw [← Nat.div_add_mod (pointFullRow (b, pool j)).val (d.CU ^ t),
          ← Nat.div_add_mod row.val (d.CU ^ t), hdiv, hmod_eq])
  -- Construct a proof-only `route` matching `srCyclicRawAnswer_eq_own_add_foreign_masked`?
  -- Note: `route` is fixed on each `(bin, mid)` only up to `ac`, so we instead apply
  -- `srCyclicRawAnswer_eq_own_add_foreign_masked` to the `ac`-restricted donor set, OR
  -- directly use the fixed `ac_R = (pointFullRow (readBlock r, a)).val / d.CU ^ t`!
  set pR := (readBlock r, a)
  set acR := (pointFullRow pR).val / d.CU ^ t
  -- Define `route_r bin mid` to pick the unique `row` with `row / nCU = acR` and `incPhi = 1`
  classical
  let route_r : Fin nBin → Fin nMid → Option (Fin nRow) := fun bin mid =>
    if h : ∃ row : Fin nRow, row.val / d.CU ^ t = acR ∧
        incPhi x bin.val (mid.val % d.ABU ^ t) (row.val % d.CU ^ t) = 1 then
      some h.choose
    else none
  --Wait: we only need `srCyclicRawAnswer` at `(r, a)`, which only reads `X` at `ac = acR`!
  -- Let's verify `x` at `acR` agrees with `srCyclicMenuIncInstMasked` on the `acR`-filtered `inst`:
  let instR : SrListInst nB numI nJ w :=
    { T := inst.T
      E := inst.E
      L := fun b j => if (pointFullRow (b, pool j)).val / d.CU ^ t = acR then inst.L b j else ∅
      capA := inst.capA
      capB := inst.capB
      hcapA := inst.hcapA
      hcapB := fun b => le_trans (Finset.sum_le_sum fun j _ => by
        split_ifs
        · exact le_rfl
        · simp) (inst.hcapB b) }
  have hdecR : ∀ b j, (instR.L b j).Nonempty → decodeMid (leftMiddle b j) = some j := by
    intro b j hen; dsimp only [instR] at hen
    split_ifs at hen with hac
    · exact hdec_lm b j hen
    · exact absurd hen Finset.not_nonempty_empty
  have hrouteR : ∀ b j, (instR.L b j).Nonempty →
      route_r (pointBin (b, pool j)) (leftMiddle b j) = some (pointFullRow (b, pool j)) := by
    intro b j hen; dsimp only [instR] at hen
    split_ifs at hen with hac
    · have hex : ∃ row : Fin nRow, row.val / d.CU ^ t = acR ∧
          incPhi x (pointBin (b, pool j)).val ((leftMiddle b j).val % d.ABU ^ t)
            (row.val % d.CU ^ t) = 1 :=
        ⟨pointFullRow (b, pool j), hac, hΦ_hit b j hen⟩
      dsimp only [route_r]; rw [dif_pos hex]; congr 1
      have hspec := hex.choose_spec
      exact (hx_uniq (pointBin (b, pool j)) hex.choose (leftMiddle b j)
        (by rw [hspec.2]; decide) b j hen rfl rfl (hac.trans hspec.1.symm)).symm
    · exact absurd hen Finset.not_nonempty_empty
  have hΦ_eq : ∀ acu abu cu,
      incPhi (srCyclicMenuIncInstMasked s t Φ_block instR eyMask pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT) acu abu cu = incPhi x acu abu cu :=
    fun _ _ _ => rfl
  have hΦ_routeR :
      let xR := srCyclicMenuIncInstMasked s t Φ_block instR eyMask pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
      ∀ (bin : Fin nBin) (row : Fin nRow) (mid : Fin nMid),
        (route_r bin mid = some row → incPhi xR bin.val (mid.val % d.ABU ^ t) (row.val % d.CU ^ t) = 1) ∧
        (incPhi xR bin.val (mid.val % d.ABU ^ t) (row.val % d.CU ^ t) ≠ 0 →
          ∀ b j, (instR.L b j).Nonempty → pointBin (b, pool j) = bin → leftMiddle b j = mid →
            (pointFullRow (b, pool j)).val / d.CU ^ t = row.val / d.CU ^ t →
            pointFullRow (b, pool j) = row) := by
    intro xR bin row mid
    constructor
    · intro hrt
      dsimp only [route_r] at hrt
      split_ifs at hrt with hex
      injection hrt with hEq; subst hEq; rw [hΦ_eq]; exact hex.choose_spec.2
    · intro hnz b j hen hpb hlm hdiv
      dsimp only [instR] at hen; split_ifs at hen with hac
      · exact hx_uniq bin row mid (by rwa [← hΦ_eq]) b j hen hpb hlm hdiv
      · exact absurd hen Finset.not_nonempty_empty
  -- `srCyclicRawAnswer` on `x` and `xR` agree at `(r, a)` because `srCyclicRawAnswer` only
  -- queries `incProdCoeff` at `ac = acR`, where `srCyclicLeftEntry` for `inst` and `instR` agree!
  set xR := srCyclicMenuIncInstMasked s t Φ_block instR eyMask pool pointBin pointFullRow pointPhase
    leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
  have hleft_eq : ∀ bin mid e₁,
      srCyclicLeftEntry instR pool pointBin pointFullRow pointPhase leftMiddle (d.CU ^ t) acR bin mid e₁ =
      srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle (d.CU ^ t) acR bin mid e₁ := by
    intro bin mid e₁
    unfold srCyclicLeftEntry
    refine Finset.sum_congr ?_ fun bj hbj => ?_
    · ext bj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, instR]
      constructor
      · rintro ⟨hen, hpb, hac, hlm⟩; rw [if_pos hac] at hen; exact ⟨hen, hpb, hac, hlm⟩
      · rintro ⟨hen, hpb, hac, hlm⟩; rw [if_pos hac]; exact ⟨hen, hpb, hac, hlm⟩
    · have hac := (Finset.mem_filter.mp hbj).2.2.2.1
      simp only [instR, if_pos hac]
  have hcoeff_eq : ∀ bc acu cu e, acu < d.ACU ^ t →
      incProdCoeff xR bc acR acu cu e = incProdCoeff x bc acR acu cu e := by
    intro bc acu cu e hacu
    unfold incProdCoeff
    refine Finset.sum_congr rfl fun ab hab => Finset.sum_congr rfl fun abu habu => ?_
    congr 1
    refine Finset.sum_congr rfl fun e₁ he₁ => ?_
    have hL_eq : xR.L = x.L := rfl
    by_cases hcond : e₁ ≤ e ∧ e - e₁ < x.L
    · rw [if_pos (by rwa [hL_eq]), if_pos hcond]
      congr 1
      have hXeq : ∀ (inst' : SrListInst nB numI nJ w),
          let x' := srCyclicMenuIncInstMasked s t Φ_block inst' eyMask pool pointBin pointFullRow pointPhase
            leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
          x'.X.getD ((((ab * x'.nAC + acR) * x'.nACU + acu) * x'.nABU + abu) * x'.L + e₁) 0 =
          if h : acu < nBin ∧ ab * d.ABU ^ t + abu < nMid then
            let val := srCyclicLeftEntry inst' pool pointBin pointFullRow pointPhase leftMiddle
              (d.CU ^ t) acR ⟨acu, h.1⟩ ⟨ab * d.ABU ^ t + abu, h.2⟩ (e₁ / 2)
            if e₁ % 2 = 0 then val.1 else val.2
          else 0 := by
        intro inst'; dsimp only [srCyclicMenuIncInstMasked, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nABU]
        have hL_pos : 0 < 2 * 2 ^ w := by positivity
        have hABU_lt : abu < d.ABU ^ t := Finset.mem_range.mp habu
        have hAB_lt : ab < d.AB ^ t := Finset.mem_range.mp hab
        have he₁_lt : e₁ < 2 * 2 ^ w := Finset.mem_range.mp he₁
        have hacR : acR < d.AC ^ t := by
          dsimp only [acR]; rw [Nat.div_lt_iff_lt_mul hnCU_t]
          exact lt_of_lt_of_le (pointFullRow pR).isLt hnRow
        have hidx_lt : ((((ab * d.AC ^ t + acR) * d.ACU ^ t + acu) * d.ABU ^ t + abu) * (2 * 2 ^ w) + e₁) <
            d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t * (2 * 2 ^ w) := by
          have h1 : ab * d.AC ^ t + acR < d.AB ^ t * d.AC ^ t := by
            have := Nat.mul_le_mul_right (d.AC ^ t) hAB_lt; rw [Nat.succ_mul] at this; omega
          have h2 : (ab * d.AC ^ t + acR) * d.ACU ^ t + acu < d.AB ^ t * d.AC ^ t * d.ACU ^ t := by
            have := Nat.mul_le_mul_right (d.ACU ^ t) h1; rw [Nat.succ_mul] at this; omega
          have h3 : ((ab * d.AC ^ t + acR) * d.ACU ^ t + acu) * d.ABU ^ t + abu <
              d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t := by
            have := Nat.mul_le_mul_right (d.ABU ^ t) h2; rw [Nat.succ_mul] at this; omega
          have h4 := Nat.mul_le_mul_right (2 * 2 ^ w) h3; rw [Nat.succ_mul] at h4; omega
        have hdiv_L : ((((ab * d.AC ^ t + acR) * d.ACU ^ t + acu) * d.ABU ^ t + abu) * (2 * 2 ^ w) + e₁) / (2 * 2 ^ w) =
            ((ab * d.AC ^ t + acR) * d.ACU ^ t + acu) * d.ABU ^ t + abu := by
          rw [mul_comm _ (2 * 2 ^ w), Nat.mul_add_div hL_pos, Nat.div_eq_of_lt he₁_lt, add_zero]
        have hdiv_ABU : (((ab * d.AC ^ t + acR) * d.ACU ^ t + acu) * d.ABU ^ t + abu) / d.ABU ^ t =
            (ab * d.AC ^ t + acR) * d.ACU ^ t + acu := by
          rw [mul_comm _ (d.ABU ^ t), Nat.mul_add_div hnABU_t, Nat.div_eq_of_lt hABU_lt, add_zero]
        have hdiv_ACU : ((ab * d.AC ^ t + acR) * d.ACU ^ t + acu) / d.ACU ^ t = ab * d.AC ^ t + acR := by
          rw [mul_comm _ (d.ACU ^ t), Nat.mul_add_div (Nat.pow_pos hnACU_pos), Nat.div_eq_of_lt hacu, add_zero]
        have hdiv_AC : (ab * d.AC ^ t + acR) / d.AC ^ t = ab := by
          rw [mul_comm _ (d.AC ^ t), Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le _) hacR),
            Nat.div_eq_of_lt hacR, add_zero]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx_lt]
        dsimp only [d] at hdiv_L hdiv_ABU hdiv_ACU hdiv_AC hABU_lt hacu hacR ⊢
        simp only [Option.map_some, Option.getD_some,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt he₁_lt, hdiv_L,
          Nat.mod_eq_of_lt hABU_lt, hdiv_ABU,
          Nat.mod_eq_of_lt hacu, hdiv_ACU,
          Nat.mod_eq_of_lt hacR, hdiv_AC]
      change (srCyclicMenuIncInstMasked s t Φ_block instR eyMask pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT).X.getD _ 0 =
        (srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT).X.getD _ 0
      rw [hXeq instR, hXeq inst]
      split_ifs with hcond'
      · dsimp only; rw [hleft_eq]
      · dsimp only; rw [hleft_eq]
      · rfl
    · rw [if_neg (by rwa [hL_eq]), if_neg hcond]
  have hraw_eq : srCyclicRawAnswer xR pointBin pointFullRow pointPhase readBlock readI readD r a =
      srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD r a := by
    have hget : ∀ e < 2 * x.L - 1,
        let pos := ((((readI r).val * x.nAC + acR) * x.nACU + (pointBin pR).val) * x.nCU +
          (pointFullRow pR).val % x.nCU) * (2 * x.L - 1)
        (incProdList xR).getD (pos + e) 0 = (incProdList x).getD (pos + e) 0 := by
      intro e he pos
      have hL2_pos : 0 < 2 * x.L - 1 := by dsimp only [x, srCyclicMenuIncInstMasked]; have := Nat.two_pow_pos w; omega
      have hbc : (readI r).val < x.nBC := lt_of_lt_of_le (readI r).isLt hnI
      have hac : acR < x.nAC := by
        dsimp only [acR, x, srCyclicMenuIncInstMasked]; rw [Nat.div_lt_iff_lt_mul hnCU_t]
        exact lt_of_lt_of_le (pointFullRow pR).isLt hnRow
      have hacu : (pointBin pR).val < x.nACU := lt_of_lt_of_le (pointBin pR).isLt hnBin
      have hcu : (pointFullRow pR).val % x.nCU < x.nCU := Nat.mod_lt _ hnCU_t
      have hlen_lt : pos + e < x.lenZ := by
        dsimp only [pos, IncProdInst.lenZ]
        have h1 : (readI r).val * x.nAC + acR < x.nBC * x.nAC := by
          have := Nat.mul_le_mul_right x.nAC hbc; rw [Nat.succ_mul] at this; omega
        have h2 : ((readI r).val * x.nAC + acR) * x.nACU + (pointBin pR).val < x.nBC * x.nAC * x.nACU := by
          have := Nat.mul_le_mul_right x.nACU h1; rw [Nat.succ_mul] at this; omega
        have h3 : (((readI r).val * x.nAC + acR) * x.nACU + (pointBin pR).val) * x.nCU +
            (pointFullRow pR).val % x.nCU < x.nBC * x.nAC * x.nACU * x.nCU := by
          have := Nat.mul_le_mul_right x.nCU h2; rw [Nat.succ_mul] at this; omega
        have h4 := Nat.mul_le_mul_right (2 * x.L - 1) h3; rw [Nat.succ_mul] at h4; omega
      have hget1 : ∀ (x' : IncProdInst), x'.d = x.d → x'.t = x.t → x'.L = x.L →
          (incProdList x').getD (pos + e) 0 =
            incProdCoeff x' (readI r).val acR (pointBin pR).val ((pointFullRow pR).val % x.nCU) e := by
        intro x' hd ht hL
        have hlen' : pos + e < x'.lenZ := by
          simpa [IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nCU,
            hd, ht, hL] using hlen_lt
        unfold incProdList
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlen']
        have hnCU : x'.nCU = x.nCU := by simp [IncProdInst.nCU, hd, ht]
        have hnACU : x'.nACU = x.nACU := by simp [IncProdInst.nACU, hd, ht]
        have hnAC : x'.nAC = x.nAC := by simp [IncProdInst.nAC, hd, ht]
        have hmodL2 : (pos + e) % (2 * x.L - 1) = e := by
          dsimp only [pos]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt he]
        have hdivL2 : (pos + e) / (2 * x.L - 1) =
            (((readI r).val * x.nAC + acR) * x.nACU + (pointBin pR).val) * x.nCU +
              (pointFullRow pR).val % x.nCU := by
          dsimp only [pos]; rw [mul_comm _ (2 * x.L - 1), Nat.mul_add_div hL2_pos, Nat.div_eq_of_lt he, add_zero]
        have hdivCU : ((((readI r).val * x.nAC + acR) * x.nACU + (pointBin pR).val) * x.nCU +
            (pointFullRow pR).val % x.nCU) / x.nCU =
            ((readI r).val * x.nAC + acR) * x.nACU + (pointBin pR).val := by
          rw [mul_comm _ x.nCU, Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le _) hcu), Nat.div_eq_of_lt hcu, add_zero]
        have hdivACU : (((readI r).val * x.nAC + acR) * x.nACU + (pointBin pR).val) / x.nACU =
            (readI r).val * x.nAC + acR := by
          rw [mul_comm _ x.nACU, Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le _) hacu), Nat.div_eq_of_lt hacu, add_zero]
        have hdivAC : ((readI r).val * x.nAC + acR) / x.nAC = (readI r).val := by
          rw [mul_comm _ x.nAC, Nat.mul_add_div (lt_of_le_of_lt (Nat.zero_le _) hac),
            Nat.div_eq_of_lt hac, add_zero]
        simp only [Option.map_some, Option.getD_some, hL, hnCU, hnACU, hnAC,
          hmodL2, hdivL2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcu, hdivCU,
          Nat.mod_eq_of_lt hacu, hdivACU, Nat.mod_eq_of_lt hac, hdivAC]
      rw [hget1 xR rfl rfl rfl, hget1 x rfl rfl rfl]
      exact hcoeff_eq _ _ _ _ hacu
    unfold srCyclicRawAnswer
    dsimp only
    have hQ := Nat.two_pow_pos w
    have htar : (readD r + pointPhase pR).val < 2 ^ w := ZMod.val_lt _
    have hxL : 2 * x.L - 1 = 4 * 2 ^ w - 1 := by
      dsimp only [x, srCyclicMenuIncInstMasked]; omega
    have hxR_nAC : xR.nAC = x.nAC := rfl
    have hxR_nACU : xR.nACU = x.nACU := rfl
    have hxR_nCU : xR.nCU = x.nCU := rfl
    have hx_nCU : x.nCU = d.CU ^ t := rfl
    rw [hxR_nAC, hxR_nACU, hxR_nCU]
    have h1 := hget (2 * (readD r + pointPhase pR).val) (by omega)
    have h2 := hget (2 * (readD r + pointPhase pR).val + 1) (by omega)
    dsimp only [pR, acR] at h1 h2
    rw [hxL, ← hx_nCU] at h1 h2
    have h2' := by simpa only [add_assoc] using h2
    have hpair_add : ∀ {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℤ},
        a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → d₁ = d₂ → (a₁, b₁) + (c₁, d₁) = (a₂, b₂) + (c₂, d₂) := by
      intro _ _ _ _ _ _ _ _ h1 h2 h3 h4; rw [h1, h2, h3, h4]
    split_ifs with ht2
    · change (readD r + pointPhase pR).val + 1 < 2 ^ w at ht2
      have h3 := hget (2 * ((readD r + pointPhase pR).val + 2 ^ w)) (by omega)
      have h4 := hget (2 * ((readD r + pointPhase pR).val + 2 ^ w) + 1) (by omega)
      dsimp only [pR, acR] at h3 h4; rw [hxL, ← hx_nCU] at h3 h4
      exact hpair_add h1 h2' h3 (by simpa only [add_assoc] using h4)
    · exact hpair_add h1 h2' rfl rfl
  rw [← hraw_eq]
  rw [srCyclicRawAnswer_eq_own_add_foreign_masked s t Φ_block instR eyMask pool p hp
    pointBin pointFullRow pointPhase leftMiddle decodeMid route_r hdecR hrouteR
    readBlock readI readD Bd PHI X_OUT Y_OUT Z_OUT hnI hnBin hnMid hnRow hnABU_t hnCU_t
    hΦ_routeR A toPhys h_inj h_run_iff_key r a]
  congr 1
  · -- Own bucket agrees because `pointFullRow (readBlock r, a)` has `/ d.CU^t = acR`!
    have hsol_eq : ∀ j : Fin nJ, pool j = a →
        (instR.T (readI r) j - readD r ∈ instR.L (readBlock r) j ↔
         inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j) := by
      intro j hpa; dsimp only [instR]; rw [hpa, if_pos rfl]
    have hfilt : (srInstSolSetMasked instR eyMask readBlock readI readD r).filter (fun u => p u = a) =
        (srInstSolSetMasked inst eyMask readBlock readI readD r).filter (fun u => p u = a) := by
      ext u; simp only [Finset.mem_filter, srInstSolSetMasked, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, ⟨hm, hl⟩, rfl⟩, hpu⟩
        exact ⟨⟨j, ⟨hm, (hsol_eq j ((hp j).symm.trans hpu)).mp hl⟩, rfl⟩, hpu⟩
      · rintro ⟨⟨j, ⟨hm, hl⟩, rfl⟩, hpu⟩
        exact ⟨⟨j, ⟨hm, (hsol_eq j ((hp j).symm.trans hpu)).mpr hl⟩, rfl⟩, hpu⟩
    simp only [bucketCount, bucketSum, hfilt]
  · -- Foreign tuple sum agrees because `accepts A τ (toPhys (b, pool j)) (toPhys pR)` implies
    -- `sameKey` → `pointFullRow (b, pool j) = pointFullRow pR` → `/ d.CU^t = acR`!
    refine Finset.sum_congr rfl fun τ _ => ?_
    unfold srCyclicForeignTupleSumMasked
    refine Finset.sum_congr ?_ fun bj hbj => ?_
    · ext bj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, instR]
      constructor
      · rintro ⟨hm, hen, hacc⟩
        have hrow_eq := ((h_run_iff_key (bj.1, pool bj.2) pR).mpr (accepts_imp_isForeignPair A hacc).1).2
        have hac : (pointFullRow (bj.1, pool bj.2)).val / d.CU ^ t = acR := by rw [hrow_eq]
        rw [if_pos hac] at hen; exact ⟨hm, hen, hacc⟩
      · rintro ⟨hm, hen, hacc⟩
        have hrow_eq := ((h_run_iff_key (bj.1, pool bj.2) pR).mpr (accepts_imp_isForeignPair A hacc).1).2
        have hac : (pointFullRow (bj.1, pool bj.2)).val / d.CU ^ t = acR := by rw [hrow_eq]
        rw [if_pos hac]; exact ⟨hm, hen, hacc⟩
    · have hacc := (Finset.mem_filter.mp hbj).2.2.2
      have hrow_eq := ((h_run_iff_key (bj.1, pool bj.2) pR).mpr (accepts_imp_isForeignPair A hacc).1).2
      have hac : (pointFullRow (bj.1, pool bj.2)).val / d.CU ^ t = acR := by rw [hrow_eq]
      simp only [instR, if_pos hac]

/-! ## 4. `ZMod 17` Linear-Map Uniformity & Single-Block `T_O` Witness -/

/-- Exact uniformity of a random `m × k` matrix `M` over `ZMod 17` applied to any fixed nonzero
vector `x : Fin k → ZMod 17`: every fiber `M x = y` has the exact same cardinality `17 ^ (m * (k - 1))`,
so the average of `f (M x)` over all `M` equals the average of `f y` over all `y : Fin m → ZMod 17`. -/
theorem srLinMap_zmod17_uniform {m k : ℕ} (x : Fin k → ZMod 17) (hx : x ≠ 0)
    (f : (Fin m → ZMod 17) → ℝ) :
    (∑ M : Fin m → Fin k → ZMod 17, f (fun i => ∑ j : Fin k, M i j * x j)) /
      (Fintype.card (Fin m → Fin k → ZMod 17) : ℝ) =
    (∑ y : Fin m → ZMod 17, f y) / (Fintype.card (Fin m → ZMod 17) : ℝ) := by
  have hex : ∃ j₀ : Fin k, x j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  let inv0 : ZMod 17 := (x j₀)⁻¹
  have hinv0 : inv0 * x j₀ = 1 := inv_mul_cancel₀ hj₀
  -- Define an explicit bijection `(Fin m → Fin k → ZMod 17) ≃ (Fin m → ZMod 17) × (Fin m → {j : Fin k // j ≠ j₀} → ZMod 17)`
  let toPair : (Fin m → Fin k → ZMod 17) →
      (Fin m → ZMod 17) × (Fin m → {j : Fin k // j ≠ j₀} → ZMod 17) :=
    fun M => (fun i => ∑ j : Fin k, M i j * x j, fun i j => M i j.val)
  let ofPair' : (Fin m → ZMod 17) × (Fin m → {j : Fin k // j ≠ j₀} → ZMod 17) →
      (Fin m → Fin k → ZMod 17) :=
    fun ⟨y, R⟩ i j =>
      if h : j = j₀ then
        (y i - ∑ j' : {j : Fin k // j ≠ j₀}, R i j' * x j'.val) * inv0
      else R i ⟨j, h⟩
  have hsum_split : ∀ (g : Fin k → ZMod 17),
      ∑ j : Fin k, g j = g j₀ + ∑ j' : {j : Fin k // j ≠ j₀}, g j'.val := by
    intro g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    congr 1
    refine Finset.sum_bij (fun j hj => ⟨j, Finset.ne_of_mem_erase hj⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
      (fun _ _ => rfl)
  have hleft : ∀ M, ofPair' (toPair M) = M := by
    intro M; funext i j; dsimp only [ofPair', toPair]
    split_ifs with h
    · rw [h, hsum_split (fun j => M i j * x j), add_sub_cancel_right, mul_assoc, mul_comm (x j₀) inv0,
        hinv0, mul_one]
    · rfl
  have hright : ∀ p, toPair (ofPair' p) = p := by
    rintro ⟨y, R⟩; ext i
    · dsimp only [toPair, ofPair']
      rw [hsum_split]
      simp only [↓reduceDIte]
      have hrest : ∑ j' : {j : Fin k // j ≠ j₀},
          (if h : j'.val = j₀ then
            (y i - ∑ j'' : {j : Fin k // j ≠ j₀}, R i j'' * x j''.val) * inv0
           else R i ⟨j'.val, h⟩) * x j'.val =
          ∑ j' : {j : Fin k // j ≠ j₀}, R i j' * x j'.val :=
        Finset.sum_congr rfl fun j' _ => by rw [dif_neg j'.2]
      rw [hrest, mul_assoc, hinv0, mul_one, sub_add_cancel]
    · dsimp only [toPair, ofPair']
      rename_i j'
      rw [dif_neg j'.2]
  let e : (Fin m → Fin k → ZMod 17) ≃
      (Fin m → ZMod 17) × (Fin m → {j : Fin k // j ≠ j₀} → ZMod 17) :=
    ⟨toPair, ofPair', hleft, hright⟩
  have hsum : ∑ M : Fin m → Fin k → ZMod 17, f (fun i => ∑ j : Fin k, M i j * x j) =
      (Fintype.card (Fin m → {j : Fin k // j ≠ j₀} → ZMod 17) : ℝ) * ∑ y : Fin m → ZMod 17, f y := by
    rw [← Equiv.sum_comp e.symm]
    have hfst : ∀ p, (fun i => ∑ j : Fin k, e.symm p i j * x j) = p.1 := fun p => by
      have := congrArg Prod.fst (hright p); exact this
    simp_rw [hfst]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : (Fintype.card (Fin m → Fin k → ZMod 17) : ℝ) =
      (Fintype.card (Fin m → ZMod 17) : ℝ) *
      (Fintype.card (Fin m → {j : Fin k // j ≠ j₀} → ZMod 17) : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  have hpos : (Fintype.card (Fin m → {j : Fin k // j ≠ j₀} → ZMod 17) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Fin m → {j : Fin k // j ≠ j₀} → ZMod 17)).ne'
  rw [hsum, hcard]
  field_simp [hpos]

/-- `ZMod 17`-linear homomorphism induced by an `m × k` matrix `M : Fin m → Fin k → ZMod 17`. -/
def srMat17Hom {m k : ℕ} (M : Fin m → Fin k → ZMod 17) : (Fin k → ZMod 17) →+ (Fin m → ZMod 17) where
  toFun x i := ∑ j : Fin k, M i j * x j
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma srMat17Hom_apply {m k : ℕ} (M : Fin m → Fin k → ZMod 17) (x : Fin k → ZMod 17) :
    srMat17Hom M x = fun i => ∑ j : Fin k, M i j * x j := rfl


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
# Shared-Rows Masked Direct-Dictionary Solver (`ModSrListSolverDict`)

Implements and verifies `srDirectDictMaskedBody` (`srDirectDictMasked_ends`):
filters by `EY_MASK` inline during the `j`-loop so `SOLS_OUT` only ever receives masked solutions
(`SOLS_OUT + 5 * (srListSolsMasked inst eyMask).card ≤ lim.space`), using only `w + 1` scratch
cells (`POW2`) and `O(numR * capA * numJ * (w + 1) + numR + w + 1)` Light-RAM steps.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-- Exact masked `j`-loop solution list for `(v, i, d)` over `j < jMax`. -/
def srDictMaskedJSols {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)) :
    ℕ → List (SrSol numR numI numJ w)
  | 0 => []
  | j + 1 =>
    srDictMaskedJSols inst eyMask v i d j ++
      if hj : j < numJ then
        if eyMask i ⟨j, hj⟩ = true ∧ inst.T i ⟨j, hj⟩ - d ∈ inst.L v ⟨j, hj⟩ then
          [⟨v, i, d, ⟨j, hj⟩, inst.T i ⟨j, hj⟩ - d⟩]
        else []
      else []

lemma srDictMaskedJSols_succ {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w))
    {j : ℕ} (hj : j < numJ) :
    srDictMaskedJSols inst eyMask v i d (j + 1) =
      srDictMaskedJSols inst eyMask v i d j ++
        if eyMask i ⟨j, hj⟩ = true ∧ inst.T i ⟨j, hj⟩ - d ∈ inst.L v ⟨j, hj⟩ then
          [⟨v, i, d, ⟨j, hj⟩, inst.T i ⟨j, hj⟩ - d⟩]
        else [] := by
  simp only [srDictMaskedJSols, hj, ↓reduceDIte]

lemma srDictMaskedJSols_prefix {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w))
    {a b : ℕ} (hab : a ≤ b) :
    srDictMaskedJSols inst eyMask v i d a <+: srDictMaskedJSols inst eyMask v i d b := by
  induction hab with
  | refl => exact List.prefix_rfl
  | step _ ih =>
    exact List.IsPrefix.trans ih (by simp only [srDictMaskedJSols]; exact List.prefix_append _ _)

lemma srDictMaskedJSols_mem_iff {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w))
    (jMax : ℕ) (s : SrSol numR numI numJ w) :
    s ∈ srDictMaskedJSols inst eyMask v i d jMax ↔
      s.j.val < jMax ∧ s.v = v ∧ s.i = i ∧ s.d = d ∧
      eyMask s.i s.j = true ∧ s.l ∈ inst.L v s.j ∧ d + s.l = inst.T i s.j := by
  induction jMax with
  | zero => simp [srDictMaskedJSols]
  | succ j ih =>
    simp only [srDictMaskedJSols, List.mem_append, ih]
    constructor
    · rintro (⟨hj, hv, hi, hd, hm, hl, hsum⟩ | hlast)
      · exact ⟨Nat.lt_succ_of_lt hj, hv, hi, hd, hm, hl, hsum⟩
      · split_ifs at hlast with hj hcond
        · simp only [List.mem_singleton] at hlast
          subst hlast
          exact ⟨Nat.lt_succ_self j, rfl, rfl, rfl, hcond.1, hcond.2, add_sub_cancel _ _⟩
        · cases hlast
        · cases hlast
    · rintro ⟨hj, hv, hi, hd, hm, hl, hsum⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact Or.inl ⟨hlt, hv, hi, hd, hm, hl, hsum⟩
      · right
        have hjn : j < numJ := heq ▸ s.j.isLt
        have hjeq : s.j = ⟨j, hjn⟩ := Fin.ext heq
        have hsl : s.l = inst.T i ⟨j, hjn⟩ - d := by rw [← hjeq, ← hsum]; abel
        have hcond : eyMask i ⟨j, hjn⟩ = true ∧ inst.T i ⟨j, hjn⟩ - d ∈ inst.L v ⟨j, hjn⟩ := by
          refine ⟨?_, ?_⟩
          · rw [← hi, ← hjeq]; exact hm
          · rw [← hsl, ← hjeq]; exact hl
        simp only [hjn, ↓reduceDIte, hcond, and_self, ↓reduceIte, List.mem_singleton]
        cases s; dsimp only at hv hi hd hjeq hsl
        subst hv; subst hi; subst hd; subst hjeq; subst hsl; rfl

lemma srDictMaskedJSols_nodup {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool) (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w))
    (jMax : ℕ) : (srDictMaskedJSols inst eyMask v i d jMax).Nodup := by
  induction jMax with
  | zero => exact List.nodup_nil
  | succ j ih =>
    simp only [srDictMaskedJSols]
    split_ifs with hj hcond
    · rw [List.nodup_append]
      refine ⟨ih, List.nodup_singleton _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      intro heq; subst heq
      exact Nat.lt_irrefl j ((srDictMaskedJSols_mem_iff inst eyMask v i d j _).mp ha).1
    · simpa using ih
    · simpa using ih

/-- Masked row solution list for row `v` over `k < len` starting at `eStart`. -/
def srDictMaskedRowSols {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (eyMask : Fin numI → Fin numJ → Bool)
    (v : Fin numR) (eStart len : ℕ) : List (SrSol numR numI numJ w) :=
  (List.range len).flatMap fun k =>
    srDictMaskedJSols inst eyMask v (csr.eI (eStart + k)) (csr.eD (eStart + k)) numJ

/-- Masked solution list over rows `0 .. vMax - 1`. -/
def srDictMaskedAllSols {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (eyMask : Fin numI → Fin numJ → Bool)
    (vMax : ℕ) : List (SrSol numR numI numJ w) :=
  (List.range vMax).flatMap fun v =>
    if hv : v < numR then
      srDictMaskedRowSols csr eyMask ⟨v, hv⟩ (csr.eOff v) (csr.eOff (v + 1) - csr.eOff v)
    else []

lemma srDictMaskedAllSols_mem_iff {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (eyMask : Fin numI → Fin numJ → Bool)
    (s : SrSol numR numI numJ w) :
    s ∈ srDictMaskedAllSols csr eyMask numR ↔ s ∈ srListSolsMasked inst eyMask := by
  rw [mem_srListSolsMasked]
  unfold srDictMaskedAllSols srDictMaskedRowSols
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨v, hv, hs⟩
    simp only [hv, ↓reduceDIte] at hs
    rcases List.mem_flatMap.mp hs with ⟨k, hk, hs'⟩
    have hk' : k < csr.eOff (v + 1) - csr.eOff v := List.mem_range.mp hk
    rcases (srDictMaskedJSols_mem_iff inst eyMask ⟨v, hv⟩ _ _ numJ s).mp hs' with
      ⟨_, hv_eq, hi_eq, hd_eq, hm, hl, hsum⟩
    rw [hv_eq, hi_eq, hd_eq]
    exact ⟨hi_eq ▸ hm, csr.he_sound ⟨v, hv⟩ (csr.eOff v + k) (by dsimp only; omega) (by dsimp only; omega),
      hl, hsum⟩
  · rintro ⟨hm, hd, hl, hsum⟩
    obtain ⟨p, hlo, hhi, hi_eq, hd_eq⟩ := csr.he_complete s.v s.i s.d hd
    refine ⟨s.v.val, s.v.isLt, ?_⟩
    simp only [s.v.isLt, ↓reduceDIte]
    refine List.mem_flatMap.mpr ⟨p - csr.eOff s.v.val, List.mem_range.mpr (by omega), ?_⟩
    have hp : csr.eOff s.v.val + (p - csr.eOff s.v.val) = p := by omega
    rw [hp, hi_eq, hd_eq]
    exact (srDictMaskedJSols_mem_iff inst eyMask s.v s.i s.d numJ s).mpr
      ⟨s.j.isLt, rfl, rfl, rfl, hm, hl, hsum⟩

lemma srDictMaskedAllSols_nodup {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (eyMask : Fin numI → Fin numJ → Bool) :
    (srDictMaskedAllSols csr eyMask numR).Nodup := by
  unfold srDictMaskedAllSols
  rw [List.nodup_flatMap]
  refine ⟨fun v hv => ?_, ?_⟩
  · have hv' : v < numR := List.mem_range.mp hv
    simp only [hv', ↓reduceDIte]
    unfold srDictMaskedRowSols
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => srDictMaskedJSols_nodup inst eyMask ⟨v, hv'⟩ _ _ numJ, ?_⟩
    refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
    intro s hsa hsb
    simp only [List.getElem_range] at hsa hsb
    have ha' := (srDictMaskedJSols_mem_iff inst eyMask ⟨v, hv'⟩ _ _ numJ s).mp hsa
    have hb' := (srDictMaskedJSols_mem_iff inst eyMask ⟨v, hv'⟩ _ _ numJ s).mp hsb
    have hlen : a < csr.eOff (v + 1) - csr.eOff v ∧ b < csr.eOff (v + 1) - csr.eOff v := by
      simp at ha hb; exact ⟨ha, hb⟩
    have heq := csr.he_nodup ⟨v, hv'⟩ (csr.eOff v + a) (csr.eOff v + b)
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      (ha'.2.2.1.symm.trans hb'.2.2.1) (ha'.2.2.2.1.symm.trans hb'.2.2.2.1)
    omega
  · refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
    intro s hsa hsb
    simp only [List.getElem_range] at hsa hsb
    have ha' : a < numR := by simp at ha; exact ha
    have hb' : b < numR := by simp at hb; exact hb
    simp only [ha', hb', ↓reduceDIte] at hsa hsb
    rcases List.mem_flatMap.mp hsa with ⟨_, _, hsa'⟩
    rcases List.mem_flatMap.mp hsb with ⟨_, _, hsb'⟩
    have hv1 := ((srDictMaskedJSols_mem_iff inst eyMask ⟨a, ha'⟩ _ _ numJ s).mp hsa').2.1
    have hv2 := ((srDictMaskedJSols_mem_iff inst eyMask ⟨b, hb'⟩ _ _ numJ s).mp hsb').2.1
    have : a = b := congrArg Fin.val (hv1.symm.trans hv2)
    omega

lemma srDictMaskedAllSols_length_le_card {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (eyMask : Fin numI → Fin numJ → Bool)
    {v : ℕ} (hv : v ≤ numR) :
    (srDictMaskedAllSols csr eyMask v).length ≤ (srListSolsMasked inst eyMask).card := by
  have hsub : srDictMaskedAllSols csr eyMask v <+: srDictMaskedAllSols csr eyMask numR := by
    unfold srDictMaskedAllSols
    have hsplit : List.range numR = List.range v ++ (List.range (numR - v)).map (v + ·) := by
      have h1 : numR = v + (numR - v) := by omega
      conv_lhs => rw [h1, List.range_add]
    rw [hsplit, List.flatMap_append]
    exact List.prefix_append _ _
  have hlen_le := hsub.length_le
  have hcard : (srDictMaskedAllSols csr eyMask numR).length = (srListSolsMasked inst eyMask).card := by
    rw [← List.toFinset_card_of_nodup (srDictMaskedAllSols_nodup csr eyMask)]
    congr 1; ext s; simp [srDictMaskedAllSols_mem_iff]
  omega

lemma srDictMasked_prefix_length_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (eyMask : Fin numI → Fin numJ → Bool)
    {v k j : ℕ} (hv : v < numR) (hk : k < csr.eOff (v + 1) - csr.eOff v) (hj : j ≤ numJ) :
    (srDictMaskedAllSols csr eyMask v).length +
      (srDictMaskedRowSols csr eyMask ⟨v, hv⟩ (csr.eOff v) k).length +
      (srDictMaskedJSols inst eyMask ⟨v, hv⟩ (csr.eI (csr.eOff v + k)) (csr.eD (csr.eOff v + k)) j).length ≤
      (srListSolsMasked inst eyMask).card := by
  have hpre_j := srDictMaskedJSols_prefix inst eyMask ⟨v, hv⟩ (csr.eI (csr.eOff v + k)) (csr.eD (csr.eOff v + k)) hj
  have hrow_k1 : srDictMaskedRowSols csr eyMask ⟨v, hv⟩ (csr.eOff v) (k + 1) =
      srDictMaskedRowSols csr eyMask ⟨v, hv⟩ (csr.eOff v) k ++
      srDictMaskedJSols inst eyMask ⟨v, hv⟩ (csr.eI (csr.eOff v + k)) (csr.eD (csr.eOff v + k)) numJ := by
    unfold srDictMaskedRowSols; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  have hrow_pre : srDictMaskedRowSols csr eyMask ⟨v, hv⟩ (csr.eOff v) (k + 1) <+:
      srDictMaskedRowSols csr eyMask ⟨v, hv⟩ (csr.eOff v) (csr.eOff (v + 1) - csr.eOff v) := by
    unfold srDictMaskedRowSols
    have hsplit : List.range (csr.eOff (v + 1) - csr.eOff v) =
        List.range (k + 1) ++ (List.range (csr.eOff (v + 1) - csr.eOff v - (k + 1))).map ((k + 1) + ·) := by
      have h1 : csr.eOff (v + 1) - csr.eOff v = (k + 1) + (csr.eOff (v + 1) - csr.eOff v - (k + 1)) := by omega
      conv_lhs => rw [h1, List.range_add]
    rw [hsplit, List.flatMap_append]; exact List.prefix_append _ _
  have hall_v1 : srDictMaskedAllSols csr eyMask (v + 1) =
      srDictMaskedAllSols csr eyMask v ++
      srDictMaskedRowSols csr eyMask ⟨v, hv⟩ (csr.eOff v) (csr.eOff (v + 1) - csr.eOff v) := by
    unfold srDictMaskedAllSols
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    simp only [hv, ↓reduceDIte]
  have hle1 := hpre_j.length_le
  have hle2 := hrow_pre.length_le
  have hle3 := srDictMaskedAllSols_length_le_card csr eyMask hv
  rw [hall_v1, List.length_append] at hle3
  rw [hrow_k1, List.length_append] at hle2
  omega

/-- Inner masked `j`-loop of `srDirectDictMaskedBody`: skips `(i, j)` when `EY_MASK[i * numJ + j] ≠ 1`. -/
def srDictMaskedJLoop (iBin : ℕ) : Stmt :=
  .set 19 (k 0) ;;
  .while (v 19 <' v 1)
    (.ite (M (v 10 +' v 17 *' v 1 +' v 19) =' k 1)
      (.set 20 (M (v 4 +' v 17 *' v 1 +' v 19)) ;;
       .ite (v 20 <' v 18)
         (.set 21 (v 20 +' v 2 -' v 18))
         (.set 21 (v 20 -' v 18)) ;;
       .set 22 (v 14 *' v 1 +' v 19) ;;
       .set 23 (M (v 8 +' v 22)) ;;
       .set 24 (M (v 8 +' v 22 +' k 1)) ;;
       .call iBin [v 9, v 23, v 24, v 21, v 11, v 3] 25 ;;
       .ite (v 25 =' k 1)
         (.set 26 (v 12 +' k 5 *' v 13) ;;
          .store (v 26) (v 14) ;;
          .store (v 26 +' k 1) (v 17) ;;
          .store (v 26 +' k 2) (v 18) ;;
          .store (v 26 +' k 3) (v 19) ;;
          .store (v 26 +' k 4) (v 21) ;;
          .set 13 (v 13 +' k 1))
         .skip)
      .skip ;;
     .set 19 (v 19 +' k 1))

/-- **Masked Direct Dictionary Solver (`srDirectDictMaskedBody`)**:
emits the exact masked solution set `srListSolsMasked inst eyMask` into `SOLS_OUT`
(5 words per solution) and returns `(srListSolsMasked inst eyMask).card` in `v 0`.
Args (`0..12`): `numR, numJ, Q, K, T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL, EY_MASK, POW2, SOLS_OUT`. -/
def srDirectDictMaskedBody (iPow2 iBin : ℕ) : Stmt :=
  .call iPow2 [v 11, v 3] 13 ;;
  .set 13 (k 0) ;;
  .set 14 (k 0) ;;
  .while (v 14 <' v 0)
    (.set 15 (M (v 5 +' v 14)) ;;
     .set 16 (M (v 5 +' v 14 +' k 1)) ;;
     .while (v 15 <' v 16)
       (.set 17 (M (v 6 +' v 15)) ;;
        .set 18 (M (v 7 +' v 15)) ;;
        srDictMaskedJLoop iBin ;;
        .set 15 (v 15 +' k 1)) ;;
     .set 14 (v 14 +' k 1)) ;;
  .set 0 (v 13)

/-- Exact step budget for `srDirectDictMaskedBody`: `O(numR * capA * numJ * (w + 1) + numR + w + 1)`. -/
def srDirectDictMaskedSteps (numR capA numJ w : ℕ) : ℕ :=
  srPow2Steps (w + 1) + numR * (capA * (numJ * (srBinSearchSteps (w + 1) + 140) + 60) + 50) + 80

set_option maxHeartbeats 1600000 in
private theorem srDictMaskedJLoop_ends {lim : Limits} {P : Program} {dp iBin numR numI numJ w : ℕ}
    {inst : SrListInst numR numI numJ w} {eyMask : Fin numI → Fin numJ → Bool} {μ0 μ : ℕ → ℤ}
    {loc : ℕ → ℤ} {csr : SrListCsr inst μ0} {EY_MASK POW2 SOLS_OUT : ℕ}
    {vF : Fin numR} {iF : Fin numI} {dVal : ZMod (2 ^ w)}
    {acc : List (SrSol numR numI numJ w)}
    (hBin : P[iBin]? = some srBinSearchBody) (hdp : dp < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw5 : (5 : ℤ) ≤ lim.word)
    (hpow_w : ((2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word)
    (hT_sp : csr.T_TAB + numI * numJ ≤ lim.space) (hL_off_sp : csr.L_OFF + numR * numJ + 1 ≤ lim.space)
    (hL_val_sp : csr.L_VAL + csr.lOff (numR * numJ) + 2 ^ (w + 1) ≤ lim.space)
    (hEY_sp : EY_MASK + numI * numJ ≤ lim.space)
    (hpow_sp : POW2 + (w + 1) ≤ lim.space)
    (hout_sp : SOLS_OUT + 5 * (acc.length + (srDictMaskedJSols inst eyMask vF iF dVal numJ).length) ≤ lim.space)
    (hdisj_T : ∀ a, csr.T_TAB ≤ a → a < csr.T_TAB + numI * numJ →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (acc.length + (srDictMaskedJSols inst eyMask vF iF dVal numJ).length) ≤ a)
    (hdisj_Lo : ∀ a, csr.L_OFF ≤ a → a < csr.L_OFF + numR * numJ + 1 →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (acc.length + (srDictMaskedJSols inst eyMask vF iF dVal numJ).length) ≤ a)
    (hdisj_Lv : ∀ a, csr.L_VAL ≤ a → a < csr.L_VAL + csr.lOff (numR * numJ) →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (acc.length + (srDictMaskedJSols inst eyMask vF iF dVal numJ).length) ≤ a)
    (hdisj_EY : ∀ a, EY_MASK ≤ a → a < EY_MASK + numI * numJ →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (acc.length + (srDictMaskedJSols inst eyMask vF iF dVal numJ).length) ≤ a)
    (hdisj_P : ∀ a, POW2 ≤ a → a < POW2 + (w + 1) →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (acc.length + (srDictMaskedJSols inst eyMask vF iF dVal numJ).length) ≤ a)
    (hT_mem : ∀ (i : Fin numI) (j : Fin numJ), μ (csr.T_TAB + i.val * numJ + j.val) = μ0 (csr.T_TAB + i.val * numJ + j.val))
    (hLo_mem : ∀ idx ≤ numR * numJ, μ (csr.L_OFF + idx) = μ0 (csr.L_OFF + idx))
    (hLv_mem : ∀ p < csr.lOff (numR * numJ), μ (csr.L_VAL + p) = μ0 (csr.L_VAL + p))
    (hEY_mem : ∀ (i : Fin numI) (j : Fin numJ), μ (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0)
    (hpow : ∀ b < w + 1, μ (POW2 + b) = ((2 ^ b : ℕ) : ℤ))
    (hseg : Seg μ SOLS_OUT (acc.flatMap srSolWords))
    (hloc1 : loc 1 = (numJ : ℤ)) (hloc2 : loc 2 = ((2 ^ w : ℕ) : ℤ))
    (hloc3 : loc 3 = ((w + 1 : ℕ) : ℤ)) (hloc4 : loc 4 = (csr.T_TAB : ℤ))
    (hloc8 : loc 8 = (csr.L_OFF : ℤ)) (hloc9 : loc 9 = (csr.L_VAL : ℤ))
    (hloc10 : loc 10 = (EY_MASK : ℤ)) (hloc11 : loc 11 = (POW2 : ℤ))
    (hloc12 : loc 12 = (SOLS_OUT : ℤ)) (hloc13 : loc 13 = (acc.length : ℤ))
    (hloc14 : loc 14 = (vF.val : ℤ)) (hloc17 : loc 17 = (iF.val : ℤ))
    (hloc18 : loc 18 = (dVal.val : ℤ)) :
    Ends lim P dp (srDictMaskedJLoop iBin) ⟨loc, μ⟩ (numJ * (srBinSearchSteps (w + 1) + 130) + 20)
      fun σ =>
        let sols := srDictMaskedJSols inst eyMask vF iF dVal numJ
        (∀ r < 19, r ≠ 13 → σ.loc r = loc r) ∧
        σ.loc 13 = ((acc.length + sols.length : ℕ) : ℤ) ∧
        Seg σ.mem SOLS_OUT ((acc ++ sols).flatMap srSolWords) ∧
        (∀ a, a < SOLS_OUT + 5 * acc.length ∨ SOLS_OUT + 5 * (acc.length + sols.length) ≤ a →
          σ.mem a = μ a) := by
  unfold srDictMaskedJLoop
  have hQ_le : 2 * 2 ^ w = 2 ^ (w + 1) := by rw [pow_succ]; ring
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  set totalSols := (srDictMaskedJSols inst eyMask vF iF dVal numJ).length
  have hcur_mono : ∀ j ≤ numJ, (srDictMaskedJSols inst eyMask vF iF dVal j).length ≤ totalSols :=
    fun j hj => (srDictMaskedJSols_prefix inst eyMask vF iF dVal hj).length_le
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega) (by simp only [Expr.cost]; omega)
  let I (j : ℕ) (σ : State) : Prop :=
    let cur := srDictMaskedJSols inst eyMask vF iF dVal j
    j ≤ numJ ∧ (∀ r < 19, r ≠ 13 → σ.loc r = loc r) ∧
    σ.loc 13 = ((acc.length + cur.length : ℕ) : ℤ) ∧ σ.loc 19 = (j : ℤ) ∧
    Seg σ.mem SOLS_OUT ((acc ++ cur).flatMap srSolWords) ∧
    (∀ a, a < SOLS_OUT + 5 * acc.length ∨ SOLS_OUT + 5 * (acc.length + cur.length) ≤ a → σ.mem a = μ a)
  refine (Ends.whileConst (Q := I numJ) I numJ (srBinSearchSteps (w + 1) + 120) ?start ?round ?done
    (by
      have h1 : numJ * ((v 19 <' v 1).cost + 1 + (srBinSearchSteps (w + 1) + 120)) ≤
          numJ * (srBinSearchSteps (w + 1) + 130) :=
        Nat.mul_le_mul_left numJ (by simp [Cond.cost, Expr.cost]; omega)
      simp only [Cond.cost, Expr.cost] at h1 ⊢; omega)).mono le_rfl ?_
  case start =>
    refine ⟨Nat.zero_le _, fun r hr h13 => by simp [Function.update_of_ne (by omega : r ≠ 19)],
      by simp [srDictMaskedJSols, hloc13], by simp, by simpa [srDictMaskedJSols] using hseg,
      fun _ _ => rfl⟩
  case round =>
    intro j ⟨locj, μj⟩ hj ⟨_, hloc_eq, h13j, h19j, hsegj, hpresj⟩
    dsimp only at hloc_eq h13j h19j hsegj hpresj
    set cur := srDictMaskedJSols inst eyMask vF iF dVal j
    have hcur_le : cur.length ≤ totalSols := hcur_mono j (le_of_lt hj)
    have hcur1_le : (srDictMaskedJSols inst eyMask vF iF dVal (j + 1)).length ≤ totalSols :=
      hcur_mono (j + 1) hj
    let jF : Fin numJ := ⟨j, hj⟩
    have h1j : locj 1 = (numJ : ℤ) := by rw [hloc_eq 1 (by omega) (by omega), hloc1]
    have h2j : locj 2 = ((2 ^ w : ℕ) : ℤ) := by rw [hloc_eq 2 (by omega) (by omega), hloc2]
    have h3j : locj 3 = ((w + 1 : ℕ) : ℤ) := by rw [hloc_eq 3 (by omega) (by omega), hloc3]
    have h4j : locj 4 = (csr.T_TAB : ℤ) := by rw [hloc_eq 4 (by omega) (by omega), hloc4]
    have h8j : locj 8 = (csr.L_OFF : ℤ) := by rw [hloc_eq 8 (by omega) (by omega), hloc8]
    have h9j : locj 9 = (csr.L_VAL : ℤ) := by rw [hloc_eq 9 (by omega) (by omega), hloc9]
    have h10j : locj 10 = (EY_MASK : ℤ) := by rw [hloc_eq 10 (by omega) (by omega), hloc10]
    have h11j : locj 11 = (POW2 : ℤ) := by rw [hloc_eq 11 (by omega) (by omega), hloc11]
    have h12j : locj 12 = (SOLS_OUT : ℤ) := by rw [hloc_eq 12 (by omega) (by omega), hloc12]
    have h14j : locj 14 = (vF.val : ℤ) := by rw [hloc_eq 14 (by omega) (by omega), hloc14]
    have h17j : locj 17 = (iF.val : ℤ) := by rw [hloc_eq 17 (by omega) (by omega), hloc17]
    have h18j : locj 18 = (dVal.val : ℤ) := by rw [hloc_eq 18 (by omega) (by omega), hloc18]
    have hi_mul_j : iF.val * numJ + j < numI * numJ := by
      have : (iF.val + 1) * numJ ≤ numI * numJ := Nat.mul_le_mul_right numJ iF.isLt
      rw [Nat.succ_mul] at this; omega
    have hv_mul_j : vF.val * numJ + j < numR * numJ := by
      have : (vF.val + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right numJ vF.isLt
      rw [Nat.succ_mul] at this; omega
    have hEY_val : μj (EY_MASK + iF.val * numJ + j) = if eyMask iF jF then 1 else 0 := by
      have hdis := hdisj_EY (EY_MASK + iF.val * numJ + j) (by omega) (by omega)
      rw [hpresj _ (by omega), hEY_mem iF jF]
    have hEY_gv : SrGives lim ⟨locj, μj⟩ (M (v 10 +' v 17 *' v 1 +' v 19))
        (if eyMask iF jF then 1 else 0) :=
      sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var h10j)
        (sr_gv_mulN (sr_gv_var h17j) (sr_gv_var h1j) (by omega)) (by omega))
        (sr_gv_var h19j) (by omega)) (by omega) hEY_val
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h19j, h1j]; omega, ?_⟩
    refine Ends.iteThen (fun hmask => ?_) (fun hnomask => ?_)
      ⟨hEY_gv.1, by simp [Expr.Safe]; omega⟩ (by simp only [Cond.cost, Expr.cost]; omega)
    · have hm_true : eyMask iF jF = true := by
        have h' : (M (v 10 +' v 17 *' v 1 +' v 19)).val ⟨locj, μj⟩ = 1 := hmask
        rw [hEY_gv.2] at h'; cases hmb : eyMask iF jF <;> simp [hmb] at h' ⊢
      have hT_val : μj (csr.T_TAB + iF.val * numJ + j) = ((inst.T iF jF).val : ℤ) := by
        have hdis := hdisj_T (csr.T_TAB + iF.val * numJ + j) (by omega) (by omega)
        rw [hpresj _ (by omega), hT_mem iF jF, csr.hT iF jF]
      have hLo_val : μj (csr.L_OFF + (vF.val * numJ + j)) = (csr.lOff (vF.val * numJ + j) : ℤ) := by
        have hdis := hdisj_Lo (csr.L_OFF + (vF.val * numJ + j)) (by omega) (by omega)
        rw [hpresj _ (by omega), hLo_mem _ (by omega), csr.hlOff_mem _ (by omega)]
      have hHi_val : μj (csr.L_OFF + (vF.val * numJ + j) + 1) = (csr.lOff (vF.val * numJ + j + 1) : ℤ) := by
        have hdis := hdisj_Lo (csr.L_OFF + (vF.val * numJ + j) + 1) (by omega) (by omega)
        rw [hpresj _ (by omega), show csr.L_OFF + (vF.val * numJ + j) + 1 = csr.L_OFF + (vF.val * numJ + j + 1) by omega,
          hLo_mem _ (by omega), csr.hlOff_mem _ (by omega)]
      have hlo_le_hi : csr.lOff (vF.val * numJ + j) ≤ csr.lOff (vF.val * numJ + j + 1) :=
        csr.hlOff_mono _ hv_mul_j
      have hhi_le_tot : csr.lOff (vF.val * numJ + j + 1) ≤ csr.lOff (numR * numJ) :=
        csr.lOff_mono_le (by omega) le_rfl
      set tN : ℕ := (inst.T iF jF).val; set dN : ℕ := dVal.val
      have hT_lt : tN < 2 ^ w := ZMod.val_lt _; have hd_lt : dN < 2 ^ w := ZMod.val_lt _
      have hT_gv : SrGives lim ⟨locj, μj⟩ (M (v 4 +' v 17 *' v 1 +' v 19)) (tN : ℤ) :=
        sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var h4j)
          (sr_gv_mulN (sr_gv_var h17j) (sr_gv_var h1j) (by omega)) (by omega))
          (sr_gv_var h19j) (by omega)) (by omega) hT_val
      refine Ends.seqAssoc ?_
      refine sr_setThen (tN : ℤ) ?_ hT_gv (by simp only [Cond.cost, Expr.cost]; omega)
      set l1 := Function.update locj 20 (tN : ℤ)
      have hl_val_eq : ((inst.T iF jF - dVal).val : ℤ) =
          if tN < dN then (tN : ℤ) + ((2 ^ w : ℕ) : ℤ) - (dN : ℤ)
          else (tN : ℤ) - (dN : ℤ) := by
        rw [srZModSubVal]; dsimp only [tN, dN]; split_ifs <;> omega
      have hQ_le_w : (2 : ℤ) ^ w + (2 : ℤ) ^ w ≤ lim.word := by
        have : (2 : ℤ) ^ w + (2 : ℤ) ^ w = ((2 ^ (w + 1) : ℕ) : ℤ) := by rw [pow_succ]; push_cast; ring
        omega
      have hT_lt_z : (tN : ℤ) < (2 : ℤ) ^ w := by exact_mod_cast hT_lt
      have hd_lt_z : (dN : ℤ) < (2 : ℤ) ^ w := by exact_mod_cast hd_lt
      have h18j' : locj 18 = (dN : ℤ) := h18j
      let tgtPost (σ' : State) : Prop :=
        σ'.mem = μj ∧ σ'.loc = Function.update l1 21 ((inst.T iF jF - dVal).val : ℤ)
      refine Ends.seqAssoc ?_
      refine Ends.pieceThen (T₁ := 12) (R := tgtPost) ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
      · refine Ends.iteLast (fun hlt => ?_) (fun hge => ?_)
          (by simp [Cond.Safe, Expr.Safe]) (by simp only [Cond.cost, Expr.cost]; omega)
        · have hlt' : tN < dN := by simp [l1, Cond.Holds, Expr.val, h18j'] at hlt; omega
          refine Ends.setLast ?_
            (by simp [l1, Expr.Safe, Expr.val, Op.eval, h2j, h18j', abs_le]; omega)
            (by simp only [Cond.cost, Expr.cost]; omega)
          exact ⟨rfl, by simp [l1, Expr.val, Op.eval, h2j, h18j', hl_val_eq, hlt']⟩
        · have hge' : ¬ (tN < dN) := by simp [l1, Cond.Holds, Expr.val, h18j'] at hge; omega
          refine Ends.setLast ?_
            (by simp [l1, Expr.Safe, Expr.val, Op.eval, h18j', abs_le]; omega)
            (by simp only [Cond.cost, Expr.cost]; omega)
          exact ⟨rfl, by simp [l1, Expr.val, Op.eval, h18j', hl_val_eq, hge']⟩
      · rintro ⟨loca, μa⟩ ⟨hμa, hloca⟩; dsimp only at hμa hloca; subst μa; subst loca
        set l2 := Function.update l1 21 ((inst.T iF jF - dVal).val : ℤ)
        refine Ends.seqAssoc ?_
        refine sr_setThen ((vF.val * numJ + j : ℕ) : ℤ) ?_
          (sr_gv_addN (sr_gv_mulN (sr_gv_var (by simp [l2, l1, h14j])) (sr_gv_var (by simp [l2, l1, h1j])) (by omega))
            (sr_gv_var (by simp [l2, l1, h19j])) (by omega))
          (by simp only [Cond.cost, Expr.cost]; omega)
        set l3 := Function.update l2 22 ((vF.val * numJ + j : ℕ) : ℤ)
        refine Ends.seqAssoc ?_
        refine sr_setThen (csr.lOff (vF.val * numJ + j) : ℤ) ?_
          (sr_gv_load (sr_gv_addN (sr_gv_var (by simp [l3, l2, l1, h8j])) (sr_gv_var (by simp [l3])) (by omega))
            (by omega) hLo_val) (by simp only [Cond.cost, Expr.cost]; omega)
        set l4 := Function.update l3 23 (csr.lOff (vF.val * numJ + j) : ℤ)
        refine Ends.seqAssoc ?_
        refine sr_setThen (csr.lOff (vF.val * numJ + j + 1) : ℤ) ?_
          (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp [l4, l3, l2, l1, h8j]))
            (sr_gv_var (by simp [l4, l3])) (by omega)) (sr_gv_const (c := 1) hw1) (by omega))
            (by omega) hHi_val) (by simp only [Cond.cost, Expr.cost]; omega)
        set l5 := Function.update l4 24 (csr.lOff (vF.val * numJ + j + 1) : ℤ)
        have hcall : Meets lim P iBin (dp + 1)
            [(csr.L_VAL : ℤ), csr.lOff (vF.val * numJ + j), csr.lOff (vF.val * numJ + j + 1),
             ((inst.T iF jF - dVal).val : ℤ), POW2, w + 1]
            μj (srBinSearchSteps (w + 1)) fun r μ' =>
              μ' = μj ∧
              (r = 1 ↔ ∃ idx, csr.lOff (vF.val * numJ + j) ≤ idx ∧
                idx < csr.lOff (vF.val * numJ + j + 1) ∧
                μj (csr.L_VAL + idx) = ((inst.T iF jF - dVal).val : ℤ)) ∧
              (r = 0 ∨ r = 1) := by
          have h2w : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
          refine srBinSearch_meets hBin hsw hw1 hlo_le_hi (by clear * - hL_val_sp hhi_le_tot h2w; omega)
            hpow_sp hpow_w (by clear * - hL_val_sp hhi_le_tot h2w; rw [h2w]; omega)
            (le_trans (csr.hl_len vF jF) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ w)))
            (fun b hb => by
              have hdis := hdisj_P (POW2 + b) (Nat.le_add_right POW2 b) (Nat.add_lt_add_left hb POW2)
              rw [hpresj _ (by clear * - hdis hcur_le; omega)]; exact hpow b hb)
            (fun p₁ p₂ h1 h2 h3 => by
              have hd1 := hdisj_Lv (csr.L_VAL + p₁) (Nat.le_add_right _ _) (by clear * - h2 h3 hhi_le_tot; omega)
              have hd2 := hdisj_Lv (csr.L_VAL + p₂) (Nat.le_add_right _ _) (by clear * - h3 hhi_le_tot; omega)
              rw [hpresj _ (by clear * - hd1 hcur_le; omega), hpresj _ (by clear * - hd2 hcur_le; omega),
                hLv_mem p₁ (by clear * - h2 h3 hhi_le_tot; omega), hLv_mem p₂ (by clear * - h3 hhi_le_tot; omega)]
              exact csr.hl_sorted vF jF p₁ p₂ h1 h2 h3)
        refine Ends.seqAssoc ?_
        refine Ends.callThen hcall ?_
          (by simp [l5, l4, l3, l2, l1, Expr.Safe, Expr.val, h9j, h11j, h3j]) hdp
          (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
        rintro r μb ⟨hμb, hr_iff, _⟩; subst μb
        set l6 := Function.update l5 25 r
        have hr_in_L : r = 1 ↔ (inst.T iF jF - dVal) ∈ inst.L vF jF := by
          rw [hr_iff, csr.hl_mem_iff vF jF (inst.T iF jF - dVal)]
          constructor <;> rintro ⟨idx, h1, h2, h3⟩ <;> refine ⟨idx, h1, h2, ?_⟩
          · change csr.lOff (vF.val * numJ + j) ≤ idx at h1; change idx < csr.lOff (vF.val * numJ + j + 1) at h2
            have hd := hdisj_Lv (csr.L_VAL + idx) (Nat.le_add_right _ _) (by clear * - h2 hhi_le_tot; omega)
            rwa [hpresj _ (by clear * - hd hcur_le; omega), hLv_mem idx (by clear * - h2 hhi_le_tot; omega)] at h3
          · change csr.lOff (vF.val * numJ + j) ≤ idx at h1; change idx < csr.lOff (vF.val * numJ + j + 1) at h2
            have hd := hdisj_Lv (csr.L_VAL + idx) (Nat.le_add_right _ _) (by clear * - h2 hhi_le_tot; omega)
            rw [hpresj _ (by clear * - hd hcur_le; omega), hLv_mem idx (by clear * - h2 hhi_le_tot; omega)]; exact h3
        refine Ends.iteThen (fun hfound => ?_) (fun hnot => ?_)
          (by simp [Cond.Safe, Expr.Safe]; omega)
          (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
        · have hr1 : r = 1 := by simp [l6, Cond.Holds, Expr.val] at hfound; exact hfound
          have hinL : inst.T iF jF - dVal ∈ inst.L vF jF := hr_in_L.mp hr1
          have hcur_succ : srDictMaskedJSols inst eyMask vF iF dVal (j + 1) =
              cur ++ [⟨vF, iF, dVal, jF, inst.T iF jF - dVal⟩] := by
            rw [srDictMaskedJSols_succ inst eyMask vF iF dVal hj]
            dsimp only [jF] at hm_true hinL; simp only [hm_true, hinL, and_self, ↓reduceIte]; rfl
          have hcur1_len : cur.length + 1 ≤ totalSols := by
            rw [hcur_succ, List.length_append, List.length_singleton] at hcur1_le; exact hcur1_le
          set pos := SOLS_OUT + 5 * (acc.length + cur.length)
          have hpos_sp : pos + 5 ≤ lim.space := by dsimp only [pos]; clear * - hout_sp hcur1_len; omega
          have h5ac : |(acc.length : ℤ) + (cur.length : ℤ)| = (acc.length : ℤ) + (cur.length : ℤ) :=
            abs_of_nonneg (by positivity)
          refine Ends.seqAssoc ?_
          refine sr_setToThen (pos : ℤ) ?_
            ⟨by simp [l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h12j, h13j, h5ac, abs_le]; omega,
             by simp [l6, l5, l4, l3, l2, l1, Expr.val, Op.eval, h12j, h13j, pos]⟩
            (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
          set l7 := Function.update l6 26 (pos : ℤ)
          refine Ends.seqAssoc ?_
          refine sr_storeToThen pos (vF.val : ℤ) ?_
            (by simp [l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, h14j]; omega)
            (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
          set μ1 := Function.update μj pos (vF.val : ℤ)
          refine Ends.seqAssoc ?_
          refine sr_storeToThen (pos + 1) (iF.val : ℤ) ?_
            (by simp [l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h17j, abs_le]; omega)
            (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
          set μ2 := Function.update μ1 (pos + 1) (iF.val : ℤ)
          refine Ends.seqAssoc ?_
          refine sr_storeToThen (pos + 2) (dN : ℤ) ?_
            (by simp [l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h18j', abs_le]; omega)
            (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
          set μ3 := Function.update μ2 (pos + 2) (dN : ℤ)
          refine Ends.seqAssoc ?_
          refine sr_storeToThen (pos + 3) (j : ℤ) ?_
            (by simp [l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h19j, abs_le]; omega)
            (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
          set μ4 := Function.update μ3 (pos + 3) (j : ℤ)
          refine Ends.seqAssoc ?_
          refine sr_storeToThen (pos + 4) ((inst.T iF jF - dVal).val : ℤ) ?_
            (by simp [l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, abs_le]; omega)
            (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
          set μ5 := Function.update μ4 (pos + 4) ((inst.T iF jF - dVal).val : ℤ)
          refine sr_setToThen ((acc.length + cur.length + 1 : ℕ) : ℤ) ?_
            (by simp [l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h13j, abs_le]; omega)
            (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
          set l8 := Function.update l7 13 ((acc.length + cur.length + 1 : ℕ) : ℤ)
          refine Ends.setLast ?_
            (by simp [l8, l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h19j, abs_le]; omega)
            (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
          let newSol : SrSol numR numI numJ w := ⟨vF, iF, dVal, jF, inst.T iF jF - dVal⟩
          have hseg_new : Seg μ5 SOLS_OUT (((acc ++ cur) ++ [newSol]).flatMap srSolWords) := by
            simpa only [List.length_append, pos, μ5, μ4, μ3, μ2, μ1, newSol, jF, dN] using
              sr_seg_append_sol (s := newSol) hsegj
          refine ⟨by omega,
            fun r hr h13 => by
              simp [l8, l7, l6, l5, l4, l3, l2, l1, Function.update_of_ne (by omega : r ≠ 19),
                Function.update_of_ne (by omega : r ≠ 13), Function.update_of_ne (by omega : r ≠ 26),
                Function.update_of_ne (by omega : r ≠ 25), Function.update_of_ne (by omega : r ≠ 24),
                Function.update_of_ne (by omega : r ≠ 23), Function.update_of_ne (by omega : r ≠ 22),
                Function.update_of_ne (by omega : r ≠ 21), Function.update_of_ne (by omega : r ≠ 20),
                hloc_eq r hr h13],
            by simp [l8, hcur_succ, add_assoc],
            by simp [l8, l7, l6, l5, l4, l3, l2, l1, Expr.val, Op.eval, h19j],
            by rw [hcur_succ, ← List.append_assoc]; exact hseg_new,
            fun a ha => by
              rw [hcur_succ, List.length_append, List.length_singleton] at ha
              dsimp only [μ5, μ4, μ3, μ2, μ1, pos]; repeat rw [Function.update_of_ne (by omega)]
              exact hpresj a (by omega)⟩
        · have hr0 : r ≠ 1 := by simp [l6, Cond.Holds, Expr.val] at hnot; exact hnot
          have hnotL : inst.T iF jF - dVal ∉ inst.L vF jF := fun h => hr0 (hr_in_L.mpr h)
          have hcur_succ : srDictMaskedJSols inst eyMask vF iF dVal (j + 1) = cur := by
            rw [srDictMaskedJSols_succ inst eyMask vF iF dVal hj]
            dsimp only [jF] at hnotL; simp only [hnotL, and_false, ↓reduceIte, List.append_nil]; rfl
          refine Ends.skipThen ?_
          refine Ends.setLast ?_
            (by simp [l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h19j, abs_le]; omega)
            (by simp only [List.map, List.sum_cons, List.sum_nil, Cond.cost, Expr.cost]; omega)
          refine ⟨by omega,
            fun r hr h13 => by
              simp [l6, l5, l4, l3, l2, l1, Function.update_of_ne (by omega : r ≠ 19),
                Function.update_of_ne (by omega : r ≠ 25), Function.update_of_ne (by omega : r ≠ 24),
                Function.update_of_ne (by omega : r ≠ 23), Function.update_of_ne (by omega : r ≠ 22),
                Function.update_of_ne (by omega : r ≠ 21), Function.update_of_ne (by omega : r ≠ 20),
                hloc_eq r hr h13],
            by simp [l6, l5, l4, l3, l2, l1, hcur_succ, h13j],
            by simp [l6, l5, l4, l3, l2, l1, Expr.val, Op.eval, h19j],
            by simpa [hcur_succ] using hsegj, by simpa [hcur_succ] using hpresj⟩
    · have hm_false : eyMask iF jF = false := by
        have h' : (M (v 10 +' v 17 *' v 1 +' v 19)).val ⟨locj, μj⟩ ≠ 1 := hnomask
        rw [hEY_gv.2] at h'; cases hmb : eyMask iF jF <;> simp [hmb] at h' ⊢
      have hcur_succ : srDictMaskedJSols inst eyMask vF iF dVal (j + 1) = cur := by
        rw [srDictMaskedJSols_succ inst eyMask vF iF dVal hj]
        dsimp only [jF] at hm_false; simp only [hm_false, Bool.false_eq_true, false_and, ↓reduceIte, List.append_nil]; rfl
      refine Ends.skipThen ?_
      refine Ends.setLast ?_
        (by simp [Expr.Safe, Expr.val, Op.eval, h19j, abs_le]; omega)
        (by simp only [Cond.cost, Expr.cost]; omega)
      refine ⟨by omega,
        fun r hr h13 => by simp [Function.update_of_ne (by omega : r ≠ 19), hloc_eq r hr h13],
        by simp [hcur_succ, h13j],
        by simp [Expr.val, Op.eval, h19j],
        by simpa [hcur_succ] using hsegj, by simpa [hcur_succ] using hpresj⟩
  case done =>
    intro ⟨locf, μf⟩ hI
    have ⟨_, hloc_eq, _, h19f, _, _⟩ := hI; dsimp only at hloc_eq h19f
    have h1f : locf 1 = (numJ : ℤ) := by rw [hloc_eq 1 (by omega) (by omega), hloc1]
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h19f, h1f], hI⟩
  · intro σ ⟨_, hloc_eq, h13f, _, hsegf, hpresf⟩
    exact ⟨hloc_eq, h13f, hsegf, hpresf⟩

set_option maxHeartbeats 1600000 in
/-- **Exact Light-RAM Specification of `srDirectDictMaskedBody`**:
emits a duplicate-free list `outList` with `outList.toFinset = srListSolsMasked inst eyMask` into
`SOLS_OUT` in `O(numR * capA * numJ * (w + 1) + numR + w + 1)` steps, requiring ONLY
`SOLS_OUT + 5 * (srListSolsMasked inst eyMask).card ≤ lim.space` and `w + 1` scratch cells! -/
theorem srDirectDictMasked_ends {lim : Limits} {P : Program} {dp iPow2 iBin numR numI numJ w : ℕ}
    {inst : SrListInst numR numI numJ w} {eyMask : Fin numI → Fin numJ → Bool} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {EY_MASK POW2 SOLS_OUT : ℕ}
    (hPow2 : P[iPow2]? = some srPow2Body) (hBin : P[iBin]? = some srBinSearchBody)
    (hdp : dp < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw5 : (5 : ℤ) ≤ lim.word)
    (hpow_w : ((2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word)
    (hEY_mem : ∀ (i : Fin numI) (j : Fin numJ), μ (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0)
    (hT_sp : csr.T_TAB + numI * numJ ≤ lim.space) (hEo_sp : csr.E_OFF + numR + 1 ≤ lim.space)
    (hEi_sp : csr.E_I + csr.eOff numR ≤ lim.space) (hEd_sp : csr.E_D + csr.eOff numR ≤ lim.space)
    (hLo_sp : csr.L_OFF + numR * numJ + 1 ≤ lim.space)
    (hLv_sp : csr.L_VAL + csr.lOff (numR * numJ) + 2 ^ (w + 1) ≤ lim.space)
    (hEY_sp : EY_MASK + numI * numJ ≤ lim.space)
    (hpow_sp : POW2 + (w + 1) ≤ lim.space)
    (hout_sp : SOLS_OUT + 5 * (srListSolsMasked inst eyMask).card ≤ lim.space)
    (hdisj_pow : ∀ a, POW2 ≤ a → a < POW2 + (w + 1) →
      (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) ∧
      (a < csr.E_OFF ∨ csr.E_OFF + numR + 1 ≤ a) ∧
      (a < csr.E_I ∨ csr.E_I + csr.eOff numR ≤ a) ∧
      (a < csr.E_D ∨ csr.E_D + csr.eOff numR ≤ a) ∧
      (a < csr.L_OFF ∨ csr.L_OFF + numR * numJ + 1 ≤ a) ∧
      (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (numR * numJ) ≤ a) ∧
      (a < EY_MASK ∨ EY_MASK + numI * numJ ≤ a) ∧
      (a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst eyMask).card ≤ a))
    (hdisj_out : ∀ a, SOLS_OUT ≤ a → a < SOLS_OUT + 5 * (srListSolsMasked inst eyMask).card →
      (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) ∧
      (a < csr.E_OFF ∨ csr.E_OFF + numR + 1 ≤ a) ∧
      (a < csr.E_I ∨ csr.E_I + csr.eOff numR ≤ a) ∧
      (a < csr.E_D ∨ csr.E_D + csr.eOff numR ≤ a) ∧
      (a < csr.L_OFF ∨ csr.L_OFF + numR * numJ + 1 ≤ a) ∧
      (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (numR * numJ) ≤ a) ∧
      (a < EY_MASK ∨ EY_MASK + numI * numJ ≤ a)) :
    Ends lim P dp (srDirectDictMaskedBody iPow2 iBin)
      ⟨frame [(numR : ℤ), numJ, (2 ^ w : ℕ), (w + 1 : ℕ),
              csr.T_TAB, csr.E_OFF, csr.E_I, csr.E_D,
              csr.L_OFF, csr.L_VAL, EY_MASK, POW2, SOLS_OUT], μ⟩
      (srDirectDictMaskedSteps numR inst.capA numJ w)
      fun σ =>
        ∃ outList : List (SrSol numR numI numJ w),
          outList.Nodup ∧
          outList.toFinset = srListSolsMasked inst eyMask ∧
          σ.loc 0 = (outList.length : ℤ) ∧
          Seg σ.mem SOLS_OUT (outList.flatMap srSolWords) ∧
          (∀ a, (a < POW2 ∨ POW2 + (w + 1) ≤ a) →
                (a < SOLS_OUT ∨ SOLS_OUT + 5 * outList.length ≤ a) → σ.mem a = μ a) := by
  unfold srDirectDictMaskedBody srDirectDictMaskedSteps
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  set cardM := (srListSolsMasked inst eyMask).card
  let initL : List ℤ := [(numR : ℤ), numJ, (2 ^ w : ℕ), (w + 1 : ℕ),
    csr.T_TAB, csr.E_OFF, csr.E_I, csr.E_D, csr.L_OFF, csr.L_VAL, EY_MASK, POW2, SOLS_OUT]
  refine Ends.callThen (srPow2_meets hPow2 hsw hpow_sp hpow_w) ?_
    (by simp [Expr.Safe, Expr.val, frame]) hdp
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro _ μ1 ⟨_, hpow1, hpres1⟩
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  let I (v : ℕ) (σ : State) : Prop :=
    let acc := srDictMaskedAllSols csr eyMask v
    v ≤ numR ∧ (∀ r < 13, σ.loc r = frame initL r) ∧
    σ.loc 13 = (acc.length : ℤ) ∧ σ.loc 14 = (v : ℤ) ∧
    Seg σ.mem SOLS_OUT (acc.flatMap srSolWords) ∧
    (∀ a, a < SOLS_OUT ∨ SOLS_OUT + 5 * acc.length ≤ a → σ.mem a = μ1 a)
  let rowBudget := inst.capA * (numJ * (srBinSearchSteps (w + 1) + 140) + 60) + 40
  have hrow_mul : numR * (3 + 1 + rowBudget) ≤ numR * (inst.capA * (numJ * (srBinSearchSteps (w + 1) + 140) + 60) + 50) :=
    Nat.mul_le_mul_left numR (by dsimp only [rowBudget]; omega)
  have hc_pow2 : (List.map Expr.cost [v 11, v 3]).sum = 2 := rfl
  have hc_k0 : (k 0 : Expr).cost = 1 := rfl
  refine Ends.pieceThen (T₁ := numR * (3 + 1 + rowBudget) + (3 + 1)) (R := I numR)
    (Ends.whileConst I numR rowBudget ?start ?round ?done (by simp [Cond.cost, Expr.cost])) ?_
    (by
      rw [hc_pow2, hc_k0]
      generalize hA : numR * (3 + 1 + rowBudget) = A at hrow_mul ⊢
      generalize hB : numR * (inst.capA * (numJ * (srBinSearchSteps (w + 1) + 140) + 60) + 50) = B at hrow_mul ⊢
      generalize hC : srPow2Steps (w + 1) = C
      omega)
  case start =>
    refine ⟨Nat.zero_le _, fun r hr => by
        simp [initL, Function.update_of_ne (by omega : r ≠ 14),
          Function.update_of_ne (by omega : r ≠ 13), frame],
      by simp [srDictMaskedAllSols], by simp, by simp [srDictMaskedAllSols], fun _ _ => rfl⟩
  case round =>
    intro v ⟨locv, μv⟩ hv ⟨_, hlocv, h13v, h14v, hsegv, hpresv⟩
    dsimp only at hlocv h13v h14v hsegv hpresv
    set accV := srDictMaskedAllSols csr eyMask v
    have haccV_le : accV.length ≤ cardM := srDictMaskedAllSols_length_le_card csr eyMask (le_of_lt hv)
    let vF : Fin numR := ⟨v, hv⟩
    have h0v : locv 0 = (numR : ℤ) := by simpa [initL, frame] using hlocv 0 (by omega)
    have h5v : locv 5 = (csr.E_OFF : ℤ) := by simpa [initL, frame] using hlocv 5 (by omega)
    have hEo_v : μv (csr.E_OFF + v) = (csr.eOff v : ℤ) := by
      have hdis1 : csr.E_OFF + v < SOLS_OUT ∨ SOLS_OUT + 5 * accV.length ≤ csr.E_OFF + v := by
        by_cases h : SOLS_OUT ≤ csr.E_OFF + v ∧ csr.E_OFF + v < SOLS_OUT + 5 * cardM
        · exfalso; have := (hdisj_out _ h.1 h.2).2.1; omega
        · omega
      have hdis2 : csr.E_OFF + v < POW2 ∨ POW2 + (w + 1) ≤ csr.E_OFF + v := by
        by_cases h : POW2 ≤ csr.E_OFF + v ∧ csr.E_OFF + v < POW2 + (w + 1)
        · exfalso; have := (hdisj_pow _ h.1 h.2).2.1; omega
        · omega
      rw [hpresv _ hdis1, hpres1 _ hdis2, csr.heOff_mem v (le_of_lt hv)]
    have hEo_v1 : μv (csr.E_OFF + v + 1) = (csr.eOff (v + 1) : ℤ) := by
      have hdis1 : csr.E_OFF + v + 1 < SOLS_OUT ∨ SOLS_OUT + 5 * accV.length ≤ csr.E_OFF + v + 1 := by
        by_cases h : SOLS_OUT ≤ csr.E_OFF + v + 1 ∧ csr.E_OFF + v + 1 < SOLS_OUT + 5 * cardM
        · exfalso; have := (hdisj_out _ h.1 h.2).2.1; omega
        · omega
      have hdis2 : csr.E_OFF + v + 1 < POW2 ∨ POW2 + (w + 1) ≤ csr.E_OFF + v + 1 := by
        by_cases h : POW2 ≤ csr.E_OFF + v + 1 ∧ csr.E_OFF + v + 1 < POW2 + (w + 1)
        · exfalso; have := (hdisj_pow _ h.1 h.2).2.1; omega
        · omega
      rw [hpresv _ hdis1, hpres1 _ hdis2, show csr.E_OFF + v + 1 = csr.E_OFF + (v + 1) by omega,
        csr.heOff_mem (v + 1) hv]
    have hev_le : csr.eOff v ≤ csr.eOff (v + 1) := csr.heOff_mono v hv
    have hrow_len_le : csr.eOff (v + 1) - csr.eOff v ≤ inst.capA := csr.row_eLen_le vF
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h14v, h0v]; omega, ?_⟩
    refine sr_setThen (csr.eOff v : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_var h5v) (sr_gv_var h14v) (by omega)) (by omega) hEo_v)
      (by simp only [Expr.cost]; omega)
    set lv1 := Function.update locv 15 (csr.eOff v : ℤ)
    refine sr_setThen (csr.eOff (v + 1) : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp [lv1, h5v])) (sr_gv_var (by simp [lv1, h14v])) (by omega))
        (sr_gv_const (c := 1) hw1) (by omega)) (by omega) hEo_v1)
      (by simp only [Expr.cost]; omega)
    set lv2 := Function.update lv1 16 (csr.eOff (v + 1) : ℤ)
    set rowLen := csr.eOff (v + 1) - csr.eOff v
    let J (k : ℕ) (σ : State) : Prop :=
      let rowAcc := srDictMaskedRowSols csr eyMask vF (csr.eOff v) k
      k ≤ rowLen ∧ (∀ r < 13, σ.loc r = frame initL r) ∧
      σ.loc 13 = ((accV.length + rowAcc.length : ℕ) : ℤ) ∧ σ.loc 14 = (v : ℤ) ∧
      σ.loc 15 = ((csr.eOff v + k : ℕ) : ℤ) ∧ σ.loc 16 = (csr.eOff (v + 1) : ℤ) ∧
      Seg σ.mem SOLS_OUT ((accV ++ rowAcc).flatMap srSolWords) ∧
      (∀ a, a < SOLS_OUT + 5 * accV.length ∨ SOLS_OUT + 5 * (accV.length + rowAcc.length) ≤ a → σ.mem a = μv a)
    let pStep := numJ * (srBinSearchSteps (w + 1) + 130) + 50
    have hp_mul : rowLen * (3 + 1 + pStep) ≤ inst.capA * (numJ * (srBinSearchSteps (w + 1) + 140) + 60) := by
      have h1' : numJ * (srBinSearchSteps (w + 1) + 130) ≤ numJ * (srBinSearchSteps (w + 1) + 140) :=
        Nat.mul_le_mul_left numJ (by omega)
      exact Nat.mul_le_mul hrow_len_le (by dsimp only [pStep]; omega)
    refine Ends.pieceThen (T₁ := rowLen * (3 + 1 + pStep) + (3 + 1)) (R := J rowLen)
      (Ends.whileConst J rowLen pStep ?pStart ?pRound ?pDone (by simp [Cond.cost, Expr.cost])) ?_
      (by dsimp only [rowBudget]; simp only [Expr.cost]; clear * - hp_mul; omega)
    case pStart =>
      refine ⟨Nat.zero_le _, fun r hr => by
          simp [lv2, lv1, Function.update_of_ne (by omega : r ≠ 16),
            Function.update_of_ne (by omega : r ≠ 15), hlocv r hr],
        by simp [lv2, lv1, srDictMaskedRowSols, h13v], by simp [lv2, lv1, h14v],
        by simp [lv2, lv1], by simp [lv2],
        by simpa [srDictMaskedRowSols] using hsegv, fun _ _ => rfl⟩
    case pRound =>
      intro k ⟨lock, μk⟩ hk ⟨_, hlock, h13k, h14k, h15k, h16k, hsegk, hpresk⟩
      dsimp only at hlock h13k h14k h15k h16k hsegk hpresk
      set rowAcc := srDictMaskedRowSols csr eyMask vF (csr.eOff v) k
      have htot_k : accV.length + rowAcc.length +
          (srDictMaskedJSols inst eyMask vF (csr.eI (csr.eOff v + k)) (csr.eD (csr.eOff v + k)) numJ).length ≤ cardM :=
        srDictMasked_prefix_length_le csr eyMask hv hk le_rfl
      have hp_lt_tot : csr.eOff v + k < csr.eOff numR :=
        lt_of_lt_of_le (by omega) (csr.eOff_mono_le (a := v + 1) hv le_rfl)
      have h6k : lock 6 = (csr.E_I : ℤ) := by simpa [initL, frame] using hlock 6 (by omega)
      have h7k : lock 7 = (csr.E_D : ℤ) := by simpa [initL, frame] using hlock 7 (by omega)
      have hpres_all : ∀ a, a < SOLS_OUT ∨ SOLS_OUT + 5 * cardM ≤ a →
          μk a = μ1 a := fun a ha => by rw [hpresk a (by omega), hpresv a (by omega)]
      have hdisj_of : ∀ a, (SOLS_OUT ≤ a → a < SOLS_OUT + 5 * cardM → False) →
          (POW2 ≤ a → a < POW2 + (w + 1) → False) → μk a = μ a := fun a hO hP => by
        rw [hpres_all a (by by_contra h; exact hO (by omega) (by omega)),
            hpres1 a (by by_contra h; exact hP (by omega) (by omega))]
      have hEi_val : μk (csr.E_I + (csr.eOff v + k)) = ((csr.eI (csr.eOff v + k)).val : ℤ) := by
        rw [hdisj_of _ (fun h1 h2 => by have := (hdisj_out _ h1 h2).2.2.1; omega)
          (fun h1 h2 => by have := (hdisj_pow _ h1 h2).2.2.1; omega), (csr.he_mem _ hp_lt_tot).1]
      have hEd_val : μk (csr.E_D + (csr.eOff v + k)) = ((csr.eD (csr.eOff v + k)).val : ℤ) := by
        rw [hdisj_of _ (fun h1 h2 => by have := (hdisj_out _ h1 h2).2.2.2.1; omega)
          (fun h1 h2 => by have := (hdisj_pow _ h1 h2).2.2.2.1; omega), (csr.he_mem _ hp_lt_tot).2]
      refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h15k, h16k]; omega, ?_⟩
      refine sr_setThen ((csr.eI (csr.eOff v + k)).val : ℤ) ?_
        (sr_gv_load (sr_gv_addN (sr_gv_var h6k) (sr_gv_var h15k) (by omega)) (by omega) hEi_val)
        (by simp only [Expr.cost]; omega)
      set lk1 := Function.update lock 17 ((csr.eI (csr.eOff v + k)).val : ℤ)
      refine sr_setThen ((csr.eD (csr.eOff v + k)).val : ℤ) ?_
        (sr_gv_load (sr_gv_addN (sr_gv_var (by simp [lk1, h7k])) (sr_gv_var (by simp [lk1, h15k])) (by omega))
          (by omega) hEd_val) (by simp only [Expr.cost]; omega)
      set lk2 := Function.update lk1 18 ((csr.eD (csr.eOff v + k)).val : ℤ)
      refine Ends.pieceThen (srDictMaskedJLoop_ends (acc := accV ++ rowAcc) (csr := csr)
        (eyMask := eyMask) (vF := vF) (iF := csr.eI (csr.eOff v + k)) (dVal := csr.eD (csr.eOff v + k))
        hBin hdp hsw hw5 hpow_w hT_sp hLo_sp hLv_sp hEY_sp hpow_sp
        (by rw [List.length_append]; omega)
        (fun a ha1 ha2 => by by_cases h : SOLS_OUT ≤ a ∧ a < SOLS_OUT + 5 * cardM
                             · exfalso; have := (hdisj_out a h.1 h.2).1; omega
                             · rw [List.length_append]; omega)
        (fun a ha1 ha2 => by by_cases h : SOLS_OUT ≤ a ∧ a < SOLS_OUT + 5 * cardM
                             · exfalso; have := (hdisj_out a h.1 h.2).2.2.2.2.1; omega
                             · rw [List.length_append]; omega)
        (fun a ha1 ha2 => by by_cases h : SOLS_OUT ≤ a ∧ a < SOLS_OUT + 5 * cardM
                             · exfalso; have := (hdisj_out a h.1 h.2).2.2.2.2.2.1; omega
                             · rw [List.length_append]; omega)
        (fun a ha1 ha2 => by by_cases h : SOLS_OUT ≤ a ∧ a < SOLS_OUT + 5 * cardM
                             · exfalso; have := (hdisj_out a h.1 h.2).2.2.2.2.2.2; omega
                             · rw [List.length_append]; omega)
        (fun a ha1 ha2 => by have := (hdisj_pow a ha1 ha2).2.2.2.2.2.2.2; rw [List.length_append]; omega)
        (fun i j => by
          have hij : i.val * numJ + j.val < numI * numJ := by
            have := Nat.mul_le_mul_right numJ i.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
          exact hdisj_of _ (fun h1 h2 => by have := (hdisj_out _ h1 h2).1; omega)
            (fun h1 h2 => by have := (hdisj_pow _ h1 h2).1; omega))
        (fun idx hidx => hdisj_of _ (fun h1 h2 => by have := (hdisj_out _ h1 h2).2.2.2.2.1; omega)
          (fun h1 h2 => by have := (hdisj_pow _ h1 h2).2.2.2.2.1; omega))
        (fun p hp => hdisj_of _ (fun h1 h2 => by have := (hdisj_out _ h1 h2).2.2.2.2.2.1; omega)
          (fun h1 h2 => by have := (hdisj_pow _ h1 h2).2.2.2.2.2.1; omega))
        (fun i j => by
          have hij : i.val * numJ + j.val < numI * numJ := by
            have := Nat.mul_le_mul_right numJ i.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
          rw [hdisj_of _ (fun h1 h2 => by have := (hdisj_out _ h1 h2).2.2.2.2.2.2; omega)
            (fun h1 h2 => by have := (hdisj_pow _ h1 h2).2.2.2.2.2.2.1; omega), hEY_mem i j])
        (fun b hb => by
          have hd := (hdisj_pow (POW2 + b) (by omega) (by omega)).2.2.2.2.2.2.2
          rw [hpres_all _ hd, hpow1 b hb])
        hsegk
        (by simpa [lk2, lk1, initL, frame] using hlock 1 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 2 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 3 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 4 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 8 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 9 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 10 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 11 (by omega))
        (by simpa [lk2, lk1, initL, frame] using hlock 12 (by omega))
        (by simp [lk2, lk1, h13k, List.length_append])
        (by simp [lk2, lk1, h14k, vF])
        (by simp [lk2, lk1])
        (by simp [lk2])) ?_ (by dsimp only [pStep]; simp only [Expr.cost]; omega)
      rintro ⟨loca, μa⟩ ⟨hloca, h13a, hsega, hpresa⟩; dsimp only at hloca h13a hsega hpresa
      have h15a : loca 15 = ((csr.eOff v + k : ℕ) : ℤ) := by
        rw [hloca 15 (by omega) (by omega)]; simp [lk2, lk1, h15k]
      have hrow_succ : srDictMaskedRowSols csr eyMask vF (csr.eOff v) (k + 1) =
          rowAcc ++ srDictMaskedJSols inst eyMask vF (csr.eI (csr.eOff v + k)) (csr.eD (csr.eOff v + k)) numJ := by
        dsimp only [rowAcc, srDictMaskedRowSols]
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine Ends.setLast ?_
        (by simp [Expr.Safe, Expr.val, Op.eval, h15a, abs_le]; omega)
        (by dsimp only [pStep]; simp only [Expr.cost]; omega)
      refine ⟨by omega,
        fun r hr => by
          dsimp only
          rw [Function.update_of_ne (by omega : r ≠ 15), hloca r (by omega) (by omega)]
          simp [lk2, lk1, Function.update_of_ne (by omega : r ≠ 18), Function.update_of_ne (by omega : r ≠ 17), hlock r hr],
        by dsimp only; rw [Function.update_of_ne (by omega), hrow_succ, List.length_append]
           simpa [List.length_append, add_assoc] using h13a,
        by dsimp only; rw [Function.update_of_ne (by omega), hloca 14 (by omega) (by omega)]; simp [lk2, lk1, h14k],
        by simp [Expr.val, Op.eval, h15a]; push_cast; ring,
        by dsimp only; rw [Function.update_of_ne (by omega), hloca 16 (by omega) (by omega)]; simp [lk2, lk1, h16k],
        by dsimp only; rw [hrow_succ, ← List.append_assoc]; exact hsega,
        fun a ha => by
          dsimp only; rw [hrow_succ, List.length_append] at ha
          rw [hpresa a (by rw [List.length_append]; omega), hpresk a (by omega)]⟩
    case pDone =>
      intro ⟨locf, μf⟩ hJ; have ⟨_, _, _, _, h15f, h16f, _, _⟩ := hJ; dsimp only at h15f h16f
      exact ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h15f, h16f, rowLen]; omega, hJ⟩
    rintro ⟨locb, μb⟩ ⟨_, hlocb, h13b, h14b, _, _, hsegb, hpresb⟩; dsimp only at hlocb h13b h14b hsegb hpresb
    have hall_succ : srDictMaskedAllSols csr eyMask (v + 1) =
        accV ++ srDictMaskedRowSols csr eyMask vF (csr.eOff v) rowLen := by
      dsimp only [accV, srDictMaskedAllSols, vF, rowLen]
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      simp only [hv, ↓reduceDIte]
    refine Ends.setLast ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, h14b, abs_le]; omega)
      (by dsimp only [rowBudget]; simp only [Expr.cost]; clear * - hp_mul; omega)
    refine ⟨by omega,
      fun r hr => by dsimp only; rw [Function.update_of_ne (by omega : r ≠ 14)]; exact hlocb r hr,
      by dsimp only; rw [Function.update_of_ne (by omega), hall_succ, List.length_append]; exact h13b,
      by simp [Expr.val, Op.eval, h14b],
      by dsimp only; rw [hall_succ]; exact hsegb,
      fun a ha => by
        dsimp only; rw [hall_succ, List.length_append] at ha
        rw [hpresb a (by omega), hpresv a (by omega)]⟩
  case done =>
    intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, _, h14f, _, _⟩ := hI; dsimp only at hlocf h14f
    have h0f : locf 0 = (numR : ℤ) := by simpa [initL, frame] using hlocf 0 (by omega)
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h14f, h0f], hI⟩
  rintro ⟨locf, μf⟩ ⟨_, _, h13f, _, hsegf, hpresf⟩; dsimp only at h13f hsegf hpresf
  refine Ends.setLast ?_ (by simp [Expr.Safe])
    (by
      rw [hc_pow2, hc_k0]; simp only [Expr.cost]
      generalize hA : numR * (3 + 1 + rowBudget) = A at hrow_mul ⊢
      generalize hB : numR * (inst.capA * (numJ * (srBinSearchSteps (w + 1) + 140) + 60) + 50) = B at hrow_mul ⊢
      generalize hC : srPow2Steps (w + 1) = C
      omega)
  refine ⟨srDictMaskedAllSols csr eyMask numR, srDictMaskedAllSols_nodup csr eyMask, ?_,
    by simp [Expr.val, h13f], hsegf, fun a haP haO => ?_⟩
  · ext s; simp [srDictMaskedAllSols_mem_iff]
  · dsimp only; rw [hpresf a haO, hpres1 a haP]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows List-Solver Base: Inductive Contract, Depth-0 Base Case & Mixed-Menu `IncProdRate`

Provides the foundational contracts and base theorems for `ModSrListSolver*.lean`:
1.
2.
3.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. General Inductive List-Node Solver Contract (`SrNodeSolverRate`) & Depth-0 Base Case -/


/-- Wrapper calling `srLog2Body` on `v 4 (= 2^w)` to compute `w + 1` and then invoking
`srDirectDictMaskedBody` with `POW2 = SCRATCH`. -/
def srDirectDictNodeBody (iLog2 iDictM : ℕ) : Stmt :=
  .call iLog2 [v 4] 14 ;;
  .set 14 (v 14 +' k 1) ;;
  .call iDictM [v 1, v 3, v 4, v 14, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 13, v 12] 0

/-- Complete Light-RAM program for the depth-0 masked direct-dictionary node solver. -/
def srDirectDictNodeProg : Program :=
  [ srPow2Body,
    srBinSearchBody,
    srLog2Body,
    srDirectDictMaskedBody 0 1,
    srDirectDictNodeBody 2 3 ]

/-- Concrete `Need` for `srDirectDictNodeProg`: `word = 2 * Q + 16`, `cells = Q + 2`, `depth = 4`. -/
def srDirectDictNodeNeed (ps : List ℕ) : Need :=
  let Q := ps.getD 4 0
  { word := 2 * Q + 16, cells := Q + 2, depth := 4 }

private lemma sr_getD_le_prod_succ_base (ps : List ℕ) (i : ℕ) :
    ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod := by
  by_cases hi : i < ps.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hmem : ps[i] + 1 ∈ ps.map (· + 1) := List.mem_map.mpr ⟨ps[i], List.getElem_mem hi, rfl⟩
    have hpos : ∀ a ∈ ps.map (· + 1), 1 ≤ a := by
      intro a ha; rcases List.mem_map.mp ha with ⟨b, _, rfl⟩; omega
    generalize hL : ps.map (· + 1) = L at hmem hpos ⊢; clear hL
    induction L with
    | nil => cases hmem
    | cons hd tl ih =>
      simp only [List.prod_cons, List.mem_cons] at hmem ⊢
      rcases hmem with rfl | htl
      · have htl_pos : 1 ≤ tl.prod := by
          clear * - hpos; induction tl with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.prod_cons]
            have h1 := hpos x (by simp)
            have h2 := ihx (fun a ha => hpos a (by simp only [List.mem_cons] at ha ⊢; tauto))
            nlinarith
        nlinarith
      · have hhd_pos := hpos hd (by simp)
        have hle := ih htl (fun a ha => hpos a (by simp [ha]))
        nlinarith
  · rw [List.getD_eq_default _ _ (by omega)]
    clear hi; induction ps with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.prod_cons]; nlinarith

lemma srDirectDictNodeNeed_poly : PolyNeedN srDirectDictNodeNeed := by
  refine ⟨5, 1, fun ps => ?_⟩
  have hQ := sr_getD_le_prod_succ_base ps 4
  unfold srDirectDictNodeNeed polyBound
  simp only [pow_one]
  refine ⟨by omega, by omega, by omega⟩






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
# Shared-Rows Root Primary Outer-Bin Incidence Loop & Masked `T_TAB` Builder (`ModSrRootPrimaryBins`)

1. **`srMaskRootTBody` / `srMaskRootT_ends`**:
   Materializes `T_MASKED[i * n + j] = if mget x.EY x.n j i = 1 then (inst.T i j).val else -1`
   from `T_TAB` and `x.ey` in `O(n^2)` Light-RAM steps, preserving all memory outside
   `[T_MASKED, T_MASKED + n * n)`.
2.
3.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Root `T_MASKED` Builder (`srMaskRootTBody`) -/

/-- Builds `T_MASKED[i * n + j] = if M[EY + j * n + i] = 1 then M[T_TAB + i * n + j] else -1`.
Args (`0..3`): `0: n, 1: T_TAB, 2: EY, 3: T_MASKED`. Scratch: `4: i, 5: j, 6: ij, 7: ji`. -/
def srMaskRootTBody : Stmt :=
  .set 4 (k 0) ;;
  .while (v 4 <' v 0)
    (.set 5 (k 0) ;;
     .while (v 5 <' v 0)
       (.set 6 (v 4 *' v 0 +' v 5) ;;
        .set 7 (v 5 *' v 0 +' v 4) ;;
        .ite (M (v 2 +' v 7) =' k 1)
          (.store (v 3 +' v 6) (M (v 1 +' v 6)))
          (.store (v 3 +' v 6) (k 0 -' k 1)) ;;
        .set 5 (v 5 +' k 1)) ;;
     .set 4 (v 4 +' k 1)) ;;
  .set 0 (k 0)

def srMaskRootTSteps (n : ℕ) : ℕ :=
  70 * (n * n) + 30 * n + 40

theorem srMaskRootT_ends {lim : Limits} {Prog : Program} {dp n w T_TAB EY T_MASKED : ℕ}
    {inst : SrListInst n n n w} {eyMask : Fin n → Fin n → Bool} {μ : ℕ → ℤ}
    (hT : ∀ i j : Fin n, μ (T_TAB + i.val * n + j.val) = ((inst.T i j).val : ℤ))
    (hEY : ∀ i j : Fin n, μ (EY + j.val * n + i.val) = if eyMask i j = true then 1 else 0)
    (hsp_T : T_TAB + n * n ≤ lim.space) (hsp_EY : EY + n * n ≤ lim.space)
    (hsp_M : T_MASKED + n * n ≤ lim.space)
    (hdisj : ∀ a, T_MASKED ≤ a → a < T_MASKED + n * n →
      (a < T_TAB ∨ T_TAB + n * n ≤ a) ∧ (a < EY ∨ EY + n * n ≤ a))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hQ_w : ((2 ^ w : ℕ) : ℤ) ≤ lim.word) :
    Ends lim Prog dp srMaskRootTBody
      ⟨frame [(n : ℤ), (T_TAB : ℤ), (EY : ℤ), (T_MASKED : ℤ)], μ⟩
      (srMaskRootTSteps n)
      fun σ =>
        σ.loc 0 = 0 ∧
        (∀ i j : Fin n, σ.mem (T_MASKED + i.val * n + j.val) =
          if eyMask i j = true then ((inst.T i j).val : ℤ) else -1) ∧
        (∀ a, a < T_MASKED ∨ T_MASKED + n * n ≤ a → σ.mem a = μ a) := by
  let initL : List ℤ := [(n : ℤ), (T_TAB : ℤ), (EY : ℤ), (T_MASKED : ℤ)]
  have hnn_sp : n * n ≤ lim.space := by omega
  have hn_sp : n ≤ lim.space := by
    by_cases hn0 : n = 0
    · omega
    · exact le_trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hn0)) hnn_sp
  unfold srMaskRootTBody srMaskRootTSteps
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  set loc1 := Function.update (frame initL) 4 (0 : ℤ)
  let Iout (iIdx : ℕ) (σ : State) : Prop :=
    iIdx ≤ n ∧ (∀ r < 4, σ.loc r = frame initL r) ∧ σ.loc 4 = (iIdx : ℤ) ∧
    (∀ i j : Fin n, i.val < iIdx →
      σ.mem (T_MASKED + i.val * n + j.val) = if eyMask i j = true then ((inst.T i j).val : ℤ) else -1) ∧
    (∀ a, a < T_MASKED ∨ T_MASKED + n * n ≤ a → σ.mem a = μ a)
  refine sr_next (n * (70 * n + 30) + 10)
    (Ends.mono (T := n * (3 + 1 + (70 * n + 26)) + (3 + 1)) (Q := Iout n)
      (Ends.whileConst Iout n (70 * n + 26) ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost]))
      (by
        have h1 : 3 + 1 + (70 * n + 26) = 70 * n + 30 := by omega
        rw [h1]; omega) (fun _ h => h))
    (by
      have h1 : n * (70 * n + 30) = 70 * (n * n) + 30 * n := by ring
      simp only [Expr.cost]; omega) ?_
  · exact ⟨Nat.zero_le _, fun r hr => by simp [loc1, Function.update_of_ne (by omega : r ≠ 4)],
      by simp [loc1], fun _ _ h => by omega, fun _ _ => rfl⟩
  · intro iIdx ⟨loci, μi⟩ hiIdx ⟨_, hloci, h4i, hmemi, hpresi⟩
    dsimp only at hloci h4i hmemi hpresi
    have h0i : loci 0 = (n : ℤ) := by simpa [initL, frame] using hloci 0 (by omega)
    have h1i : loci 1 = (T_TAB : ℤ) := by simpa [initL, frame] using hloci 1 (by omega)
    have h2i : loci 2 = (EY : ℤ) := by simpa [initL, frame] using hloci 2 (by omega)
    have h3i : loci 3 = (T_MASKED : ℤ) := by simpa [initL, frame] using hloci 3 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h4i, h0i]; omega, ?_⟩
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
    set li1 := Function.update loci 5 (0 : ℤ)
    let Iin (jIdx : ℕ) (σ : State) : Prop :=
      jIdx ≤ n ∧ (∀ r < 5, σ.loc r = loci r) ∧ σ.loc 5 = (jIdx : ℤ) ∧
      (∀ i j : Fin n, (i.val < iIdx ∨ i.val = iIdx ∧ j.val < jIdx) →
        σ.mem (T_MASKED + i.val * n + j.val) = if eyMask i j = true then ((inst.T i j).val : ℤ) else -1) ∧
      (∀ a, a < T_MASKED ∨ T_MASKED + n * n ≤ a → σ.mem a = μ a)
    refine sr_next (70 * n + 10)
      (Ends.mono (T := n * (3 + 1 + 66) + (3 + 1)) (Q := Iin n)
        (Ends.whileConst Iin n 66 ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost]))
        (by omega) (fun _ h => h))
      (by simp only [Expr.cost]; omega) ?_
    · exact ⟨Nat.zero_le _, fun r hr => by simp [li1, Function.update_of_ne (by omega : r ≠ 5)],
        by simp [li1], fun i j h => by
          rcases h with h | ⟨_, h0⟩
          · exact hmemi i j h
          · omega, hpresi⟩
    · intro jIdx ⟨locj, μj⟩ hjIdx ⟨_, hlocj, h5j, hmemj, hpresj⟩
      dsimp only at hlocj h5j hmemj hpresj
      have h0j : locj 0 = (n : ℤ) := (hlocj 0 (by omega)).trans h0i
      have h1j : locj 1 = (T_TAB : ℤ) := (hlocj 1 (by omega)).trans h1i
      have h2j : locj 2 = (EY : ℤ) := (hlocj 2 (by omega)).trans h2i
      have h3j : locj 3 = (T_MASKED : ℤ) := (hlocj 3 (by omega)).trans h3i
      have h4j : locj 4 = (iIdx : ℤ) := (hlocj 4 (by omega)).trans h4i
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5j, h0j]; omega, ?_⟩
      have hij_lt : iIdx * n + jIdx < n * n := by
        have := Nat.mul_le_mul_right n hiIdx; rw [Nat.succ_mul] at this; omega
      have hji_lt : jIdx * n + iIdx < n * n := by
        have := Nat.mul_le_mul_right n hjIdx; rw [Nat.succ_mul] at this; omega
      refine sr_setThen ((iIdx * n + jIdx : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_mulN (sr_gv_var h4j) (sr_gv_var h0j) (by omega)) (sr_gv_var h5j) (by omega))
        (by light_time)
      set lj1 := Function.update locj 6 ((iIdx * n + jIdx : ℕ) : ℤ)
      refine sr_setThen ((jIdx * n + iIdx : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_mulN (sr_gv_var (by simp [lj1, h5j])) (sr_gv_var (by simp [lj1, h0j])) (by omega))
          (sr_gv_var (by simp [lj1, h4j])) (by omega)) (by light_time)
      set lj2 := Function.update lj1 7 ((jIdx * n + iIdx : ℕ) : ℤ)
      have hEY_addr : SrGives lim ⟨lj2, μj⟩ (v 2 +' v 7) ((EY + (jIdx * n + iIdx) : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (by simp [lj2, lj1, h2j])) (sr_gv_var (by simp [lj2])) (by omega)
      have hEY_pres : μj (EY + (jIdx * n + iIdx)) = μ (EY + (jIdx * n + iIdx)) := by
        apply hpresj; by_contra h; push Not at h
        have := (hdisj (EY + (jIdx * n + iIdx)) h.1 h.2).2; omega
      have hEY_val : μj (EY + (jIdx * n + iIdx)) =
          if eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ = true then 1 else 0 := by
        rw [hEY_pres, ← add_assoc]; exact hEY ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩
      have hT_pres : μj (T_TAB + (iIdx * n + jIdx)) = μ (T_TAB + (iIdx * n + jIdx)) := by
        apply hpresj; by_contra h; push Not at h
        have := (hdisj (T_TAB + (iIdx * n + jIdx)) h.1 h.2).1; omega
      have hT_val : μj (T_TAB + (iIdx * n + jIdx)) = ((inst.T ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩).val : ℤ) := by
        rw [hT_pres, ← add_assoc]; exact hT ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩
      set outVal : ℤ := if eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ = true then
        ((inst.T ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩).val : ℤ) else -1
      let itePost (σ' : State) : Prop :=
        σ'.loc = lj2 ∧ σ'.mem = Function.update μj (T_MASKED + (iIdx * n + jIdx)) outVal
      have hdst_gv : SrGives lim ⟨lj2, μj⟩ (v 3 +' v 6) ((T_MASKED + (iIdx * n + jIdx) : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (by simp [lj2, lj1, h3j])) (sr_gv_var (by simp [lj2, lj1])) (by omega)
      refine sr_next 25
        (Ends.ite (Q := itePost) 18
          ⟨(sr_gv_load hEY_addr (by omega) hEY_val).1, by simp [Expr.Safe]; omega⟩
          (fun hpos => by
            have hmask : eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ = true := by
              have hld := (sr_gv_load hEY_addr (by omega) hEY_val).2
              dsimp only [Cond.Holds] at hpos
              rw [hld] at hpos
              cases hm : eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩
              · simp [hm, Expr.val] at hpos
              · rfl
            have hT_gv : SrGives lim ⟨lj2, μj⟩ (M (v 1 +' v 6)) outVal := by
              have h1_2 : lj2 1 = (T_TAB : ℤ) := by simp [lj2, lj1, h1j]
              have h6_2 : lj2 6 = ((iIdx * n + jIdx : ℕ) : ℤ) := by simp [lj2, lj1]
              have h1 := sr_gv_load (lim := lim) (sr_gv_addN (lim := lim) (sr_gv_var h1_2) (sr_gv_var h6_2) (by omega)) (by omega) hT_val
              simpa [outVal, hmask] using h1
            exact sr_store (T_MASKED + (iIdx * n + jIdx)) outVal ⟨rfl, rfl⟩
              ⟨hdst_gv, hT_gv, by omega⟩ (by light_time))
          (fun hneg => by
            have hmask : eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ = false := by
              cases hm : eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩
              · rfl
              · exfalso; apply hneg
                have hld := (sr_gv_load hEY_addr (by omega) hEY_val).2
                dsimp only [Cond.Holds]; rw [hld, hm]; simp [Expr.val]
            have hm1_gv : SrGives lim ⟨lj2, μj⟩ (k 0 -' k 1) outVal := by
              have : outVal = -1 := by simp [outVal, hmask]
              rw [this]
              refine ⟨⟨by simp [Expr.Safe]; omega, by simp [Expr.Safe]; omega, ?_⟩, by simp [Expr.val, Op.eval]⟩
              simp [Expr.val, Op.eval]; omega
            exact sr_store (T_MASKED + (iIdx * n + jIdx)) outVal ⟨rfl, rfl⟩
              ⟨hdst_gv, hm1_gv, by omega⟩ (by light_time))
          (by simp [Cond.cost, Expr.cost])) (by simp only [Expr.cost]; omega) ?_
      rintro ⟨l3, μ3⟩ ⟨hl3, hμ3⟩; dsimp only at hl3 hμ3; subst l3; subst μ3
      refine sr_set ((jIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var (by simp [lj2, lj1, h5j])) (sr_gv_const (c := 1) hw1) (by omega))
        (by light_time)
      refine ⟨hjIdx, fun r hr => by
        simp [Function.update_of_ne (by omega : r ≠ 5), lj2, Function.update_of_ne (by omega : r ≠ 7),
          lj1, Function.update_of_ne (by omega : r ≠ 6), hlocj r hr], by simp, ?_, ?_⟩
      · intro i j hcond; dsimp only
        rw [add_assoc]
        by_cases heq : T_MASKED + (i.val * n + j.val) = T_MASKED + (iIdx * n + jIdx)
        · rw [heq, Function.update_self]
          have h1 : i.val * n + j.val = iIdx * n + jIdx := by omega
          have hj_eq : j.val = jIdx := by
            have := congrArg (· % n) h1
            rw [mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt,
                mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hjIdx] at this
            exact this
          have hi_eq : i.val = iIdx := by
            have := congrArg (· / n) h1
            rw [mul_comm _ n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt j.isLt, add_zero,
                mul_comm _ n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt hjIdx, add_zero] at this
            exact this
          have hiF : i = ⟨iIdx, hiIdx⟩ := Fin.ext hi_eq
          have hjF : j = ⟨jIdx, hjIdx⟩ := Fin.ext hj_eq
          rw [hiF, hjF]
        · rw [Function.update_of_ne heq, ← add_assoc]
          apply hmemj i j
          rcases hcond with h | ⟨hi, hj⟩
          · exact Or.inl h
          · by_cases hjeq : j.val = jIdx
            · exfalso; apply heq; rw [hi, hjeq]
            · exact Or.inr ⟨hi, by omega⟩
      · intro a ha; dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresj a ha
    · intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h5f, _, _⟩ := hI; dsimp only at hlocf h5f
      have h0f : locf 0 = (n : ℤ) := (hlocf 0 (by omega)).trans h0i
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5f, h0f]; omega, hI⟩
    · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
      refine sr_set ((iIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var ((hlocf 4 (by omega)).trans h4i)) (sr_gv_const (c := 1) hw1) (by omega))
        (by light_time)
      refine ⟨hiIdx, fun r hr => by
        simp [Function.update_of_ne (by omega : r ≠ 4), hlocf r (by omega), hloci r hr], by simp,
        fun i j hi => hmemf i j (by
          by_cases hieq : i.val = iIdx
          · exact Or.inr ⟨hieq, j.isLt⟩
          · exact Or.inl (by omega)), hpresf⟩
  · intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h4f, _, _⟩ := hI; dsimp only at hlocf h4f
    have h0f : locf 0 = (n : ℤ) := by simpa [initL, frame] using hlocf 0 (by omega)
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h4f, h0f]; omega, hI⟩
  · rintro ⟨locf, μf⟩ ⟨_, _, _, hmemf, hpresf⟩; dsimp only at hmemf hpresf
    refine sr_set (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
    exact ⟨by simp, fun i j => hmemf i j i.isLt, hpresf⟩

/-! ## 2. Outer-Bin Primary Incidence Product Loop (`srRootPrimaryBinsBody`) -/

/-- Stride of a single outer-bin primary incidence product descriptor (`56` words, holding
the 49 arguments for `srCyclicMenuCallBody` at offsets `0..48`). -/
def srRootBinDescStride : ℕ := 56

def srRootBinDescArgs : List Expr :=
  (List.range 49).map fun j => M (v 3 +' k j)

def srRootBinDescSlice (desc : Fin srRootBinDescStride → ℤ) : List ℤ :=
  (List.range 49).map fun j =>
    if hj : j < srRootBinDescStride then desc ⟨j, hj⟩ else 0

/-- Loops `b = 0 .. nBinOuter - 1` calling `iCyclicMenu` (`srCyclicMenuCallBody`) with the
49-word descriptor at `BDESC_BASE + 56 * b`.
Args (`0..1`): `0: nBinOuter, 1: BDESC_BASE`. Scratch: `2: b, 3: curPtr, 4: ret`. -/
def srRootPrimaryBinsBody (iCyclicMenu : ℕ) : Stmt :=
  .set 2 (k 0) ;;
  .set 3 (v 1) ;;
  .while (v 2 <' v 0)
    (.call iCyclicMenu srRootBinDescArgs 4 ;;
     .set 3 (v 3 +' k srRootBinDescStride) ;;
     .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

private lemma srRootBinDescArgs_eval {lim : Limits} {loc μ : ℕ → ℤ} {ptr : ℕ}
    {desc : Fin srRootBinDescStride → ℤ}
    (h3 : loc 3 = (ptr : ℤ)) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : ptr + srRootBinDescStride ≤ lim.space)
    (hmem : ∀ j : Fin srRootBinDescStride, μ (ptr + j.val) = desc j) :
    (∀ e ∈ srRootBinDescArgs, e.Safe lim ⟨loc, μ⟩) ∧
    srRootBinDescArgs.map (Expr.val ⟨loc, μ⟩) = srRootBinDescSlice desc := by
  unfold srRootBinDescArgs srRootBinDescSlice
  constructor
  · intro e he
    rcases List.mem_map.mp he with ⟨j, hj, rfl⟩
    have hj' : j < 49 := List.mem_range.mp hj
    have hjb : j < srRootBinDescStride := by unfold srRootBinDescStride; omega
    have h1 : (j : ℤ) ≤ lim.word := by omega
    have h2 : (ptr : ℤ) + (j : ℤ) = ((ptr + j : ℕ) : ℤ) := by push_cast; ring
    have h3' : ((ptr + j : ℕ) : ℤ) ≤ lim.word := by omega
    have h4 : ptr + j < lim.space := by omega
    refine ⟨⟨trivial, by simp only [Expr.Safe]; exact h1, ?_⟩, ?_⟩
    · simp only [Op.eval, Expr.val, h3, h2, abs_of_nonneg (Int.natCast_nonneg _)]; exact h3'
    · simp only [Limits.Addr, Expr.val, Op.eval, h3, h2]
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast h4⟩
  · rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < 49 := List.mem_range.mp hj
    have hjb : j < srRootBinDescStride := by unfold srRootBinDescStride; omega
    have h2 : (ptr : ℤ) + (j : ℤ) = ((ptr + j : ℕ) : ℤ) := by push_cast; ring
    simp only [Function.comp_apply, Expr.val, Op.eval, h3, h2, Int.toNat_natCast, hjb, ↓reduceDIte]
    exact hmem ⟨j, hjb⟩

private lemma srRootBinDescArgs_cost :
    (srRootBinDescArgs.map Expr.cost).sum = 196 := by
  decide

/-- Exact Light-RAM specification of `srRootPrimaryBinsBody`: threads invariant `Inv b μ` across
all `nBinOuter` outer bins in `(∑ b : Fin nBinOuter, (binSteps b + 240)) + 40` steps! -/
theorem srRootPrimaryBins_ends {lim : Limits} {Prog : Program}
    {dp iCyclicMenu nBinOuter BDESC_BASE : ℕ} {μ : ℕ → ℤ}
    (descs : Fin nBinOuter → Fin srRootBinDescStride → ℤ)
    (binSteps : Fin nBinOuter → ℕ)
    (Inv : ℕ → (ℕ → ℤ) → Prop)
    (hdp : dp < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hwStride : ((srRootBinDescStride : ℕ) : ℤ) ≤ lim.word)
    (hsp : BDESC_BASE + nBinOuter * srRootBinDescStride ≤ lim.space)
    (hnB_w : ((nBinOuter + 1 : ℕ) : ℤ) ≤ lim.word)
    (hInit : Inv 0 μ ∧ ∀ (b : Fin nBinOuter) (j : Fin srRootBinDescStride),
      μ (BDESC_BASE + b.val * srRootBinDescStride + j.val) = descs b j)
    (hStep : ∀ (b : Fin nBinOuter) (μb : ℕ → ℤ),
      Inv b.val μb →
      (∀ (b' : Fin nBinOuter) (j : Fin srRootBinDescStride),
        μb (BDESC_BASE + b'.val * srRootBinDescStride + j.val) = descs b' j) →
      Meets lim Prog iCyclicMenu (dp + 1) (srRootBinDescSlice (descs b))
        μb (binSteps b) (fun _ μ' =>
          Inv (b.val + 1) μ' ∧
          ∀ (b' : Fin nBinOuter) (j : Fin srRootBinDescStride),
            μ' (BDESC_BASE + b'.val * srRootBinDescStride + j.val) = descs b' j)) :
    Ends lim Prog dp (srRootPrimaryBinsBody iCyclicMenu)
      ⟨frame [(nBinOuter : ℤ), (BDESC_BASE : ℤ)], μ⟩
      ((∑ b : Fin nBinOuter, (binSteps b + 240)) + 40)
      fun σ => σ.loc 0 = (nBinOuter : ℤ) ∧ Inv nBinOuter σ.mem := by
  let initL : List ℤ := [(nBinOuter : ℤ), (BDESC_BASE : ℤ)]
  unfold srRootPrimaryBinsBody
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  set loc1 := Function.update (frame initL) 2 (0 : ℤ)
  refine sr_setThen (BDESC_BASE : ℤ) ?_ (sr_gv_var (by simp [loc1, initL, frame])) (by light_time)
  set loc2 := Function.update loc1 3 (BDESC_BASE : ℤ)
  let I (b : ℕ) (σ : State) : Prop :=
    b ≤ nBinOuter ∧ σ.loc 0 = (nBinOuter : ℤ) ∧ σ.loc 1 = (BDESC_BASE : ℤ) ∧
    σ.loc 2 = (b : ℤ) ∧ σ.loc 3 = ((BDESC_BASE + b * srRootBinDescStride : ℕ) : ℤ) ∧
    Inv b σ.mem ∧
    (∀ (b' : Fin nBinOuter) (j : Fin srRootBinDescStride),
      σ.mem (BDESC_BASE + b'.val * srRootBinDescStride + j.val) = descs b' j)
  let stepCost (b : ℕ) : ℕ :=
    if hb : b < nBinOuter then binSteps ⟨b, hb⟩ + 236 else 236
  have hsum_eq : ∑ b ∈ Finset.range nBinOuter, ((v 2 <' v 0).cost + 1 + stepCost b) =
      ∑ b : Fin nBinOuter, (binSteps b + 240) := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc : (v 2 <' v 0).cost = 3 := rfl
    simp only [stepCost, b.isLt, ↓reduceDIte, Fin.eta, hc]; omega
  refine sr_next ((∑ b : Fin nBinOuter, (binSteps b + 240)) + 10)
    ((Ends.while (Q := I nBinOuter) I nBinOuter stepCost ?_ ?_ ?_).mono
      (by have hc : (v 2 <' v 0).cost = 3 := rfl; rw [hsum_eq, hc]; omega) (fun _ h => h))
    (by simp only [Expr.cost]; omega) ?_
  · exact ⟨Nat.zero_le _, by simp [loc2, loc1, initL, frame], by simp [loc2, loc1, initL, frame],
      by simp [loc2, loc1], by simp [loc2], hInit.1, hInit.2⟩
  · intro b ⟨locb, μb⟩ hb ⟨_, h0b, h1b, h2b, h3b, hInvb, hdescb⟩
    dsimp only at h0b h1b h2b h3b hInvb hdescb
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h2b, h0b]; omega, ?_⟩
    have hsc : stepCost b = binSteps ⟨b, hb⟩ + 236 := by simp [stepCost, hb]
    rw [hsc]
    have hmul_le : (b + 1) * srRootBinDescStride ≤ nBinOuter * srRootBinDescStride :=
      Nat.mul_le_mul_right srRootBinDescStride hb
    have hptr_eq : BDESC_BASE + b * srRootBinDescStride + srRootBinDescStride =
        BDESC_BASE + (b + 1) * srRootBinDescStride := by ring
    refine Ends.callThen (hStep ⟨b, hb⟩ μb hInvb hdescb) ?_
      (srRootBinDescArgs_eval h3b hsw (by omega) (fun j => hdescb ⟨b, hb⟩ j)) hdp
      (by simp only [srRootBinDescArgs_cost]; omega)
    rintro r4 μb' ⟨hInvb', hdescb'⟩
    set l1 := Function.update locb 4 r4
    have h3_1 : l1 3 = ((BDESC_BASE + b * srRootBinDescStride : ℕ) : ℤ) := by simp [l1, h3b]
    refine sr_setThen ((BDESC_BASE + (b + 1) * srRootBinDescStride : ℕ) : ℤ) ?_
      (by
        have hadd := sr_gv_addN (lim := lim) (σ := ⟨l1, μb'⟩)
          (sr_gv_var h3_1) (sr_gv_const (c := srRootBinDescStride) hwStride) (by omega)
        rwa [hptr_eq] at hadd) (by have := srRootBinDescArgs_cost; light_time)
    set l2 := Function.update l1 3 ((BDESC_BASE + (b + 1) * srRootBinDescStride : ℕ) : ℤ)
    refine sr_set ((b + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var (by simp [l2, l1, h2b])) (sr_gv_const (c := 1) (by omega)) (by omega))
      (by have := srRootBinDescArgs_cost; light_time)
    exact ⟨hb, by simp [l2, l1, h0b], by simp [l2, l1, h1b], by simp, by simp [l2], hInvb', hdescb'⟩
  · intro ⟨locf, μf⟩ hI; have ⟨_, h0f, _, h2f, _, _, _⟩ := hI; dsimp only at h0f h2f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h2f, h0f]; omega, hI⟩
  · rintro ⟨locf, μf⟩ ⟨_, _, _, h2f, _, hInvf, _⟩; dsimp only at h2f hInvf
    refine sr_set (nBinOuter : ℤ) ?_ (sr_gv_var h2f) (by light_time)
    exact ⟨by simp, hInvf⟩

/-! ## 3. Asymptotic Root Primary Outer-Bin Rate Theorem (`srRootPrimaryBins_rate_le`) -/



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
# Shared-Rows Root Full-Order Demand Histogram via Dense Cyclic Convolution (`ModSrRootPrimaryHist`)

Computes the exact root full-order demand histogram
`H_FULL[(v * n + j) * Q + δ] = srDemHist inst eyMask w v j δ`
in Light-RAM in `O(n^(9/4 + p + ε)) ≤ O(n^srCeilExp)` steps using a single dense square
polynomial matrix-multiplication call (`[.dense 1 1 1 1]` at `L = 2^w`):

1. **`srRootHistIncRate_done`**: unconditional `IncProdRate [([.dense 1 1 1 1], M)]` via
   `modIncProd_rate_of_parts` + `zhou_realization_done`, with `incMixPrice = matrixCurve 1 1 1 = 9/4`.
2. **`srRootHistInst`, `srRootHistInst_split`, `srRootHistInst_eq_demHist`**:
   exact `IncProdInst` (`L = 2^w`, `Φ = [1]`, `Bd = 1`) whose folded cyclic output
   `Z[δ] + (if δ + Q < 2*Q - 1 then Z[δ + Q] else 0)` equals `srDemHist inst eyMask w v j δ`.
3. **Light-RAM Packers & Extractor (`srPackRootHistXBody`, `srPackRootHistYBody`,
   `srExtractRootHistBody`, `srRootDemHistBody`)** + exact `Ends` specifications:
   materializes `H_FULL` directly from `SrListCsr inst μ` and `EY_MASK` in
   `O(nAC * nAB * Q + nBC * nAB * Q + n^2 * Q + T_IP)` steps.
4. **`srRootDemHist_rate_le`**: proves `srRootDemHistSteps ≤ C * n ^ srCeilExp` whenever
   `2^w ≤ 4 * n^srP`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light Filter

/-! ## 1. Unconditional `IncProdRate` for `[([.dense 1 1 1 1], M)]` -/

/-- Unconditional `IncProdRate` for the square dense shape `([.dense 1 1 1 1], M)`,
with `incMixPrice [.dense 1 1 1 1] = matrixCurve 1 1 1 = 9 / 4`. -/
theorem srRootHistIncRate_done (M : ℕ) : IncProdRate [([IncFactor.dense 1 1 1 1], M)] := by
  refine modIncProd_rate_of_parts (ipPlan_exists_done zhou_realization_done)
    ipNative_exists_done ipTime_rate_done [([IncFactor.dense 1 1 1 1], M)] ?_
  intro s hs f hf
  simp only [List.mem_singleton] at hs; subst hs
  simp only [List.mem_singleton] at hf; subst hf
  exact ⟨by norm_num, by norm_num, by norm_num⟩

lemma srRootHist_incMixPrice_eq :
    incMixPrice [IncFactor.dense 1 1 1 1] = (9 / 4 : ℝ) := by
  have h1 := (srRectangular_eq_matrixCurve 1 1 1).2
  have h94 : srRectangular 1 1 1 = 9 / 4 := by decide +kernel
  rw [h94] at h1; simpa using h1

/-! ## 2. Exact Pure-Math `IncProdInst` for `srDemHist` -/

/-- Exact `IncProdInst` (`L = 2^w`, `Φ = [1]`, `Bd = 1`) for the root cyclic demand histogram:
- `X[(i * nAC + v) * Q + e]` counts `d ∈ inst.E v i` with `(-d).val = e`,
- `Y[(j * nAB + i) * Q + e]` is `1` iff `eyMask i j = true ∧ (inst.T i j).val = e`. -/
def srRootHistInst {n w : ℕ} (M t : ℕ) (inst : SrListInst n n n w)
    (eyMask : Fin n → Fin n → Bool) (Bd PHI X_OUT Y_OUT Z_OUT : ℕ) : IncProdInst :=
  let d := incMixDims [IncFactor.dense 1 1 1 1] M
  let nBC := d.BC ^ t; let nAB := d.AB ^ t; let nAC := d.AC ^ t
  let Q := 2 ^ w
  { d := d, us := incMixUs [IncFactor.dense 1 1 1 1] M, t := t, L := Q, Bd := Bd
    f := PHI, a := X_OUT, b := Y_OUT, c := Z_OUT, Φ := [1]
    X := (List.range (nAB * nAC * Q)).map fun idx =>
      let e := idx % Q; let r := idx / Q
      let v := r % nAC; let i := r / nAC
      if h : v < n ∧ i < n then
        (((inst.E ⟨v, h.1⟩ ⟨i, h.2⟩).filter fun d => (-d).val = e).card : ℤ)
      else 0
    Y := (List.range (nBC * nAB * Q)).map fun idx =>
      let e := idx % Q; let r := idx / Q
      let i := r % nAB; let j := r / nAB
      if h : i < n ∧ j < n then
        if eyMask ⟨i, h.1⟩ ⟨j, h.2⟩ = true ∧ (inst.T ⟨i, h.1⟩ ⟨j, h.2⟩).val = e then 1 else 0
      else 0 }


/-- **Exact Cyclic Demand-Histogram Equivalence (`srRootHistInst_eq_demHist`)**:
folding the degree-`δ` and degree-`(δ + Q)` coefficients of `incProdList (srRootHistInst ...)`
at `(j, v)` equals `(srDemHist inst eyMask w v j δ : ℤ)`! -/
theorem srRootHistInst_eq_demHist {n w : ℕ} (M t : ℕ) (inst : SrListInst n n n w)
    (eyMask : Fin n → Fin n → Bool) (Bd PHI X_OUT Y_OUT Z_OUT : ℕ)
    (hn : n ≤ (incMixDims [IncFactor.dense 1 1 1 1] M).BC ^ t)
    (v j : Fin n) (δ : ZMod (2 ^ w)) :
    let x := srRootHistInst M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
    let Q := 2 ^ w
    let base := (j.val * x.nAC + v.val) * (2 * Q - 1)
    base + δ.val < x.lenZ ∧
    (incProdList x).getD (base + δ.val) 0 +
      (if δ.val + Q < 2 * Q - 1 then (incProdList x).getD (base + δ.val + Q) 0 else 0) =
      (srDemHist inst eyMask w v j δ : ℤ) := by
  dsimp only
  set x := srRootHistInst M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
  let Q := 2 ^ w
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hU1 : x.d.ACU = 1 ∧ x.d.ABU = 1 ∧ x.d.CU = 1 := by
    simp [x, srRootHistInst, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
  have hnU1 : x.nACU = 1 ∧ x.nABU = 1 ∧ x.nCU = 1 := by
    simp [IncProdInst.nACU, IncProdInst.nABU, IncProdInst.nCU, hU1.1, hU1.2.1, hU1.2.2]
  have hd_eq : x.d.AB = x.d.BC ∧ x.d.AC = x.d.BC := by
    simp [x, srRootHistInst, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
  have hn_eq : x.nAB = x.nBC ∧ x.nAC = x.nBC := by
    simp [IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nBC, hd_eq.1, hd_eq.2]
  have hv_lt : v.val < x.nAC := by rw [hn_eq.2]; exact lt_of_lt_of_le v.isLt hn
  have hj_lt : j.val < x.nBC := lt_of_lt_of_le j.isLt hn
  have hlenZ : x.lenZ = x.nBC * x.nAC * (2 * Q - 1) := by
    simp [IncProdInst.lenZ, hnU1.1, hnU1.2.2, show x.L = Q from rfl]
  have h2Q_pos : 0 < 2 * Q - 1 := by omega
  have hδ_lt : δ.val < Q := ZMod.val_lt δ
  have hjv_lt : j.val * x.nAC + v.val < x.nBC * x.nAC := by
    have := Nat.mul_le_mul_right x.nAC hj_lt; rw [Nat.succ_mul] at this; omega
  have hidx_lt : ∀ k < 2 * Q - 1, (j.val * x.nAC + v.val) * (2 * Q - 1) + k < x.lenZ := fun k hk => by
    rw [hlenZ]
    have := Nat.mul_le_mul_right (2 * Q - 1) hjv_lt; rw [Nat.succ_mul] at this; omega
  refine ⟨by simpa [Q] using hidx_lt δ.val (by omega), ?_⟩
  have hcoeff : ∀ k (hk : k < 2 * Q - 1),
      (incProdList x).getD ((j.val * x.nAC + v.val) * (2 * Q - 1) + k) 0 =
        ∑ i : Fin n,
          if eyMask i j = true then
            (((inst.E v i).filter fun d => (-d).val + (inst.T i j).val = k).card : ℤ)
          else 0 := by
    intro k hk
    have hlt := hidx_lt k hk
    have hmodL : ((j.val * x.nAC + v.val) * (2 * Q - 1) + k) % (2 * Q - 1) = k := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
    have hdivL : ((j.val * x.nAC + v.val) * (2 * Q - 1) + k) / (2 * Q - 1) = j.val * x.nAC + v.val := by
      rw [mul_comm, Nat.mul_add_div h2Q_pos, Nat.div_eq_of_lt hk, add_zero]
    have hmodAC : (j.val * x.nAC + v.val) % x.nAC = v.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv_lt]
    have hdivAC : (j.val * x.nAC + v.val) / x.nAC = j.val := by
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAC), Nat.div_eq_of_lt hv_lt, add_zero]
    have hget : (incProdList x).getD ((j.val * x.nAC + v.val) * (2 * Q - 1) + k) 0 =
        incProdCoeff x j.val v.val 0 0 k := by
      simp only [incProdList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
        Option.map_some, Option.getD_some, show x.L = Q from rfl, hmodL, hdivL,
        hnU1.1, hnU1.2.2, Nat.mod_one, Nat.div_one, hmodAC, hdivAC]
    rw [hget]; unfold incProdCoeff
    have hphi : incPhi x 0 0 0 = 1 := by
      unfold incPhi; refine Finset.prod_eq_one fun _ _ => ?_; simp [x, srRootHistInst, incDigit]
    simp only [hnU1.1, hnU1.2.1, show x.L = Q from rfl, Finset.range_one, Finset.sum_singleton,
      mul_one, add_zero, hphi, one_mul]
    -- Restrict ab ∈ range x.nAB to i : Fin n
    have hX_get : ∀ ab < x.nAB, ∀ e < Q,
        x.X.getD ((ab * x.nAC + v.val) * Q + e) 0 =
          if h : ab < n then (((inst.E v ⟨ab, h⟩).filter fun d => (-d).val = e).card : ℤ) else 0 := by
      intro ab hab e he
      have hidx : (ab * x.nAC + v.val) * Q + e < x.nAB * x.nAC * Q := by
        have h1 : ab * x.nAC + v.val < x.nAB * x.nAC := by
          have := Nat.mul_le_mul_right x.nAC hab; rw [Nat.succ_mul] at this; omega
        have := Nat.mul_le_mul_right Q h1; rw [Nat.succ_mul] at this; omega
      have h1 : ((ab * x.nAC + v.val) * Q + e) % Q = e := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
      have h2 : ((ab * x.nAC + v.val) * Q + e) / Q = ab * x.nAC + v.val := by
        rw [mul_comm, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt he, add_zero]
      have h3 : (ab * x.nAC + v.val) % x.nAC = v.val := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv_lt]
      have h4 : (ab * x.nAC + v.val) / x.nAC = ab := by
        rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAC), Nat.div_eq_of_lt hv_lt, add_zero]
      have hidx' : (ab * (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t + v.val) * 2 ^ w + e <
          (incMixDims [IncFactor.dense 1 1 1 1] M).AB ^ t * (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t * 2 ^ w := hidx
      simp only [x, srRootHistInst, IncProdInst.nAC, Q, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hidx', Option.map_some, Option.getD_some]
      have h1' : ((ab * (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t + v.val) * 2 ^ w + e) % 2 ^ w = e := h1
      have h2' : ((ab * (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t + v.val) * 2 ^ w + e) / 2 ^ w =
          ab * (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t + v.val := h2
      have h3' : (ab * (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t + v.val) %
          (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t = v.val := h3
      have h4' : (ab * (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t + v.val) /
          (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t = ab := h4
      simp only [h1', h2', h3', h4']
      by_cases habn : ab < n
      · simp [v.isLt, habn]
      · simp [habn]
    have hY_get : ∀ ab < x.nAB, ∀ e < Q,
        x.Y.getD ((j.val * x.nAB + ab) * Q + e) 0 =
          if h : ab < n then
            if eyMask ⟨ab, h⟩ j = true ∧ (inst.T ⟨ab, h⟩ j).val = e then 1 else 0
          else 0 := by
      intro ab hab e he
      have hidx : (j.val * x.nAB + ab) * Q + e < x.nBC * x.nAB * Q := by
        have h1 : j.val * x.nAB + ab < x.nBC * x.nAB := by
          have := Nat.mul_le_mul_right x.nAB hj_lt; rw [Nat.succ_mul] at this; omega
        have := Nat.mul_le_mul_right Q h1; rw [Nat.succ_mul] at this; omega
      have h1 : ((j.val * x.nAB + ab) * Q + e) % Q = e := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
      have h2 : ((j.val * x.nAB + ab) * Q + e) / Q = j.val * x.nAB + ab := by
        rw [mul_comm, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt he, add_zero]
      have h3 : (j.val * x.nAB + ab) % x.nAB = ab := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hab]
      have h4 : (j.val * x.nAB + ab) / x.nAB = j.val := by
        rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAB), Nat.div_eq_of_lt hab, add_zero]
      have hidx' : (j.val * (incMixDims [IncFactor.dense 1 1 1 1] M).AB ^ t + ab) * 2 ^ w + e <
          (incMixDims [IncFactor.dense 1 1 1 1] M).BC ^ t * (incMixDims [IncFactor.dense 1 1 1 1] M).AB ^ t * 2 ^ w := hidx
      simp only [x, srRootHistInst, IncProdInst.nAB, Q, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hidx', Option.map_some, Option.getD_some]
      have h1' : ((j.val * (incMixDims [IncFactor.dense 1 1 1 1] M).AB ^ t + ab) * 2 ^ w + e) % 2 ^ w = e := h1
      have h2' : ((j.val * (incMixDims [IncFactor.dense 1 1 1 1] M).AB ^ t + ab) * 2 ^ w + e) / 2 ^ w =
          j.val * (incMixDims [IncFactor.dense 1 1 1 1] M).AB ^ t + ab := h2
      have h3' : (j.val * (incMixDims [IncFactor.dense 1 1 1 1] M).AB ^ t + ab) %
          (incMixDims [IncFactor.dense 1 1 1 1] M).AB ^ t = ab := h3
      have h4' : (j.val * (incMixDims [IncFactor.dense 1 1 1 1] M).AB ^ t + ab) /
          (incMixDims [IncFactor.dense 1 1 1 1] M).AB ^ t = j.val := h4
      simp only [h1', h2', h3', h4']
      by_cases habn : ab < n
      · simp [j.isLt, habn]
      · simp [habn]
    have hsplit_ab : ∑ ab ∈ Finset.range x.nAB,
        ∑ p ∈ Finset.range Q,
          (if p ≤ k ∧ k - p < Q then
            x.X.getD ((ab * x.nAC + v.val) * Q + p) 0 * x.Y.getD ((j.val * x.nAB + ab) * Q + (k - p)) 0
          else 0) =
        ∑ i : Fin n,
          if eyMask i j = true then
            (((inst.E v i).filter fun d => (-d).val + (inst.T i j).val = k).card : ℤ)
          else 0 := by
      have hn_le_AB : n ≤ x.nAB := by rw [hn_eq.1]; exact hn
      rw [← Finset.sum_subset (Finset.range_mono hn_le_AB)]
      · rw [Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiAB : i.val < x.nAB := lt_of_lt_of_le i.isLt hn_le_AB
        by_cases hmask : eyMask i j = true
        · simp only [hmask]
          have hTlt : (inst.T i j).val < Q := ZMod.val_lt _
          by_cases hleT : (inst.T i j).val ≤ k
          · by_cases hsub : k - (inst.T i j).val < Q
            · rw [Finset.sum_eq_single (k - (inst.T i j).val)]
              · have hp_le : k - (inst.T i j).val ≤ k := Nat.sub_le _ _
                have hkp_eq : k - (k - (inst.T i j).val) = (inst.T i j).val := Nat.sub_sub_self hleT
                simp only [hp_le, hkp_eq, hTlt, and_self, ↓reduceIte]
                rw [hX_get i.val hiAB _ hsub, hY_get i.val hiAB _ hTlt]
                simp only [i.isLt, ↓reduceDIte, hmask, and_self, ↓reduceIte, mul_one]
                congr 2; ext d; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩)
              · intro p hp hne
                have hpQ : p < Q := Finset.mem_range.mp hp
                split_ifs with hcond
                · rw [hY_get i.val hiAB (k - p) hcond.2]
                  simp only [i.isLt, ↓reduceDIte, hmask, true_and]
                  have : (inst.T i j).val ≠ k - p := by omega
                  simp [this]
                · rfl
              · intro hnot; exact absurd (Finset.mem_range.mpr hsub) hnot
            · have hemp : ((inst.E v i).filter fun d => (-d).val + (inst.T i j).val = k) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro d hd; have h1 := (Finset.mem_filter.mp hd).2; have h2 : (-d).val < Q := ZMod.val_lt _; omega
              rw [hemp, Finset.card_empty, Nat.cast_zero]
              refine Finset.sum_eq_zero fun p hp => ?_
              have hpQ : p < Q := Finset.mem_range.mp hp
              split_ifs with hcond
              · rw [hY_get i.val hiAB (k - p) hcond.2]
                simp only [i.isLt, ↓reduceDIte, hmask, true_and]
                have : (inst.T i j).val ≠ k - p := by omega
                simp [this]
              · rfl
          · have hemp : ((inst.E v i).filter fun d => (-d).val + (inst.T i j).val = k) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro d hd; have h1 := (Finset.mem_filter.mp hd).2; omega
            rw [hemp, Finset.card_empty, Nat.cast_zero]
            refine Finset.sum_eq_zero fun p hp => ?_
            split_ifs with hcond
            · rw [hY_get i.val hiAB (k - p) hcond.2]
              simp only [i.isLt, ↓reduceDIte, hmask, true_and]
              have : (inst.T i j).val ≠ k - p := by omega
              simp [this]
            · rfl
        · simp only [hmask]
          refine Finset.sum_eq_zero fun p hp => ?_
          split_ifs with hcond
          · rw [hY_get i.val hiAB (k - p) hcond.2]
            simp [i.isLt, hmask]
          · rfl
      · intro ab hab hnot
        have habAB : ab < x.nAB := Finset.mem_range.mp hab
        have hge : ¬ (ab < n) := by simpa [Finset.mem_range] using hnot
        refine Finset.sum_eq_zero fun p hp => ?_
        split_ifs with hcond
        · rw [hX_get ab habAB p (Finset.mem_range.mp hp)]
          simp [hge]
        · rfl
    exact hsplit_ab
  rw [hcoeff δ.val (by omega)]
  have hQ_cast : (srDemHist inst eyMask w v j δ : ℤ) =
      ∑ i : Fin n,
        if eyMask i j = true then
          (((inst.E v i).filter fun d => ((inst.T i j - d).val : ZMod (2 ^ w)) = δ).card : ℤ)
        else 0 := by
    unfold srDemHist; push_cast
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [hQ_cast]
  by_cases hadd : δ.val + 2 ^ w < 2 * 2 ^ w - 1
  · simp only [hadd, ↓reduceIte]
    have hadd' : (j.val * x.nAC + v.val) * (2 * Q - 1) + δ.val + Q =
        (j.val * x.nAC + v.val) * (2 * Q - 1) + (δ.val + Q) := by ring
    rw [hadd', hcoeff (δ.val + Q) hadd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hmask : eyMask i j = true
    · simp only [hmask, ↓reduceIte]
      norm_cast
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext d
        simp only [Finset.mem_union, Finset.mem_filter, ZMod.natCast_zmod_val]
        constructor
        · rintro (⟨hdE, h1⟩ | ⟨hdE, h2⟩)
          · refine ⟨hdE, ?_⟩
            have hsum : ((-d + inst.T i j).val : ℕ) = δ.val := by
              rw [ZMod.val_add, h1, Nat.mod_eq_of_lt hδ_lt]
            rw [sub_eq_neg_add]; exact ZMod.val_injective Q hsum
          · refine ⟨hdE, ?_⟩
            have hsum : ((-d + inst.T i j).val : ℕ) = δ.val := by
              rw [ZMod.val_add, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hδ_lt]
            rw [sub_eq_neg_add]; exact ZMod.val_injective Q hsum
        · rintro ⟨hdE, heq⟩
          have hval : (-d + inst.T i j).val = δ.val := by
            rw [← sub_eq_neg_add]; exact congrArg ZMod.val heq
          rw [ZMod.val_add] at hval
          have h1 : (-d).val < Q := ZMod.val_lt _
          have h2 : (inst.T i j).val < Q := ZMod.val_lt _
          by_cases hlt : (-d).val + (inst.T i j).val < Q
          · left; refine ⟨hdE, ?_⟩; rwa [Nat.mod_eq_of_lt hlt] at hval
          · right; refine ⟨hdE, ?_⟩
            have hsub : ((-d).val + (inst.T i j).val) % Q = (-d).val + (inst.T i j).val - Q := by
              have : (-d).val + (inst.T i j).val = ((-d).val + (inst.T i j).val - Q) + Q := by omega
              conv_lhs => rw [this]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hval; omega
      · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    · simp [hmask]
  · simp only [hadd, ↓reduceIte, add_zero]
    -- Here δ.val = Q - 1, so (-d).val + (inst.T i j).val < 2*Q - 1 < δ.val + Q always!
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hmask : eyMask i j = true
    · simp only [hmask, ↓reduceIte]
      congr 2; ext d
      simp only [Finset.mem_filter, ZMod.natCast_zmod_val]
      have h1 : (-d).val < Q := ZMod.val_lt _
      have h2 : (inst.T i j).val < Q := ZMod.val_lt _
      constructor
      · rintro ⟨hdE, hsum⟩
        refine ⟨hdE, ?_⟩
        rw [sub_eq_neg_add]
        apply ZMod.val_injective Q
        rw [ZMod.val_add, hsum, Nat.mod_eq_of_lt hδ_lt]
      · rintro ⟨hdE, heq⟩
        refine ⟨hdE, ?_⟩
        have hval : (-d + inst.T i j).val = δ.val := by
          rw [← sub_eq_neg_add]; exact congrArg ZMod.val heq
        rw [ZMod.val_add] at hval
        by_cases hlt : (-d).val + (inst.T i j).val < Q
        · rwa [Nat.mod_eq_of_lt hlt] at hval
        · have hsub : ((-d).val + (inst.T i j).val) % Q = (-d).val + (inst.T i j).val - Q := by
            have : (-d).val + (inst.T i j).val = ((-d).val + (inst.T i j).val - Q) + Q := by omega
            conv_lhs => rw [this]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hval; omega
    · simp [hmask]

/-! ## 3. Asymptotic Rate Bound for `srRootHistInst` -/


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
# Shared-Rows Root Demand-Histogram Light-RAM Packer, Call & Extractor (`ModSrRootPrimaryHistRam`)

1. `srPackRootHistXBody`, `srPackRootHistX_ends`:
   Packs `X_OUT` (`nPow * nPow * Q` words) from `SrListCsr (E_OFF, E_I, E_D)` in
   `O(nPow^2 * Q + totalE)` Light-RAM steps.
2. `srPackRootHistYBody`, `srPackRootHistY_ends`:
   Packs `Y_OUT` (`nPow * nPow * Q` words) from `eyMask`-masked `T_TAB` (`-1` when masked out)
   in `O(nPow^2 * Q + n^2)` Light-RAM steps.
3. `srExtractRootHistBody`, `srExtractRootHist_ends`:
   Folds `Z_OUT` (`nPow * nPow * (2 * Q - 1)` words) into `H_FULL[(v * n + j) * Q + δ] =
   srDemHist inst eyMask w v j δ` in `O(n^2 * Q)` Light-RAM steps.
4. `srRootDemHistBody`, `srRootDemHist_ends`:
   Composes `PHI := [1]` → `srPackRootHistXBody` → `srPackRootHistYBody` → `iHistIP` →
   `srExtractRootHistBody` in `O(nPow^2 * Q + totalE + T_hist)` steps.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Light-RAM Zero-Fill Helper (`srZeroArrStmt`) -/

/-- Zero-fills `M[base .. base + len - 1]` using scratch counter `rIdx` (`rIdx ≠ rBase, rLen`). -/
def srZeroArrStmt (rBase rLen rIdx : ℕ) : Stmt :=
  .set rIdx (k 0) ;;
  .while (v rIdx <' v rLen)
    (.store (v rBase +' v rIdx) (k 0) ;;
     .set rIdx (v rIdx +' k 1))

lemma srZeroArr_ends {lim : Limits} {Prog : Program} {dp rBase rLen rIdx base len : ℕ}
    {loc μ : ℕ → ℤ}
    (hr1 : rIdx ≠ rBase) (hr2 : rIdx ≠ rLen)
    (hBase : loc rBase = (base : ℤ)) (hLen : loc rLen = (len : ℤ))
    (hsp : base + len ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim Prog dp (srZeroArrStmt rBase rLen rIdx) ⟨loc, μ⟩ (24 * len + 12) fun σ =>
      (∀ r, r ≠ rIdx → σ.loc r = loc r) ∧
      (∀ k < len, σ.mem (base + k) = 0) ∧
      (∀ a, a < base ∨ base + len ≤ a → σ.mem a = μ a) := by
  unfold srZeroArrStmt
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ len ∧ (∀ r, r ≠ rIdx → σ.loc r = loc r) ∧ σ.loc rIdx = (i : ℤ) ∧
    (∀ k < i, σ.mem (base + k) = 0) ∧
    (∀ a, a < base ∨ base + i ≤ a → σ.mem a = μ a)
  refine (Ends.while (Q := I len) I len (fun _ => 20) ?_ ?_ ?_).mono (by
    have hcc : (v rIdx <' v rLen).cost = 3 := rfl
    simp only [hcc, Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega)
    (fun _ ⟨_, hloc, _, hz, hpr⟩ => ⟨hloc, hz, hpr⟩)
  · exact ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne hr], by simp,
      fun _ h => by omega, fun _ _ => rfl⟩
  · intro i ⟨loci, μi⟩ hi ⟨_, hloc, hri, hz, hpr⟩; dsimp only at hloc hri hz hpr
    have hB : loci rBase = (base : ℤ) := (hloc rBase hr1.symm).trans hBase
    have hL : loci rLen = (len : ℤ) := (hloc rLen hr2.symm).trans hLen
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hri, hL]; omega, ?_⟩
    refine sr_storeThen (base + i) 0 ?_
      ⟨sr_gv_addN (sr_gv_var hB) (sr_gv_var hri) (by omega), sr_gv_const (c := 0) (by omega), by omega⟩
      (by light_time)
    refine sr_set ((i + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var hri) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
    refine ⟨hi, fun r hr => by simp [Function.update_of_ne hr, hloc r hr], by simp,
      fun k hk => by
        dsimp only; rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · rw [Function.update_of_ne (by omega)]; exact hz k hlt
        · exact Function.update_self _ _ _,
      fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpr a (by omega)⟩
  · intro ⟨locf, μf⟩ hI; have ⟨_, hloc, hri, _, _⟩ := hI; dsimp only at hloc hri
    have hL : locf rLen = (len : ℤ) := (hloc rLen hr2.symm).trans hLen
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hri, hL]; omega, hI⟩

/-! ## 2. Light-RAM `X_OUT` Packer (`srPackRootHistXBody`) -/

/-- Packs `X_OUT` (`nPow * nPow * Q` words) for `srRootHistInst` from `SrListCsr`:
Args (`0..6`): `0: n`, `1: nPow`, `2: Q`, `3: E_OFF`, `4: E_I`, `5: E_D`, `6: X_OUT`.
For each `v < n` and `p ∈ [E_OFF[v], E_OFF[v+1])`, reads `i = E_I[p]`, `d = E_D[p]`,
sets `negD = if d = 0 then 0 else Q - d`, and increments `X_OUT[(i * nPow + v) * Q + negD]`. -/
def srPackRootHistXBody : Stmt :=
  .set 7 (v 1 *' v 1 *' v 2) ;;
  srZeroArrStmt 6 7 8 ;;
  .set 8 (k 0) ;;
  .while (v 8 <' v 0)
    (.set 9 (M (v 3 +' v 8)) ;;
     .set 10 (M (v 3 +' v 8 +' k 1)) ;;
     .while (v 9 <' v 10)
       (.set 11 (M (v 4 +' v 9)) ;;
        .set 12 (M (v 5 +' v 9)) ;;
        .ite (v 12 =' k 0) (.set 13 (k 0)) (.set 13 (v 2 -' v 12)) ;;
        .set 14 ((v 11 *' v 1 +' v 8) *' v 2 +' v 13) ;;
        .store (v 6 +' v 14) (M (v 6 +' v 14) +' k 1) ;;
        .set 9 (v 9 +' k 1)) ;;
     .set 8 (v 8 +' k 1)) ;;
  .set 0 (v 7)

def srPackRootHistXSteps (n nPow Q totalE : ℕ) : ℕ :=
  24 * (nPow * nPow * Q) + 45 * n + 85 * totalE + 80

private lemma srZModNegVal {w : ℕ} (d : ZMod (2 ^ w)) :
    (-d).val = if d.val = 0 then 0 else 2 ^ w - d.val := by
  have hd_lt : d.val < 2 ^ w := ZMod.val_lt d
  by_cases h0 : d.val = 0
  · have hd0 : d = 0 := (ZMod.val_eq_zero d).mp h0
    simp [hd0, h0]
  · rw [if_neg h0]
    have hneg_add : d + (-d) = 0 := add_neg_cancel d
    have hv_lt : (-d).val < 2 ^ w := ZMod.val_lt (-d)
    have hval := congrArg ZMod.val hneg_add
    rw [ZMod.val_add, ZMod.val_zero] at hval
    have hne0 : (-d).val ≠ 0 := by
      intro hz; have : -d = 0 := (ZMod.val_eq_zero (-d)).mp hz
      have : d = 0 := by simpa using congrArg Neg.neg this
      exact h0 (by simp [this])
    have hsum_lt : d.val + (-d).val < 2 * 2 ^ w := by omega
    have hdiv := Nat.dvd_of_mod_eq_zero hval
    rcases hdiv with ⟨c, hc⟩
    have hc1 : c = 1 := by
      rcases c with _ | _ | c
      · rw [mul_zero] at hc; omega
      · rfl
      · have : 2 * 2 ^ w ≤ 2 ^ w * (c + 1 + 1) := by nlinarith
        omega
    rw [hc1, mul_one] at hc; omega

set_option maxHeartbeats 1200000 in
/-- **Exact Light-RAM Specification of `srPackRootHistXBody`**:
writes `Seg σ.mem X_OUT (srRootHistInst M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT).X` in
`srPackRootHistXSteps n nPow Q (csr.eOff n)` steps, preserving all memory outside
`[X_OUT, X_OUT + nPow * nPow * Q)`. -/
theorem srPackRootHistX_ends {lim : Limits} {Prog : Program}
    {dp n M t w Bd PHI X_OUT Y_OUT Z_OUT : ℕ}
    {inst : SrListInst n n n w} {eyMask : Fin n → Fin n → Bool} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ)
    (hM_eq : (incMixDims [IncFactor.dense 1 1 1 1] M).BC ^ t = 2 ^ (M * t))
    (hn : n ≤ 2 ^ (M * t))
    (hsp_in : csr.E_OFF + n + 1 ≤ lim.space ∧ csr.E_I + csr.eOff n ≤ lim.space ∧
              csr.E_D + csr.eOff n ≤ lim.space)
    (hsp_out : X_OUT + 2 ^ (M * t) * 2 ^ (M * t) * 2 ^ w ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hdisj : ∀ a, X_OUT ≤ a → a < X_OUT + 2 ^ (M * t) * 2 ^ (M * t) * 2 ^ w →
      (a < csr.E_OFF ∨ csr.E_OFF + n + 1 ≤ a) ∧
      (a < csr.E_I ∨ csr.E_I + csr.eOff n ≤ a) ∧
      (a < csr.E_D ∨ csr.E_D + csr.eOff n ≤ a)) :
    let nPow : ℕ := 2 ^ (M * t)
    let Q : ℕ := 2 ^ w
    let x := srRootHistInst M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
    Ends lim Prog dp srPackRootHistXBody
      ⟨frame [(n : ℤ), (nPow : ℤ), (Q : ℤ), csr.E_OFF, csr.E_I, csr.E_D, X_OUT], μ⟩
      (srPackRootHistXSteps n nPow Q (csr.eOff n)) fun σ =>
        σ.loc 0 = ((nPow * nPow * Q : ℕ) : ℤ) ∧
        Seg σ.mem X_OUT x.X ∧
        (∀ a, a < X_OUT ∨ X_OUT + nPow * nPow * Q ≤ a → σ.mem a = μ a) := by
  dsimp only
  set nPow := 2 ^ (M * t)
  set Q := 2 ^ w
  set x := srRootHistInst M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hnPow_pos : 0 < nPow := Nat.two_pow_pos (M * t)
  have hlenX_eq : nPow * nPow * Q = x.X.length := by
    simp only [x, srRootHistInst, List.length_map, List.length_range]
    have hAB : (incMixDims [IncFactor.dense 1 1 1 1] M).AB ^ t = nPow := by
      rw [← hM_eq]; simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
    have hAC : (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t = nPow := by
      rw [← hM_eq]; simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
    rw [hAB, hAC]
  have hlen_le_sp : nPow * nPow * Q ≤ lim.space := by omega
  have hnn_le_sp : nPow * nPow ≤ lim.space :=
    le_trans (Nat.le_mul_of_pos_right _ hQ_pos) hlen_le_sp
  let initL : List ℤ := [(n : ℤ), nPow, Q, csr.E_OFF, csr.E_I, csr.E_D, X_OUT]
  unfold srPackRootHistXBody srPackRootHistXSteps
  -- 1. Set v 7 := nPow * nPow * Q
  refine sr_setThen ((nPow * nPow * Q : ℕ) : ℤ) ?_
    (sr_gv_mulN (sr_gv_mulN (sr_gv_var (by simp [initL, frame])) (sr_gv_var (by simp [initL, frame])) (by omega))
      (sr_gv_var (by simp [initL, frame])) (by omega)) (by light_time)
  set loc1 := Function.update (frame initL) 7 ((nPow * nPow * Q : ℕ) : ℤ)
  -- 2. Zero-fill X_OUT[0 .. nPow * nPow * Q)
  refine sr_next (24 * (nPow * nPow * Q) + 12)
    (srZeroArr_ends (rBase := 6) (rLen := 7) (rIdx := 8) (base := X_OUT) (len := nPow * nPow * Q)
      (by omega) (by omega) (by simp [loc1, initL, frame]) (by simp [loc1]) hsp_out hsw hw1)
    (by simp only [Expr.cost]; omega) ?_
  rintro ⟨loc2, μ2⟩ ⟨hloc2, hzero2, hpres2⟩; dsimp only at hloc2 hzero2 hpres2
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  -- 3. Outer loop over v = 0 .. n - 1
  -- Exact partial count at `(ab, v', e)` after processing rows `0 .. v - 1`
  let valAt (vLim : ℕ) (k : ℕ) : ℤ :=
    let e := k % Q; let r := k / Q
    let v' := r % nPow; let ab := r / nPow
    if h : v' < vLim ∧ v' < n ∧ ab < n then
      (((inst.E ⟨v', h.2.1⟩ ⟨ab, h.2.2⟩).filter fun d => (-d).val = e).card : ℤ)
    else 0
  let Iout (vIdx : ℕ) (σ : State) : Prop :=
    vIdx ≤ n ∧
    (∀ r < 8, σ.loc r = loc1 r) ∧
    σ.loc 8 = (vIdx : ℤ) ∧
    (∀ k < nPow * nPow * Q, σ.mem (X_OUT + k) = valAt vIdx k) ∧
    (∀ a, a < X_OUT ∨ X_OUT + nPow * nPow * Q ≤ a → σ.mem a = μ a)
  have hsum_step : ∑ vIdx ∈ Finset.range n, (85 * (csr.eOff (vIdx + 1) - csr.eOff vIdx) + 40) =
      85 * csr.eOff n + 40 * n := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
    have htele2 : ∀ m ≤ n, ∑ vIdx ∈ Finset.range m, (csr.eOff (vIdx + 1) - csr.eOff vIdx) = csr.eOff m := by
      intro m
      induction m with
      | zero => intro _; simp [csr.heOff_zero]
      | succ m ih =>
        intro hm; rw [Finset.sum_range_succ, ih (by omega)]
        have hmono := csr.heOff_mono m (by omega); omega
    rw [htele2 n le_rfl]; ring
  refine sr_next (85 * csr.eOff n + 45 * n + 10)
    ((Ends.while (Q := Iout n) Iout n (fun vIdx => 85 * (csr.eOff (vIdx + 1) - csr.eOff vIdx) + 40)
      ?_ ?_ ?_).mono (by
        have hcc : (v 8 <' v 0).cost = 3 := rfl
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, hsum_step]
        simp only [hcc]; omega) (fun _ h => h))
    (by simp only [Expr.cost]; omega) ?_
  · refine ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 8), hloc2 r (by omega)],
      by simp, fun k hk => by simp [hzero2 k hk, valAt], hpres2⟩
  · -- Outer loop body for `vIdx < n`
    intro vIdx ⟨locv, μv⟩ hvIdx ⟨_, hlocv, h8v, hmemv, hpresv⟩
    dsimp only at hlocv h8v hmemv hpresv
    have h0v : locv 0 = (n : ℤ) := by simpa [loc1, initL, frame] using hlocv 0 (by omega)
    have h1v : locv 1 = (nPow : ℤ) := by simpa [loc1, initL, frame] using hlocv 1 (by omega)
    have h2v : locv 2 = (Q : ℤ) := by simpa [loc1, initL, frame] using hlocv 2 (by omega)
    have h3v : locv 3 = (csr.E_OFF : ℤ) := by simpa [loc1, initL, frame] using hlocv 3 (by omega)
    have h4v : locv 4 = (csr.E_I : ℤ) := by simpa [loc1, initL, frame] using hlocv 4 (by omega)
    have h5v : locv 5 = (csr.E_D : ℤ) := by simpa [loc1, initL, frame] using hlocv 5 (by omega)
    have h6v : locv 6 = (X_OUT : ℤ) := by simpa [loc1, initL, frame] using hlocv 6 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h8v, h0v]; omega, ?_⟩
    have hm_lo : μv (csr.E_OFF + vIdx) = (csr.eOff vIdx : ℤ) := by
      have hpr := hpresv (csr.E_OFF + vIdx) (by
        by_contra h; push Not at h; exact (hdisj _ h.1 h.2).1.elim (by omega) (by omega))
      exact hpr.trans (csr.heOff_mem vIdx (by omega))
    have hm_hi : μv (csr.E_OFF + vIdx + 1) = (csr.eOff (vIdx + 1) : ℤ) := by
      have hpr := hpresv (csr.E_OFF + vIdx + 1) (by
        by_contra h; push Not at h; exact (hdisj _ h.1 h.2).1.elim (by omega) (by omega))
      rw [show csr.E_OFF + vIdx + 1 = csr.E_OFF + (vIdx + 1) by omega] at hpr ⊢
      exact hpr.trans (csr.heOff_mem (vIdx + 1) (by omega))
    refine sr_setThen (csr.eOff vIdx : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_var h3v) (sr_gv_var h8v) (by omega)) (by omega) hm_lo) (by light_time)
    set l1 := Function.update locv 9 (csr.eOff vIdx : ℤ)
    refine sr_setThen (csr.eOff (vIdx + 1) : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp [l1, h3v])) (sr_gv_var (by simp [l1, h8v])) (by omega))
        (sr_gv_const (c := 1) hw1) (by omega)) (by omega) hm_hi) (by light_time)
    set l2 := Function.update l1 10 (csr.eOff (vIdx + 1) : ℤ)
    -- Inner loop over `u = 0 .. (eOff (vIdx+1) - eOff vIdx) - 1`, `p = eOff vIdx + u`
    let pLo := csr.eOff vIdx
    let pHi := csr.eOff (vIdx + 1)
    have hlo_le_hi : pLo ≤ pHi := csr.heOff_mono vIdx hvIdx
    have hhi_le_tot : pHi ≤ csr.eOff n := csr.eOff_mono_le (by omega) le_rfl
    let cntIn (u : ℕ) (i dNeg : ℕ) : ℕ :=
      ((Finset.range u).filter fun t' =>
        ∃ ht : pLo + t' < pHi,
          μ (csr.E_I + (pLo + t')) = (i : ℤ) ∧
          (if μ (csr.E_D + (pLo + t')) = 0 then 0 else Q - (μ (csr.E_D + (pLo + t'))).toNat) = dNeg).card
    let Iin (u : ℕ) (σ : State) : Prop :=
      u ≤ pHi - pLo ∧
      (∀ r < 9, σ.loc r = l2 r) ∧
      σ.loc 9 = ((pLo + u : ℕ) : ℤ) ∧ σ.loc 10 = (pHi : ℤ) ∧
      (∀ k < nPow * nPow * Q,
        let e := k % Q; let r := k / Q; let v' := r % nPow; let ab := r / nPow
        σ.mem (X_OUT + k) = valAt vIdx k + if v' = vIdx then (cntIn u ab e : ℤ) else 0) ∧
      (∀ a, a < X_OUT ∨ X_OUT + nPow * nPow * Q ≤ a → σ.mem a = μ a)
    refine sr_next (85 * (pHi - pLo) + 12)
      ((Ends.while (Q := Iin (pHi - pLo)) Iin (pHi - pLo) (fun _ => 80) ?_ ?_ ?_).mono (by
        have hcc : (v 9 <' v 10).cost = 3 := rfl
        simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) (fun _ h => h))
      (by simp only [Expr.cost]; omega) ?_
    · refine ⟨Nat.zero_le _, fun _ _ => rfl, by simp [l2, l1, pLo], by simp [l2, pHi],
        fun k hk => by simp [cntIn, hmemv k hk], hpresv⟩
    · -- Inner loop step for `u < pHi - pLo`
      intro u ⟨locu, μu⟩ hu ⟨_, hlocu, h9u, h10u, hmemu, hpresu⟩
      dsimp only at hlocu h9u h10u hmemu hpresu
      set p := pLo + u
      have hp_lt : p < pHi := by omega
      have hp_tot : p < csr.eOff n := lt_of_lt_of_le hp_lt hhi_le_tot
      have h1u : locu 1 = (nPow : ℤ) := by simpa [l2, l1, h1v] using hlocu 1 (by omega)
      have h2u : locu 2 = (Q : ℤ) := by simpa [l2, l1, h2v] using hlocu 2 (by omega)
      have h4u : locu 4 = (csr.E_I : ℤ) := by simpa [l2, l1, h4v] using hlocu 4 (by omega)
      have h5u : locu 5 = (csr.E_D : ℤ) := by simpa [l2, l1, h5v] using hlocu 5 (by omega)
      have h6u : locu 6 = (X_OUT : ℤ) := by simpa [l2, l1, h6v] using hlocu 6 (by omega)
      have h8u : locu 8 = (vIdx : ℤ) := by simpa [l2, l1, h8v] using hlocu 8 (by omega)
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h9u, h10u]; omega, ?_⟩
      let iF := csr.eI p
      let dF := csr.eD p
      obtain ⟨hEi_m, hEd_m⟩ := csr.he_mem p hp_tot
      have hm_ei : μu (csr.E_I + p) = (iF.val : ℤ) := by
        have hpr := hpresu (csr.E_I + p) (by
          by_contra h; push Not at h; exact (hdisj _ h.1 h.2).2.1.elim (by omega) (by omega))
        exact hpr.trans hEi_m
      have hm_ed : μu (csr.E_D + p) = (dF.val : ℤ) := by
        have hpr := hpresu (csr.E_D + p) (by
          by_contra h; push Not at h; exact (hdisj _ h.1 h.2).2.2.elim (by omega) (by omega))
        exact hpr.trans hEd_m
      refine sr_setThen (iF.val : ℤ) ?_
        (sr_gv_load (sr_gv_addN (sr_gv_var h4u) (sr_gv_var h9u) (by omega)) (by omega) hm_ei) (by light_time)
      set lu1 := Function.update locu 11 (iF.val : ℤ)
      refine sr_setThen (dF.val : ℤ) ?_
        (sr_gv_load (sr_gv_addN (sr_gv_var (by simp [lu1, h5u])) (sr_gv_var (by simp [lu1, h9u])) (by omega))
          (by omega) hm_ed) (by light_time)
      set lu2 := Function.update lu1 12 (dF.val : ℤ)
      set dNeg : ℕ := if dF.val = 0 then 0 else Q - dF.val
      have hdF_lt : dF.val < Q := ZMod.val_lt dF
      have hdNeg_lt : dNeg < Q := by dsimp only [dNeg]; split_ifs <;> omega
      have hQ_le_sp : Q ≤ lim.space :=
        le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hnPow_pos hnPow_pos)) hlen_le_sp
      -- Compute dNeg into v 13
      let dNegPost (σ' : State) : Prop := σ'.mem = μu ∧ σ'.loc = Function.update lu2 13 (dNeg : ℤ)
      refine sr_next 14 (Ends.ite (Q := dNegPost) 10 ⟨trivial, by simp [Expr.Safe]; omega⟩
        (fun h0 => by
          have hd0 : dF.val = 0 := by
            have : (dF.val : ℤ) = 0 := by simpa [lu2, Cond.Holds, Expr.val] using h0
            omega
          have hdn : (dNeg : ℤ) = 0 := by simp [dNeg, hd0]
          refine sr_set (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
          exact ⟨rfl, by simp [hdn]⟩)
        (fun hne => by
          have hdn0 : dF.val ≠ 0 := by
            have : (dF.val : ℤ) ≠ 0 := by simpa [lu2, Cond.Holds, Expr.val] using hne
            omega
          have hdn : (dNeg : ℤ) = ((Q - dF.val : ℕ) : ℤ) := by simp [dNeg, hdn0]
          refine sr_set ((Q - dF.val : ℕ) : ℤ) ?_
            (sr_gv_subN (sr_gv_var (by simp [lu2, lu1, h2u])) (sr_gv_var (by simp [lu2]))
              (le_of_lt hdF_lt) (by omega)) (by light_time)
          exact ⟨rfl, by simp [hdn]⟩) (by light_time)) (by simp only [Expr.cost]; omega) ?_
      rintro ⟨lu3, μu3⟩ ⟨hμu3, hlu3⟩; dsimp only at hμu3 hlu3; subst μu3; subst lu3
      set lu3 := Function.update lu2 13 (dNeg : ℤ)
      set idx := (iF.val * nPow + vIdx) * Q + dNeg
      have hiF_lt : iF.val < nPow := lt_of_lt_of_le iF.isLt hn
      have hv_lt : vIdx < nPow := lt_of_lt_of_le hvIdx hn
      have h1_lt : iF.val * nPow + vIdx < nPow * nPow := by
        have := Nat.mul_le_mul_right nPow hiF_lt; rw [Nat.succ_mul] at this; omega
      have hidx_lt : idx < nPow * nPow * Q := by
        have h2 := Nat.mul_le_mul_right Q h1_lt; rw [Nat.succ_mul] at h2; omega
      have hidx_gv : SrGives lim ⟨lu3, μu⟩ ((v 11 *' v 1 +' v 8) *' v 2 +' v 13) (idx : ℤ) :=
        sr_gv_addN
          (sr_gv_mulN
            (sr_gv_addN (sr_gv_mulN (sr_gv_var (by simp [lu3, lu2, lu1])) (sr_gv_var (by simp [lu3, lu2, lu1, h1u])) (by omega))
              (sr_gv_var (by simp [lu3, lu2, lu1, h8u])) (by omega))
            (sr_gv_var (by simp [lu3, lu2, lu1, h2u])) (by omega))
          (sr_gv_var (by simp [lu3])) (by omega)
      refine sr_setThen (idx : ℤ) ?_ hidx_gv (by light_time)
      set lu4 := Function.update lu3 14 (idx : ℤ)
      have hcur_val : μu (X_OUT + idx) = (cntIn u iF.val dNeg : ℤ) := by
        have hm := hmemu idx hidx_lt
        have hmodQ : idx % Q = dNeg := by
          dsimp only [idx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdNeg_lt]
        have hdivQ : idx / Q = iF.val * nPow + vIdx := by
          dsimp only [idx]; rw [mul_comm _ Q, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hdNeg_lt, add_zero]
        have hmodN : (iF.val * nPow + vIdx) % nPow = vIdx := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv_lt]
        have hdivN : (iF.val * nPow + vIdx) / nPow = iF.val := by
          rw [mul_comm _ nPow, Nat.mul_add_div hnPow_pos, Nat.div_eq_of_lt hv_lt, add_zero]
        have hv0 : valAt vIdx idx = 0 := by
          dsimp only [valAt]; rw [hdivQ, hmodN]; simp
        simpa only [hmodQ, hdivQ, hmodN, hdivN, hv0, zero_add, ↓reduceIte] using hm
      have hcnt_le : cntIn u iF.val dNeg ≤ u := le_trans (Finset.card_filter_le _ _) (by simp)
      have hcnt_sp : cntIn u iF.val dNeg + 1 ≤ lim.space := by omega
      have hnew_gv : SrGives lim ⟨lu4, μu⟩ (Light.M (v 6 +' v 14) +' k 1) (((cntIn u iF.val dNeg + 1 : ℕ) : ℤ)) :=
        sr_gv_addN (sr_gv_load (sr_gv_addN (sr_gv_var (by simp [lu4, lu3, lu2, lu1, h6u]))
          (sr_gv_var (by simp [lu4])) (by omega)) (by omega) hcur_val)
          (sr_gv_const (c := 1) hw1) (by omega)
      refine sr_storeThen (X_OUT + idx) (((cntIn u iF.val dNeg + 1 : ℕ) : ℤ)) ?_
        ⟨sr_gv_addN (sr_gv_var (by simp [lu4, lu3, lu2, lu1, h6u])) (sr_gv_var (by simp [lu4])) (by omega),
         hnew_gv, by omega⟩ (by light_time)
      refine sr_set ((pLo + (u + 1) : ℕ) : ℤ) ?_
        (by
          have h9_4 : lu4 9 = ((pLo + u : ℕ) : ℤ) := by simp [lu4, lu3, lu2, lu1, h9u, p]
          have hpu1 : ((pLo + u + 1 : ℕ) : ℤ) ≤ lim.word := by
            have : pLo + u + 1 ≤ csr.eOff n := by omega
            omega
          have hadd := sr_gv_addN (lim := lim)
            (σ := ⟨lu4, Function.update μu (X_OUT + idx) ((cntIn u iF.val dNeg + 1 : ℕ) : ℤ)⟩)
            (sr_gv_var h9_4) (sr_gv_const (c := 1) hw1) hpu1
          rwa [show pLo + u + 1 = pLo + (u + 1) by omega] at hadd) (by light_time)
      refine ⟨hu, fun r hr => by
        simp [lu4, lu3, lu2, lu1, Function.update_of_ne (by omega : r ≠ 9),
          Function.update_of_ne (by omega : r ≠ 11), Function.update_of_ne (by omega : r ≠ 12),
          Function.update_of_ne (by omega : r ≠ 13), Function.update_of_ne (by omega : r ≠ 14), hlocu r hr],
        by simp, by simp [lu4, lu3, lu2, lu1, h10u], ?_,
        fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresu a ha⟩
      -- Show updated memory matches `cntIn (u + 1)`
      intro k hk; dsimp only
      have hcnt_step : ∀ ab e, cntIn (u + 1) ab e =
          cntIn u ab e + if ab = iF.val ∧ e = dNeg then 1 else 0 := by
        intro ab e
        dsimp only [cntIn]
        rw [Finset.range_add_one, Finset.filter_insert]
        have hmem_u : ¬ (u ∈ (Finset.range u).filter fun t' =>
            ∃ ht : pLo + t' < pHi, μ (csr.E_I + (pLo + t')) = (ab : ℤ) ∧
              (if μ (csr.E_D + (pLo + t')) = 0 then 0 else Q - (μ (csr.E_D + (pLo + t'))).toNat) = e) := by
          intro hm; have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1; omega
        have hcond_iff : (∃ ht : pLo + u < pHi, μ (csr.E_I + (pLo + u)) = (ab : ℤ) ∧
            (if μ (csr.E_D + (pLo + u)) = 0 then 0 else Q - (μ (csr.E_D + (pLo + u))).toNat) = e) ↔
            (ab = iF.val ∧ e = dNeg) := by
          have hEi' : μ (csr.E_I + (pLo + u)) = (iF.val : ℤ) := hEi_m
          have hEd' : μ (csr.E_D + (pLo + u)) = (dF.val : ℤ) := hEd_m
          constructor
          · rintro ⟨_, h1, h2⟩
            rw [hEi'] at h1; rw [hEd'] at h2
            simp only [Int.natCast_eq_zero, Int.toNat_natCast] at h2
            exact ⟨by omega, by dsimp only [dNeg]; omega⟩
          · rintro ⟨rfl, rfl⟩
            refine ⟨hp_lt, hEi', ?_⟩
            rw [hEd']; simp only [Int.natCast_eq_zero, Int.toNat_natCast]; rfl
        by_cases hc : ab = iF.val ∧ e = dNeg
        · rw [if_pos (hcond_iff.mpr hc), Finset.card_insert_of_notMem hmem_u, if_pos hc]
        · rw [if_neg (fun h => hc (hcond_iff.mp h)), if_neg hc, add_zero]
      by_cases hk_eq : k = idx
      · subst hk_eq
        rw [Function.update_self]
        have hmodQ : idx % Q = dNeg := by
          dsimp only [idx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdNeg_lt]
        have hdivQ : idx / Q = iF.val * nPow + vIdx := by
          dsimp only [idx]; rw [mul_comm _ Q, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hdNeg_lt, add_zero]
        have hmodN : (iF.val * nPow + vIdx) % nPow = vIdx := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv_lt]
        have hdivN : (iF.val * nPow + vIdx) / nPow = iF.val := by
          rw [mul_comm _ nPow, Nat.mul_add_div hnPow_pos, Nat.div_eq_of_lt hv_lt, add_zero]
        have hv0 : valAt vIdx idx = 0 := by dsimp only [valAt]; rw [hdivQ, hmodN]; simp
        rw [hmodQ, hdivQ, hmodN, hdivN, hv0, if_pos rfl, hcnt_step, if_pos ⟨rfl, rfl⟩]
        push_cast; ring
      · rw [Function.update_of_ne (by omega), hmemu k hk, hcnt_step]
        by_cases hv_eq : k / Q % nPow = vIdx
        · rw [if_pos hv_eq, if_pos hv_eq]
          have hne_pair : ¬ (k / Q / nPow = iF.val ∧ k % Q = dNeg) := by
            rintro ⟨hab_eq, he_eq⟩
            apply hk_eq
            have h1 : k = k / Q * Q + k % Q := (Nat.div_add_mod' k Q).symm
            have h2 : k / Q = k / Q / nPow * nPow + k / Q % nPow := (Nat.div_add_mod' (k / Q) nPow).symm
            dsimp only [idx]; rw [h1, h2, hab_eq, hv_eq, he_eq]
          rw [if_neg hne_pair, add_zero]
        · rw [if_neg hv_eq, if_neg hv_eq]
    · -- Inner loop exit
      intro ⟨locf, μf⟩ hI; have ⟨_, _, h9f, h10f, _, _⟩ := hI; dsimp only at h9f h10f
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h9f, h10f]; omega, hI⟩
    · -- After inner loop: increment vIdx and prove `cntIn (pHi - pLo) ab e = |{d ∈ E(vIdx, ab) | (-d).val = e}|`
      rintro ⟨locf, μf⟩ ⟨_, hlocf, _, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
      refine sr_set ((vIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var (by simpa [l2, l1, h8v] using hlocf 8 (by omega)))
          (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
      refine ⟨hvIdx, fun r hr => by
        dsimp only
        rw [Function.update_of_ne (by omega : r ≠ 8), hlocf r (by omega)]
        simp [l2, l1, Function.update_of_ne (by omega : r ≠ 9), Function.update_of_ne (by omega : r ≠ 10), hlocv r hr],
        by simp, ?_, hpresf⟩
      intro k hk
      dsimp only
      rw [hmemf k hk]
      set e := k % Q; set r := k / Q; set v' := r % nPow; set ab := r / nPow
      by_cases hv_eq : v' = vIdx
      · rw [if_pos hv_eq]
        have hv0 : valAt vIdx k = 0 := by dsimp only [valAt]; rw [show k / Q % nPow = vIdx from hv_eq]; simp
        rw [hv0, zero_add]
        dsimp only [valAt]
        change (cntIn (pHi - pLo) ab e : ℤ) = if h : v' < vIdx + 1 ∧ v' < n ∧ ab < n then
          (((inst.E ⟨v', h.2.1⟩ ⟨ab, h.2.2⟩).filter fun d => (-d).val = e).card : ℤ) else 0
        by_cases habn : ab < n
        · rw [dif_pos ⟨by omega, by omega, habn⟩]
          have hbij : cntIn (pHi - pLo) ab e =
              ((inst.E ⟨v', by omega⟩ ⟨ab, habn⟩).filter fun d => (-d).val = e).card := by
            have hv'_eq : (⟨v', by omega⟩ : Fin n) = ⟨vIdx, hvIdx⟩ := Fin.ext hv_eq
            rw [hv'_eq]
            refine Finset.card_bij (fun t' _ => csr.eD (pLo + t')) ?_ ?_ ?_
            · intro t' ht'
              rcases (Finset.mem_filter.mp ht') with ⟨_, ht_lt, hEi_t, hEd_t⟩
              have hp_tot' : pLo + t' < csr.eOff n := lt_of_lt_of_le ht_lt hhi_le_tot
              obtain ⟨hEi_m, hEd_m⟩ := csr.he_mem (pLo + t') hp_tot'
              rw [hEi_m] at hEi_t
              have hi_eq : csr.eI (pLo + t') = ⟨ab, habn⟩ := Fin.ext (by exact_mod_cast hEi_t)
              rw [Finset.mem_filter]
              refine ⟨hi_eq ▸ csr.he_sound ⟨vIdx, hvIdx⟩ (pLo + t') (Nat.le_add_right _ _) ht_lt, ?_⟩
              rw [srZModNegVal]
              rw [hEd_m] at hEd_t
              simp only [Q, Int.natCast_eq_zero, Int.toNat_natCast] at hEd_t
              exact hEd_t
            · intro t₁ ht₁ t₂ ht₂ hEq
              rcases (Finset.mem_filter.mp ht₁) with ⟨_, ht₁_lt, hEi₁, _⟩
              rcases (Finset.mem_filter.mp ht₂) with ⟨_, ht₂_lt, hEi₂, _⟩
              obtain ⟨hEi₁m, _⟩ := csr.he_mem (pLo + t₁) (lt_of_lt_of_le ht₁_lt hhi_le_tot)
              obtain ⟨hEi₂m, _⟩ := csr.he_mem (pLo + t₂) (lt_of_lt_of_le ht₂_lt hhi_le_tot)
              rw [hEi₁m] at hEi₁; rw [hEi₂m] at hEi₂
              have hi_eq : csr.eI (pLo + t₁) = csr.eI (pLo + t₂) := Fin.ext (by omega)
              have hp_eq := csr.he_nodup ⟨vIdx, hvIdx⟩ (pLo + t₁) (pLo + t₂)
                (Nat.le_add_right _ _) ht₁_lt (Nat.le_add_right _ _) ht₂_lt hi_eq hEq
              omega
            · intro d hd
              rcases Finset.mem_filter.mp hd with ⟨hEm, hneg⟩
              obtain ⟨p, hp_lo, hp_hi, hEi_p, hEd_p⟩ := csr.he_complete ⟨vIdx, hvIdx⟩ ⟨ab, habn⟩ d hEm
              have hp_lo' : pLo ≤ p := hp_lo
              have hp_hi' : p < pHi := hp_hi
              obtain ⟨hEi_m, hEd_m⟩ := csr.he_mem p (lt_of_lt_of_le hp_hi' hhi_le_tot)
              refine ⟨p - pLo, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_, ?_⟩, ?_⟩
              · rw [show pLo + (p - pLo) = p by omega, hEi_m, hEi_p]
              · rw [show pLo + (p - pLo) = p by omega, hEd_m, hEd_p]
                simp only [Int.natCast_eq_zero, Int.toNat_natCast]
                rw [srZModNegVal] at hneg; exact hneg
              · rw [show pLo + (p - pLo) = p by omega, hEd_p]
          exact_mod_cast hbij
        · rw [dif_neg (by omega)]
          have h0 : cntIn (pHi - pLo) ab e = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            rintro t' _ ⟨ht_lt, hEi_t, _⟩
            obtain ⟨hEi_m, _⟩ := csr.he_mem (pLo + t') (lt_of_lt_of_le ht_lt hhi_le_tot)
            have := (csr.eI (pLo + t')).isLt; omega
          exact_mod_cast h0
      · rw [if_neg hv_eq, add_zero]
        dsimp only [valAt]
        change (if h : v' < vIdx ∧ v' < n ∧ ab < n then _ else 0) =
          if h : v' < vIdx + 1 ∧ v' < n ∧ ab < n then _ else 0
        by_cases h1 : v' < vIdx ∧ v' < n ∧ ab < n
        · rw [dif_pos h1, dif_pos ⟨by omega, h1.2.1, h1.2.2⟩]
        · rw [dif_neg h1, dif_neg (by omega)]
  · -- Outer loop exit
    intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h8f, _, _⟩ := hI; dsimp only at hlocf h8f
    have h0f : locf 0 = (n : ℤ) := by simpa [loc1, initL, frame] using hlocf 0 (by omega)
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h8f, h0f]; omega, hI⟩
  · -- Final return `v 0 := v 7` and prove `Seg σ.mem X_OUT x.X`
    rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
    refine sr_set ((nPow * nPow * Q : ℕ) : ℤ) ?_
      (sr_gv_var (by simpa [loc1] using hlocf 7 (by omega))) (by light_time)
    refine ⟨rfl, ?_, hpresf⟩
    intro k hk
    dsimp only
    have hk' : k < nPow * nPow * Q := by omega
    rw [hmemf k hk']
    have hAB : (incMixDims [IncFactor.dense 1 1 1 1] M).AB ^ t = nPow := by
      rw [← hM_eq]; simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
    have hAC : (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t = nPow := by
      rw [← hM_eq]; simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
    dsimp only [x, srRootHistInst, valAt, Q]
    simp only [hAB, hAC, List.getElem_map, List.getElem_range]
    split_ifs <;> simp_all

/-! ## 3. Light-RAM `Y_OUT` Packer (`srPackRootHistYBody`) & `H_FULL` Extractor (`srExtractRootHistBody`) -/

/-- Packs `Y_OUT` (`nPow * nPow * Q` words) for `srRootHistInst` from `eyMask`-masked `T_TAB`
(`-1` when masked out):
Args (`0..4`): `0: n`, `1: nPow`, `2: Q`, `3: T_MASKED`, `4: Y_OUT`. -/
def srPackRootHistYBody : Stmt :=
  .set 5 (v 1 *' v 1 *' v 2) ;;
  srZeroArrStmt 4 5 6 ;;
  .set 6 (k 0) ;;
  .while (v 6 <' v 0)
    (.set 7 (k 0) ;;
     .while (v 7 <' v 0)
       (.set 8 (M (v 3 +' v 6 *' v 0 +' v 7)) ;;
        .ite (k 0 <' v 8 +' k 1)
          (.store (v 4 +' ((v 7 *' v 1 +' v 6) *' v 2 +' v 8)) (k 1))
          .skip ;;
        .set 7 (v 7 +' k 1)) ;;
     .set 6 (v 6 +' k 1)) ;;
  .set 0 (v 5)

def srPackRootHistYSteps (n nPow Q : ℕ) : ℕ :=
  24 * (nPow * nPow * Q) + 75 * (n * n) + 30 * n + 80



set_option maxHeartbeats 1200000 in
/-- **Exact Light-RAM Specification of `srPackRootHistYBody`**:
writes `Seg σ.mem Y_OUT (srRootHistInst M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT).Y` in
`srPackRootHistYSteps n nPow Q` steps, preserving all memory outside `[Y_OUT, Y_OUT + nPow^2 * Q)`. -/
theorem srPackRootHistY_ends {lim : Limits} {Prog : Program}
    {dp n M t w Bd PHI X_OUT Y_OUT Z_OUT T_MASKED : ℕ}
    {inst : SrListInst n n n w} {eyMask : Fin n → Fin n → Bool} {μ : ℕ → ℤ}
    (hT : ∀ (i j : Fin n), μ (T_MASKED + i.val * n + j.val) =
      if eyMask i j = true then ((inst.T i j).val : ℤ) else -1)
    (hM_eq : (incMixDims [IncFactor.dense 1 1 1 1] M).BC ^ t = 2 ^ (M * t))
    (hn : n ≤ 2 ^ (M * t))
    (hsp_in : T_MASKED + n * n ≤ lim.space)
    (hsp_out : Y_OUT + 2 ^ (M * t) * 2 ^ (M * t) * 2 ^ w ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hdisj : ∀ a, Y_OUT ≤ a → a < Y_OUT + 2 ^ (M * t) * 2 ^ (M * t) * 2 ^ w →
      a < T_MASKED ∨ T_MASKED + n * n ≤ a) :
    let nPow : ℕ := 2 ^ (M * t)
    let Q : ℕ := 2 ^ w
    let x := srRootHistInst M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
    Ends lim Prog dp srPackRootHistYBody
      ⟨frame [(n : ℤ), (nPow : ℤ), (Q : ℤ), T_MASKED, Y_OUT], μ⟩
      (srPackRootHistYSteps n nPow Q) fun σ =>
        σ.loc 0 = ((nPow * nPow * Q : ℕ) : ℤ) ∧
        Seg σ.mem Y_OUT x.Y ∧
        (∀ a, a < Y_OUT ∨ Y_OUT + nPow * nPow * Q ≤ a → σ.mem a = μ a) := by
  dsimp only
  set nPow := 2 ^ (M * t)
  set Q := 2 ^ w
  set x := srRootHistInst M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hnPow_pos : 0 < nPow := Nat.two_pow_pos (M * t)
  have hAB : (incMixDims [IncFactor.dense 1 1 1 1] M).AB ^ t = nPow := by
    rw [← hM_eq]; simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
  have hlenY_eq : nPow * nPow * Q = x.Y.length := by
    simp only [x, srRootHistInst, List.length_map, List.length_range, hM_eq, hAB, Q]
  have hlen_le_sp : nPow * nPow * Q ≤ lim.space := by omega
  have hnn_le_sp : nPow * nPow ≤ lim.space := le_trans (Nat.le_mul_of_pos_right _ hQ_pos) hlen_le_sp
  let initL : List ℤ := [(n : ℤ), (nPow : ℤ), (Q : ℤ), T_MASKED, Y_OUT]
  unfold srPackRootHistYBody srPackRootHistYSteps
  refine sr_setThen ((nPow * nPow * Q : ℕ) : ℤ) ?_
    (sr_gv_mulN (sr_gv_mulN (sr_gv_var (by simp [frame])) (sr_gv_var (by simp [frame])) (by omega))
      (sr_gv_var (by simp [frame])) (by omega)) (by light_time)
  set loc1 := Function.update (frame initL) 5 ((nPow * nPow * Q : ℕ) : ℤ)
  refine sr_next (24 * (nPow * nPow * Q) + 12)
    (srZeroArr_ends (rBase := 4) (rLen := 5) (rIdx := 6) (base := Y_OUT) (len := nPow * nPow * Q)
      (by omega) (by omega) (by simp [loc1, initL, frame]) (by simp [loc1]) hsp_out hsw hw1)
    (by simp only [Expr.cost]; omega) ?_
  rintro ⟨loc2, μ2⟩ ⟨hloc2, hzero2, hpres2⟩; dsimp only at hloc2 hzero2 hpres2
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let valY (iLim jLim k : ℕ) : ℤ :=
    let e := k % Q; let r := k / Q; let ab := r % nPow; let bc := r / nPow
    if h : ab < n ∧ bc < n ∧ (ab < iLim ∨ (ab = iLim ∧ bc < jLim)) then
      if eyMask ⟨ab, h.1⟩ ⟨bc, h.2.1⟩ = true ∧ (inst.T ⟨ab, h.1⟩ ⟨bc, h.2.1⟩).val = e then 1 else 0
    else 0
  let Iout (iIdx : ℕ) (σ : State) : Prop :=
    iIdx ≤ n ∧ (∀ r < 6, σ.loc r = loc1 r) ∧ σ.loc 6 = (iIdx : ℤ) ∧
    (∀ k < nPow * nPow * Q, σ.mem (Y_OUT + k) = valY iIdx 0 k) ∧
    (∀ a, a < Y_OUT ∨ Y_OUT + nPow * nPow * Q ≤ a → σ.mem a = μ a)
  refine sr_next (75 * (n * n) + 30 * n + 10)
    ((Ends.while (Q := Iout n) Iout n (fun _ => 75 * n + 25) ?_ ?_ ?_).mono (by
      have hcc : (v 6 <' v 0).cost = 3 := rfl
      simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; nlinarith) (fun _ h => h))
    (by simp only [Expr.cost]; omega) ?_
  · refine ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 6), hloc2 r (by omega)],
      by simp, fun k hk => by simp [hzero2 k hk, valY], hpres2⟩
  · intro iIdx ⟨loci, μi⟩ hiIdx ⟨_, hloci, h6i, hmemi, hpresi⟩; dsimp only at hloci h6i hmemi hpresi
    have h0i : loci 0 = (n : ℤ) := by simpa [loc1, initL, frame] using hloci 0 (by omega)
    have h1i : loci 1 = (nPow : ℤ) := by simpa [loc1, initL, frame] using hloci 1 (by omega)
    have h2i : loci 2 = (Q : ℤ) := by simpa [loc1, initL, frame] using hloci 2 (by omega)
    have h3i : loci 3 = (T_MASKED : ℤ) := by simpa [loc1, initL, frame] using hloci 3 (by omega)
    have h4i : loci 4 = (Y_OUT : ℤ) := by simpa [loc1, initL, frame] using hloci 4 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6i, h0i]; omega, ?_⟩
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
    set li1 := Function.update loci 7 (0 : ℤ)
    let Iin (jIdx : ℕ) (σ : State) : Prop :=
      jIdx ≤ n ∧ (∀ r < 7, σ.loc r = loci r) ∧ σ.loc 7 = (jIdx : ℤ) ∧
      (∀ k < nPow * nPow * Q, σ.mem (Y_OUT + k) = valY iIdx jIdx k) ∧
      (∀ a, a < Y_OUT ∨ Y_OUT + nPow * nPow * Q ≤ a → σ.mem a = μ a)
    refine sr_next (75 * n + 10)
      ((Ends.while (Q := Iin n) Iin n (fun _ => 70) ?_ ?_ ?_).mono (by
        have hcc : (v 7 <' v 0).cost = 3 := rfl
        simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) (fun _ h => h))
      (by simp only [Expr.cost]; omega) ?_
    · exact ⟨Nat.zero_le _, fun r hr => by simp [li1, Function.update_of_ne (by omega : r ≠ 7)], by simp [li1],
        hmemi, hpresi⟩
    · intro jIdx ⟨locj, μj⟩ hjIdx ⟨_, hlocj, h7j, hmemj, hpresj⟩; dsimp only at hlocj h7j hmemj hpresj
      have h0j : locj 0 = (n : ℤ) := (hlocj 0 (by omega)).trans h0i
      have h1j : locj 1 = (nPow : ℤ) := (hlocj 1 (by omega)).trans h1i
      have h2j : locj 2 = (Q : ℤ) := (hlocj 2 (by omega)).trans h2i
      have h3j : locj 3 = (T_MASKED : ℤ) := (hlocj 3 (by omega)).trans h3i
      have h4j : locj 4 = (Y_OUT : ℤ) := (hlocj 4 (by omega)).trans h4i
      have h6j : locj 6 = (iIdx : ℤ) := (hlocj 6 (by omega)).trans h6i
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h7j, h0j]; omega, ?_⟩
      have hij_lt : iIdx * n + jIdx < n * n := by
        have := Nat.mul_le_mul_right n hiIdx; rw [Nat.succ_mul] at this; omega
      have hm_t : μj (T_MASKED + iIdx * n + jIdx) =
          if eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ = true then ((inst.T ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩).val : ℤ) else -1 := by
        have hpr := hpresj (T_MASKED + iIdx * n + jIdx) (by
          by_contra h; push Not at h; exact (hdisj _ h.1 h.2).elim (by omega) (by omega))
        exact hpr.trans (hT ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩)
      set tVal : ℤ := if eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ = true then ((inst.T ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩).val : ℤ) else -1
      have hin_gv : SrGives lim ⟨locj, μj⟩ (v 3 +' v 6 *' v 0 +' v 7) ((T_MASKED + iIdx * n + jIdx : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_addN (sr_gv_var h3j) (sr_gv_mulN (sr_gv_var h6j) (sr_gv_var h0j) (by omega)) (by omega))
          (sr_gv_var h7j) (by omega)
      refine sr_setThen tVal ?_ (sr_gv_load hin_gv (by omega) hm_t) (by light_time)
      set lj1 := Function.update locj 8 tVal
      have hQ_le_sp : Q ≤ lim.space := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hnPow_pos hnPow_pos)) hlen_le_sp
      have htVal_le : |tVal + 1| ≤ lim.word := by
        dsimp only [tVal]; split_ifs
        · have := ZMod.val_lt (inst.T ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩); rw [abs_le]; constructor <;> omega
        · rw [abs_le]; constructor <;> omega
      let itePost (σ' : State) : Prop :=
        σ'.loc = lj1 ∧
        (∀ k < nPow * nPow * Q, σ'.mem (Y_OUT + k) = valY iIdx (jIdx + 1) k) ∧
        (∀ a, a < Y_OUT ∨ Y_OUT + nPow * nPow * Q ≤ a → σ'.mem a = μ a)
      refine sr_next 32 (Ends.ite (Q := itePost) 26
        ⟨by simp [Expr.Safe]; omega, ⟨trivial, by simp [Expr.Safe]; omega, by simp [Op.eval, lj1, htVal_le]⟩⟩
        (fun hpos => by
          have hmask : eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ = true := by
            by_contra hm; have htv : tVal = -1 := by simp [tVal, hm]
            simp [Cond.Holds, Expr.val, Op.eval, lj1, htv] at hpos
          set eT : ℕ := (inst.T ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩).val
          have heT_lt : eT < Q := ZMod.val_lt _
          have htVal_eq : tVal = (eT : ℤ) := by simp [tVal, hmask, eT]
          set idx := (jIdx * nPow + iIdx) * Q + eT
          have hi_lt : iIdx < nPow := lt_of_lt_of_le hiIdx hn
          have hj_lt : jIdx < nPow := lt_of_lt_of_le hjIdx hn
          have hji_lt : jIdx * nPow + iIdx < nPow * nPow := by
            have := Nat.mul_le_mul_right nPow hj_lt; rw [Nat.succ_mul] at this; omega
          have hidx_lt : idx < nPow * nPow * Q := by
            have := Nat.mul_le_mul_right Q hji_lt; rw [Nat.succ_mul] at this; omega
          have hidx_gv : SrGives lim ⟨lj1, μj⟩ ((v 7 *' v 1 +' v 6) *' v 2 +' v 8) (idx : ℤ) :=
            sr_gv_addN (sr_gv_mulN (sr_gv_addN (sr_gv_mulN (sr_gv_var (by simp [lj1, h7j]))
              (sr_gv_var (by simp [lj1, h1j])) (by omega)) (sr_gv_var (by simp [lj1, h6j])) (by omega))
              (sr_gv_var (by simp [lj1, h2j])) (by omega)) (sr_gv_var (by simp [lj1, htVal_eq])) (by omega)
          refine sr_store (Y_OUT + idx) 1 ?_
            ⟨sr_gv_addN (sr_gv_var (by simp [lj1, h4j])) hidx_gv (by omega),
             sr_gv_const (c := 1) hw1, by omega⟩ (by light_time)
          refine ⟨rfl, fun k hk => ?_, fun a ha => by
            dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresj a ha⟩
          dsimp only
          by_cases hk_eq : k = idx
          · subst hk_eq; rw [Function.update_self]
            have hmQ : idx % Q = eT := by dsimp only [idx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt heT_lt]
            have hdQ : idx / Q = jIdx * nPow + iIdx := by
              dsimp only [idx]; rw [mul_comm _ Q, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt heT_lt, add_zero]
            have hmN : (jIdx * nPow + iIdx) % nPow = iIdx := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi_lt]
            have hdN : (jIdx * nPow + iIdx) / nPow = jIdx := by
              rw [mul_comm _ nPow, Nat.mul_add_div hnPow_pos, Nat.div_eq_of_lt hi_lt, add_zero]
            dsimp only [valY]; rw [hmQ, hdQ, hmN, hdN]
            simp [hiIdx, hjIdx, hmask, eT]
          · rw [Function.update_of_ne (by omega), hmemj k hk]
            dsimp only [valY]
            by_cases hcond : k / Q % nPow < n ∧ k / Q / nPow < n ∧
                (k / Q % nPow < iIdx ∨ k / Q % nPow = iIdx ∧ k / Q / nPow < jIdx)
            · rw [dif_pos hcond, dif_pos ⟨hcond.1, hcond.2.1, by omega⟩]
            · rw [dif_neg hcond]
              by_cases hcond2 : k / Q % nPow < n ∧ k / Q / nPow < n ∧
                  (k / Q % nPow < iIdx ∨ k / Q % nPow = iIdx ∧ k / Q / nPow < jIdx + 1)
              · rw [dif_pos hcond2]
                have hi_eq : k / Q % nPow = iIdx := by omega
                have hj_eq : k / Q / nPow = jIdx := by omega
                have he_ne : eT ≠ k % Q := by
                  intro heq; apply hk_eq
                  have h1 : k = k / Q * Q + k % Q := (Nat.div_add_mod' k Q).symm
                  have h2 : k / Q = k / Q / nPow * nPow + k / Q % nPow := (Nat.div_add_mod' (k / Q) nPow).symm
                  dsimp only [idx]; rw [h1, h2, hi_eq, hj_eq, heq]
                have hT_eq : (inst.T ⟨k / Q % nPow, hcond2.1⟩ ⟨k / Q / nPow, hcond2.2.1⟩).val = eT := by
                  dsimp only [eT]
                  have h1 : (⟨k / Q % nPow, hcond2.1⟩ : Fin n) = ⟨iIdx, hiIdx⟩ := Fin.ext hi_eq
                  have h2 : (⟨k / Q / nPow, hcond2.2.1⟩ : Fin n) = ⟨jIdx, hjIdx⟩ := Fin.ext hj_eq
                  rw [h1, h2]
                rw [hT_eq, if_neg (by tauto)]
              · rw [dif_neg hcond2])
        (fun hneg => by
          have hmask : eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ = false := by
            cases hm : eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩
            · rfl
            · have htv : tVal = ((inst.T ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩).val : ℤ) := by simp [tVal, hm]
              exfalso; apply hneg; simp only [Cond.Holds, Expr.val, Op.eval, lj1, Function.update_self, htv]
              omega
          refine (Ends.skip ?_).mono (Nat.zero_le _) (fun _ h => h)
          refine ⟨rfl, fun k hk => ?_, hpresj⟩
          dsimp only; rw [hmemj k hk]; dsimp only [valY]
          by_cases hcond : k / Q % nPow < n ∧ k / Q / nPow < n ∧
              (k / Q % nPow < iIdx ∨ k / Q % nPow = iIdx ∧ k / Q / nPow < jIdx)
          · rw [dif_pos hcond, dif_pos ⟨hcond.1, hcond.2.1, by omega⟩]
          · rw [dif_neg hcond]
            by_cases hcond2 : k / Q % nPow < n ∧ k / Q / nPow < n ∧
                (k / Q % nPow < iIdx ∨ k / Q % nPow = iIdx ∧ k / Q / nPow < jIdx + 1)
            · rw [dif_pos hcond2]
              have hi_eq : k / Q % nPow = iIdx := by omega
              have hj_eq : k / Q / nPow = jIdx := by omega
              have hm_eq : eyMask ⟨k / Q % nPow, hcond2.1⟩ ⟨k / Q / nPow, hcond2.2.1⟩ = false := by
                have h1 : (⟨k / Q % nPow, hcond2.1⟩ : Fin n) = ⟨iIdx, hiIdx⟩ := Fin.ext hi_eq
                have h2 : (⟨k / Q / nPow, hcond2.2.1⟩ : Fin n) = ⟨jIdx, hjIdx⟩ := Fin.ext hj_eq
                rw [h1, h2, hmask]
              rw [hm_eq]; simp
            · rw [dif_neg hcond2]) (by light_time)) (by simp only [Expr.cost]; omega) ?_
      rintro ⟨loca, μa⟩ ⟨hloca, hmema, hpresa⟩; dsimp only at hloca hmema hpresa; subst loca
      refine sr_set ((jIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var (by simp [lj1, h7j])) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
      exact ⟨hjIdx, fun r hr => by simp [lj1, Function.update_of_ne (by omega : r ≠ 7),
        Function.update_of_ne (by omega : r ≠ 8), hlocj r hr], by simp, hmema, hpresa⟩
    · intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h7f, _, _⟩ := hI; dsimp only at hlocf h7f
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h7f, (hlocf 0 (by omega)).trans h0i]; omega, hI⟩
    · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
      refine sr_set ((iIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var ((hlocf 6 (by omega)).trans h6i)) (sr_gv_const (c := 1) hw1) (by
          have : n ≤ lim.space := le_trans hn (le_trans (Nat.le_mul_of_pos_right _ hnPow_pos) hnn_le_sp)
          omega)) (by light_time)
      refine ⟨hiIdx, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 6), hlocf r (by omega), hloci r hr],
        by simp, fun k hk => ?_, hpresf⟩
      dsimp only; rw [hmemf k hk]; dsimp only [valY]
      by_cases h1 : k / Q % nPow < n ∧ k / Q / nPow < n ∧
          (k / Q % nPow < iIdx ∨ k / Q % nPow = iIdx ∧ k / Q / nPow < n)
      · rw [dif_pos h1, dif_pos ⟨h1.1, h1.2.1, by omega⟩]
      · rw [dif_neg h1, dif_neg (fun ⟨ha, hb, hc⟩ => h1 ⟨ha, hb, by
          rcases hc with hc | ⟨_, h0⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
            · exact Or.inl hlt
            · exact Or.inr ⟨heq, hb⟩
          · exact absurd h0 (Nat.not_lt_zero _)⟩)]
  · intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h6f, _, _⟩ := hI; dsimp only at hlocf h6f
    have h0f : locf 0 = (n : ℤ) := by simpa [loc1, initL, frame] using hlocf 0 (by omega)
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6f, h0f]; omega, hI⟩
  · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
    refine sr_set ((nPow * nPow * Q : ℕ) : ℤ) ?_
      (sr_gv_var (by simpa [loc1] using hlocf 5 (by omega))) (by light_time)
    refine ⟨rfl, ?_, hpresf⟩
    intro k hk; dsimp only
    have hk' : k < nPow * nPow * Q := by omega
    rw [hmemf k hk']
    dsimp only [x, srRootHistInst, valY, Q]
    simp only [hM_eq, hAB, List.getElem_map, List.getElem_range]
    split_ifs <;> simp_all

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
# Shared-Rows Root Demand-Histogram Extraction & End-to-End Driver (`ModSrRootPrimaryHistCall`)

Completes the Light-RAM demand-histogram computation for the full-scale `n × n × n` root instance:
1. **`srExtractRootHistBody` / `srExtractRootHist_ends`**:
   Extracts `H_FULL[(v * n + j) * Q + δ] = Z[(j * nPow + v) * (2 * Q - 1) + δ] +
   (if δ + Q < 2 * Q - 1 then Z[(j * nPow + v) * (2 * Q - 1) + (δ + Q)] else 0)` for all
   `v < n, j < n, δ < Q` in `O(n^2 * Q + n^2 + n)` steps, proving
   `H_FULL[(v * n + j) * Q + δ] = srDemHist inst eyMask w v j δ` via `srRootHistInst_eq_demHist`.
2. **`srRootDemHistBody` / `srRootDemHist_ends`**:
   Composes `M[PHI] := 1` → `srPackRootHistXBody` → `srPackRootHistYBody` → `iHistIP`
   (from `srRootHist_incProd_rate`) → `srExtractRootHistBody`, materializing the full masked
   demand histogram `H_FULL` for `srRealPhaseDriverBody` in
   `O(nPow^2 * Q + n^2 * Q + csr.eOff n + T_hist)` Light-RAM steps!
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Root Demand-Histogram Extractor (`srExtractRootHistBody`) -/

/-- Extract `H_FULL[(v * n + j) * Q + δ]` from `Z_OUT` of `srRootHistInst` by folding
non-cyclic convolution degrees `δ` and `δ + Q` modulo `Q = 2^w`.
Args (`0..4`): `0: n, 1: nPow, 2: Q, 3: Z_OUT, 4: H_FULL`.
Scratch: `5: sLen (= 2 * Q - 1), 6: v, 7: j, 8: base, 9: δ, 10: val`. -/
def srExtractRootHistFoldBody : Stmt :=
  .set 5 (v 2 +' v 2 -' k 1) ;;
  .set 6 (k 0) ;;
  .while (v 6 <' v 0)
    (.set 7 (k 0) ;;
     .while (v 7 <' v 0)
       (.set 8 ((v 7 *' v 1 +' v 6) *' v 5) ;;
        .set 9 (k 0) ;;
        .while (v 9 <' v 2)
          (.set 10 (Light.M (v 3 +' v 8 +' v 9)) ;;
           .ite (v 9 +' v 2 <' v 5)
             (.set 10 (v 10 +' Light.M (v 3 +' v 8 +' v 9 +' v 2)))
             .skip ;;
           .store (v 4 +' (v 6 *' v 0 +' v 7) *' v 2 +' v 9) (v 10) ;;
           .set 9 (v 9 +' k 1)) ;;
        .set 7 (v 7 +' k 1)) ;;
     .set 6 (v 6 +' k 1)) ;;
  .set 0 (k 0)

def srExtractRootHistFoldSteps (n Q : ℕ) : ℕ :=
  80 * (n * n * Q) + 40 * (n * n) + 30 * n + 40

theorem srExtractRootHistFold_ends {lim : Limits} {Prog : Program} {dp n M t w Bd PHI X_OUT Y_OUT Z_OUT H_FULL : ℕ}
    {inst : SrListInst n n n w} {eyMask : Fin n → Fin n → Bool} {μ : ℕ → ℤ}
    (hM_eq : (incMixDims [IncFactor.dense 1 1 1 1] M).BC ^ t = 2 ^ (M * t))
    (hn : n ≤ 2 ^ (M * t))
    (hZ : Seg μ Z_OUT (incProdList (srRootHistInst M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT)))
    (hsp_Z : Z_OUT + 2 ^ (M * t) * 2 ^ (M * t) * (2 * 2 ^ w - 1) ≤ lim.space)
    (hsp_H : H_FULL + n * n * 2 ^ w ≤ lim.space)
    (hdisj : ∀ a, H_FULL ≤ a → a < H_FULL + n * n * 2 ^ w →
      a < Z_OUT ∨ Z_OUT + 2 ^ (M * t) * 2 ^ (M * t) * (2 * 2 ^ w - 1) ≤ a)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hn_w : ((n + 1 : ℕ) : ℤ) ≤ lim.word)
    (h2Q_w : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word) :
    let nPow : ℕ := 2 ^ (M * t)
    let Q : ℕ := 2 ^ w
    Ends lim Prog dp srExtractRootHistFoldBody
      ⟨frame [(n : ℤ), (nPow : ℤ), (Q : ℤ), (Z_OUT : ℤ), (H_FULL : ℤ)], μ⟩
      (srExtractRootHistFoldSteps n Q)
      fun σ =>
        σ.loc 0 = 0 ∧
        (∀ (v j : Fin n) (δ : ZMod (2 ^ w)),
          σ.mem (H_FULL + (v.val * n + j.val) * Q + δ.val) = (srDemHist inst eyMask w v j δ : ℤ)) ∧
        (∀ a, a < H_FULL ∨ H_FULL + n * n * Q ≤ a → σ.mem a = μ a) := by
  dsimp only
  set nPow := 2 ^ (M * t)
  set Q := 2 ^ w
  set sLen := 2 * Q - 1
  set x := srRootHistInst M t inst eyMask Bd PHI X_OUT Y_OUT Z_OUT
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hnPow_pos : 0 < nPow := Nat.two_pow_pos (M * t)
  have hsLen_pos : 0 < sLen := by omega
  have hlenZ_le_sp : nPow * nPow * sLen ≤ lim.space := by omega
  have hnnQ_le_sp : n * n * Q ≤ lim.space := by omega
  have hnn_le_sp : n * n ≤ lim.space := le_trans (Nat.le_mul_of_pos_right _ hQ_pos) hnnQ_le_sp
  have h2Q_le_sp : 2 * Q - 1 ≤ lim.space := by
    have h1 : 1 * sLen ≤ (nPow * nPow) * sLen := Nat.mul_le_mul_right sLen (Nat.mul_pos hnPow_pos hnPow_pos)
    omega
  have hAC : (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t = nPow := by
    rw [← hM_eq]; simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
  have hZ_len : (incProdList x).length = nPow * nPow * sLen := by
    simp only [incProdList, List.length_map, List.length_range, x, srRootHistInst,
      IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nCU,
      hM_eq, hAC, sLen, Q]
    simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
  have hZ_at : ∀ idx < nPow * nPow * sLen, μ (Z_OUT + idx) = (incProdList x).getD idx 0 := by
    intro idx hidx
    have hidx' : idx < (incProdList x).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
    exact hZ idx hidx'
  let initL : List ℤ := [(n : ℤ), (nPow : ℤ), (Q : ℤ), (Z_OUT : ℤ), (H_FULL : ℤ)]
  change Ends lim Prog dp srExtractRootHistFoldBody ⟨frame initL, μ⟩ (srExtractRootHistFoldSteps n Q) _
  unfold srExtractRootHistFoldBody srExtractRootHistFoldSteps
  refine sr_setThen (sLen : ℤ) ?_
    (by
      have h2q : SrGives lim ⟨frame initL, μ⟩ (v 2 +' v 2) ((2 * Q : ℕ) : ℤ) := by
        rw [show 2 * Q = Q + Q by omega]
        exact sr_gv_addN (sr_gv_var (by simp [initL, frame])) (sr_gv_var (by simp [initL, frame])) (by omega)
      have hsub := sr_gv_subN (a := 2 * Q) (b := 1) h2q (sr_gv_const (c := 1) hw1) (by omega) (by omega)
      simpa [sLen] using hsub) (by light_time)
  set loc1 := Function.update (frame initL) 5 (sLen : ℤ)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  set loc2 := Function.update loc1 6 (0 : ℤ)
  let Iout (vIdx : ℕ) (σ : State) : Prop :=
    vIdx ≤ n ∧ (∀ r < 6, σ.loc r = loc1 r) ∧ σ.loc 6 = (vIdx : ℤ) ∧
    (∀ (v j : Fin n) (δ : ZMod (2 ^ w)), v.val < vIdx →
      σ.mem (H_FULL + (v.val * n + j.val) * Q + δ.val) = (srDemHist inst eyMask w v j δ : ℤ)) ∧
    (∀ a, a < H_FULL ∨ H_FULL + n * n * Q ≤ a → σ.mem a = μ a)
  refine sr_next (n * (80 * (n * Q) + 40 * n + 30) + 10)
    (Ends.mono (T := n * (3 + 1 + (80 * (n * Q) + 40 * n + 26)) + (3 + 1)) (Q := Iout n)
      (Ends.whileConst Iout n (80 * (n * Q) + 40 * n + 26) ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost]))
      (by
        have h1 : 3 + 1 + (80 * (n * Q) + 40 * n + 26) = 80 * (n * Q) + 40 * n + 30 := by omega
        rw [h1]; omega) (fun _ h => h))
    (by
      have h1 : n * (80 * (n * Q) + 40 * n + 30) = 80 * (n * n * Q) + 40 * (n * n) + 30 * n := by ring
      simp only [Expr.cost]; omega) ?_
  · exact ⟨Nat.zero_le _, fun r hr => by simp [loc2, Function.update_of_ne (by omega : r ≠ 6)],
      by simp [loc2], fun _ _ _ h => by omega, fun _ _ => rfl⟩
  · intro vIdx ⟨locv, μv⟩ hvIdx ⟨_, hlocv, h6v, hmemv, hpresv⟩
    dsimp only at hlocv h6v hmemv hpresv
    have h0v : locv 0 = (n : ℤ) := by simpa [loc1, initL, frame] using hlocv 0 (by omega)
    have h1v : locv 1 = (nPow : ℤ) := by simpa [loc1, initL, frame] using hlocv 1 (by omega)
    have h2v : locv 2 = (Q : ℤ) := by simpa [loc1, initL, frame] using hlocv 2 (by omega)
    have h3v : locv 3 = (Z_OUT : ℤ) := by simpa [loc1, initL, frame] using hlocv 3 (by omega)
    have h4v : locv 4 = (H_FULL : ℤ) := by simpa [loc1, initL, frame] using hlocv 4 (by omega)
    have h5v : locv 5 = (sLen : ℤ) := by simpa [loc1] using hlocv 5 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6v, h0v]; omega, ?_⟩
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
    set lv1 := Function.update locv 7 (0 : ℤ)
    let Imid (jIdx : ℕ) (σ : State) : Prop :=
      jIdx ≤ n ∧ (∀ r < 7, σ.loc r = locv r) ∧ σ.loc 7 = (jIdx : ℤ) ∧
      (∀ (v j : Fin n) (δ : ZMod (2 ^ w)), (v.val < vIdx ∨ v.val = vIdx ∧ j.val < jIdx) →
        σ.mem (H_FULL + (v.val * n + j.val) * Q + δ.val) = (srDemHist inst eyMask w v j δ : ℤ)) ∧
      (∀ a, a < H_FULL ∨ H_FULL + n * n * Q ≤ a → σ.mem a = μ a)
    refine sr_next (n * (80 * Q + 40) + 10)
      (Ends.mono (T := n * (3 + 1 + (80 * Q + 36)) + (3 + 1)) (Q := Imid n)
        (Ends.whileConst Imid n (80 * Q + 36) ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost]))
        (by
          have h1 : 3 + 1 + (80 * Q + 36) = 80 * Q + 40 := by omega
          rw [h1]; omega) (fun _ h => h))
      (by
        have h1 : n * (80 * Q + 40) = 80 * (n * Q) + 40 * n := by ring
        simp only [Expr.cost]; omega) ?_
    · exact ⟨Nat.zero_le _, fun r hr => by simp [lv1, Function.update_of_ne (by omega : r ≠ 7)],
        by simp [lv1], fun v j δ h => by
          rcases h with h | ⟨_, h0⟩
          · exact hmemv v j δ h
          · omega, hpresv⟩
    · intro jIdx ⟨locj, μj⟩ hjIdx ⟨_, hlocj, h7j, hmemj, hpresj⟩
      dsimp only at hlocj h7j hmemj hpresj
      have h0j : locj 0 = (n : ℤ) := (hlocj 0 (by omega)).trans h0v
      have h1j : locj 1 = (nPow : ℤ) := (hlocj 1 (by omega)).trans h1v
      have h2j : locj 2 = (Q : ℤ) := (hlocj 2 (by omega)).trans h2v
      have h3j : locj 3 = (Z_OUT : ℤ) := (hlocj 3 (by omega)).trans h3v
      have h4j : locj 4 = (H_FULL : ℤ) := (hlocj 4 (by omega)).trans h4v
      have h5j : locj 5 = (sLen : ℤ) := (hlocj 5 (by omega)).trans h5v
      have h6j : locj 6 = (vIdx : ℤ) := (hlocj 6 (by omega)).trans h6v
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h7j, h0j]; omega, ?_⟩
      set base := (jIdx * nPow + vIdx) * sLen
      have hjv_lt : jIdx * nPow + vIdx < nPow * nPow := by
        have h1 : jIdx < nPow := lt_of_lt_of_le hjIdx hn
        have h2 : vIdx < nPow := lt_of_lt_of_le hvIdx hn
        have h3 := Nat.mul_le_mul_right nPow h1; rw [Nat.succ_mul] at h3; omega
      have hbase_le : base + sLen ≤ nPow * nPow * sLen := by
        have := Nat.mul_le_mul_right sLen hjv_lt; rw [Nat.succ_mul] at this; omega
      have hbase_gv : SrGives lim ⟨locj, μj⟩ ((v 7 *' v 1 +' v 6) *' v 5) (base : ℤ) :=
        sr_gv_mulN (sr_gv_addN (sr_gv_mulN (sr_gv_var h7j) (sr_gv_var h1j) (by
          have : jIdx * nPow ≤ nPow * nPow := Nat.mul_le_mul_right nPow (le_trans hjIdx.le hn)
          have : nPow * nPow ≤ nPow * nPow * sLen := Nat.le_mul_of_pos_right _ hsLen_pos
          omega)) (sr_gv_var h6j) (by
          have : nPow * nPow ≤ nPow * nPow * sLen := Nat.le_mul_of_pos_right _ hsLen_pos
          omega)) (sr_gv_var h5j) (by omega)
      refine sr_setThen (base : ℤ) ?_ hbase_gv (by light_time)
      set lj1 := Function.update locj 8 (base : ℤ)
      refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
      set lj2 := Function.update lj1 9 (0 : ℤ)
      let Iin (dIdx : ℕ) (σ : State) : Prop :=
        dIdx ≤ Q ∧ (∀ r < 9, σ.loc r = lj1 r) ∧ σ.loc 9 = (dIdx : ℤ) ∧
        (∀ (v j : Fin n) (δ : ZMod (2 ^ w)),
          (v.val < vIdx ∨ (v.val = vIdx ∧ j.val < jIdx) ∨ (v.val = vIdx ∧ j.val = jIdx ∧ δ.val < dIdx)) →
          σ.mem (H_FULL + (v.val * n + j.val) * Q + δ.val) = (srDemHist inst eyMask w v j δ : ℤ)) ∧
        (∀ a, a < H_FULL ∨ H_FULL + n * n * Q ≤ a → σ.mem a = μ a)
      refine sr_next (80 * Q + 10)
        (Ends.mono (T := Q * (3 + 1 + 76) + (3 + 1)) (Q := Iin Q)
          (Ends.whileConst Iin Q 76 ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost]))
          (by omega) (fun _ h => h))
        (by simp only [Expr.cost]; omega) ?_
      · exact ⟨Nat.zero_le _, fun r hr => by simp [lj2, Function.update_of_ne (by omega : r ≠ 9)],
          by simp [lj2], fun v j δ h => by
            rcases h with h | h | ⟨_, _, h0⟩
            · exact hmemj v j δ (Or.inl h)
            · exact hmemj v j δ (Or.inr h)
            · omega, hpresj⟩
      · intro dIdx ⟨locd, μd⟩ hdIdx ⟨_, hlocd, h9d, hmemd, hpresd⟩
        dsimp only at hlocd h9d hmemd hpresd
        have h0d : locd 0 = (n : ℤ) := (hlocd 0 (by omega)).trans (by simp [lj1, h0j])
        have h2d : locd 2 = (Q : ℤ) := (hlocd 2 (by omega)).trans (by simp [lj1, h2j])
        have h3d : locd 3 = (Z_OUT : ℤ) := (hlocd 3 (by omega)).trans (by simp [lj1, h3j])
        have h4d : locd 4 = (H_FULL : ℤ) := (hlocd 4 (by omega)).trans (by simp [lj1, h4j])
        have h5d : locd 5 = (sLen : ℤ) := (hlocd 5 (by omega)).trans (by simp [lj1, h5j])
        have h6d : locd 6 = (vIdx : ℤ) := (hlocd 6 (by omega)).trans (by simp [lj1, h6j])
        have h7d : locd 7 = (jIdx : ℤ) := (hlocd 7 (by omega)).trans (by simp [lj1, h7j])
        have h8d : locd 8 = (base : ℤ) := (hlocd 8 (by omega)).trans (by simp [lj1])
        refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h9d, h2d]; omega, ?_⟩
        have hbd1 : base + dIdx < nPow * nPow * sLen := by omega
        have hpres_z1 : μd (Z_OUT + base + dIdx) = μ (Z_OUT + base + dIdx) := by
          apply hpresd; by_contra h; push Not at h
          have := hdisj (Z_OUT + base + dIdx) h.1 h.2; omega
        set v0 := (incProdList x).getD (base + dIdx) 0
        have hz1_eq : μd (Z_OUT + base + dIdx) = v0 := by
          rw [hpres_z1, add_assoc]; exact hZ_at (base + dIdx) hbd1
        set δF : ZMod (2 ^ w) := (dIdx : ZMod (2 ^ w))
        have hδF_val : δF.val = dIdx := by
          dsimp only [δF]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdIdx]
        have hdem_eq : (srDemHist inst eyMask w ⟨vIdx, hvIdx⟩ ⟨jIdx, hjIdx⟩ δF : ℤ) =
            v0 + if dIdx + Q < sLen then (incProdList x).getD (base + dIdx + Q) 0 else 0 := by
          have h := srRootHistInst_eq_demHist (M := M) (t := t) (inst := inst) (eyMask := eyMask)
            (Bd := Bd) (PHI := PHI) (X_OUT := X_OUT) (Y_OUT := Y_OUT) (Z_OUT := Z_OUT)
            (by rw [hM_eq]; exact hn) ⟨vIdx, hvIdx⟩ ⟨jIdx, hjIdx⟩ δF
          rw [hδF_val] at h
          have hbase_eq : (jIdx * x.nAC + vIdx) * (2 * 2 ^ w - 1) + dIdx = base + dIdx := by
            simp only [base, sLen, Q, x, srRootHistInst, IncProdInst.nAC, hAC]
          simpa only [x, v0, sLen, Q, hbase_eq] using h.2.symm
        have hdem_le_n : srDemHist inst eyMask w ⟨vIdx, hvIdx⟩ ⟨jIdx, hjIdx⟩ δF ≤ n := by
          calc srDemHist inst eyMask w ⟨vIdx, hvIdx⟩ ⟨jIdx, hjIdx⟩ δF
              ≤ ∑ _i : Fin n, 1 := by
                unfold srDemHist
                refine Finset.sum_le_sum fun i _ => ?_
                by_cases hm : eyMask i ⟨jIdx, hjIdx⟩ = true
                · rw [if_pos hm]
                  have hsub : ((inst.E ⟨vIdx, hvIdx⟩ i).filter fun d =>
                      ((inst.T i ⟨jIdx, hjIdx⟩ - d).val : ZMod (2 ^ w)) = δF) ⊆
                      {inst.T i ⟨jIdx, hjIdx⟩ - δF} := by
                    intro d hd
                    simp only [Finset.mem_filter, Finset.mem_singleton] at hd ⊢
                    rw [ZMod.natCast_zmod_val] at hd
                    have hsub' := hd.2
                    exact eq_sub_of_add_eq (by rw [← hsub']; ring)
                  exact le_trans (Finset.card_le_card hsub) (by simp)
                · rw [if_neg hm]; exact Nat.zero_le 1
            _ = n := by simp
        have hgetD_nn : ∀ {l : List ℤ}, (∀ v ∈ l, 0 ≤ v) → ∀ k, 0 ≤ l.getD k 0 := by
          intro l hl k; rw [List.getD_eq_getElem?_getD]
          cases h : l[k]? with
          | none => simp
          | some v => exact hl v (List.mem_of_getElem? h)
        have hnn_Z : ∀ idx < nPow * nPow * sLen, 0 ≤ (incProdList x).getD idx 0 := by
          intro idx hidx
          have hidx' : idx < (incProdList x).length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx', Option.getD_some]
          simp only [incProdList, List.getElem_map, List.getElem_range, incProdCoeff]
          apply Finset.sum_nonneg; intro ab _
          apply Finset.sum_nonneg; intro abu _
          apply mul_nonneg
          · unfold incPhi
            apply Finset.prod_nonneg; intro i _
            exact hgetD_nn (by intro v hv; simp [x, srRootHistInst] at hv; omega) _
          · apply Finset.sum_nonneg; intro p _
            split_ifs
            · apply mul_nonneg
              · exact hgetD_nn (by
                  intro v hv; simp only [x, srRootHistInst, List.mem_map] at hv
                  obtain ⟨m, _, rfl⟩ := hv; split_ifs <;> positivity) _
              · exact hgetD_nn (by
                  intro v hv; simp only [x, srRootHistInst, List.mem_map] at hv
                  obtain ⟨m, _, rfl⟩ := hv; split_ifs <;> omega) _
            · exact le_rfl
        have hv0_nn : 0 ≤ v0 := hnn_Z (base + dIdx) hbd1
        have hv0_le : v0 ≤ (n : ℤ) := by
          by_cases hlt : dIdx + Q < sLen
          · have hv1_nn : 0 ≤ (incProdList x).getD (base + dIdx + Q) 0 := hnn_Z (base + dIdx + Q) (by omega)
            rw [if_pos hlt] at hdem_eq; omega
          · rw [if_neg hlt, add_zero] at hdem_eq; omega
        have hz1_addr_gv : SrGives lim ⟨locd, μd⟩ (v 3 +' v 8 +' v 9) ((Z_OUT + base + dIdx : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_addN (sr_gv_var h3d) (sr_gv_var h8d) (by omega)) (sr_gv_var h9d) (by omega)
        refine sr_setThen v0 ?_ (sr_gv_load hz1_addr_gv (by omega) hz1_eq) (by light_time)
        set ld1 := Function.update locd 10 v0
        set finalVal : ℤ := (srDemHist inst eyMask w ⟨vIdx, hvIdx⟩ ⟨jIdx, hjIdx⟩ δF : ℤ)
        let itePost (σ' : State) : Prop :=
          σ'.mem = μd ∧ (∀ r, r ≠ 10 → σ'.loc r = ld1 r) ∧ σ'.loc 10 = finalVal
        refine sr_next 28
          (Ends.ite (Q := itePost) 20 (by
              have : SrGives lim ⟨ld1, μd⟩ (v 9 +' v 2) ((dIdx + Q : ℕ) : ℤ) :=
                sr_gv_addN (sr_gv_var (by simp [ld1, h9d])) (sr_gv_var (by simp [ld1, h2d])) (by omega)
              exact ⟨this.1, trivial⟩)
              (fun hpos => by
                have hlt : dIdx + Q < sLen := by
                  simp only [Cond.Holds, Expr.val, Op.eval, ld1, Function.update_of_ne (by omega : (9 : ℕ) ≠ 10),
                    Function.update_of_ne (by omega : (2 : ℕ) ≠ 10),
                    Function.update_of_ne (by omega : (5 : ℕ) ≠ 10), h9d, h2d, h5d] at hpos
                  omega
                have hbd2 : base + dIdx + Q < nPow * nPow * sLen := by omega
                have hpres_z2 : μd (Z_OUT + base + dIdx + Q) = μ (Z_OUT + base + dIdx + Q) := by
                  apply hpresd; by_contra h; push Not at h
                  have := hdisj (Z_OUT + base + dIdx + Q) h.1 h.2; omega
                have hz2_eq : μd (Z_OUT + base + dIdx + Q) = (incProdList x).getD (base + dIdx + Q) 0 := by
                  rw [hpres_z2, show Z_OUT + base + dIdx + Q = Z_OUT + (base + dIdx + Q) by omega]
                  exact hZ_at (base + dIdx + Q) hbd2
                have hz2_addr : SrGives lim ⟨ld1, μd⟩ (v 3 +' v 8 +' v 9 +' v 2)
                    ((Z_OUT + base + dIdx + Q : ℕ) : ℤ) :=
                  sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp [ld1, h3d]))
                    (sr_gv_var (by simp [ld1, h8d])) (by omega))
                    (sr_gv_var (by simp [ld1, h9d])) (by omega))
                    (sr_gv_var (by simp [ld1, h2d])) (by omega)
                have hfinal_eq : finalVal = v0 + (incProdList x).getD (base + dIdx + Q) 0 :=
                  hdem_eq.trans (by rw [if_pos hlt])
                have hsum_gv : SrGives lim ⟨ld1, μd⟩ (v 10 +' Light.M (v 3 +' v 8 +' v 9 +' v 2)) finalVal := by
                  have hl10 : SrGives lim ⟨ld1, μd⟩ (v 10) v0 := sr_gv_var (by simp [ld1])
                  have hld : SrGives lim ⟨ld1, μd⟩ (Light.M (v 3 +' v 8 +' v 9 +' v 2))
                      ((incProdList x).getD (base + dIdx + Q) 0) :=
                    sr_gv_load hz2_addr (by omega) hz2_eq
                  refine ⟨⟨hl10.1, hld.1, ?_⟩, ?_⟩
                  · dsimp only [Op.eval]; rw [hl10.2, hld.2, ← hfinal_eq]
                    have : (0 : ℤ) ≤ finalVal := Int.natCast_nonneg _
                    rw [abs_of_nonneg this]; omega
                  · exact (congrArg₂ (· + ·) hl10.2 hld.2).trans hfinal_eq.symm
                exact sr_set finalVal ⟨rfl, fun r hr => by simp [Function.update_of_ne hr], by simp⟩
                  hsum_gv (by light_time))
              (fun hneg => by
                have hge : ¬(dIdx + Q < sLen) := by
                  intro hlt; apply hneg
                  simp only [Cond.Holds, Expr.val, Op.eval, ld1, Function.update_of_ne (by omega : (9 : ℕ) ≠ 10),
                    Function.update_of_ne (by omega : (2 : ℕ) ≠ 10),
                    Function.update_of_ne (by omega : (5 : ℕ) ≠ 10), h9d, h2d, h5d]; omega
                have hfinal_eq : finalVal = v0 := hdem_eq.trans (by rw [if_neg hge, add_zero])
                exact Ends.mono (T := 0) (T' := 20) (Ends.skip ⟨rfl, fun _ _ => rfl, by simp [ld1, hfinal_eq]⟩)
                  (by omega) (fun _ h => h))
              (by simp [Cond.cost, Expr.cost])) (by simp only [Expr.cost]; omega) ?_
        rintro ⟨ld2, μd2⟩ ⟨hμd2, hld2_ne, hld2_10⟩; dsimp only at hμd2 hld2_ne hld2_10; subst μd2
        have hdst_lt : (vIdx * n + jIdx) * Q + dIdx < n * n * Q := by
          have h1 : vIdx * n + jIdx < n * n := by
            have := Nat.mul_le_mul_right n hvIdx; rw [Nat.succ_mul] at this; omega
          have := Nat.mul_le_mul_right Q h1; rw [Nat.succ_mul] at this; omega
        have hdst_gv : SrGives lim ⟨ld2, μd⟩ (v 4 +' (v 6 *' v 0 +' v 7) *' v 2 +' v 9)
            ((H_FULL + (vIdx * n + jIdx) * Q + dIdx : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_addN (sr_gv_var ((hld2_ne 4 (by omega)).trans (by simp [ld1, h4d])))
            (sr_gv_mulN (sr_gv_addN (sr_gv_mulN
              (sr_gv_var ((hld2_ne 6 (by omega)).trans (by simp [ld1, h6d])))
              (sr_gv_var ((hld2_ne 0 (by omega)).trans (by simp [ld1, h0d]))) (by
                have : vIdx * n ≤ n * n := Nat.mul_le_mul_right n hvIdx.le; omega))
              (sr_gv_var ((hld2_ne 7 (by omega)).trans (by simp [ld1, h7d]))) (by
                have : vIdx * n + jIdx < n * n := by
                  have := Nat.mul_le_mul_right n hvIdx; rw [Nat.succ_mul] at this; omega
                omega))
              (sr_gv_var ((hld2_ne 2 (by omega)).trans (by simp [ld1, h2d]))) (by omega))
            (by omega))
            (sr_gv_var ((hld2_ne 9 (by omega)).trans (by simp [ld1, h9d]))) (by omega)
        refine sr_storeThen (H_FULL + (vIdx * n + jIdx) * Q + dIdx) finalVal ?_
          ⟨hdst_gv, sr_gv_var hld2_10, by omega⟩ (by light_time)
        refine sr_set ((dIdx + 1 : ℕ) : ℤ) ?_
          (sr_gv_addN (sr_gv_var ((hld2_ne 9 (by omega)).trans (by simp [ld1, h9d])))
            (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
        refine ⟨hdIdx, fun r hr => by
          simp [Function.update_of_ne (by omega : r ≠ 9), hld2_ne r (by omega), ld1,
            Function.update_of_ne (by omega : r ≠ 10), hlocd r hr], by simp, ?_, ?_⟩
        · intro v j δ hcond; dsimp only
          by_cases heq : H_FULL + (v.val * n + j.val) * Q + δ.val = H_FULL + (vIdx * n + jIdx) * Q + dIdx
          · rw [heq, Function.update_self]
            have hv_eq : v.val = vIdx ∧ j.val = jIdx ∧ δ.val = dIdx := by
              have h1 : (v.val * n + j.val) * Q + δ.val = (vIdx * n + jIdx) * Q + dIdx := by omega
              have hd_eq : δ.val = dIdx := by
                have := congrArg (· % Q) h1
                rw [mul_comm _ Q, Nat.mul_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt δ),
                    mul_comm _ Q, Nat.mul_add_mod, Nat.mod_eq_of_lt hdIdx] at this
                exact this
              have hvj_eq : v.val * n + j.val = vIdx * n + jIdx := by
                have := congrArg (· / Q) h1
                rw [mul_comm _ Q, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt (ZMod.val_lt δ), add_zero,
                    mul_comm _ Q, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt hdIdx, add_zero] at this
                exact this
              have hj_eq : j.val = jIdx := by
                have := congrArg (· % n) hvj_eq
                rw [mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt,
                    mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hjIdx] at this
                exact this
              have hv_eq' : v.val = vIdx := by
                have := congrArg (· / n) hvj_eq
                rw [mul_comm _ n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt j.isLt, add_zero,
                    mul_comm _ n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt hjIdx, add_zero] at this
                exact this
              exact ⟨hv_eq', hj_eq, hd_eq⟩
            have hvF : v = ⟨vIdx, hvIdx⟩ := Fin.ext hv_eq.1
            have hjF : j = ⟨jIdx, hjIdx⟩ := Fin.ext hv_eq.2.1
            have hδEq : δ = δF := ZMod.val_injective Q (hv_eq.2.2.trans hδF_val.symm)
            rw [hvF, hjF, hδEq]
          · rw [Function.update_of_ne heq]
            apply hmemd v j δ
            rcases hcond with h | h | ⟨hv, hj, hd⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · by_cases hd_eq : δ.val = dIdx
              · exfalso; apply heq; rw [hv, hj, hd_eq]
              · exact Or.inr (Or.inr ⟨hv, hj, by omega⟩)
        · intro a ha; dsimp only
          rw [Function.update_of_ne (by omega)]; exact hpresd a ha
      · intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h9f, _, _⟩ := hI; dsimp only at hlocf h9f
        have h2f : locf 2 = (Q : ℤ) := (hlocf 2 (by omega)).trans (by simp [lj1, h2j])
        exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h9f, h2f]; omega, hI⟩
      · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
        refine sr_set ((jIdx + 1 : ℕ) : ℤ) ?_
          (sr_gv_addN (sr_gv_var ((hlocf 7 (by omega)).trans (by simp [lj1, h7j])))
            (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
        refine ⟨hjIdx, fun r hr => by
          simp [Function.update_of_ne (by omega : r ≠ 7), hlocf r (by omega), lj1,
            Function.update_of_ne (by omega : r ≠ 8), hlocj r hr], by simp,
          fun v j δ h => hmemf v j δ (by
            rcases h with h | ⟨hv, hj⟩
            · exact Or.inl h
            · by_cases hjeq : j.val = jIdx
              · exact Or.inr (Or.inr ⟨hv, hjeq, ZMod.val_lt δ⟩)
              · exact Or.inr (Or.inl ⟨hv, by omega⟩)), hpresf⟩
    · intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h7f, _, _⟩ := hI; dsimp only at hlocf h7f
      have h0f : locf 0 = (n : ℤ) := (hlocf 0 (by omega)).trans h0v
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h7f, h0f]; omega, hI⟩
    · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
      refine sr_set ((vIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var ((hlocf 6 (by omega)).trans h6v)) (sr_gv_const (c := 1) hw1) (by omega))
        (by light_time)
      refine ⟨hvIdx, fun r hr => by
        simp [Function.update_of_ne (by omega : r ≠ 6), hlocf r (by omega), hlocv r hr], by simp,
        fun v j δ h => hmemf v j δ (by
          by_cases hveq : v.val = vIdx
          · exact Or.inr ⟨hveq, j.isLt⟩
          · exact Or.inl (by omega)), hpresf⟩
  · intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h6f, _, _⟩ := hI; dsimp only at hlocf h6f
    have h0f : locf 0 = (n : ℤ) := by simpa [loc1, initL, frame] using hlocf 0 (by omega)
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6f, h0f]; omega, hI⟩
  · rintro ⟨locf, μf⟩ ⟨_, _, _, hmemf, hpresf⟩; dsimp only at hmemf hpresf
    refine sr_set (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
    exact ⟨by simp, fun v j δ => hmemf v j δ v.isLt, hpresf⟩

/-! ## 2. End-to-End Root Demand-Histogram Driver (`srRootDemHistBody`) -/

/-- Arena for `srRootDemHistBody`: all inputs lie below `PHI`; `PHI`, `X_OUT`, `Y_OUT`, `Z_OUT`,
`ipFr`, `H_FULL` are contiguous and non-overlapping inside `[PHI, limSp)`. -/
structure SrRootHistArena (n M t w totalE limSp : ℕ) where
  E_OFF : ℕ
  E_I : ℕ
  E_D : ℕ
  T_MASKED : ℕ
  PHI : ℕ
  X_OUT : ℕ
  Y_OUT : ℕ
  Z_OUT : ℕ
  ipFr : ℕ
  H_FULL : ℕ
  hin_EO : E_OFF + n + 1 ≤ PHI
  hin_EI : E_I + totalE ≤ PHI
  hin_ED : E_D + totalE ≤ PHI
  hin_TM : T_MASKED + n * n ≤ PHI
  ho1 : PHI + 1 ≤ X_OUT
  ho2 : X_OUT + 2 ^ (M * t) * 2 ^ (M * t) * 2 ^ w ≤ Y_OUT
  ho3 : Y_OUT + 2 ^ (M * t) * 2 ^ (M * t) * 2 ^ w ≤ Z_OUT
  ho4 : Z_OUT + 2 ^ (M * t) * 2 ^ (M * t) * (2 * 2 ^ w - 1) ≤ ipFr
  ho5 : ipFr ≤ H_FULL
  ho6 : H_FULL + n * n * 2 ^ w ≤ limSp

/-- End-to-end root demand-histogram driver (`srRootDemHistBody`).
Args (`0..15`):
`0: n, 1: nPow (= 2^(M*t)), 2: Q (= 2^w), 3: nBlk (= 2^M), 4: t,`
`5: E_OFF, 6: E_I, 7: E_D, 8: T_MASKED, 9: PHI, 10: X_OUT, 11: Y_OUT, 12: Z_OUT, 13: ipFr, 14: H_FULL`. -/
def srRootDemHistBody (iPackX iPackY iHistIP iExtract : ℕ) : Stmt :=
  .call iPackX [v 0, v 1, v 2, v 5, v 6, v 7, v 10] 15 ;;
  .call iPackY [v 0, v 1, v 2, v 8, v 11] 15 ;;
  .store (v 9) (k 1) ;;
  .call iHistIP [v 3, v 3, v 3, k 1, k 1, k 1, v 4, v 2, v 0, v 9, v 10, v 11, v 12, v 13] 15 ;;
  .call iExtract [v 0, v 1, v 2, v 12, v 14] 0

def srRootDemHistSteps (n M t w totalE T_hist : ℕ) : ℕ :=
  srPackRootHistXSteps n (2 ^ (M * t)) (2 ^ w) totalE +
  srPackRootHistYSteps n (2 ^ (M * t)) (2 ^ w) +
  T_hist + srExtractRootHistFoldSteps n (2 ^ w) + 120

theorem srRootDemHist_ends {P_hist R : Program} {iHist T_hist need_hist}
    (hHist : SolvesN incProdTask P_hist iHist T_hist need_hist)
    {lim : Limits} {dp iPackX iPackY iExtract n M t w : ℕ}
    {inst : SrListInst n n n w} {eyMask : Fin n → Fin n → Bool} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ)
    (ar : SrRootHistArena n M t w (csr.eOff n) lim.space)
    (hEO : csr.E_OFF = ar.E_OFF) (hEI : csr.E_I = ar.E_I) (hED : csr.E_D = ar.E_D)
    (hTM : ∀ i j : Fin n, μ (ar.T_MASKED + i.val * n + j.val) =
      if eyMask i j = true then ((inst.T i j).val : ℤ) else -1)
    (hpX : (P_hist ++ R)[iPackX]? = some srPackRootHistXBody)
    (hpY : (P_hist ++ R)[iPackY]? = some srPackRootHistYBody)
    (hpEx : (P_hist ++ R)[iExtract]? = some srExtractRootHistFoldBody)
    (hn1 : 1 ≤ n)
    (hM_eq : (incMixDims [IncFactor.dense 1 1 1 1] M).BC ^ t = 2 ^ (M * t))
    (hM_blk : (incMixDims [IncFactor.dense 1 1 1 1] M).BC = 2 ^ M)
    (hn : n ≤ 2 ^ (M * t))
    (hdp : dp + 1 < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hn_w : ((n + 1 : ℕ) : ℤ) ≤ lim.word)
    (h2Q_w : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hneed : (need_hist (incProdTask.pars
      (srRootHistInst M t inst eyMask n ar.PHI ar.X_OUT ar.Y_OUT ar.Z_OUT))).Ok lim ar.ipFr (dp + 1)) :
    let nPow : ℕ := 2 ^ (M * t)
    let Q : ℕ := 2 ^ w
    let x := srRootHistInst M t inst eyMask n ar.PHI ar.X_OUT ar.Y_OUT ar.Z_OUT
    Ends lim (P_hist ++ R) dp (srRootDemHistBody iPackX iPackY iHist iExtract)
      ⟨frame [(n : ℤ), (nPow : ℤ), (Q : ℤ), ((2 ^ M : ℕ) : ℤ), (t : ℤ),
              (ar.E_OFF : ℤ), (ar.E_I : ℤ), (ar.E_D : ℤ), (ar.T_MASKED : ℤ),
              (ar.PHI : ℤ), (ar.X_OUT : ℤ), (ar.Y_OUT : ℤ), (ar.Z_OUT : ℤ),
              (ar.ipFr : ℤ), (ar.H_FULL : ℤ)], μ⟩
      (srRootDemHistSteps n M t w (csr.eOff n) (T_hist (incProdTask.pars x)))
      fun σ =>
        σ.loc 0 = 0 ∧
        (∀ (v j : Fin n) (δ : ZMod (2 ^ w)),
          σ.mem (ar.H_FULL + (v.val * n + j.val) * Q + δ.val) = (srDemHist inst eyMask w v j δ : ℤ)) ∧
        (∀ a < ar.PHI, σ.mem a = μ a) := by
  dsimp only
  set nPow := 2 ^ (M * t)
  set Q := 2 ^ w
  set P := P_hist ++ R
  set x := srRootHistInst M t inst eyMask n ar.PHI ar.X_OUT ar.Y_OUT ar.Z_OUT
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hnPow_pos : 0 < nPow := Nat.two_pow_pos (M * t)
  have hAB_blk : (incMixDims [IncFactor.dense 1 1 1 1] M).AB = 2 ^ M := by
    rw [← hM_blk]; simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
  have hAC_blk : (incMixDims [IncFactor.dense 1 1 1 1] M).AC = 2 ^ M := by
    rw [← hM_blk]; simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
  have hU_blk : (incMixDims [IncFactor.dense 1 1 1 1] M).ACU = 1 ∧
      (incMixDims [IncFactor.dense 1 1 1 1] M).ABU = 1 ∧
      (incMixDims [IncFactor.dense 1 1 1 1] M).CU = 1 := by
    simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]
  have hAB : (incMixDims [IncFactor.dense 1 1 1 1] M).AB ^ t = nPow := by
    rw [hAB_blk, ← pow_mul]
  have hAC : (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t = nPow := by
    rw [hAC_blk, ← pow_mul]
  have hsp_PHI : ar.PHI < lim.space := by
    have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; omega
  have hsp_X : ar.X_OUT + nPow * nPow * Q ≤ lim.space := by
    dsimp only [nPow, Q]; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; omega
  have hsp_Y : ar.Y_OUT + nPow * nPow * Q ≤ lim.space := by
    dsimp only [nPow, Q]; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; omega
  have hsp_Z : ar.Z_OUT + nPow * nPow * (2 * Q - 1) ≤ lim.space := by
    dsimp only [nPow, Q]; have := ar.ho4; have := ar.ho5; have := ar.ho6; omega
  have hsp_inX : csr.E_OFF + n + 1 ≤ lim.space ∧ csr.E_I + csr.eOff n ≤ lim.space ∧ csr.E_D + csr.eOff n ≤ lim.space := by
    rw [hEO, hEI, hED]
    have := ar.hin_EO; have := ar.hin_EI; have := ar.hin_ED; omega
  have hsp_inY : ar.T_MASKED + n * n ≤ lim.space := by have := ar.hin_TM; omega
  let initL : List ℤ :=
    [(n : ℤ), (nPow : ℤ), (Q : ℤ), ((2 ^ M : ℕ) : ℤ), (t : ℤ),
     (ar.E_OFF : ℤ), (ar.E_I : ℤ), (ar.E_D : ℤ), (ar.T_MASKED : ℤ),
     (ar.PHI : ℤ), (ar.X_OUT : ℤ), (ar.Y_OUT : ℤ), (ar.Z_OUT : ℤ),
     (ar.ipFr : ℤ), (ar.H_FULL : ℤ)]
  change Ends lim P dp (srRootDemHistBody iPackX iPackY iHist iExtract) ⟨frame initL, μ⟩
    (srRootDemHistSteps n M t w (csr.eOff n) (T_hist (incProdTask.pars x))) _
  unfold srRootDemHistBody srRootDemHistSteps
  -- Step 1: pack X_OUT
  have hX_meets : Meets lim P iPackX (dp + 1)
      [(n : ℤ), (nPow : ℤ), (Q : ℤ), (ar.E_OFF : ℤ), (ar.E_I : ℤ), (ar.E_D : ℤ), (ar.X_OUT : ℤ)]
      μ (srPackRootHistXSteps n nPow Q (csr.eOff n))
      (fun _ μ1 => Seg μ1 ar.X_OUT x.X ∧
        ∀ a, a < ar.X_OUT ∨ ar.X_OUT + nPow * nPow * Q ≤ a → μ1 a = μ a) := by
    refine Meets.of_body hpX ?_
    rw [← hEO, ← hEI, ← hED]
    refine (srPackRootHistX_ends (eyMask := eyMask) (Bd := n) (PHI := ar.PHI) (Y_OUT := ar.Y_OUT)
      (Z_OUT := ar.Z_OUT) csr hM_eq hn hsp_inX hsp_X hsw hw1 ?_).mono le_rfl ?_
    · intro a ha1 ha2; rw [hEO, hEI, hED]
      have := ar.hin_EO; have := ar.hin_EI; have := ar.hin_ED; have := ar.ho1; omega
    · intro σ h; exact ⟨h.2.1, h.2.2⟩
  refine Ends.callThen hX_meets ?_
    (by
      refine ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial, ?_⟩
      simp [initL, frame]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, nPow, Q]; omega)
  intro r1 μ1 ⟨hsegX1, hpres1⟩
  set loc1 := Function.update (frame initL) 15 r1
  -- Step 2: pack Y_OUT
  have hTM1 : ∀ i j : Fin n, μ1 (ar.T_MASKED + i.val * n + j.val) =
      if eyMask i j = true then ((inst.T i j).val : ℤ) else -1 := by
    intro i j
    have hij : i.val * n + j.val < n * n := by
      have := Nat.mul_le_mul_right n i.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
    rw [hpres1 _ (Or.inl (by have := ar.hin_TM; have := ar.ho1; omega))]; exact hTM i j
  have hY_meets : Meets lim P iPackY (dp + 1)
      [(n : ℤ), (nPow : ℤ), (Q : ℤ), (ar.T_MASKED : ℤ), (ar.Y_OUT : ℤ)]
      μ1 (srPackRootHistYSteps n nPow Q)
      (fun _ μ2 => Seg μ2 ar.Y_OUT x.Y ∧
        ∀ a, a < ar.Y_OUT ∨ ar.Y_OUT + nPow * nPow * Q ≤ a → μ2 a = μ1 a) := by
    refine Meets.of_body hpY ?_
    refine (srPackRootHistY_ends (inst := inst) (eyMask := eyMask) (Bd := n) (PHI := ar.PHI)
      (X_OUT := ar.X_OUT) (Z_OUT := ar.Z_OUT) hTM1 hM_eq hn hsp_inY hsp_Y hsw hw1 ?_).mono le_rfl ?_
    · intro a ha1 _; right; have := ar.hin_TM; have := ar.ho1; have := ar.ho2; omega
    · intro σ h; exact ⟨h.2.1, h.2.2⟩
  refine Ends.callThen hY_meets ?_
    (by
      refine ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> exact trivial, ?_⟩
      simp [loc1, initL, frame]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, nPow, Q]; omega)
  intro r2 μ2 ⟨hsegY2, hpres2⟩
  set loc2 := Function.update loc1 15 r2
  -- Step 3: store PHI[0] := 1
  refine sr_storeThen ar.PHI (1 : ℤ) ?_
    ⟨sr_gv_var (by simp [loc2, loc1, initL, frame]), sr_gv_const (c := 1) hw1, hsp_PHI⟩
    (by dsimp only [nPow, Q]; light_time)
  set μ3 := Function.update μ2 ar.PHI (1 : ℤ)
  -- Step 4: invoke iHistIP
  have hpre_ip : x.Pre μ3 ar.ipFr := {
    L_pos := hQ_pos
    split := by
      unfold IncPhiSplit
      refine ⟨by simp [x, srRootHistInst, hU_blk.1, incMixUs, IncFactor.mult, IncFactor.dims1, incDimsPow],
        by simp [x, srRootHistInst, hU_blk.2.1, incMixUs, IncFactor.mult, IncFactor.dims1, incDimsPow],
        by simp [x, srRootHistInst, hU_blk.2.2, incMixUs, IncFactor.mult, IncFactor.dims1, incDimsPow],
        fun _ _ _ _ => 1, fun acu hacu abu habu cu hcu => ?_⟩
      simp [x, srRootHistInst, hU_blk.1, hU_blk.2.1, hU_blk.2.2] at hacu habu hcu
      subst hacu habu hcu; simp [x, srRootHistInst, incMixUs, IncFactor.mult]
    lenΦ := by simp [x, srRootHistInst, IncProdInst.lenΦ, hU_blk.1, hU_blk.2.1, hU_blk.2.2]
    lenX := by simp [x, srRootHistInst, IncProdInst.lenX, IncProdInst.nAB, IncProdInst.nAC,
      IncProdInst.nACU, IncProdInst.nABU, hU_blk.1, hU_blk.2.1]
    lenY := by simp [x, srRootHistInst, IncProdInst.lenY, IncProdInst.nBC, IncProdInst.nAB,
      IncProdInst.nABU, hU_blk.2.1]
    binΦ := by intro v hv; simp [x, srRootHistInst] at hv; exact Or.inr hv
    segΦ := fun k hk => by
      simp [x, srRootHistInst] at hk; subst hk; simp [μ3, x, srRootHistInst]
    segX := fun k hk => by
      change μ3 (ar.X_OUT + k) = x.X[k]
      have hk' : k < nPow * nPow * Q := by
        have hlen : x.X.length = nPow * nPow * Q := by
          simp [x, srRootHistInst, hAB, hAC, Q]
        omega
      rw [show μ3 (ar.X_OUT + k) = μ2 (ar.X_OUT + k) from Function.update_of_ne (by have := ar.ho1; omega) _ _,
          hpres2 _ (Or.inl (by dsimp only [nPow, Q] at hk' ⊢; have := ar.ho2; omega))]
      exact hsegX1 k hk
    segY := fun k hk => by
      change μ3 (ar.Y_OUT + k) = x.Y[k]
      rw [show μ3 (ar.Y_OUT + k) = μ2 (ar.Y_OUT + k) from Function.update_of_ne (by have := ar.ho1; have := ar.ho2; omega) _ _]
      exact hsegY2 k hk
    bdX := by
      intro val hval
      dsimp only [x, srRootHistInst] at hval
      rw [List.mem_map] at hval; obtain ⟨k, _, rfl⟩ := hval
      split_ifs with hc
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]
        have hle : ({d ∈ inst.E ⟨k / 2 ^ w % (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t, hc.1⟩
            ⟨k / 2 ^ w / (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t, hc.2⟩ |
            (-d).val = k % 2 ^ w}).card ≤ 1 := by
          have hsub : ({d ∈ inst.E ⟨k / 2 ^ w % (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t, hc.1⟩
              ⟨k / 2 ^ w / (incMixDims [IncFactor.dense 1 1 1 1] M).AC ^ t, hc.2⟩ |
              (-d).val = k % 2 ^ w}) ⊆ {-((k % 2 ^ w : ℕ) : ZMod (2 ^ w))} := by
            intro d hd; simp only [Finset.mem_filter, Finset.mem_singleton] at hd ⊢
            have hneg : -d = ((k % 2 ^ w : ℕ) : ZMod (2 ^ w)) := by
              apply ZMod.val_injective (2 ^ w)
              rw [hd.2, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos w))]
            exact neg_eq_iff_eq_neg.mp hneg
          exact le_trans (Finset.card_le_card hsub) (by simp)
        exact_mod_cast le_trans hle hn1
      · simp
    bdY := by
      intro val hval
      dsimp only [x, srRootHistInst] at hval
      rw [List.mem_map] at hval; obtain ⟨k, _, rfl⟩ := hval
      split_ifs <;> simp <;> exact_mod_cast (by omega : 0 ≤ n ∧ 1 ≤ n).2
    belowΦ := by
      simp only [x, srRootHistInst, IncProdInst.lenΦ, hU_blk.1, hU_blk.2.1, hU_blk.2.2, mul_one]
      have := ar.ho1; have := ar.ho2; have := ar.ho3; omega
    belowX := by
      simp only [x, srRootHistInst, IncProdInst.lenX, IncProdInst.nAB, IncProdInst.nAC,
        IncProdInst.nACU, IncProdInst.nABU, hAB, hAC, hU_blk.1, hU_blk.2.1, one_pow, mul_one]
      dsimp only [nPow]; have := ar.ho2; have := ar.ho3; omega
    belowY := by
      simp only [x, srRootHistInst, IncProdInst.lenY, IncProdInst.nBC, IncProdInst.nAB,
        IncProdInst.nABU, hM_eq, hAB, hU_blk.2.1, one_pow, mul_one]
      dsimp only [nPow]; have := ar.ho3; omega
    belowZ := by
      simp only [x, srRootHistInst, IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC,
        IncProdInst.nACU, IncProdInst.nCU, hM_eq, hAC, hU_blk.1, hU_blk.2.2, one_pow, mul_one]
      dsimp only [nPow]; exact ar.ho4 }
  have hIP_meets : Meets lim P iHist (dp + 1)
      (incProdTask.args x ++ [(ar.ipFr : ℤ)]) μ3 (T_hist (incProdTask.pars x))
      (fun _ μ4 => Seg μ4 ar.Z_OUT (incProdList x) ∧ KeptBut μ3 μ4 ar.ipFr ar.Z_OUT x.lenZ) := by
    obtain ⟨bodyH, hbodyH, hsolH⟩ := hHist
    exact ⟨bodyH, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hbodyH).1]; exact hbodyH,
      hsolH R lim (dp + 1) x μ3 ar.ipFr hpre_ip hneed⟩
  have hargs_ip : (∀ e ∈ [v 3, v 3, v 3, k 1, k 1, k 1, v 4, v 2, v 0, v 9, v 10, v 11, v 12, v 13],
      e.Safe lim ⟨loc2, μ3⟩) ∧
      [v 3, v 3, v 3, k 1, k 1, k 1, v 4, v 2, v 0, v 9, v 10, v 11, v 12, v 13].map (·.val ⟨loc2, μ3⟩) =
      incProdTask.args x ++ [(ar.ipFr : ℤ)] := by
    constructor
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact trivial
      simp [Expr.Safe]; omega
    · simp only [incProdTask, x, srRootHistInst, hM_blk, hAB_blk, hAC_blk, hU_blk.1, hU_blk.2.1, hU_blk.2.2,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true, Q]
      refine ⟨?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [loc2, loc1, initL, frame, Q]
  refine Ends.callThen hIP_meets ?_ hargs_ip (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, nPow, Q]; omega)
  intro r3 μ4 ⟨hsegZ4, hkept4⟩
  set loc3 := Function.update loc2 15 r3
  -- Step 5: extract H_FULL
  have hEx_meets : Meets lim P iExtract (dp + 1)
      [(n : ℤ), (nPow : ℤ), (Q : ℤ), (ar.Z_OUT : ℤ), (ar.H_FULL : ℤ)]
      μ4 (srExtractRootHistFoldSteps n Q)
      (fun r μ5 => r = 0 ∧
        (∀ (v j : Fin n) (δ : ZMod (2 ^ w)),
          μ5 (ar.H_FULL + (v.val * n + j.val) * Q + δ.val) = (srDemHist inst eyMask w v j δ : ℤ)) ∧
        (∀ a, a < ar.H_FULL ∨ ar.H_FULL + n * n * Q ≤ a → μ5 a = μ4 a)) := by
    refine Meets.of_body hpEx ?_
    exact srExtractRootHistFold_ends hM_eq hn hsegZ4 hsp_Z ar.ho6
      (fun a ha1 _ => Or.inr (by have := ar.ho4; have := ar.ho5; omega)) hsw hw1 hn_w h2Q_w
  refine Ends.callLast hEx_meets
    (fun r5 μ5 ⟨hr5, hH5, hpres5⟩ => ?_)
    (by
      refine ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> exact trivial, ?_⟩
      simp [loc3, loc2, loc1, initL, frame]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, nPow, Q]; omega)
  refine ⟨hr5, hH5, fun a ha => ?_⟩
  dsimp only
  have ha_lt_H : a < ar.H_FULL := by
    have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; omega
  have ha_lt_Z : a < ar.Z_OUT := by have := ar.ho1; have := ar.ho2; have := ar.ho3; omega
  have ha_lt_fr : a < ar.ipFr := by have := ar.ho4; omega
  have h43 : μ4 a = μ3 a := hkept4 a ⟨ha_lt_fr, Or.inl ha_lt_Z⟩
  rw [hpres5 a (Or.inl ha_lt_H), h43]
  rw [show μ3 a = μ2 a from Function.update_of_ne (by omega) _ _,
      hpres2 a (Or.inl (by have := ar.ho1; have := ar.ho2; omega)),
      hpres1 a (Or.inl (by have := ar.ho1; omega))]

end APSPResearch.Modular.SharedRows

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
# Shared-Rows Root Primary Static Setup & Raw-Debit Finalizer (`ModSrRootPrimarySetup`)

1. **`srWriteConstListStmt` / `srWriteConstList_ends`**:
   Writes a hardcoded constant `List ℤ` (specifically the constant-size single-block `Φ_block`
   of length `d.ACU * d.ABU * d.CU` depending only on `M`, independent of `n`) into `DST` in
   `O(xs.length)` steps.
2. **`srBuildRootReadsBody` / `srBuildRootReads_ends`**:
   Scans `E_OFF[0..n], E_I, E_D` of `csr : SrListCsr inst μ` to materialize `READ_BLK`,
   `READ_I`, `READ_D` of length `nR = csr.eOff n` in `O(n + csr.eOff n)` steps.
3. **`srBuildRootDonorsBody` / `srBuildRootDonors_ends`**:
   Scans `L_OFF[0..n*n]` of `csr : SrListCsr inst μ` to materialize `DONORS[0..2*nDonors)`
   satisfying `donors.Nodup ∧ ∀ bj, bj ∈ donors ↔ (inst.L bj.1 bj.2).Nonempty` in `O(n^2)` steps.
4. **`srSubAccFromRawBody` / `srSubAccFromRaw_ends`**:
   Subtracts accumulated foreign debits `(ACC_CNT[q], ACC_SUM[q] - ACC_CNT[q])` (converting
   `srExpandCompressedDebitsBody`'s `j + 1` convention to `srCyclicRawAnswer`'s `j` convention)
   from `RAW_OUT[2 * q .. 2 * q + 1]` in `O(nQueries)` steps.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Constant-List Writer (`srWriteConstListStmt`) -/



/-! ## 2. Root Reads Materializer (`srBuildRootReadsBody`) -/

/-- Scans `E_OFF[0..n], E_I, E_D` to write `READ_BLK[p], READ_I[p], READ_D[p]` for `p < csr.eOff n`.
Args (`0..6`): `0: n, 1: E_OFF, 2: E_I, 3: E_D, 4: READ_BLK, 5: READ_I, 6: READ_D`.
Scratch: `7: v, 8: p, 9: pHi`. Returns `csr.eOff n` in `v 0`. -/
def srBuildRootReadsBody : Stmt :=
  .set 7 (k 0) ;;
  .while (v 7 <' v 0)
    (.set 8 (M (v 1 +' v 7)) ;;
     .set 9 (M (v 1 +' v 7 +' k 1)) ;;
     .while (v 8 <' v 9)
       (.store (v 4 +' v 8) (v 7) ;;
        .store (v 5 +' v 8) (M (v 2 +' v 8)) ;;
        .store (v 6 +' v 8) (M (v 3 +' v 8)) ;;
        .set 8 (v 8 +' k 1)) ;;
     .set 7 (v 7 +' k 1)) ;;
  .set 0 (M (v 1 +' v 0))

def srBuildRootReadsSteps (n totalE : ℕ) : ℕ :=
  60 * totalE + 45 * n + 40

theorem srBuildRootReads_ends {lim : Limits} {Prog : Program}
    {dp n w READ_BLK READ_I READ_D : ℕ}
    {inst : SrListInst n n n w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (hsp_in : csr.E_OFF + n + 1 ≤ lim.space ∧ csr.E_I + csr.eOff n ≤ lim.space ∧ csr.E_D + csr.eOff n ≤ lim.space)
    (hsp_out : READ_BLK + csr.eOff n ≤ lim.space ∧ READ_I + csr.eOff n ≤ lim.space ∧ READ_D + csr.eOff n ≤ lim.space)
    (hdisj : ∀ a,
      let outR := (READ_BLK ≤ a ∧ a < READ_BLK + csr.eOff n) ∨
                  (READ_I ≤ a ∧ a < READ_I + csr.eOff n) ∨
                  (READ_D ≤ a ∧ a < READ_D + csr.eOff n)
      let inR := (csr.E_OFF ≤ a ∧ a < csr.E_OFF + n + 1) ∨
                 (csr.E_I ≤ a ∧ a < csr.E_I + csr.eOff n) ∨
                 (csr.E_D ≤ a ∧ a < csr.E_D + csr.eOff n)
      ¬ (outR ∧ inR) ∧
      ¬ ((READ_BLK ≤ a ∧ a < READ_BLK + csr.eOff n) ∧ (READ_I ≤ a ∧ a < READ_I + csr.eOff n)) ∧
      ¬ ((READ_BLK ≤ a ∧ a < READ_BLK + csr.eOff n) ∧ (READ_D ≤ a ∧ a < READ_D + csr.eOff n)) ∧
      ¬ ((READ_I ≤ a ∧ a < READ_I + csr.eOff n) ∧ (READ_D ≤ a ∧ a < READ_D + csr.eOff n)))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    let nR := csr.eOff n
    Ends lim Prog dp srBuildRootReadsBody
      ⟨frame [(n : ℤ), csr.E_OFF, csr.E_I, csr.E_D, READ_BLK, READ_I, READ_D], μ⟩
      (srBuildRootReadsSteps n nR)
      fun σ =>
        σ.loc 0 = (nR : ℤ) ∧
        (∀ v : Fin n, ∀ p, csr.eOff v.val ≤ p → p < csr.eOff (v.val + 1) →
          σ.mem (READ_BLK + p) = (v.val : ℤ) ∧
          σ.mem (READ_I + p) = ((csr.eI p).val : ℤ) ∧
          σ.mem (READ_D + p) = ((csr.eD p).val : ℤ)) ∧
        (∀ a, (a < READ_BLK ∨ READ_BLK + nR ≤ a) →
              (a < READ_I ∨ READ_I + nR ≤ a) →
              (a < READ_D ∨ READ_D + nR ≤ a) → σ.mem a = μ a) := by
  dsimp only
  set nR := csr.eOff n
  let initL : List ℤ := [(n : ℤ), csr.E_OFF, csr.E_I, csr.E_D, READ_BLK, READ_I, READ_D]
  have hnR_le_sp : nR ≤ lim.space := by omega
  have heOff_mono_le : ∀ a b, a ≤ b → b ≤ n → csr.eOff a ≤ csr.eOff b := by
    intro a b hab hb
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases Nat.le_succ_iff.mp hab with hle | rfl
      · exact le_trans (ih hle (by omega)) (csr.heOff_mono b (by omega))
      · exact le_rfl
  have hsum_step : ∑ vIdx ∈ Finset.range n, (4 + (60 * (csr.eOff (vIdx + 1) - csr.eOff vIdx) + 41)) =
      60 * nR + 45 * n := by
    have htele : ∑ vIdx ∈ Finset.range n, (csr.eOff (vIdx + 1) - csr.eOff vIdx) = nR := by
      have h0 : csr.eOff 0 = 0 := csr.heOff_zero
      clear * - h0 heOff_mono_le
      have hrec : ∀ k ≤ n, ∑ vIdx ∈ Finset.range k, (csr.eOff (vIdx + 1) - csr.eOff vIdx) = csr.eOff k := by
        intro k hk; induction k with
        | zero => simp [h0]
        | succ k ih =>
          rw [Finset.sum_range_succ, ih (by omega)]
          have := heOff_mono_le k (k + 1) (by omega) hk; omega
      exact hrec n le_rfl
    have h1 : ∑ vIdx ∈ Finset.range n, (4 + (60 * (csr.eOff (vIdx + 1) - csr.eOff vIdx) + 41)) =
        60 * (∑ vIdx ∈ Finset.range n, (csr.eOff (vIdx + 1) - csr.eOff vIdx)) + 45 * n := by
      rw [Finset.mul_sum]
      calc ∑ vIdx ∈ Finset.range n, (4 + (60 * (csr.eOff (vIdx + 1) - csr.eOff vIdx) + 41))
          = ∑ vIdx ∈ Finset.range n, (60 * (csr.eOff (vIdx + 1) - csr.eOff vIdx) + 45) :=
            Finset.sum_congr rfl fun _ _ => by omega
        _ = (∑ vIdx ∈ Finset.range n, 60 * (csr.eOff (vIdx + 1) - csr.eOff vIdx)) +
            ∑ _vIdx ∈ Finset.range n, 45 := Finset.sum_add_distrib
        _ = _ := by simp [mul_comm]
    rw [h1, htele]
  unfold srBuildRootReadsBody srBuildRootReadsSteps
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  set loc1 := Function.update (frame initL) 7 (0 : ℤ)
  let Iout (vLim : ℕ) (σ : State) : Prop :=
    vLim ≤ n ∧ (∀ r < 7, σ.loc r = frame initL r) ∧ σ.loc 7 = (vLim : ℤ) ∧
    (∀ v : Fin n, v.val < vLim → ∀ p, csr.eOff v.val ≤ p → p < csr.eOff (v.val + 1) →
      σ.mem (READ_BLK + p) = (v.val : ℤ) ∧
      σ.mem (READ_I + p) = ((csr.eI p).val : ℤ) ∧
      σ.mem (READ_D + p) = ((csr.eD p).val : ℤ)) ∧
    (∀ a, (a < READ_BLK ∨ READ_BLK + nR ≤ a) →
          (a < READ_I ∨ READ_I + nR ≤ a) →
          (a < READ_D ∨ READ_D + nR ≤ a) → σ.mem a = μ a)
  refine sr_next (60 * nR + 45 * n + 10)
    ((Ends.while (Q := Iout n) Iout n (fun vIdx => 60 * (csr.eOff (vIdx + 1) - csr.eOff vIdx) + 41) ?_ ?_ ?_).mono
      (by have hc : (v 7 <' v 0).cost = 3 := rfl; simp only [hc, hsum_step]; omega) (fun _ h => h))
    (by simp only [Expr.cost]; omega) ?_
  · exact ⟨Nat.zero_le _, fun r hr => by simp [loc1, Function.update_of_ne (by omega : r ≠ 7)],
      by simp [loc1], fun _ h => by omega, fun _ _ _ _ => rfl⟩
  · intro vIdx ⟨locv, μv⟩ hvIdx ⟨_, hlocv, h7v, hmemv, hpresv⟩
    dsimp only at hlocv h7v hmemv hpresv
    have h0v : locv 0 = (n : ℤ) := by simpa [initL, frame] using hlocv 0 (by omega)
    have h1v : locv 1 = (csr.E_OFF : ℤ) := by simpa [initL, frame] using hlocv 1 (by omega)
    have h2v : locv 2 = (csr.E_I : ℤ) := by simpa [initL, frame] using hlocv 2 (by omega)
    have h3v : locv 3 = (csr.E_D : ℤ) := by simpa [initL, frame] using hlocv 3 (by omega)
    have h4v : locv 4 = (READ_BLK : ℤ) := by simpa [initL, frame] using hlocv 4 (by omega)
    have h5v : locv 5 = (READ_I : ℤ) := by simpa [initL, frame] using hlocv 5 (by omega)
    have h6v : locv 6 = (READ_D : ℤ) := by simpa [initL, frame] using hlocv 6 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h7v, h0v]; omega, ?_⟩
    set pLo := csr.eOff vIdx
    set pHi := csr.eOff (vIdx + 1)
    have hlo_le_hi : pLo ≤ pHi := heOff_mono_le vIdx (vIdx + 1) (by omega) hvIdx
    have hhi_le_nR : pHi ≤ nR := heOff_mono_le (vIdx + 1) n hvIdx le_rfl
    have hkeep_in : ∀ a, ((csr.E_OFF ≤ a ∧ a < csr.E_OFF + n + 1) ∨
        (csr.E_I ≤ a ∧ a < csr.E_I + nR) ∨ (csr.E_D ≤ a ∧ a < csr.E_D + nR)) → μv a = μ a := by
      intro a ha
      apply hpresv a
      · by_contra h; push Not at h; exact (hdisj a).1 ⟨Or.inl h, ha⟩
      · by_contra h; push Not at h; exact (hdisj a).1 ⟨Or.inr (Or.inl h), ha⟩
      · by_contra h; push Not at h; exact (hdisj a).1 ⟨Or.inr (Or.inr h), ha⟩
    have hm_lo : μv (csr.E_OFF + vIdx) = (pLo : ℤ) :=
      (hkeep_in _ (Or.inl ⟨by omega, by omega⟩)).trans (csr.heOff_mem vIdx (by omega))
    have hm_hi : μv (csr.E_OFF + vIdx + 1) = (pHi : ℤ) := by
      rw [show csr.E_OFF + vIdx + 1 = csr.E_OFF + (vIdx + 1) by omega]
      exact (hkeep_in _ (Or.inl ⟨by omega, by omega⟩)).trans (csr.heOff_mem (vIdx + 1) hvIdx)
    refine sr_setThen (pLo : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_var h1v) (sr_gv_var h7v) (by omega)) (by omega) hm_lo) (by light_time)
    set l1 := Function.update locv 8 (pLo : ℤ)
    refine sr_setThen (pHi : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp [l1, h1v]))
        (sr_gv_var (by simp [l1, h7v])) (by omega)) (sr_gv_const (c := 1) hw1) (by omega))
        (by omega) hm_hi) (by light_time)
    set l2 := Function.update l1 9 (pHi : ℤ)
    let Iin (u : ℕ) (σ : State) : Prop :=
      u ≤ pHi - pLo ∧ (∀ r < 8, σ.loc r = locv r) ∧ σ.loc 8 = ((pLo + u : ℕ) : ℤ) ∧ σ.loc 9 = (pHi : ℤ) ∧
      (∀ v : Fin n, v.val < vIdx → ∀ p, csr.eOff v.val ≤ p → p < csr.eOff (v.val + 1) →
        σ.mem (READ_BLK + p) = (v.val : ℤ) ∧ σ.mem (READ_I + p) = ((csr.eI p).val : ℤ) ∧
        σ.mem (READ_D + p) = ((csr.eD p).val : ℤ)) ∧
      (∀ p, pLo ≤ p → p < pLo + u →
        σ.mem (READ_BLK + p) = (vIdx : ℤ) ∧ σ.mem (READ_I + p) = ((csr.eI p).val : ℤ) ∧
        σ.mem (READ_D + p) = ((csr.eD p).val : ℤ)) ∧
      (∀ a, (a < READ_BLK ∨ READ_BLK + nR ≤ a) →
            (a < READ_I ∨ READ_I + nR ≤ a) →
            (a < READ_D ∨ READ_D + nR ≤ a) → σ.mem a = μ a)
    refine sr_next (60 * (pHi - pLo) + 10)
      (Ends.mono (T := (pHi - pLo) * (3 + 1 + 56) + (3 + 1)) (Q := Iin (pHi - pLo))
        (Ends.whileConst Iin (pHi - pLo) 56 ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost]))
        (by omega) (fun _ h => h))
      (by simp only [Expr.cost]; omega) ?_
    · exact ⟨Nat.zero_le _, fun r hr => by simp [l2, l1, Function.update_of_ne (by omega : r ≠ 9),
          Function.update_of_ne (by omega : r ≠ 8)], by simp [l2, l1], by simp [l2],
        hmemv, fun _ h1 h2 => by omega, hpresv⟩
    · intro u ⟨locu, μu⟩ hu ⟨_, hlocu, h8u, h9u, hmem_prev, hmem_cur, hpresu⟩
      dsimp only at hlocu h8u h9u hmem_prev hmem_cur hpresu
      set p := pLo + u
      have hp_lt : p < pHi := by omega
      have hp_nR : p < nR := by omega
      have h2u : locu 2 = (csr.E_I : ℤ) := (hlocu 2 (by omega)).trans h2v
      have h3u : locu 3 = (csr.E_D : ℤ) := (hlocu 3 (by omega)).trans h3v
      have h4u : locu 4 = (READ_BLK : ℤ) := (hlocu 4 (by omega)).trans h4v
      have h5u : locu 5 = (READ_I : ℤ) := (hlocu 5 (by omega)).trans h5v
      have h6u : locu 6 = (READ_D : ℤ) := (hlocu 6 (by omega)).trans h6v
      have h7u : locu 7 = (vIdx : ℤ) := (hlocu 7 (by omega)).trans h7v
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h8u, h9u]; omega, ?_⟩
      have hkeep_u : ∀ a, ((csr.E_I ≤ a ∧ a < csr.E_I + nR) ∨ (csr.E_D ≤ a ∧ a < csr.E_D + nR)) → μu a = μ a := by
        intro a ha
        apply hpresu a
        · by_contra h; push Not at h; exact (hdisj a).1 ⟨Or.inl h, Or.inr ha⟩
        · by_contra h; push Not at h; exact (hdisj a).1 ⟨Or.inr (Or.inl h), Or.inr ha⟩
        · by_contra h; push Not at h; exact (hdisj a).1 ⟨Or.inr (Or.inr h), Or.inr ha⟩
      -- Store READ_BLK[p] := vIdx
      refine sr_storeThen (READ_BLK + p) (vIdx : ℤ) ?_
        ⟨sr_gv_addN (sr_gv_var h4u) (sr_gv_var h8u) (by omega), sr_gv_var h7u, by omega⟩ (by light_time)
      set μu1 := Function.update μu (READ_BLK + p) (vIdx : ℤ)
      -- Store READ_I[p] := E_I[p]
      have hEi_u1 : μu1 (csr.E_I + p) = ((csr.eI p).val : ℤ) := by
        have hne : csr.E_I + p ≠ READ_BLK + p := by
          intro h; exact (hdisj (READ_BLK + p)).1 ⟨Or.inl ⟨by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
        rw [show μu1 (csr.E_I + p) = μu (csr.E_I + p) from Function.update_of_ne hne _ _,
            hkeep_u _ (Or.inl ⟨by omega, by omega⟩)]
        exact (csr.he_mem p hp_nR).1
      refine sr_storeThen (READ_I + p) ((csr.eI p).val : ℤ) ?_
        ⟨sr_gv_addN (sr_gv_var h5u) (sr_gv_var h8u) (by omega),
         sr_gv_load (sr_gv_addN (sr_gv_var h2u) (sr_gv_var h8u) (by omega)) (by omega) hEi_u1,
         by omega⟩ (by light_time)
      set μu2 := Function.update μu1 (READ_I + p) ((csr.eI p).val : ℤ)
      -- Store READ_D[p] := E_D[p]
      have hEd_u2 : μu2 (csr.E_D + p) = ((csr.eD p).val : ℤ) := by
        have hne2 : csr.E_D + p ≠ READ_I + p := by
          intro h; exact (hdisj (READ_I + p)).1 ⟨Or.inr (Or.inl ⟨by omega, by omega⟩), Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
        have hne1 : csr.E_D + p ≠ READ_BLK + p := by
          intro h; exact (hdisj (READ_BLK + p)).1 ⟨Or.inl ⟨by omega, by omega⟩, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
        rw [show μu2 (csr.E_D + p) = μu1 (csr.E_D + p) from Function.update_of_ne hne2 _ _,
            show μu1 (csr.E_D + p) = μu (csr.E_D + p) from Function.update_of_ne hne1 _ _,
            hkeep_u _ (Or.inr ⟨by omega, by omega⟩)]
        exact (csr.he_mem p hp_nR).2
      refine sr_storeThen (READ_D + p) ((csr.eD p).val : ℤ) ?_
        ⟨sr_gv_addN (sr_gv_var h6u) (sr_gv_var h8u) (by omega),
         sr_gv_load (sr_gv_addN (sr_gv_var h3u) (sr_gv_var h8u) (by omega)) (by omega) hEd_u2,
         by omega⟩ (by light_time)
      set μu3 := Function.update μu2 (READ_D + p) ((csr.eD p).val : ℤ)
      refine sr_set ((pLo + (u + 1) : ℕ) : ℤ) ?_
        (by
          have hadd := sr_gv_addN (lim := lim) (σ := ⟨locu, μu3⟩) (sr_gv_var h8u) (sr_gv_const (c := 1) hw1) (by omega)
          rwa [show pLo + u + 1 = pLo + (u + 1) by omega] at hadd) (by light_time)
      have hdisj_BI : ∀ q1 q2, q1 < nR → q2 < nR → READ_BLK + q1 ≠ READ_I + q2 := fun q1 q2 hq1 hq2 h =>
        (hdisj (READ_BLK + q1)).2.1 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      have hdisj_BD : ∀ q1 q2, q1 < nR → q2 < nR → READ_BLK + q1 ≠ READ_D + q2 := fun q1 q2 hq1 hq2 h =>
        (hdisj (READ_BLK + q1)).2.2.1 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      have hdisj_ID : ∀ q1 q2, q1 < nR → q2 < nR → READ_I + q1 ≠ READ_D + q2 := fun q1 q2 hq1 hq2 h =>
        (hdisj (READ_I + q1)).2.2.2 ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      refine ⟨hu, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 8), hlocu r hr],
        by simp, by simp [h9u], ?_, ?_, ?_⟩
      · intro v hv q hq1 hq2; dsimp only
        have hq_lt : q < pLo := lt_of_lt_of_le hq2 (heOff_mono_le (v.val + 1) vIdx hv hvIdx.le)
        have hq_nR : q < nR := by omega
        have hprev := hmem_prev v hv q hq1 hq2
        refine ⟨?_, ?_, ?_⟩
        · simp only [μu3, μu2, μu1, Function.update_of_ne (hdisj_BD q p hq_nR hp_nR),
            Function.update_of_ne (hdisj_BI q p hq_nR hp_nR), Function.update_of_ne (by omega : READ_BLK + q ≠ READ_BLK + p)]
          exact hprev.1
        · simp only [μu3, μu2, μu1, Function.update_of_ne (hdisj_ID q p hq_nR hp_nR),
            Function.update_of_ne (by omega : READ_I + q ≠ READ_I + p),
            Function.update_of_ne (Ne.symm (hdisj_BI p q hp_nR hq_nR))]
          exact hprev.2.1
        · simp only [μu3, μu2, μu1, Function.update_of_ne (by omega : READ_D + q ≠ READ_D + p),
            Function.update_of_ne (Ne.symm (hdisj_ID p q hp_nR hq_nR)),
            Function.update_of_ne (Ne.symm (hdisj_BD p q hp_nR hq_nR))]
          exact hprev.2.2
      · intro q hq1 hq2; dsimp only
        have hq_nR : q < nR := by omega
        by_cases hqp : q = p
        · subst hqp
          refine ⟨?_, ?_, ?_⟩
          · simp only [μu3, μu2, μu1, Function.update_of_ne (hdisj_BD p p hp_nR hp_nR),
              Function.update_of_ne (hdisj_BI p p hp_nR hp_nR), Function.update_self]
          · simp only [μu3, μu2, μu1, Function.update_of_ne (hdisj_ID p p hp_nR hp_nR), Function.update_self]
          · simp only [μu3, Function.update_self]
        · have hcur := hmem_cur q hq1 (by omega)
          refine ⟨?_, ?_, ?_⟩
          · simp only [μu3, μu2, μu1, Function.update_of_ne (hdisj_BD q p hq_nR hp_nR),
              Function.update_of_ne (hdisj_BI q p hq_nR hp_nR), Function.update_of_ne (by omega : READ_BLK + q ≠ READ_BLK + p)]
            exact hcur.1
          · simp only [μu3, μu2, μu1, Function.update_of_ne (hdisj_ID q p hq_nR hp_nR),
              Function.update_of_ne (by omega : READ_I + q ≠ READ_I + p),
              Function.update_of_ne (Ne.symm (hdisj_BI p q hp_nR hq_nR))]
            exact hcur.2.1
          · simp only [μu3, μu2, μu1, Function.update_of_ne (by omega : READ_D + q ≠ READ_D + p),
              Function.update_of_ne (Ne.symm (hdisj_ID p q hp_nR hq_nR)),
              Function.update_of_ne (Ne.symm (hdisj_BD p q hp_nR hq_nR))]
            exact hcur.2.2
      · intro a ha1 ha2 ha3; dsimp only
        simp only [μu3, μu2, μu1, Function.update_of_ne (by omega : a ≠ READ_D + p),
          Function.update_of_ne (by omega : a ≠ READ_I + p),
          Function.update_of_ne (by omega : a ≠ READ_BLK + p)]
        exact hpresu a ha1 ha2 ha3
    · intro ⟨locf, μf⟩ hI; have ⟨_, _, h8f, h9f, _, _, _⟩ := hI; dsimp only at h8f h9f
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h8f, h9f]; omega, hI⟩
    · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, _, hmem_prev, hmem_cur, hpresf⟩
      dsimp only at hlocf hmem_prev hmem_cur hpresf
      refine sr_set ((vIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var ((hlocf 7 (by omega)).trans h7v)) (sr_gv_const (c := 1) hw1) (by omega))
        (by light_time)
      refine ⟨hvIdx, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 7), hlocf r (by omega), hlocv r hr],
        by simp, fun v hv q hq1 hq2 => ?_, hpresf⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
      · exact hmem_prev v hlt q hq1 hq2
      · subst heq; exact hmem_cur q hq1 (by omega)
  · intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h7f, _, _⟩ := hI; dsimp only at hlocf h7f
    have h0f : locf 0 = (n : ℤ) := by simpa [initL, frame] using hlocf 0 (by omega)
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h7f, h0f]; omega, hI⟩
  · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
    have h0f : locf 0 = (n : ℤ) := by simpa [initL, frame] using hlocf 0 (by omega)
    have h1f : locf 1 = (csr.E_OFF : ℤ) := by simpa [initL, frame] using hlocf 1 (by omega)
    have hm_nR : μf (csr.E_OFF + n) = (nR : ℤ) := by
      have hp : μf (csr.E_OFF + n) = μ (csr.E_OFF + n) := by
        apply hpresf
        · by_contra h; push Not at h; exact (hdisj (csr.E_OFF + n)).1 ⟨Or.inl h, Or.inl ⟨by omega, by omega⟩⟩
        · by_contra h; push Not at h; exact (hdisj (csr.E_OFF + n)).1 ⟨Or.inr (Or.inl h), Or.inl ⟨by omega, by omega⟩⟩
        · by_contra h; push Not at h; exact (hdisj (csr.E_OFF + n)).1 ⟨Or.inr (Or.inr h), Or.inl ⟨by omega, by omega⟩⟩
      rw [hp]; exact csr.heOff_mem n le_rfl
    refine sr_set (nR : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_var h1f) (sr_gv_var h0f) (by omega)) (by omega) hm_nR)
      (by light_time)
    exact ⟨by simp, fun v => hmemf v v.isLt, hpresf⟩

/-! ## 3. In-Place Foreign-Debit Subtractor (`srSubAccFromRawBody`) -/

/-- Subtracts accumulated foreign debits `(ACC_CNT[q], ACC_SUM[q] - ACC_CNT[q])` from
`RAW_OUT[2 * q .. 2 * q + 1]` in place in `O(nQueries)` steps.
Args (`0..3`): `0: nQueries, 1: RAW_OUT, 2: ACC_CNT, 3: ACC_SUM`.
Scratch: `4: q, 5: c, 6: s`. -/
def srSubAccFromRawBody : Stmt :=
  .set 4 (k 0) ;;
  .while (v 4 <' v 0)
    (.set 5 (M (v 2 +' v 4)) ;;
     .set 6 (M (v 3 +' v 4) -' v 5) ;;
     .store (v 1 +' k 2 *' v 4) (M (v 1 +' k 2 *' v 4) -' v 5) ;;
     .store (v 1 +' k 2 *' v 4 +' k 1) (M (v 1 +' k 2 *' v 4 +' k 1) -' v 6) ;;
     .set 4 (v 4 +' k 1)) ;;
  .set 0 (v 4)

def srSubAccFromRawSteps (nQueries : ℕ) : ℕ :=
  64 * nQueries + 30

theorem srSubAccFromRaw_ends {lim : Limits} {Prog : Program}
    {dp nQueries RAW_OUT ACC_CNT ACC_SUM : ℕ} {μ : ℕ → ℤ}
    (rawCnt rawSum accCnt accSum : Fin nQueries → ℤ)
    (hRAW : ∀ q : Fin nQueries, μ (RAW_OUT + 2 * q.val) = rawCnt q ∧ μ (RAW_OUT + 2 * q.val + 1) = rawSum q)
    (hCNT : ∀ q : Fin nQueries, μ (ACC_CNT + q.val) = accCnt q)
    (hSUM : ∀ q : Fin nQueries, μ (ACC_SUM + q.val) = accSum q)
    (hsp_R : RAW_OUT + 2 * nQueries ≤ lim.space)
    (hsp_C : ACC_CNT + nQueries ≤ lim.space) (hsp_S : ACC_SUM + nQueries ≤ lim.space)
    (hdisj : ∀ a, RAW_OUT ≤ a → a < RAW_OUT + 2 * nQueries →
      (a < ACC_CNT ∨ ACC_CNT + nQueries ≤ a) ∧ (a < ACC_SUM ∨ ACC_SUM + nQueries ≤ a))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw2 : (2 : ℤ) ≤ lim.word)
    (hwb : ∀ q : Fin nQueries,
      |accSum q - accCnt q| ≤ lim.word ∧
      |rawCnt q - accCnt q| ≤ lim.word ∧
      |rawSum q - (accSum q - accCnt q)| ≤ lim.word) :
    Ends lim Prog dp srSubAccFromRawBody
      ⟨frame [(nQueries : ℤ), RAW_OUT, ACC_CNT, ACC_SUM], μ⟩
      (srSubAccFromRawSteps nQueries)
      fun σ =>
        σ.loc 0 = (nQueries : ℤ) ∧
        (∀ q : Fin nQueries,
          σ.mem (RAW_OUT + 2 * q.val) = rawCnt q - accCnt q ∧
          σ.mem (RAW_OUT + 2 * q.val + 1) = rawSum q - (accSum q - accCnt q)) ∧
        (∀ a, a < RAW_OUT ∨ RAW_OUT + 2 * nQueries ≤ a → σ.mem a = μ a) := by
  let initL : List ℤ := [(nQueries : ℤ), RAW_OUT, ACC_CNT, ACC_SUM]
  unfold srSubAccFromRawBody srSubAccFromRawSteps
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  set loc1 := Function.update (frame initL) 4 (0 : ℤ)
  let I (qIdx : ℕ) (σ : State) : Prop :=
    qIdx ≤ nQueries ∧ (∀ r < 4, σ.loc r = frame initL r) ∧ σ.loc 4 = (qIdx : ℤ) ∧
    (∀ q : Fin nQueries,
      σ.mem (RAW_OUT + 2 * q.val) = (if q.val < qIdx then rawCnt q - accCnt q else rawCnt q) ∧
      σ.mem (RAW_OUT + 2 * q.val + 1) = (if q.val < qIdx then rawSum q - (accSum q - accCnt q) else rawSum q)) ∧
    (∀ a, a < RAW_OUT ∨ RAW_OUT + 2 * nQueries ≤ a → σ.mem a = μ a)
  refine sr_next (64 * nQueries + 10)
    (Ends.mono (T := nQueries * (3 + 1 + 60) + (3 + 1)) (Q := I nQueries)
      (Ends.whileConst I nQueries 60 ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost]))
      (by omega) (fun _ h => h))
    (by simp only [Expr.cost]; omega) ?_
  · exact ⟨Nat.zero_le _, fun r hr => by simp [loc1, Function.update_of_ne (by omega : r ≠ 4)],
      by simp [loc1], fun q => by simpa using hRAW q, fun _ _ => rfl⟩
  · intro qIdx ⟨locq, μq⟩ hqIdx ⟨_, hlocq, h4q, hmemq, hpresq⟩
    dsimp only at hlocq h4q hmemq hpresq
    have h0q : locq 0 = (nQueries : ℤ) := by simpa [initL, frame] using hlocq 0 (by omega)
    have h1q : locq 1 = (RAW_OUT : ℤ) := by simpa [initL, frame] using hlocq 1 (by omega)
    have h2q : locq 2 = (ACC_CNT : ℤ) := by simpa [initL, frame] using hlocq 2 (by omega)
    have h3q : locq 3 = (ACC_SUM : ℤ) := by simpa [initL, frame] using hlocq 3 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h4q, h0q]; omega, ?_⟩
    let qF : Fin nQueries := ⟨qIdx, hqIdx⟩
    have hC_pres : μq (ACC_CNT + qIdx) = accCnt qF := by
      rw [hpresq (ACC_CNT + qIdx) (by by_contra h; push Not at h; have := (hdisj _ h.1 h.2).1; omega)]
      exact hCNT qF
    have hS_pres : μq (ACC_SUM + qIdx) = accSum qF := by
      rw [hpresq (ACC_SUM + qIdx) (by by_contra h; push Not at h; have := (hdisj _ h.1 h.2).2; omega)]
      exact hSUM qF
    refine sr_setThen (accCnt qF) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_var h2q) (sr_gv_var h4q) (by omega)) (by omega) hC_pres)
      (by light_time)
    set l1 := Function.update locq 5 (accCnt qF)
    have hsub1 : SrGives lim ⟨l1, μq⟩ (M (v 3 +' v 4) -' v 5) (accSum qF - accCnt qF) := by
      have h3_1 : l1 3 = (ACC_SUM : ℤ) := by simp [l1, h3q]
      have h4_1 : l1 4 = (qIdx : ℤ) := by simp [l1, h4q]
      have hld := sr_gv_load (lim := lim) (σ := ⟨l1, μq⟩)
        (sr_gv_addN (lim := lim) (sr_gv_var h3_1) (sr_gv_var h4_1) (by omega))
        (by omega) hS_pres
      have hv5 : SrGives lim ⟨l1, μq⟩ (v 5) (accCnt qF) := sr_gv_var (by simp [l1])
      refine ⟨⟨hld.1, hv5.1, ?_⟩, ?_⟩
      · dsimp only [Op.eval]; rw [hld.2, hv5.2]; exact (hwb qF).1
      · exact congrArg₂ (· - ·) hld.2 hv5.2
    refine sr_setThen (accSum qF - accCnt qF) ?_ hsub1 (by light_time)
    set l2 := Function.update l1 6 (accSum qF - accCnt qF)
    have h2q_addr : SrGives lim ⟨l2, μq⟩ (v 1 +' k 2 *' v 4) ((RAW_OUT + 2 * qIdx : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var (by simp [l2, l1, h1q]))
        (sr_gv_mulN (sr_gv_const (c := 2) hw2) (sr_gv_var (by simp [l2, l1, h4q])) (by omega)) (by omega)
    have hraw0 : μq (RAW_OUT + 2 * qIdx) = rawCnt qF := by
      have := (hmemq qF).1; simp [qF] at this; exact this
    have hsubC : SrGives lim ⟨l2, μq⟩ (M (v 1 +' k 2 *' v 4) -' v 5) (rawCnt qF - accCnt qF) := by
      have hld := sr_gv_load h2q_addr (by omega) hraw0
      have hv5 : SrGives lim ⟨l2, μq⟩ (v 5) (accCnt qF) := sr_gv_var (by simp [l2, l1])
      refine ⟨⟨hld.1, hv5.1, ?_⟩, ?_⟩
      · dsimp only [Op.eval]; rw [hld.2, hv5.2]; exact (hwb qF).2.1
      · exact congrArg₂ (· - ·) hld.2 hv5.2
    refine sr_storeThen (RAW_OUT + 2 * qIdx) (rawCnt qF - accCnt qF) ?_
      ⟨h2q_addr, hsubC, by omega⟩ (by light_time)
    set μq1 := Function.update μq (RAW_OUT + 2 * qIdx) (rawCnt qF - accCnt qF)
    have h2q1_addr : SrGives lim ⟨l2, μq1⟩ (v 1 +' k 2 *' v 4 +' k 1) ((RAW_OUT + 2 * qIdx + 1 : ℕ) : ℤ) :=
      sr_gv_addN
        (sr_gv_addN (sr_gv_var (by simp [l2, l1, h1q]))
          (sr_gv_mulN (sr_gv_const (c := 2) hw2) (sr_gv_var (by simp [l2, l1, h4q])) (by omega)) (by omega))
        (sr_gv_const (c := 1) (by omega)) (by omega)
    have hraw1 : μq1 (RAW_OUT + 2 * qIdx + 1) = rawSum qF := by
      rw [show μq1 (RAW_OUT + 2 * qIdx + 1) = μq (RAW_OUT + 2 * qIdx + 1) from Function.update_of_ne (by omega) _ _]
      have := (hmemq qF).2; simp [qF] at this; exact this
    have hsubS : SrGives lim ⟨l2, μq1⟩ (M (v 1 +' k 2 *' v 4 +' k 1) -' v 6)
        (rawSum qF - (accSum qF - accCnt qF)) := by
      have hld := sr_gv_load h2q1_addr (by omega) hraw1
      have hv6 : SrGives lim ⟨l2, μq1⟩ (v 6) (accSum qF - accCnt qF) := sr_gv_var (by simp [l2])
      refine ⟨⟨hld.1, hv6.1, ?_⟩, ?_⟩
      · dsimp only [Op.eval]; rw [hld.2, hv6.2]; exact (hwb qF).2.2
      · exact congrArg₂ (· - ·) hld.2 hv6.2
    refine sr_storeThen (RAW_OUT + 2 * qIdx + 1) (rawSum qF - (accSum qF - accCnt qF)) ?_
      ⟨h2q1_addr, hsubS, by omega⟩ (by light_time)
    set μq2 := Function.update μq1 (RAW_OUT + 2 * qIdx + 1) (rawSum qF - (accSum qF - accCnt qF))
    refine sr_set ((qIdx + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var (by simp [l2, l1, h4q])) (sr_gv_const (c := 1) (by omega)) (by omega))
      (by light_time)
    refine ⟨hqIdx, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 4), l2,
        Function.update_of_ne (by omega : r ≠ 6), l1, Function.update_of_ne (by omega : r ≠ 5), hlocq r hr],
      by simp, ?_, ?_⟩
    · intro q; dsimp only
      by_cases hqeq : q.val = qIdx
      · have hqF : q = qF := Fin.ext hqeq
        subst hqF
        refine ⟨?_, ?_⟩
        · simp only [μq2, μq1, Function.update_of_ne (by omega : RAW_OUT + 2 * qF.val ≠ RAW_OUT + 2 * qIdx + 1),
            qF, Function.update_self, Nat.lt_succ_self, ↓reduceIte]
        · simp only [μq2, qF, Function.update_self, Nat.lt_succ_self, ↓reduceIte]
      · refine ⟨?_, ?_⟩
        · simp only [μq2, μq1, Function.update_of_ne (by omega : RAW_OUT + 2 * q.val ≠ RAW_OUT + 2 * qIdx + 1),
            Function.update_of_ne (by omega : RAW_OUT + 2 * q.val ≠ RAW_OUT + 2 * qIdx)]
          rw [(hmemq q).1]; by_cases hlt : q.val < qIdx
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · have hge : ¬(q.val < qIdx + 1) := by omega
            simp [hlt, hge]
        · simp only [μq2, μq1, Function.update_of_ne (by omega : RAW_OUT + 2 * q.val + 1 ≠ RAW_OUT + 2 * qIdx + 1),
            Function.update_of_ne (by omega : RAW_OUT + 2 * q.val + 1 ≠ RAW_OUT + 2 * qIdx)]
          rw [(hmemq q).2]; by_cases hlt : q.val < qIdx
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · have hge : ¬(q.val < qIdx + 1) := by omega
            simp [hlt, hge]
    · intro a ha; dsimp only
      simp only [μq2, μq1, Function.update_of_ne (by omega : a ≠ RAW_OUT + 2 * qIdx + 1),
        Function.update_of_ne (by omega : a ≠ RAW_OUT + 2 * qIdx)]
      exact hpresq a ha
  · intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h4f, _, _⟩ := hI; dsimp only at hlocf h4f
    have h0f : locf 0 = (nQueries : ℤ) := by simpa [initL, frame] using hlocf 0 (by omega)
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h4f, h0f]; omega, hI⟩
  · rintro ⟨locf, μf⟩ ⟨_, _, h4f, hmemf, hpresf⟩; dsimp only at h4f hmemf hpresf
    refine sr_set (nQueries : ℤ) ?_ (sr_gv_var h4f) (by light_time)
    exact ⟨by simp, fun q => by simpa [q.isLt] using hmemf q, hpresf⟩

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
# Shared-Rows Full-Scale Root Primary Tally Driver & Asymptotic Assembly (`ModSrRootPrimary`)

This top-level module provides:
1.
2. **`srRootPrimary_asymptotic_total_le`**:
   Combines all 4 asymptotic root primary cost components (dense demand histogram, outer-bin
   primary incidence products, 6-family compressed child debits + direct tail, and `O(polylog n)`
   oracle-free recovery rounds) into a single `≤ C * n ^ (srCeilExp + ε)` bound!
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light Filter

/-! ## 1. Full-Scale Root Primary `SrTallySpec` Driver (`srRootPrimaryTallyBody`) -/

/-- Static 7-word context block at `TALLY_CTX` for `srRootPrimaryTallyBody`:
- `0: R` (number of active root reads `≤ n^2`),
- `1: BDESC_BASE` (outer-bin 56-word descriptor array),
- `2: RDESC_BASE` (compressed foreign-tuple 80-word debit descriptor array),
- `3: RAW_OUT` (`2 * R * 2^B` words for raw/net `(cnt, sum)`),
- `4: ACC_CNT` (`R * 2^B` words for accumulated foreign debit counts),
- `5: ACC_SUM` (`R * 2^B` words for accumulated foreign debit `(j + 1)`-sums),
- `6: NPIECES_CELL` (1-word cell where `iPlan` writes `nPieces`). -/
structure SrRootPrimaryTallyCtx (R B : ℕ) where
  TALLY_CTX : ℕ
  BDESC_BASE : ℕ
  RDESC_BASE : ℕ
  RAW_OUT : ℕ
  ACC_CNT : ℕ
  ACC_SUM : ℕ
  NPIECES_CELL : ℕ

/-- **Full-Scale Root Primary `SrTallySpec` Body (`srRootPrimaryTallyBody`)**:
Entry locals (`SrTallySpec` contract): `0: TALLY_CTX, 1: nPools, 2: POOL_IN, 3: BUCKETS`.
Scratch: `4: R, 5: nBinOuter, 6: nPieces, 7: nQueries, 8: ret`.
1. Calls `iPlan [TALLY_CTX, nPools, POOL_IN]` → materializes `BDESC_BASE`, `RDESC_BASE`,
   `POINT_PHASE`, zeroes `ACC_CNT`/`ACC_SUM`, writes `nPieces` to `NPIECES_CELL`, returns `nBinOuter`.
2. Calls `iBins [nBinOuter, BDESC_BASE]` (`srRootPrimaryBinsBody`) → fills `RAW_OUT` with
   masked `own + foreign` sums (`srCyclicRawAnswer_eq_own_add_foreign_of_suffix`).
3. Calls `iDebits [nPieces, RDESC_BASE]` (`srRootAllDebitsLoopBody`) → accumulates exact
   foreign debits into `(ACC_CNT, ACC_SUM)`.
4. Calls `iSubAcc [R * nPools, RAW_OUT, ACC_CNT, ACC_SUM]` (`srSubAccFromRawBody`) →
   subtracts foreign debits from `RAW_OUT` in place.
5. Calls `iAdapt [R, nPools, RAW_OUT, BUCKETS]` (`srAdaptBucketsBody`) → writes 3-word
   `[r, bucketCount, bucketSum]` records into `BUCKETS`! -/
def srRootPrimaryTallyBody (iPlan iBins iDebits iSubAcc iAdapt : ℕ) : Stmt :=
  .set 4 (M (v 0)) ;;
  .set 7 (v 4 *' v 1) ;;
  .call iPlan [v 0, v 1, v 2] 5 ;;
  .set 6 (M (M (v 0 +' k 6))) ;;
  .call iBins [v 5, M (v 0 +' k 1)] 8 ;;
  .call iDebits [v 6, M (v 0 +' k 2)] 8 ;;
  .set 9 (M (v 0 +' k 3)) ;;
  .call iSubAcc [v 7, v 9, M (v 0 +' k 4), M (v 0 +' k 5)] 8 ;;
  .call iAdapt [v 4, v 1, v 9, v 3] 0

def srRootPrimaryTallySteps (R nPools tPlan tBins tDebits : ℕ) : ℕ :=
  tPlan + tBins + tDebits + srSubAccFromRawSteps (R * nPools) + srAdaptBucketsSteps R nPools + 180

/-- Modular contract for the per-tally dynamic planner `iPlan` inside `srRootPrimaryTallyBody`:
given `POOL_IN` encoding `p : ℕ → Fin nPools`, materializes `nBinOuter` outer-bin descriptors at
`BDESC_BASE` and `nPieces` compressed foreign-tuple debit descriptors at `RDESC_BASE` (storing
`nPieces` at `NPIECES_CELL`), such that running `iBins` followed by `iDebits` produces `rawCnt`,
`rawSum`, `accCnt`, `accSum` whose difference equals exact `(bucketCount allSols p, bucketSum allSols p)`!
Call depths are bounded by `dmax` (`dp ≤ dmax`): the planner's own resources are sized for the
factory depth, so an unbounded `dp` (only `dp + 2 ≤ lim.depth`) made the contract false. -/
def SrRootPrimaryPlanSpec (lim : Limits) (Prog : Program) (iPlan iBins iDebits : ℕ)
    {R n B : ℕ} (ctx : SrRootPrimaryTallyCtx R B)
    (allSols : Fin R → Finset ℕ) (tPlan tBins tDebits : ℕ)
    (tallyStatic tallyOut : ℕ → Prop) (μ₀ : ℕ → ℤ) (dmax : ℕ) : Prop :=
  ∀ (dp : ℕ) (_hdp : dp + 2 ≤ lim.depth) (_hdmax : dp ≤ dmax) (nPools : ℕ) (_hnP : 0 < nPools) (_hnP_le : nPools ≤ 2 ^ B)
    (POOL_IN : ℕ) (p : ℕ → Fin nPools) (μ : ℕ → ℤ),
    (∀ a, tallyStatic a → μ a = μ₀ a) →
    (∀ u < n, μ (POOL_IN + u) = ((p u).val : ℤ)) →
    (POOL_IN + n ≤ lim.space) →
    (∀ a, POOL_IN ≤ a ∧ a < POOL_IN + n → ¬ tallyOut a) →
    Meets lim Prog iPlan (dp + 1) [(ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ)] μ tPlan
      fun rBins μ1 =>
        ∃ (nBinOuter nPieces : ℕ)
          (rawCnt rawSum accCnt accSum : Fin (R * nPools) → ℤ),
          rBins = (nBinOuter : ℤ) ∧
          μ1 ctx.NPIECES_CELL = (nPieces : ℤ) ∧
          (∀ a, tallyStatic a → μ1 a = μ₀ a) ∧
          (∀ a, ¬ tallyOut a → μ1 a = μ a) ∧
          Meets lim Prog iBins (dp + 1) [(nBinOuter : ℤ), (ctx.BDESC_BASE : ℤ)] μ1 tBins
            (fun _ μ2 =>
              (∀ a, tallyStatic a → μ2 a = μ₀ a) ∧
              (∀ a, ¬ tallyOut a → μ2 a = μ a) ∧
              Meets lim Prog iDebits (dp + 1) [(nPieces : ℤ), (ctx.RDESC_BASE : ℤ)] μ2 tDebits
                (fun _ μ3 =>
                  (∀ q : Fin (R * nPools),
                    μ3 (ctx.RAW_OUT + 2 * q.val) = rawCnt q ∧
                    μ3 (ctx.RAW_OUT + 2 * q.val + 1) = rawSum q ∧
                    μ3 (ctx.ACC_CNT + q.val) = accCnt q ∧
                    μ3 (ctx.ACC_SUM + q.val) = accSum q ∧
                    |accSum q - accCnt q| ≤ lim.word ∧
                    |rawCnt q - accCnt q| ≤ lim.word ∧
                    |rawSum q - (accSum q - accCnt q)| ≤ lim.word) ∧
                  (∀ (r : Fin R) (a : Fin nPools),
                    have hq : r.val * nPools + a.val < R * nPools := by
                      have := Nat.mul_le_mul_right nPools r.isLt; rw [Nat.succ_mul] at this; omega
                    let q : Fin (R * nPools) := ⟨r.val * nPools + a.val, hq⟩
                    rawCnt q - accCnt q = (bucketCount allSols p r a : ℤ) ∧
                    rawSum q - (accSum q - accCnt q) = (bucketSum allSols p r a : ℤ)) ∧
                  (∀ a, tallyStatic a → μ3 a = μ₀ a) ∧
                  (∀ a, ¬ tallyOut a → μ3 a = μ a)))

theorem srRootPrimaryTally_spec {lim : Limits} {Prog : Program}
    {iPlan iBins iDebits iSubAcc iAdapt R n B tPlan tBins tDebits dmax : ℕ}
    (ctx : SrRootPrimaryTallyCtx R B)
    (allSols : Fin R → Finset ℕ) (BUCKETS : ℕ)
    (tallyStatic tallyOut : ℕ → Prop) (μ₀ : ℕ → ℤ)
    (hpSub : Prog[iSubAcc]? = some srSubAccFromRawBody)
    (hpAdapt : Prog[iAdapt]? = some srAdaptBucketsBody)
    (hPlan : SrRootPrimaryPlanSpec lim Prog iPlan iBins iDebits (n := n) ctx allSols tPlan tBins tDebits tallyStatic tallyOut μ₀ dmax)
    (hdmax : dmax + 2 ≤ lim.depth)
    (hctx_static : ∀ k < 7, tallyStatic (ctx.TALLY_CTX + k))
    (hctx_mem :
      μ₀ (ctx.TALLY_CTX + 0) = (R : ℤ) ∧
      μ₀ (ctx.TALLY_CTX + 1) = (ctx.BDESC_BASE : ℤ) ∧
      μ₀ (ctx.TALLY_CTX + 2) = (ctx.RDESC_BASE : ℤ) ∧
      μ₀ (ctx.TALLY_CTX + 3) = (ctx.RAW_OUT : ℤ) ∧
      μ₀ (ctx.TALLY_CTX + 4) = (ctx.ACC_CNT : ℤ) ∧
      μ₀ (ctx.TALLY_CTX + 5) = (ctx.ACC_SUM : ℤ) ∧
      μ₀ (ctx.TALLY_CTX + 6) = (ctx.NPIECES_CELL : ℤ))
    (hsp_ctx : ctx.TALLY_CTX + 7 ≤ lim.space)
    (hsp_np : ctx.NPIECES_CELL < lim.space)
    (hsp_raw : ctx.RAW_OUT + 2 * (R * 2 ^ B) ≤ lim.space)
    (hsp_cnt : ctx.ACC_CNT + R * 2 ^ B ≤ lim.space)
    (hsp_sum : ctx.ACC_SUM + R * 2 ^ B ≤ lim.space)
    (hsp_b : BUCKETS + 3 * (R * 2 ^ B) ≤ lim.space)
    (hraw_in_out : ∀ a, ctx.RAW_OUT ≤ a → a < ctx.RAW_OUT + 2 * (R * 2 ^ B) → tallyOut a)
    (hbuck_in_out : ∀ a, BUCKETS ≤ a → a < BUCKETS + 3 * (R * 2 ^ B) → tallyOut a)
    (hdisj_ra : ∀ a, ctx.RAW_OUT ≤ a → a < ctx.RAW_OUT + 2 * (R * 2 ^ B) →
      (a < ctx.ACC_CNT ∨ ctx.ACC_CNT + R * 2 ^ B ≤ a) ∧
      (a < ctx.ACC_SUM ∨ ctx.ACC_SUM + R * 2 ^ B ≤ a))
    (hdisj_rb : ctx.RAW_OUT + 2 * (R * 2 ^ B) ≤ BUCKETS ∨ BUCKETS + 3 * (R * 2 ^ B) ≤ ctx.RAW_OUT)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw6 : (6 : ℤ) ≤ lim.word)
    (hw_R : (R : ℤ) ≤ lim.word) :
    SrTallySpec lim Prog (srRootPrimaryTallyBody iPlan iBins iDebits iSubAcc iAdapt)
      n B allSols ctx.TALLY_CTX BUCKETS
      (srRootPrimaryTallySteps R (2 ^ B) tPlan tBins tDebits)
      tallyStatic tallyOut μ₀ (lim.depth - dmax) := by
  intro dp hdp' nPools hnP hnP_le POOL_IN p μ hstat hpool hsp_pool hdisj_pool
  have hdp : dp + 2 ≤ lim.depth := by omega
  have hdpm : dp ≤ dmax := by omega
  clear hdp'
  have hRnP_le : R * nPools ≤ R * 2 ^ B := Nat.mul_le_mul_left R hnP_le
  have hRnP_sp : R * nPools ≤ lim.space := by omega
  let initL : List ℤ := [(ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BUCKETS : ℤ)]
  unfold srRootPrimaryTallyBody srRootPrimaryTallySteps
  have hctx0 : μ ctx.TALLY_CTX = (R : ℤ) := by
    simpa using (hstat (ctx.TALLY_CTX + 0) (hctx_static 0 (by omega))).trans hctx_mem.1
  refine sr_setThen (R : ℤ) ?_
    (sr_gv_load (sr_gv_var (by simp [initL, frame])) (by omega) hctx0) (by light_time)
  set l1 := Function.update (frame initL) 4 (R : ℤ)
  refine sr_setThen ((R * nPools : ℕ) : ℤ) ?_
    (sr_gv_mulN (sr_gv_var (by simp [l1])) (sr_gv_var (by simp [l1, initL, frame])) (by omega)) (by light_time)
  set l2 := Function.update l1 7 ((R * nPools : ℕ) : ℤ)
  -- Step 1: call iPlan
  have hPlan_m := hPlan dp hdp hdpm nPools hnP hnP_le POOL_IN p μ hstat hpool hsp_pool hdisj_pool
  refine Ends.callThen hPlan_m ?_
    ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl <;> exact trivial,
     by simp [l2, l1, initL, frame]⟩ (by omega)
    (by
      have hs1 : srSubAccFromRawSteps (R * nPools) ≤ srSubAccFromRawSteps (R * 2 ^ B) := by
        unfold srSubAccFromRawSteps; omega
      have hs2 : srAdaptBucketsSteps R nPools ≤ srAdaptBucketsSteps R (2 ^ B) := by
        unfold srAdaptBucketsSteps; omega
      simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro rBins μ1 ⟨nBinOuter, nPieces, rawCnt, rawSum, accCnt, accSum, hrBins, hnp1, hstat1, hpres1, hBins_m⟩
  set l3 := Function.update l2 5 rBins
  -- Load nPieces = M[M[TALLY_CTX + 6]]
  have hctx6 : μ1 (ctx.TALLY_CTX + 6) = (ctx.NPIECES_CELL : ℤ) :=
    (hstat1 (ctx.TALLY_CTX + 6) (hctx_static 6 (by omega))).trans hctx_mem.2.2.2.2.2.2
  have hnp_gv : SrGives lim ⟨l3, μ1⟩ (M (M (v 0 +' k 6))) (nPieces : ℤ) :=
    sr_gv_load (sr_gv_load (sr_gv_addN (sr_gv_var (by simp [l3, l2, l1, initL, frame]))
      (sr_gv_const (c := 6) hw6) (by omega)) (by omega) hctx6) hsp_np hnp1
  refine sr_setThen (nPieces : ℤ) ?_ hnp_gv (by light_time)
  set l4 := Function.update l3 6 (nPieces : ℤ)
  -- Step 2: call iBins
  have hctx1 : μ1 (ctx.TALLY_CTX + 1) = (ctx.BDESC_BASE : ℤ) :=
    (hstat1 (ctx.TALLY_CTX + 1) (hctx_static 1 (by omega))).trans hctx_mem.2.1
  have hbdesc_gv : SrGives lim ⟨l4, μ1⟩ (M (v 0 +' k 1)) (ctx.BDESC_BASE : ℤ) :=
    sr_gv_load (sr_gv_addN (sr_gv_var (by simp [l4, l3, l2, l1, initL, frame]))
      (sr_gv_const (c := 1) (by omega)) (by omega)) (by omega) hctx1
  refine Ends.callThen hBins_m ?_
    ⟨fun e he => by
      simp at he; rcases he with rfl | rfl
      · exact trivial
      · exact hbdesc_gv.1,
     by rw [List.map_cons, List.map_cons, List.map_nil, hbdesc_gv.2]; simp [Expr.val, l4, l3, hrBins]⟩ (by omega)
    (by
      have hs1 : srSubAccFromRawSteps (R * nPools) ≤ srSubAccFromRawSteps (R * 2 ^ B) := by
        unfold srSubAccFromRawSteps; omega
      have hs2 : srAdaptBucketsSteps R nPools ≤ srAdaptBucketsSteps R (2 ^ B) := by
        unfold srAdaptBucketsSteps; omega
      simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro rB μ2 ⟨hstat2, hpres2, hDeb_m⟩
  set l5 := Function.update l4 8 rB
  -- Step 3: call iDebits
  have hctx2 : μ2 (ctx.TALLY_CTX + 2) = (ctx.RDESC_BASE : ℤ) :=
    (hstat2 (ctx.TALLY_CTX + 2) (hctx_static 2 (by omega))).trans hctx_mem.2.2.1
  have hrdesc_gv : SrGives lim ⟨l5, μ2⟩ (M (v 0 +' k 2)) (ctx.RDESC_BASE : ℤ) :=
    sr_gv_load (sr_gv_addN (sr_gv_var (by simp [l5, l4, l3, l2, l1, initL, frame]))
      (sr_gv_const (c := 2) (by omega)) (by omega)) (by omega) hctx2
  refine Ends.callThen hDeb_m ?_
    ⟨fun e he => by
      simp at he; rcases he with rfl | rfl
      · exact trivial
      · exact hrdesc_gv.1,
     by rw [List.map_cons, List.map_cons, List.map_nil, hrdesc_gv.2]; simp [Expr.val, l5, l4]⟩ (by omega)
    (by
      have hs1 : srSubAccFromRawSteps (R * nPools) ≤ srSubAccFromRawSteps (R * 2 ^ B) := by
        unfold srSubAccFromRawSteps; omega
      have hs2 : srAdaptBucketsSteps R nPools ≤ srAdaptBucketsSteps R (2 ^ B) := by
        unfold srAdaptBucketsSteps; omega
      simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro rD μ3 ⟨hraw3, hdiff3, hstat3, hpres3⟩
  set l6 := Function.update l5 8 rD
  -- Cache RAW_OUT into v 9
  have hctx3 : μ3 (ctx.TALLY_CTX + 3) = (ctx.RAW_OUT : ℤ) :=
    (hstat3 (ctx.TALLY_CTX + 3) (hctx_static 3 (by omega))).trans hctx_mem.2.2.2.1
  have hraw_gv : SrGives lim ⟨l6, μ3⟩ (M (v 0 +' k 3)) (ctx.RAW_OUT : ℤ) :=
    sr_gv_load (sr_gv_addN (sr_gv_var (by simp [l6, l5, l4, l3, l2, l1, initL, frame]))
      (sr_gv_const (c := 3) (by omega)) (by omega)) (by omega) hctx3
  refine sr_setThen (ctx.RAW_OUT : ℤ) ?_ hraw_gv (by light_time)
  set l6' := Function.update l6 9 (ctx.RAW_OUT : ℤ)
  -- Step 4: call iSubAcc
  have hctx4 : μ3 (ctx.TALLY_CTX + 4) = (ctx.ACC_CNT : ℤ) :=
    (hstat3 (ctx.TALLY_CTX + 4) (hctx_static 4 (by omega))).trans hctx_mem.2.2.2.2.1
  have hctx5 : μ3 (ctx.TALLY_CTX + 5) = (ctx.ACC_SUM : ℤ) :=
    (hstat3 (ctx.TALLY_CTX + 5) (hctx_static 5 (by omega))).trans hctx_mem.2.2.2.2.2.1
  have hcnt_gv : SrGives lim ⟨l6', μ3⟩ (M (v 0 +' k 4)) (ctx.ACC_CNT : ℤ) :=
    sr_gv_load (sr_gv_addN (sr_gv_var (by simp [l6', l6, l5, l4, l3, l2, l1, initL, frame]))
      (sr_gv_const (c := 4) (by omega)) (by omega)) (by omega) hctx4
  have hsum_gv : SrGives lim ⟨l6', μ3⟩ (M (v 0 +' k 5)) (ctx.ACC_SUM : ℤ) :=
    sr_gv_load (sr_gv_addN (sr_gv_var (by simp [l6', l6, l5, l4, l3, l2, l1, initL, frame]))
      (sr_gv_const (c := 5) (by omega)) (by omega)) (by omega) hctx5
  have hSub_m : Meets lim Prog iSubAcc (dp + 1)
      [((R * nPools : ℕ) : ℤ), (ctx.RAW_OUT : ℤ), (ctx.ACC_CNT : ℤ), (ctx.ACC_SUM : ℤ)]
      μ3 (srSubAccFromRawSteps (R * nPools))
      (fun _ μ4 =>
        (∀ q : Fin (R * nPools),
          μ4 (ctx.RAW_OUT + 2 * q.val) = rawCnt q - accCnt q ∧
          μ4 (ctx.RAW_OUT + 2 * q.val + 1) = rawSum q - (accSum q - accCnt q)) ∧
        (∀ a, a < ctx.RAW_OUT ∨ ctx.RAW_OUT + 2 * (R * nPools) ≤ a → μ4 a = μ3 a)) := by
    refine Meets.of_body hpSub ?_
    exact (srSubAccFromRaw_ends rawCnt rawSum accCnt accSum
      (fun q => ⟨(hraw3 q).1, (hraw3 q).2.1⟩) (fun q => (hraw3 q).2.2.1) (fun q => (hraw3 q).2.2.2.1)
      (by omega) (by omega) (by omega)
      (fun a ha1 ha2 => by
        have h := hdisj_ra a ha1 (by omega)
        exact ⟨h.1.imp id (by omega), h.2.imp id (by omega)⟩)
      hsw (by omega) (fun q => ⟨(hraw3 q).2.2.2.2.1, (hraw3 q).2.2.2.2.2.1, (hraw3 q).2.2.2.2.2.2⟩)).mono
      le_rfl (fun σ h => ⟨h.2.1, h.2.2⟩)
  refine Ends.callThen hSub_m ?_
    ⟨fun e he => by
      simp at he; rcases he with rfl | rfl | rfl | rfl
      · exact trivial
      · exact trivial
      · exact hcnt_gv.1
      · exact hsum_gv.1,
     by rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hcnt_gv.2, hsum_gv.2]
        simp [Expr.val, l6', l6, l5, l4, l3, l2]⟩ (by omega)
    (by
      have hs1 : srSubAccFromRawSteps (R * nPools) ≤ srSubAccFromRawSteps (R * 2 ^ B) := by
        unfold srSubAccFromRawSteps; omega
      have hs2 : srAdaptBucketsSteps R nPools ≤ srAdaptBucketsSteps R (2 ^ B) := by
        unfold srAdaptBucketsSteps; omega
      simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro rS μ4 ⟨hraw4, hpres4⟩
  set l7 := Function.update l6' 8 rS
  -- Step 5: call iAdapt
  have hAd_m : Meets lim Prog iAdapt (dp + 1)
      [(R : ℤ), (nPools : ℤ), (ctx.RAW_OUT : ℤ), (BUCKETS : ℤ)]
      μ4 (srAdaptBucketsSteps R nPools)
      (fun _ μ5 =>
        (∀ (r : Fin R) (a : Fin nPools),
          let base := BUCKETS + 3 * (r.val * nPools + a.val)
          μ5 base = (r.val : ℤ) ∧
          μ5 (base + 1) = (bucketCount allSols p r a : ℤ) ∧
          μ5 (base + 2) = (bucketSum allSols p r a : ℤ)) ∧
        (∀ a, a < BUCKETS ∨ BUCKETS + 3 * (R * nPools) ≤ a → μ5 a = μ4 a)) := by
    refine Meets.of_body hpAdapt ?_
    refine (srAdaptBuckets_ends
      (fun r a => (bucketCount allSols p r a : ℤ))
      (fun r a => (bucketSum allSols p r a : ℤ))
      (fun r a => by
        have hq : r.val * nPools + a.val < R * nPools := by
          have := Nat.mul_le_mul_right nPools r.isLt; rw [Nat.succ_mul] at this; omega
        let q : Fin (R * nPools) := ⟨r.val * nPools + a.val, hq⟩
        have hd := hdiff3 r a
        have hr := hraw4 q
        exact ⟨hr.1.trans hd.1, hr.2.trans hd.2⟩)
      (by omega) (by omega) hsw (by omega) hw_R
      (hdisj_rb.imp (by omega) (by omega))).mono
      le_rfl (fun σ h => ⟨h.1, h.2⟩)
  refine Ends.callLast hAd_m (fun _ μ5 ⟨hbuck5, hpres5⟩ => ⟨hbuck5, fun a ha => ?_⟩)
    ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl | rfl <;> exact trivial,
     by simp [l7, l6', l6, l5, l4, l3, l2, l1, initL, frame]⟩ (by omega)
    (by
      have hs1 : srSubAccFromRawSteps (R * nPools) ≤ srSubAccFromRawSteps (R * 2 ^ B) := by
        unfold srSubAccFromRawSteps; omega
      have hs2 : srAdaptBucketsSteps R nPools ≤ srAdaptBucketsSteps R (2 ^ B) := by
        unfold srAdaptBucketsSteps; omega
      simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  have hnb : a < BUCKETS ∨ BUCKETS + 3 * (R * nPools) ≤ a := by
    by_contra h; push Not at h; exact ha (hbuck_in_out a h.1 (by omega))
  have hnr : a < ctx.RAW_OUT ∨ ctx.RAW_OUT + 2 * (R * nPools) ≤ a := by
    by_contra h; push Not at h; exact ha (hraw_in_out a h.1 (by omega))
  dsimp only
  rw [hpres5 a hnb, hpres4 a hnr, hpres3 a ha]

/-! ## 2. Master Asymptotic Root Primary Total Cost Absorption -/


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
# Transposed Root Debit CSR Extractor Stages 1 & 2 (`ModSrRootDebitFixTE`)

- `srRootTransposedChildInst`: pure-math transposed compressed root child `SrListInst R_rect J_rect I_slab w`.
- `srRootTransposedLOff`: prefix offsets for the transposed receiver `L`-array (`≤ 1` per cell).
- `srListCsr_of_mem_eq`: transports `SrListCsr inst μ` across memory-preserving updates.
- `srExtractRootTStmt` / `srExtractRootT_ends`: Stage 1 (`T_OUT[j' * I_slab + i']`, `O(J_rect * I_slab)`).
- `srExtractRootEStmt` / `srExtractRootE_ends`: Stage 2 (transposed donor `E` + per-cell `E_CELL_OFF`,
  `O(R_rect * J_rect + totalE)`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Pure-Math Transposed Child Instance & Offset Functions -/

/-- Transposed compressed root child `SrListInst R_rect J_rect I_slab w`:
donor completions sit on the `E`-side (`numI = J_rect`, `capA = capA_child`),
and receiver entries sit on the `L`-side (`numJ = I_slab`, `capB = inst.capA`). -/
def srRootTransposedChildInst {numR numI numJ w R_rect I_slab J_rect : ℕ}
    (inst : SrListInst numR numI numJ w)
    (vRMap : Fin R_rect → Fin numR)
    (iMap : Fin I_slab → Fin numI) (hiMap_inj : Function.Injective iMap)
    (jMap : Fin J_rect → Fin numJ)
    (vDMap : Fin R_rect → Fin J_rect → Fin numR)
    (pred : Fin R_rect → Fin J_rect → Bool)
    (delta : Fin R_rect → Fin J_rect → ZMod (2 ^ w))
    (capA_child : ℕ)
    (hcapA_child : ∀ r' : Fin R_rect,
      (∑ j' : Fin J_rect, if pred r' j' then (inst.L (vDMap r' j') (jMap j')).card else 0) ≤ capA_child) :
    SrListInst R_rect J_rect I_slab w :=
  srListTranspose (srExtractedChildInst inst vRMap iMap hiMap_inj jMap vDMap pred delta capA_child hcapA_child)

/-- Prefix offsets `lOff'` for the transposed receiver `L`-array (`R_rect * I_slab` cells,
each of size `≤ 1` since `∀ v i, (inst.E v i).card ≤ 1` at the root). -/
def srRootTransposedLOff {numR numI numJ w R_rect I_slab : ℕ}
    (inst : SrListInst numR numI numJ w)
    (vRMap : Fin R_rect → Fin numR) (iMap : Fin I_slab → Fin numI) (idx : ℕ) : ℕ :=
  ∑ k ∈ Finset.range idx,
    if hk : k < R_rect * I_slab then
      let hI : 0 < I_slab := Nat.pos_of_ne_zero fun h0 => by
        have := Nat.lt_of_lt_of_eq hk (by rw [h0, mul_zero]); omega
      let r' : Fin R_rect := ⟨k / I_slab, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hk (Nat.mul_comm _ _))⟩
      let i' : Fin I_slab := ⟨k % I_slab, Nat.mod_lt _ hI⟩
      if (inst.E (vRMap r') (iMap i')).Nonempty then 1 else 0
    else 0





/-- Transport `SrListCsr inst μ` to `μ'` whenever `μ'` agrees with `μ` on all 6 CSR arrays. -/
def srListCsr_of_mem_eq {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ μ' : ℕ → ℤ} (csr : SrListCsr inst μ)
    (hT : ∀ a, csr.T_TAB ≤ a → a < csr.T_TAB + numI * numJ → μ' a = μ a)
    (hEO : ∀ a, csr.E_OFF ≤ a → a < csr.E_OFF + numR + 1 → μ' a = μ a)
    (hEI : ∀ a, csr.E_I ≤ a → a < csr.E_I + csr.eOff numR → μ' a = μ a)
    (hED : ∀ a, csr.E_D ≤ a → a < csr.E_D + csr.eOff numR → μ' a = μ a)
    (hLO : ∀ a, csr.L_OFF ≤ a → a < csr.L_OFF + numR * numJ + 1 → μ' a = μ a)
    (hLV : ∀ a, csr.L_VAL ≤ a → a < csr.L_VAL + csr.lOff (numR * numJ) → μ' a = μ a) :
    SrListCsr inst μ' where
  T_TAB := csr.T_TAB; E_OFF := csr.E_OFF; E_I := csr.E_I; E_D := csr.E_D
  L_OFF := csr.L_OFF; L_VAL := csr.L_VAL
  eOff := csr.eOff; eI := csr.eI; eD := csr.eD; lOff := csr.lOff
  hT i j := by
    have := Nat.mul_le_mul_right numJ i.isLt; rw [Nat.succ_mul] at this; have := j.isLt
    exact (hT _ (by omega) (by omega)).trans (csr.hT i j)
  heOff_zero := csr.heOff_zero; heOff_mono := csr.heOff_mono
  heOff_mem v hv := (hEO _ (by omega) (by omega)).trans (csr.heOff_mem v hv)
  he_mem p hp := ⟨(hEI _ (by omega) (by omega)).trans (csr.he_mem p hp).1,
    (hED _ (by omega) (by omega)).trans (csr.he_mem p hp).2⟩
  he_sound := csr.he_sound; he_nodup := csr.he_nodup; he_complete := csr.he_complete
  hlOff_zero := csr.hlOff_zero; hlOff_mono := csr.hlOff_mono
  hlOff_mem idx hidx := (hLO _ (by omega) (by omega)).trans (csr.hlOff_mem idx hidx)
  hl_len := csr.hl_len
  hl_sorted v j p₁ p₂ h1 h2 h3 := by
    have hvj : v.val * numJ + j.val + 1 ≤ numR * numJ := by
      have := Nat.mul_le_mul_right numJ v.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
    have hle := csr.lOff_mono_le hvj le_rfl
    rw [hLV _ (by omega) (by omega), hLV _ (by omega) (by omega)]
    exact csr.hl_sorted v j p₁ p₂ h1 h2 h3
  hl_mem_iff v j l := by
    have hvj : v.val * numJ + j.val + 1 ≤ numR * numJ := by
      have := Nat.mul_le_mul_right numJ v.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
    have hle := csr.lOff_mono_le hvj le_rfl
    rw [csr.hl_mem_iff v j l]; constructor <;> rintro ⟨p, h1, h2, h3⟩ <;> refine ⟨p, h1, h2, ?_⟩
    · exact (hLV _ (by omega) (by omega)).trans h3
    · exact (hLV _ (by omega) (by omega)).symm.trans h3


/-! ## 2. Stage 1: Transposed `T_OUT[j' * I_slab + i'] = T_IN[I_MAP[i'] * numJ + J_MAP[j']]` -/



/-! ## 3. Stage 2: Transposed `E`-Side (Donor Completions + Per-Cell Offsets `E_CELL_OFF`) -/



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Root Primary Rounded Site-Count Convergence (`ModSrRootPrimaryMask2Sub`)

1. **Concrete `Fin 12` / `Fin 5` Mask-Section Accessors & `decide +kernel` Soundness**:
   - Extracts the 12 fixed masks (`srRootF_mask`, `srRootF_quota`, `srRootF_weight`) and 5 omitted
     masks (`srRootO_mask`, `srRootO_quota`, `srRootO_weight`) of `srContactPrimary.masks`.
   - Proves `srRootPrimary_quota_den_dvd` (all 17 quota denominators divide `srRootQuotaDen = 10^14`),
     `srRootF_eval_eq_sums` and `srRootO_eval_eq_sums` connecting `srRootF_eval` / `srRootO_eval`
     exact `jointVals` (`O_f, O_o`) and `sepVals` (`D_f, D_o`) to finite `Fin 12` / `Fin 5` sums
     over single-power `srThetaNums 17`.
2. **Exact-Scale Rounded Site-Count Moment Bounds (`srRootF_joint_prod_le`, `srRootF_sep_perm_le`,
   `srRootO_joint_prod_le`, `srRootO_sep_perm_le`)**:
   - At any scale `M_blk = K * 10^14` (`K ≥ 1`), the rounded integer site counts
     `mF_i = (M_blk * qF_i.num.toNat) / qF_i.den`, `mO_j = (M_blk * qO_j.num.toNat) / qO_j.den`
     satisfy `(mF_i : ℚ) / M_blk = qF_i` and `(mO_j : ℚ) / M_blk = qO_j` exactly.
   - Using `srLg_sound` and `srTilted_perm_avg_le`, proves that the site-product joint moment
     bound is `≤ 2 ^ (-M_blk * O_f(u))` (resp. `2 ^ (-M_blk * O_o(u))`) and the uniform
     permutation-averaged separated moment bound is `≤ (M_F + 1)^12 * 2 ^ (-M_blk * D_f(u))`
     (resp. `(M_O + 1)^5 * 2 ^ (-M_blk * D_o(u))`).
3. **Deliverable 1 (`srRootPrimary_rounded_quota_ok`)**:
   - For any `δ > 0`, chooses a sufficiently large fixed integer block size `M_blk = K * 10^14`
     so that all polynomial overhead log-losses `12 * log₂(M_F + 1) / M_blk`,
     `5 * log₂(M_O + 1) / M_blk`, and `log₂(C_blk) / M_blk` are `< δ`, preserving all strict
     margins of `srCheckPrimary` (`srContactMargin`)!
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## 1. Elementary `srLg` Inversion, Histogram Assignment & `log₂(A * x + 1) / x < δ` -/

lemma srDiv_le_two_rpow_neg_srLg {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (2 : ℝ) ^ (-(srLg (b / a) : ℝ)) := by
  have hv : (0 : ℚ) < b / a := div_pos hb ha
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hlg := srLg_sound hv
  have hpow : (2 : ℝ) ^ (srLg (b / a) : ℝ) ≤ ((b / a : ℚ) : ℝ) := by
    calc (2 : ℝ) ^ (srLg (b / a) : ℝ)
        ≤ (2 : ℝ) ^ (Real.logb 2 ((b / a : ℚ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlg
      _ = ((b / a : ℚ) : ℝ) :=
          Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hv)
  have hba : ((b / a : ℚ) : ℝ) = (b : ℝ) / (a : ℝ) := by push_cast; rfl
  rw [hba] at hpow
  rw [Real.rpow_neg (by norm_num)]
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hpow
  simpa [inv_div] using hinv




/-! ## 2. Concrete `Fin 12` / `Fin 5` Mask-Section Accessors for `srContactPrimary` -/

/-- Exact common denominator `10^14` for all 17 quota weights in `srContactPrimary.masks`. -/
def srRootQuotaDen : ℕ := 10 ^ 14

/-- Fixed-section mask `i : Fin 12` of `srContactPrimary`. -/
def srRootF_mask (i : Fin 12) : ℕ :=
  (srContactPrimary.masks.quotaF.getD i.val (0, 0)).1

/-- Fixed-section rational quota weight `i : Fin 12` of `srContactPrimary`. -/
def srRootF_quota (i : Fin 12) : ℚ :=
  (srContactPrimary.masks.quotaF.getD i.val (0, 0)).2

/-- Omitted-section mask `j : Fin 5` of `srContactPrimary`. -/
def srRootO_mask (j : Fin 5) : ℕ :=
  (srContactPrimary.masks.quotaO.getD j.val (0, 0)).1

/-- Omitted-section rational quota weight `j : Fin 5` of `srContactPrimary`. -/
def srRootO_quota (j : Fin 5) : ℚ :=
  (srContactPrimary.masks.quotaO.getD j.val (0, 0)).2








/-- Rounded integer site count for fixed mask `i : Fin 12` at scale `M_blk`. -/
def srRootF_count (M_blk : ℕ) (i : Fin 12) : ℕ :=
  (M_blk * (srRootF_quota i).num.toNat) / (srRootF_quota i).den

/-- Rounded integer site count for omitted mask `j : Fin 5` at scale `M_blk`. -/
def srRootO_count (M_blk : ℕ) (j : Fin 5) : ℕ :=
  (M_blk * (srRootO_quota j).num.toNat) / (srRootO_quota j).den

/-- Total fixed sites `mF(M_blk) = ∑ i, srRootF_count M_blk i`. -/
def srRootF_total (M_blk : ℕ) : ℕ :=
  ∑ i : Fin 12, srRootF_count M_blk i

/-- Total omitted sites `mO(M_blk) = ∑ j, srRootO_count M_blk j`. -/
def srRootO_total (M_blk : ℕ) : ℕ :=
  ∑ j : Fin 5, srRootO_count M_blk j




/-! ## 3. Exact Scale Ratios & Rounded Site-Count Moment Bounds -/












/-! ## 4. Deliverable 1: Rounded Site-Count Convergence (`srRootPrimary_rounded_quota_ok`) -/

/-- Uniform per-block constant overhead `C_blk(M_blk) = 408 * (mF + 1)^12 * (mO + 1)^5` covering
all 6 tuple classes simultaneously. -/
def srRootBlkConst (M_blk : ℕ) : ℝ :=
  408 * ((srRootF_total M_blk + 1 : ℕ) : ℝ) ^ 12 * ((srRootO_total M_blk + 1 : ℕ) : ℝ) ^ 5



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Root Primary Single-Block Component Existence (`ModSrRootPrimaryMask2Blk`)

1. Exact 6-class intercept bridge (`srRootClassPower`, `srRootClassPenalty`, `srRootClassScore`,
   `srRootClassIntercept`, `srRootPrimary_param_props`, `srRootClass_rate_ok`),
2. Deterministic single-block component existence (`srRootBlk_TF_exists`,
   `srRootBlk_TO_quarter_exists`, `srRootBlk_TFO_exists`, `srRootBlk_sepF_exists`,
   `srRootBlk_sepO_exists`),
3. Block bit-width & `ZMod 17`-dimension helpers (`srBlkBits`, `srBlkDim17`,
   `srBlkDim17_bounds`, `srBlkDim17_pos`, `srBlkBits_lt_of_rat_lt`, `srBlkBits_add_lt`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## 1. Exact 6-Class Intercept Bridge to `srIntercepts` & `srRoot_sixClass_rate_le` -/

/-- Moment exponent `u_c` for each of the 6 root tuple classes (`srContactPrimary.powers`). -/
def srRootClassPower : SrTupleClass → ℚ
  | .SN => srRoot_uHi
  | .DN => srRoot_uHi
  | .SK => srRoot_uLo
  | .DK => srRoot_uLo
  | .DS => srRoot_uHi
  | .DD => srRoot_uHi


/-- Exact rational class score `S_c` matching `srClassScore` and `srIntercepts`. -/
def srRootClassScore (c : SrTupleClass) : ℚ :=
  let u := srRootClassPower c
  let Of := srLookupQ srRootF_eval.jointVals u
  let Df := srLookupQ srRootF_eval.sepVals u
  let Oo := srLookupQ srRootO_eval.jointVals u
  let Do := srLookupQ srRootO_eval.sepVals u
  let rho := srContactPrimary.rho
  let xf := srContactPrimary.xf
  let pa := srContactPrimary.pa
  let pb := srContactPrimary.pb
  match c with
  | .SN => Of + min Oo (rho + xf)
  | .DN => Of + min Do (pb + min Oo (rho + xf))
  | .SK => min Oo rho
  | .DK => min Do (pb + min Oo rho)
  | .DS => Df + min Do (pa + min Oo (rho + xf))
  | .DD => Df + min Do (pa + pb + min Oo (rho + xf))





/-! ## 2. Single-Block Deterministic Component Existence (`T_F, T_O, T_FO, π_F, π_O`) -/








/-! ## 3. Block Bit-Widths & `ZMod 17` Dimensions -/

/-- Exact integer bit-width at scale `M_blk = K * 10^14` for any parameter `q : ℚ`. -/
def srBlkBits (M_blk : ℕ) (q : ℚ) : ℕ :=
  (M_blk * q.num.toNat) / q.den

/-- Exact `ZMod 17`-vector dimension `⌊M_blk * q / log₂ 17⌋` so `17^d ≤ 2^(M_blk * q) < 17 * 17^d`. -/
noncomputable def srBlkDim17 (M_blk : ℕ) (q : ℚ) : ℕ :=
  Nat.floor ((M_blk : ℝ) * (q : ℝ) / Real.logb 2 17)






end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Root Primary Single-Block & `t`-Block Prime-17 Witness (`ModSrRootPrimaryMask2`)

1. **Deliverable 2: Simultaneous Single-Block `srContactPrimary` Witness
   (`SrRootPrimaryBlockWitness`, `srRootPrimary_singleBlock_witness_exists`)**:
   - Constructs a single fixed-block witness `(T_F, T_FO, T_O, π_F, g_F, π_O, g_O, P_a, P_b, P_axf,
     σ, lookup, Φ_block)` of constant size `O_{M_blk}(1)` (independent of `n` and `POOL_IN`)
     simultaneously satisfying:
     - All 6 tuple-class moment bounds (`SN, DN, SK, DK, DS, DD`) matching `srIntercepts`
       (`srRootClassScore`, `srRootClass_rate_ok`),
     - Orbit fixed-point bounds `b_X < 1/4` and `b_K < 1/4`, implying
       `|orbits_X| ≤ 2 * 2^(17 * mF) / |X_loc|`, `|orbits_K| ≤ 2 * 2^(17 * mO) / |K_loc|`,
       and faithfulness of both actions (`srOrbit_card_le_two_div`),
     - Full-rank linear projections `(P_a, P_b, P_axf)` (`Function.Surjective`, 0 nonzero
       annihilators) + bounded-orbit degree (`srOrbit_degree_bound`) + prefix-balancing
       (`srBuildSuffixPhiBlock` → `srSparse1_incPhiSplit` for `srPrimaryAxes`).
2. **Deliverable 3: `t`-Block Product Lifting (`srRootPrimary_tBlock_witness`)**:
   - Lifts the single-block witness to `t = srTensorPower (Nat.log2 n) M_blk 1` blocks, proving:
     - `srCyclicRawAnswer_eq_own_add_foreign_of_suffix` holds for every outer bin `b < nBinOuter`,
     - Total `t`-block realized moment sum for each of the 6 classes `(SN, DN, SK, DK, DS, DD)` is
       `≤ C * (Real.log n + 1) ^ K_log * n ^ (v + s + a_c - S_c + δ)` (via
       `srTBlock_moment_prod_le` and `srTBlock_overhead_le_rpow`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## 1. Deliverable 2: Simultaneous Single-Block `srContactPrimary` Witness -/

/-- Single-block realized normalized 6-class moment expression for `(T_F, T_FO, T_O, π_F, g_F, π_O, g_O)`. -/
noncomputable def srRootBlk_realMom {M_blk f17 rho17 : ℕ}
    (typF : Fin (srRootF_total M_blk) → Fin 12)
    (typO : Fin (srRootO_total M_blk) → Fin 5)
    (T_F : Fin (srRootF_total M_blk) → Fin f17 → ZMod 17)
    (T_FO : Fin (srRootO_total M_blk) → Fin f17 → ZMod 17)
    (T_O : Fin (srRootO_total M_blk) → Fin rho17 → ZMod 17)
    (π_F : Equiv.Perm (Fin (srRootF_total M_blk)))
    (g_F : Fin (srRootF_total M_blk) → SrAff17)
    (π_O : Equiv.Perm (Fin (srRootO_total M_blk)))
    (g_O : Fin (srRootO_total M_blk) → SrAff17)
    (c : SrTupleClass) : ℝ :=
  let mF := srRootF_total M_blk
  let mO := srRootO_total M_blk
  let u := srRootClassPower c
  let X_nz := (Finset.univ : Finset (Fin f17 → ZMod 17)).erase 0
  let K_nz := (Finset.univ : Finset (Fin rho17 → ZMod 17)).erase 0
  let K_all := (Finset.univ : Finset (Fin rho17 → ZMod 17))
  let avgJointF : ℝ :=
    (∑ x ∈ X_nz, ((2 : ℝ) ^ (-(srRoot_uHi : ℝ))) ^
      (∑ s : Fin mF, srSiteExch (srRootF_mask (typF s)) (srRootF_mask (typF s))
        (srShift17Aff (srMat17Hom T_F x s)))) / (X_nz.card : ℝ)
  let avgJointO_k : ℝ :=
    (∑ k ∈ K_nz, ((2 : ℝ) ^ (-(u : ℝ))) ^
      (∑ s : Fin mO, srSiteExch (srRootO_mask (typO s)) (srRootO_mask (typO s))
        (srShift17Aff (srMat17Hom T_O k s)))) / (K_nz.card : ℝ)
  let avgJointO_xk : ℝ :=
    (∑ x ∈ X_nz, ∑ k ∈ K_all, ((2 : ℝ) ^ (-(srRoot_uHi : ℝ))) ^
      (∑ s : Fin mO, srSiteExch (srRootO_mask (typO s)) (srRootO_mask (typO s))
        (srShift17Aff (srMat17Hom T_FO x s + srMat17Hom T_O k s)))) /
      ((X_nz.card : ℝ) * (K_all.card : ℝ))
  let sepF : ℝ :=
    ((2 : ℝ) ^ (-(srRoot_uHi : ℝ))) ^
      (∑ s : Fin mF, srSiteExch (srRootF_mask (typF (π_F s))) (srRootF_mask (typF s)) (g_F s))
  let sepO : ℝ :=
    ((2 : ℝ) ^ (-(u : ℝ))) ^
      (∑ s : Fin mO, srSiteExch (srRootO_mask (typO (π_O s))) (srRootO_mask (typO s)) (g_O s))
  let zeroK : ℝ := (1 : ℝ) / ((17 ^ rho17 : ℕ) : ℝ)
  let zeroXK : ℝ := (1 : ℝ) / (((17 ^ rho17 : ℕ) : ℝ) * (2 : ℝ) ^ ((M_blk : ℝ) * (srContactPrimary.xf : ℝ)))
  let colA : ℝ := (2 : ℝ) ^ (-((M_blk : ℝ) * (srContactPrimary.pa : ℝ)))
  let colB : ℝ := (2 : ℝ) ^ (-((M_blk : ℝ) * (srContactPrimary.pb : ℝ)))
  match c with
  | .SN => avgJointF * (avgJointO_xk + zeroXK)
  | .DN => avgJointF * (sepO + colB * (avgJointO_xk + zeroXK))
  | .SK => avgJointO_k + zeroK
  | .DK => sepO + colB * (avgJointO_k + zeroK)
  | .DS => sepF * (sepO + colA * (avgJointO_xk + zeroXK))
  | .DD => sepF * (sepO + (colA * colB) * (avgJointO_xk + zeroXK))

set_option maxHeartbeats 600000 in
/-- **Single-Block `srContactPrimary` Witness (`SrRootPrimaryBlockWitness`)**:
Packages a complete fixed-block witness `(T_F, T_FO, T_O, π_F, g_F, π_O, g_O, P_a, P_b, P_axf,
σ, lookup, Φ_block)` of constant size `O_{M_blk}(1)` (independent of `n` and `POOL_IN`). -/
structure SrRootPrimaryBlockWitness (K M_ax nKeys kBal : ℕ)
    (S : Fin nKeys → Finset (Fin ((ShareDims.ofAxes srPrimaryAxes M_ax).ACU *
      (ShareDims.ofAxes srPrimaryAxes M_ax).CU))) where
  M_blk : ℕ
  hM_eq : M_blk = K * srRootQuotaDen
  typF : Fin (srRootF_total M_blk) → Fin 12
  typO : Fin (srRootO_total M_blk) → Fin 5
  f17 : ℕ
  rho17 : ℕ
  hf17_eq : f17 = srBlkDim17 M_blk (srContactPrimary.k - srContactPrimary.v - srContactPrimary.s - srContactPrimary.k0)
  hrho17_eq : rho17 = srBlkDim17 M_blk srContactPrimary.rho
  T_F : Fin (srRootF_total M_blk) → Fin f17 → ZMod 17
  T_FO : Fin (srRootO_total M_blk) → Fin f17 → ZMod 17
  T_O : Fin (srRootO_total M_blk) → Fin rho17 → ZMod 17
  π_F : Equiv.Perm (Fin (srRootF_total M_blk))
  g_F : Fin (srRootF_total M_blk) → SrAff17
  π_O : Equiv.Perm (Fin (srRootO_total M_blk))
  g_O : Fin (srRootO_total M_blk) → SrAff17
  P_a : (Fin (srBlkBits M_blk srContactPrimary.v) → ZMod 2) →ₗ[ZMod 2]
    (Fin (srBlkBits M_blk srContactPrimary.pa) → ZMod 2)
  P_b : (Fin (srBlkBits M_blk srContactPrimary.s) → ZMod 2) →ₗ[ZMod 2]
    (Fin (srBlkBits M_blk srContactPrimary.pb) → ZMod 2)
  P_axf : (Fin (srBlkBits M_blk srContactPrimary.v +
      srBlkBits M_blk (srContactPrimary.k - srContactPrimary.v - srContactPrimary.s - srContactPrimary.k0)) → ZMod 2) →ₗ[ZMod 2]
    (Fin (srBlkBits M_blk srContactPrimary.pa + srBlkBits M_blk srContactPrimary.xf) → ZMod 2)
  σ : Equiv.Perm (Fin ((ShareDims.ofAxes srPrimaryAxes M_ax).ACU *
    (ShareDims.ofAxes srPrimaryAxes M_ax).CU))
  lookup : Fin nKeys → Fin (ShareDims.ofAxes srPrimaryAxes M_ax).ACU → ℕ → ℕ
  Φ_block : List ℤ
  hΦ_def : Φ_block = srBuildSuffixPhiBlock (ShareDims.ofAxes srPrimaryAxes M_ax) nKeys (2 * kBal) lookup
  /-- 1. Orbit fixed-point bounds `b_X < 1/4`, `b_K < 1/4` + exact orbit-count & faithfulness bounds. -/
  hbX_lt : srPrime17FixFracX (srMat17Hom T_F) (srMat17Hom T_FO) (srMat17Hom T_O) < 1 / 4
  hbK_lt : srPrime17FixFracK (srMat17Hom T_F) (srMat17Hom T_FO) (srMat17Hom T_O) < 1 / 4
  hOrbitsX :
    let _ := srShiftVec17LinearOrder f17
    let _ := srShiftVec17LinearOrder rho17
    ((srPrime17OrbitsX (srMat17Hom T_F) (srMat17Hom T_FO) (srMat17Hom T_O)).card : ℝ) ≤
      2 * ((2 ^ (17 * srRootF_total M_blk) : ℕ) : ℝ) / ((17 ^ f17 : ℕ) : ℝ) ∧
    ∀ x : Fin f17 → ZMod 17, x ≠ 0 → ∃ w : SrSites17 (srRootF_total M_blk),
      (srPrime17Action (srMat17Hom T_F) (srMat17Hom T_FO) (srMat17Hom T_O)).F x w ≠ w
  hOrbitsK :
    let _ := srShiftVec17LinearOrder f17
    let _ := srShiftVec17LinearOrder rho17
    ((srPrime17OrbitsK (srMat17Hom T_F) (srMat17Hom T_FO) (srMat17Hom T_O)).card : ℝ) ≤
      2 * ((2 ^ (17 * srRootO_total M_blk) : ℕ) : ℝ) / ((17 ^ rho17 : ℕ) : ℝ) ∧
    ∀ k : Fin rho17 → ZMod 17, k ≠ 0 → ∃ w : SrSites17 (srRootO_total M_blk),
      (srPrime17Action (srMat17Hom T_F) (srMat17Hom T_FO) (srMat17Hom T_O)).O 0 k w ≠ w
  /-- 2. All 6 single-block class moment bounds matching `srIntercepts` (`srRootClassScore`). -/
  hSixClass : ∀ c : SrTupleClass,
    srRootBlk_realMom typF typO T_F T_FO T_O π_F g_F π_O g_O c ≤
      srRootBlkConst M_blk * (2 : ℝ) ^ (-((M_blk : ℝ) * (srRootClassScore c : ℝ)))
  /-- 3. Full-rank linear projections `(P_a, P_b, P_axf)` + bounded-orbit degree. -/
  hFullRank : Function.Surjective P_a ∧ Function.Surjective P_b ∧ Function.Surjective P_axf
  hOrbitDeg : ∀ {n' b' : ℕ} {α : Type*} (W : Finset α) (r : α → ℕ) (S_pkt : ℕ)
    (place : Fin (2 ^ b') → Fin (2 ^ n') → α) (neighbors : Finset ℕ),
    (∀ p ∈ neighbors, ∃ x ∈ W, a1Packet W r S_pkt x = p ∧
      ∃ tg : Fin (2 ^ b'), ∃ bt : Fin (2 ^ n'), r x = r (place tg bt)) →
    neighbors.card ≤ 2 ^ (n' + b')
  /-- 4. Prefix-balancing + `Φ_block` `IncPhiSplit` & suffix uniqueness for `srPrimaryAxes`. -/
  hLookupBound : ∀ key a u, lookup key a u ≤ (ShareDims.ofAxes srPrimaryAxes M_ax).CU
  hPrefixBal : ∀ key a, ((S key).filter fun x => A1IncPrefix.preIx (σ x) = a).card < 2 * kBal
  hLookupRec : ∀ key, ∀ x ∈ S key, ∃ u < 2 * kBal,
    lookup key (A1IncPrefix.preIx (σ x)) u = (A1IncPrefix.suffix (σ x)).val + 1
  hPhiSplit : IncPhiSplit (incMixUs [.sparse srPrimaryAxes 1] M_ax)
    (incMixDims [.sparse srPrimaryAxes 1] M_ax) Φ_block
  hPhiUnique : ∀ acu < (ShareDims.ofAxes srPrimaryAxes M_ax).ACU,
    ∀ abu < (ShareDims.ofAxes srPrimaryAxes M_ax).ABU,
    ∀ cu₁ < (ShareDims.ofAxes srPrimaryAxes M_ax).CU,
    ∀ cu₂ < (ShareDims.ofAxes srPrimaryAxes M_ax).CU,
    Φ_block.getD ((acu * (ShareDims.ofAxes srPrimaryAxes M_ax).ABU + abu) *
      (ShareDims.ofAxes srPrimaryAxes M_ax).CU + cu₁) 0 ≠ 0 →
    Φ_block.getD ((acu * (ShareDims.ofAxes srPrimaryAxes M_ax).ABU + abu) *
      (ShareDims.ofAxes srPrimaryAxes M_ax).CU + cu₂) 0 ≠ 0 → cu₁ = cu₂











/-! ## 2. Deliverable 3: `t`-Block Product Lifting (`srRootPrimary_tBlock_witness`) -/




end APSPResearch.Modular.SharedRows

end
end

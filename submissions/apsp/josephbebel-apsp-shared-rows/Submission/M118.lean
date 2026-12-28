module

public import Submission.M109
public import Submission.M110
public import Submission.M111
public import Submission.M115
public import Submission.M116
public import Submission.M117
public meta import Submission.M3
public import Submission.M54
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Transposed Root Debit CSR Extractor Stage 3 & Composed Driver (`ModSrRootDebitFixSub`)

Completes Deliverable 1 for the Light-RAM root debit pipeline:
- `srExtractRootLStmt` / `srExtractRootL_ends`: Stage 3 (transposed receiver CSR
  `(L_OFF_OUT, L_VAL_OUT)` from `(E_OFF_IN, E_I_IN, E_D_IN)` using `I_slab`-sized scratch
  `(ROW_HAS, ROW_D)` stamped with `r' + 1`, `O(I_slab + R_rect * I_slab + totalEIn)`).
- `srExtractRootTransposedCsrBody`, `srExtractRootTransposedCsrSteps`,
  `srExtractRootTransposedCsr_ends`: composes Stages 1–3 to materialize a complete, valid
  `SrListCsr (srRootTransposedChildInst ...) σ.mem` (donor completions on `E`-side, receiver
  entries on `L`-side, matching `SrChildListRate`), plus per-cell `E_CELL_OFF` for `srRootLift5To4Body`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Stage 3: Transposed `L`-Side (Receiver Entries, `≤ 1` per Cell) -/



/-! ## 2. Composed Transposed Root Debit CSR Extractor (`srExtractRootTransposedCsrBody`) -/



/-- Disjointness bundle for `srExtractRootTransposedCsr_ends`. -/
structure SrExtractRootTransposedDisj
    (numR numI numJ R_rect I_slab J_rect eLenIn lLenIn totalEOut totalLOut : ℕ)
    (T_IN E_OFF_IN E_I_IN E_D_IN L_OFF_IN L_VAL_IN VR_MAP I_MAP I_INV J_MAP VD_MAP PRED DELTA : ℕ)
    (T_OUT E_OFF_OUT E_I_OUT E_D_OUT E_CELL_OFF L_OFF_OUT L_VAL_OUT ROW_HAS ROW_D : ℕ) : Prop where
  hdisj : ∀ a,
    let inR :=
      (T_IN ≤ a ∧ a < T_IN + numI * numJ) ∨ (E_OFF_IN ≤ a ∧ a < E_OFF_IN + numR + 1) ∨
      (E_I_IN ≤ a ∧ a < E_I_IN + eLenIn) ∨ (E_D_IN ≤ a ∧ a < E_D_IN + eLenIn) ∨
      (L_OFF_IN ≤ a ∧ a < L_OFF_IN + numR * numJ + 1) ∨ (L_VAL_IN ≤ a ∧ a < L_VAL_IN + lLenIn) ∨
      (VR_MAP ≤ a ∧ a < VR_MAP + R_rect) ∨ (I_MAP ≤ a ∧ a < I_MAP + I_slab) ∨
      (I_INV ≤ a ∧ a < I_INV + numI) ∨ (J_MAP ≤ a ∧ a < J_MAP + J_rect) ∨
      (VD_MAP ≤ a ∧ a < VD_MAP + R_rect * J_rect) ∨ (PRED ≤ a ∧ a < PRED + R_rect * J_rect) ∨
      (DELTA ≤ a ∧ a < DELTA + R_rect * J_rect)
    let o1 := T_OUT ≤ a ∧ a < T_OUT + J_rect * I_slab; let o2 := E_OFF_OUT ≤ a ∧ a < E_OFF_OUT + R_rect + 1
    let o3 := E_I_OUT ≤ a ∧ a < E_I_OUT + totalEOut; let o4 := E_D_OUT ≤ a ∧ a < E_D_OUT + totalEOut
    let o5 := E_CELL_OFF ≤ a ∧ a < E_CELL_OFF + R_rect * J_rect + 1; let o6 := L_OFF_OUT ≤ a ∧ a < L_OFF_OUT + R_rect * I_slab + 1
    let o7 := L_VAL_OUT ≤ a ∧ a < L_VAL_OUT + totalLOut; let o8 := ROW_HAS ≤ a ∧ a < ROW_HAS + I_slab; let o9 := ROW_D ≤ a ∧ a < ROW_D + I_slab
    ¬ (inR ∧ (o1 ∨ o2 ∨ o3 ∨ o4 ∨ o5 ∨ o6 ∨ o7 ∨ o8 ∨ o9)) ∧ ¬ (o1 ∧ (o2 ∨ o3 ∨ o4 ∨ o5 ∨ o6 ∨ o7 ∨ o8 ∨ o9)) ∧
    ¬ (o2 ∧ (o3 ∨ o4 ∨ o5 ∨ o6 ∨ o7 ∨ o8 ∨ o9)) ∧ ¬ (o3 ∧ (o4 ∨ o5 ∨ o6 ∨ o7 ∨ o8 ∨ o9)) ∧
    ¬ (o4 ∧ (o5 ∨ o6 ∨ o7 ∨ o8 ∨ o9)) ∧ ¬ (o5 ∧ (o6 ∨ o7 ∨ o8 ∨ o9)) ∧
    ¬ (o6 ∧ (o7 ∨ o8 ∨ o9)) ∧ ¬ (o7 ∧ (o8 ∨ o9)) ∧ ¬ (o8 ∧ o9)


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
# Light-RAM Root Debit Interface Fixes (`ModSrRootDebitFix`)

Closes all 4 concrete Light-RAM root debit interface mismatches for `apsp_target_28536759`:
1.
2.
   - `srRootLift5To4Body`, `srRootLift5To4Steps`, `srRootLift5To4_ends`
   - `srAccumPosDebitsBody`, `srAccumPosDebitsSteps`, `srAccumPosDebits_ends`
3. **Fixed Root Piece-Debit & All-Debits Loop** (this file):
   - `srRootPieceDebitFixedBody`, `srRootPieceDebitFixedSteps`,
     `srRootPieceDebitFixed_ends_child` (Mode 0: 27 → 14 → 16 → 7 → 11 → 9),
     `srRootPieceDebitFixed_ends_tail` (Mode 1: 27 → 13 → 9).
   - `srRootAllDebitsLoopFixedBody`, `srRootAllDebitsLoopFixed_ends`.
4.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 3. Fixed Root Piece-Debit Driver & All-Debits Loop -/

/-- Stride of a fixed compressed root `(cut, rect, slab)` debit descriptor `RDESC` (`96` words):
- `0`: `mode` (`0` = 6-family child solver `x ≤ 79/250`, `1` = direct tail `x > 79/250`),
- `1..27`: 27 args for `srExtractRootTransposedCsrBody`,
- `28..41`: 14 args for `srReduceOrderBody` (`mode = 0`),
- `42..57`: 16 args for `iFam` (`SrChildListCallSpec`, `mode = 0`),
- `58..63`: 6 args for `srRootLift5To4Body` (prepended with `v 2 = nRedSols` → 7 args, `mode = 0`),
- `64..73`: 10 args for `srLiftCandidatesMaskedBody` (prepended with `v 2 = nCands` → 11 args, `mode = 0`),
- `74..86`: 13 args for `srDirectDictMaskedBody` (including `EY_MASK`, `mode = 1`),
- `87..94`: 8 args for `srAccumPosDebitsBody` (prepended with `v 3 = nFullSols` → 9 args). -/
def srRootDebitFixedDescStride : ℕ := 96









/-- **Fixed All-Pieces Root Foreign-Tuple Debit Loop (`srRootAllDebitsLoopFixedBody`)**:
Loops `p = 0 .. nPieces - 1` calling `iPiece [RDESC_BASE + 96 * p]`.
Args (`0..1`): `0: nPieces, 1: RDESC_BASE`. Scratch: `2: p, 3: curPtr, 4: ret`. -/
def srRootAllDebitsLoopFixedBody (iPiece : ℕ) : Stmt :=
  .set 2 (k 0) ;;
  .set 3 (v 1) ;;
  .while (v 2 <' v 0)
    (.call iPiece [v 3] 4 ;;
     .set 3 (v 3 +' k srRootDebitFixedDescStride) ;;
     .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

/-- Exact Light-RAM specification of `srRootAllDebitsLoopFixedBody`: threads invariant `Inv p μ`
across all `nPieces` compressed `(cut, rect, slab)` debit pieces in
`∑ p < nPieces, (pieceSteps p + 32) + 40` steps! -/
theorem srRootAllDebitsLoopFixed_ends {lim : Limits} {Prog : Program}
    {dp iPiece nPieces RDESC_BASE : ℕ} {μ : ℕ → ℤ}
    (pieceSteps : Fin nPieces → ℕ) (Inv : ℕ → (ℕ → ℤ) → Prop)
    (hdp : dp < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hwStride : ((srRootDebitFixedDescStride : ℕ) : ℤ) ≤ lim.word)
    (hsp : RDESC_BASE + nPieces * srRootDebitFixedDescStride ≤ lim.space)
    (hnP_w : ((nPieces + 1 : ℕ) : ℤ) ≤ lim.word)
    (hInit : Inv 0 μ)
    (hStep : ∀ (p : Fin nPieces) (μp : ℕ → ℤ), Inv p.val μp →
      Meets lim Prog iPiece (dp + 1) [((RDESC_BASE + p.val * srRootDebitFixedDescStride : ℕ) : ℤ)]
        μp (pieceSteps p) (fun _ μ' => Inv (p.val + 1) μ')) :
    Ends lim Prog dp (srRootAllDebitsLoopFixedBody iPiece)
      ⟨frame [(nPieces : ℤ), (RDESC_BASE : ℤ)], μ⟩
      ((∑ p : Fin nPieces, (pieceSteps p + 32)) + 40)
      fun σ => σ.loc 0 = (nPieces : ℤ) ∧ Inv nPieces σ.mem := by
  let initL : List ℤ := [(nPieces : ℤ), (RDESC_BASE : ℤ)]
  unfold srRootAllDebitsLoopFixedBody
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  set loc1 := Function.update (frame initL) 2 (0 : ℤ)
  refine sr_setThen (RDESC_BASE : ℤ) ?_ (sr_gv_var (by simp [loc1, initL, frame])) (by light_time)
  set loc2 := Function.update loc1 3 (RDESC_BASE : ℤ)
  let I (p : ℕ) (σ : State) : Prop :=
    p ≤ nPieces ∧ σ.loc 0 = (nPieces : ℤ) ∧ σ.loc 1 = (RDESC_BASE : ℤ) ∧
    σ.loc 2 = (p : ℤ) ∧ σ.loc 3 = ((RDESC_BASE + p * srRootDebitFixedDescStride : ℕ) : ℤ) ∧ Inv p σ.mem
  let stepCost (p : ℕ) : ℕ := if hp : p < nPieces then pieceSteps ⟨p, hp⟩ + 28 else 28
  have hsum_eq : ∑ p ∈ Finset.range nPieces, ((v 2 <' v 0).cost + 1 + stepCost p) =
      ∑ p : Fin nPieces, (pieceSteps p + 32) := by
    rw [Finset.sum_range]; refine Finset.sum_congr rfl fun p _ => ?_
    have hc : (v 2 <' v 0).cost = 3 := rfl; simp only [stepCost, p.isLt, ↓reduceDIte, Fin.eta, hc]; omega
  refine sr_next ((∑ p : Fin nPieces, (pieceSteps p + 32)) + 10)
    ((Ends.while (Q := I nPieces) I nPieces stepCost ?_ ?_ ?_).mono
      (by have hc : (v 2 <' v 0).cost = 3 := rfl; rw [hsum_eq, hc]; omega) (fun _ h => h))
    (by simp only [Expr.cost]; omega) ?_
  · exact ⟨Nat.zero_le _, by simp [loc2, loc1, initL, frame], by simp [loc2, loc1, initL, frame],
      by simp [loc2, loc1], by simp [loc2], hInit⟩
  · intro p ⟨locp, μp⟩ hp ⟨_, h0p, h1p, h2p, h3p, hInvp⟩
    dsimp only at h0p h1p h2p h3p hInvp
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h2p, h0p]; omega, ?_⟩
    rw [show stepCost p = pieceSteps ⟨p, hp⟩ + 28 by simp [stepCost, hp]]
    refine Ends.callThen (hStep ⟨p, hp⟩ μp hInvp) ?_
      ⟨fun e he => by simp at he; subst he; exact trivial, by simp [h3p]⟩ hdp
      (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
    intro r4 μp' hInvp'; set l1 := Function.update locp 4 r4
    have hmul_le : (p + 1) * srRootDebitFixedDescStride ≤ nPieces * srRootDebitFixedDescStride :=
      Nat.mul_le_mul_right srRootDebitFixedDescStride hp
    have hptr_eq : RDESC_BASE + p * srRootDebitFixedDescStride + srRootDebitFixedDescStride =
        RDESC_BASE + (p + 1) * srRootDebitFixedDescStride := by ring
    have hl3 : l1 3 = ((RDESC_BASE + p * srRootDebitFixedDescStride : ℕ) : ℤ) := by simp [l1, h3p]
    refine sr_setThen ((RDESC_BASE + (p + 1) * srRootDebitFixedDescStride : ℕ) : ℤ) ?_
      (hptr_eq ▸ sr_gv_addN (lim := lim) (σ := ⟨l1, μp'⟩) (sr_gv_var hl3)
        (sr_gv_const (c := srRootDebitFixedDescStride) hwStride) (by rw [hptr_eq]; omega)) (by light_time)
    set l2 := Function.update l1 3 ((RDESC_BASE + (p + 1) * srRootDebitFixedDescStride : ℕ) : ℤ)
    refine sr_set ((p + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var (by simp [l2, l1, h2p])) (sr_gv_const (c := 1) (by omega)) (by omega)) (by light_time)
    exact ⟨hp, by simp [l2, l1, h0p], by simp [l2, l1, h1p], by simp, by simp [l2], hInvp'⟩
  · intro ⟨locf, μf⟩ hI; have ⟨_, h0f, _, h2f, _, _⟩ := hI; dsimp only at h0f h2f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h2f, h0f]; omega, hI⟩
  · rintro ⟨locf, μf⟩ ⟨_, _, _, h2f, _, hInvf⟩; dsimp only at h2f hInvf
    refine sr_set (nPieces : ℤ) ?_ (sr_gv_var h2f) (by light_time); exact ⟨by simp, hInvf⟩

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
# Shared-Rows Root Primary Helpers: Zeroing, `EY` Transpose, Prime `M_p` & Fallback (`ModSrRootPrimaryPlanCands`)

1. `srRootZeroArrBody` / `srRootZeroArr_ends`: zeroes `DST[0..len)` in `O(len)` steps.
2. `srTransposeEyBody` / `srTransposeEy_ends`: transposes `EY_IN[j * n + i]` into
   `EY_MASK[i * n + j]` in `O(n^2)` steps (matching `srListSolsMasked` and `srDirectDictMaskedBody`).
3. `srRootZeroK_sols_empty`: when `x.K = 0`, `srFilteredRootSols x w = ∅`.
4. `srRootDirectFallbackBody` / `srRootDirectFallback_ends`: transposes `x.ey` into `SCRATCH` and
   invokes `srDirectDictMaskedBody`, unconditionally discharging `SrRootSolverSpec` for ALL `K`
   in `O(n^3 * (w + 1))` steps.
5. `srPrimeExpOf` / `srPrimeExpOf_spec`: computable `M_p(C_p, L)` achieving `L^3 ≤ |primes < 2^M_p|`
   and `2^M_p ≤ 2 * C_p * L^3 * (Nat.log2 L + 2)` from `sr_exists_prime_exp`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Array Zeroer (`srRootZeroArrBody`) -/




/-! ## 2. `EY` Matrix Transposer (`srTransposeEyBody`) -/

/-- Transposes `EY_IN[j * n + i]` into `EY_MASK[i * n + j]` for `i, j < n`.
Args (`0..2`): `0: n, 1: EY_IN, 2: EY_MASK`. Scratch: `3: i, 4: j, 5: ij, 6: ji`. -/
def srTransposeEyBody : Stmt :=
  .set 3 (k 0) ;;
  .while (v 3 <' v 0)
    (.set 4 (k 0) ;;
     .while (v 4 <' v 0)
       (.set 5 (v 3 *' v 0 +' v 4) ;;
        .set 6 (v 4 *' v 0 +' v 3) ;;
        .store (v 2 +' v 5) (M (v 1 +' v 6)) ;;
        .set 4 (v 4 +' k 1)) ;;
     .set 3 (v 3 +' k 1)) ;;
  .set 0 (k 0)

def srTransposeEySteps (n : ℕ) : ℕ :=
  50 * (n * n) + 30 * n + 40

theorem srTransposeEy_ends {lim : Limits} {Prog : Program} {dp n EY_IN EY_MASK : ℕ}
    {eyMask : Fin n → Fin n → Bool} {μ : ℕ → ℤ}
    (hEY : ∀ i j : Fin n, μ (EY_IN + j.val * n + i.val) = if eyMask i j = true then 1 else 0)
    (hsp_in : EY_IN + n * n ≤ lim.space) (hsp_out : EY_MASK + n * n ≤ lim.space)
    (hdisj : ∀ a, EY_MASK ≤ a → a < EY_MASK + n * n → a < EY_IN ∨ EY_IN + n * n ≤ a)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim Prog dp srTransposeEyBody ⟨frame [(n : ℤ), (EY_IN : ℤ), (EY_MASK : ℤ)], μ⟩
      (srTransposeEySteps n) fun σ =>
        σ.loc 0 = 0 ∧
        (∀ i j : Fin n, σ.mem (EY_MASK + i.val * n + j.val) = if eyMask i j = true then 1 else 0) ∧
        (∀ a, a < EY_MASK ∨ EY_MASK + n * n ≤ a → σ.mem a = μ a) := by
  let initL : List ℤ := [(n : ℤ), (EY_IN : ℤ), (EY_MASK : ℤ)]
  have hnn_sp : n * n ≤ lim.space := by omega
  have hn_sp : n ≤ lim.space := by
    by_cases hn0 : n = 0
    · omega
    · exact le_trans (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hn0)) hnn_sp
  unfold srTransposeEyBody srTransposeEySteps
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  set loc1 := Function.update (frame initL) 3 (0 : ℤ)
  let Iout (iIdx : ℕ) (σ : State) : Prop :=
    iIdx ≤ n ∧ (∀ r < 3, σ.loc r = frame initL r) ∧ σ.loc 3 = (iIdx : ℤ) ∧
    (∀ i j : Fin n, i.val < iIdx →
      σ.mem (EY_MASK + i.val * n + j.val) = if eyMask i j = true then 1 else 0) ∧
    (∀ a, a < EY_MASK ∨ EY_MASK + n * n ≤ a → σ.mem a = μ a)
  refine sr_next (n * (50 * n + 30) + 10)
    (Ends.mono (T := n * (3 + 1 + (50 * n + 26)) + (3 + 1)) (Q := Iout n)
      (Ends.whileConst Iout n (50 * n + 26) ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost]))
      (by have h1 : 3 + 1 + (50 * n + 26) = 50 * n + 30 := by omega
          rw [h1]; omega) (fun _ h => h))
    (by have h2 : n * (50 * n + 30) = 50 * (n * n) + 30 * n := by ring
        simp only [Expr.cost]; omega) ?_
  · exact ⟨Nat.zero_le _, fun r hr => by simp [loc1, Function.update_of_ne (by omega : r ≠ 3)],
      by simp [loc1], fun _ _ h => by omega, fun _ _ => rfl⟩
  · intro iIdx ⟨loci, μi⟩ hiIdx ⟨_, hloci, h3i, hmemi, hpresi⟩
    dsimp only at hloci h3i hmemi hpresi
    have h0i : loci 0 = (n : ℤ) := by simpa [initL, frame] using hloci 0 (by omega)
    have h1i : loci 1 = (EY_IN : ℤ) := by simpa [initL, frame] using hloci 1 (by omega)
    have h2i : loci 2 = (EY_MASK : ℤ) := by simpa [initL, frame] using hloci 2 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h3i, h0i]; omega, ?_⟩
    refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
    set li1 := Function.update loci 4 (0 : ℤ)
    let Iin (jIdx : ℕ) (σ : State) : Prop :=
      jIdx ≤ n ∧ (∀ r < 4, σ.loc r = loci r) ∧ σ.loc 4 = (jIdx : ℤ) ∧
      (∀ i j : Fin n, (i.val < iIdx ∨ i.val = iIdx ∧ j.val < jIdx) →
        σ.mem (EY_MASK + i.val * n + j.val) = if eyMask i j = true then 1 else 0) ∧
      (∀ a, a < EY_MASK ∨ EY_MASK + n * n ≤ a → σ.mem a = μ a)
    refine sr_next (50 * n + 10)
      (Ends.mono (T := n * (3 + 1 + 46) + (3 + 1)) (Q := Iin n)
        (Ends.whileConst Iin n 46 ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost]))
        (by omega) (fun _ h => h))
      (by simp only [Expr.cost]; omega) ?_
    · exact ⟨Nat.zero_le _, fun r hr => by simp [li1, Function.update_of_ne (by omega : r ≠ 4)],
        by simp [li1], fun i j h => by rcases h with h | ⟨_, h0⟩; exact hmemi i j h; omega, hpresi⟩
    · intro jIdx ⟨locj, μj⟩ hjIdx ⟨_, hlocj, h4j, hmemj, hpresj⟩
      dsimp only at hlocj h4j hmemj hpresj
      have h0j : locj 0 = (n : ℤ) := (hlocj 0 (by omega)).trans h0i
      have h1j : locj 1 = (EY_IN : ℤ) := (hlocj 1 (by omega)).trans h1i
      have h2j : locj 2 = (EY_MASK : ℤ) := (hlocj 2 (by omega)).trans h2i
      have h3j : locj 3 = (iIdx : ℤ) := (hlocj 3 (by omega)).trans h3i
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h4j, h0j]; omega, ?_⟩
      have hij_lt : iIdx * n + jIdx < n * n := by
        have := Nat.mul_le_mul_right n hiIdx; rw [Nat.succ_mul] at this; omega
      have hji_lt : jIdx * n + iIdx < n * n := by
        have := Nat.mul_le_mul_right n hjIdx; rw [Nat.succ_mul] at this; omega
      refine sr_setThen ((iIdx * n + jIdx : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_mulN (sr_gv_var h3j) (sr_gv_var h0j) (by omega)) (sr_gv_var h4j) (by omega))
        (by light_time)
      set lj1 := Function.update locj 5 ((iIdx * n + jIdx : ℕ) : ℤ)
      refine sr_setThen ((jIdx * n + iIdx : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_mulN (sr_gv_var (by simp [lj1, h4j])) (sr_gv_var (by simp [lj1, h0j])) (by omega))
          (sr_gv_var (by simp [lj1, h3j])) (by omega)) (by light_time)
      set lj2 := Function.update lj1 6 ((jIdx * n + iIdx : ℕ) : ℤ)
      have hEY_pres : μj (EY_IN + (jIdx * n + iIdx)) = μ (EY_IN + (jIdx * n + iIdx)) := by
        apply hpresj; by_contra h; push Not at h
        have := hdisj (EY_IN + (jIdx * n + iIdx)) h.1 h.2; omega
      have hEY_val : μj (EY_IN + (jIdx * n + iIdx)) =
          if eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ = true then 1 else 0 := by
        rw [hEY_pres, ← add_assoc]; exact hEY ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩
      refine sr_storeThen (EY_MASK + (iIdx * n + jIdx))
        (if eyMask ⟨iIdx, hiIdx⟩ ⟨jIdx, hjIdx⟩ = true then 1 else 0) ?_
        ⟨sr_gv_addN (sr_gv_var (by simp [lj2, lj1, h2j])) (sr_gv_var (by simp [lj2, lj1])) (by omega),
         sr_gv_load (sr_gv_addN (sr_gv_var (by simp [lj2, lj1, h1j])) (sr_gv_var (by simp [lj2])) (by omega))
           (by omega) hEY_val, by omega⟩ (by light_time)
      refine sr_set ((jIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var (by simp [lj2, lj1, h4j])) (sr_gv_const (c := 1) hw1) (by omega))
        (by light_time)
      refine ⟨hjIdx, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 4), lj2,
          Function.update_of_ne (by omega : r ≠ 6), lj1, Function.update_of_ne (by omega : r ≠ 5), hlocj r hr],
        by simp, fun i j hcond => ?_, fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresj a ha⟩
      dsimp only; rw [add_assoc]
      by_cases heq : EY_MASK + (i.val * n + j.val) = EY_MASK + (iIdx * n + jIdx)
      · rw [heq, Function.update_self]
        have h1 : i.val * n + j.val = iIdx * n + jIdx := by omega
        have hj_eq : j.val = jIdx := by
          have := congrArg (· % n) h1
          rwa [mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt,
               mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt hjIdx] at this
        have hi_eq : i.val = iIdx := by
          have := congrArg (· / n) h1
          rwa [mul_comm _ n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt j.isLt, add_zero,
               mul_comm _ n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt hjIdx, add_zero] at this
        rw [show i = ⟨iIdx, hiIdx⟩ from Fin.ext hi_eq, show j = ⟨jIdx, hjIdx⟩ from Fin.ext hj_eq]
      · rw [Function.update_of_ne heq, ← add_assoc]
        apply hmemj i j
        rcases hcond with h | ⟨hi, hj⟩
        · exact Or.inl h
        · by_cases hjeq : j.val = jIdx
          · exfalso; apply heq; rw [hi, hjeq]
          · exact Or.inr ⟨hi, by omega⟩
    · intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h4f, _, _⟩ := hI; dsimp only at hlocf h4f
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h4f, (hlocf 0 (by omega)).trans h0i]; omega, hI⟩
    · rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hmemf, hpresf⟩; dsimp only at hlocf hmemf hpresf
      refine sr_set ((iIdx + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var ((hlocf 3 (by omega)).trans h3i)) (sr_gv_const (c := 1) hw1) (by omega))
        (by light_time)
      refine ⟨hiIdx, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 3), hlocf r (by omega), hloci r hr],
        by simp, fun i j hi => hmemf i j (by by_cases h : i.val = iIdx; exact Or.inr ⟨h, j.isLt⟩; exact Or.inl (by omega)), hpresf⟩
  · intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h3f, _, _⟩ := hI; dsimp only at hlocf h3f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h3f, by simpa [initL, frame] using hlocf 0 (by omega)]; omega, hI⟩
  · rintro ⟨locf, μf⟩ ⟨_, _, _, hmemf, hpresf⟩; dsimp only at hmemf hpresf
    refine sr_set (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
    exact ⟨by simp, fun i j => hmemf i j i.isLt, hpresf⟩

/-! ## 3. `K = 0` Empty-Solution Lemma & Direct Masked Fallback (`srRootDirectFallbackBody`) -/

/-- When `x.K = 0`, `srFilteredRootSols x w = ∅`. -/
lemma srRootZeroK_sols_empty {x : ListInst} {w fr : ℕ} {μ : ℕ → ℤ}
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w) (hK0 : x.K = 0) :
    srFilteredRootSols x w = ∅ := by
  have hcard : (listSols x).card = 0 := by
    have hle := sr_card_listSols_le_n2K hpre; rw [hK0, mul_zero] at hle; omega
  have hL := (srFilteredRootSols x w).toList
  have hlen := sr_filteredRootSols_length_eq_card hpre hq (Finset.nodup_toList _) (fun s => Finset.mem_toList)
  rw [Finset.length_toList, hcard] at hlen
  exact Finset.card_eq_zero.mp hlen

/-- Root EY mask `eyMask i j := decide (mget x.EY x.n j i = 1)`. -/
def srRootEyMask (x : ListInst) : Fin x.n → Fin x.n → Bool :=
  fun i j => decide (mget x.EY x.n j.val i.val = 1)

lemma srRootEyMask_sols_eq (x : ListInst) (w : ℕ) :
    srListSolsMasked (rootInstOfListInst x w) (srRootEyMask x) = srFilteredRootSols x w := by
  ext s; simp [srListSolsMasked, srFilteredRootSols, srRootEyMask]

/-- Unconditional masked direct-dictionary fallback for `SrRootSolverSpec`.
Entry locals (`SrRootSolverSpec`, `0..14`):
`0: n, 1: q, 2: K, 3: w+1, 4: PARAM_OUT, 5: T_TAB, 6: E_OFF, 7: E_I, 8: E_D,`
`9: L_OFF, 10: L_VAL, 11: POW2, 12: SOLS_OUT, 13: SCRATCH, 14: EY_IN`. -/
def srRootDirectFallbackBody (iTransEy iDictM : ℕ) : Stmt :=
  .call iTransEy [v 0, v 14, v 13] 15 ;;
  .call iDictM [v 0, v 0, v 1, v 3, v 5, v 6, v 7, v 8, v 9, v 10, v 13, v 11, v 12] 0

def srRootDirectFallbackSteps (n w : ℕ) : ℕ :=
  srTransposeEySteps n + srDirectDictMaskedSteps n n n w + 80

set_option maxHeartbeats 1200000 in
theorem srRootDirectFallback_ends {lim : Limits} {Prog : Program}
    {dp iPow2 iBin iTransEy iDictM : ℕ}
    {x : ListInst} {w fr PARAM_OUT T_TAB E_OFF E_I E_D L_OFF L_VAL POW2 SOLS_OUT SCRATCH : ℕ}
    {μ μ1 : ℕ → ℤ}
    (hpPow2 : Prog[iPow2]? = some srPow2Body)
    (hpBin : Prog[iBin]? = some srBinSearchBody)
    (hpTrans : Prog[iTransEy]? = some srTransposeEyBody)
    (hpDict : Prog[iDictM]? = some (srDirectDictMaskedBody iPow2 iBin))
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w)
    (hpres1 : ∀ a < fr, μ1 a = μ a)
    (csr : SrListCsr (rootInstOfListInst x w) μ1)
    (hT : csr.T_TAB = T_TAB) (hEo : csr.E_OFF = E_OFF) (hEi : csr.E_I = E_I)
    (hEd : csr.E_D = E_D) (hLo : csr.L_OFF = L_OFF) (hLv : csr.L_VAL = L_VAL)
    (hfr_T : fr ≤ T_TAB) (hT_Eo : T_TAB + x.n * x.n ≤ E_OFF)
    (hEo_Ei : E_OFF + x.n + 1 ≤ E_I) (hEi_Ed : E_I + x.n * x.n ≤ E_D)
    (hEd_Lo : E_D + x.n * x.n ≤ L_OFF) (hLo_Lv : L_OFF + x.n * x.n + 1 ≤ L_VAL)
    (hLv_P : L_VAL + x.n * x.n * x.q + 2 * x.q ≤ POW2)
    (hP_S : POW2 + (w + 1) ≤ SOLS_OUT)
    (hS_Sc : SOLS_OUT + 5 * (x.n * x.n) * x.K + 1 ≤ SCRATCH)
    (hsp_Sc : SCRATCH + x.n * x.n ≤ lim.space)
    (hdp : dp + 3 ≤ lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw5 : (5 : ℤ) ≤ lim.word) (hw2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word) :
    Ends lim Prog dp (srRootDirectFallbackBody iTransEy iDictM)
      ⟨frame [(x.n : ℤ), x.q, x.K, ((w + 1 : ℕ) : ℤ), PARAM_OUT, T_TAB, E_OFF, E_I, E_D,
              L_OFF, L_VAL, POW2, SOLS_OUT, SCRATCH, x.ey], μ1⟩
      (srRootDirectFallbackSteps x.n w) fun σ =>
        ∃ outList : List (SrSol x.n x.n x.n w),
          outList.Nodup ∧
          (∀ s, s ∈ outList ↔ s ∈ srFilteredRootSols x w) ∧
          σ.loc 0 = (outList.length : ℤ) ∧
          Seg σ.mem SOLS_OUT (outList.flatMap srSolWords) ∧
          (∀ a < fr, σ.mem a = μ1 a) := by
  subst hT; subst hEo; subst hEi; subst hEd; subst hLo; subst hLv
  have hcard_le : (srListSolsMasked (rootInstOfListInst x w) (srRootEyMask x)).card ≤ x.n * x.n * x.K := by
    rw [srRootEyMask_sols_eq]
    have hL := (srFilteredRootSols x w).toList
    have hlen := sr_filteredRootSols_length_eq_card hpre hq (Finset.nodup_toList _) (fun s => Finset.mem_toList)
    rw [Finset.length_toList] at hlen
    exact hlen ▸ sr_card_listSols_le_n2K hpre
  have heOff_le : csr.eOff x.n ≤ x.n * x.n := by
    have h1 := csr.eOff_le x.n le_rfl
    simpa [rootInstOfListInst, SrListInst.ofRoot] using h1
  have hlOff_le : csr.lOff (x.n * x.n) ≤ x.n * x.n * x.q := by
    have hstep : ∀ k ≤ x.n * x.n, csr.lOff k ≤ k * 2 ^ w := by
      intro k hk
      induction k with
      | zero => rw [csr.hlOff_zero]; simp
      | succ k ih =>
        have hle := ih (Nat.le_of_succ_le hk)
        have hmono := csr.hlOff_mono k hk
        have hn_pos : 0 < x.n := by have := hpre.n_pos; omega
        have hv : k / x.n < x.n := Nat.div_lt_of_lt_mul hk
        have hj : k % x.n < x.n := Nat.mod_lt k hn_pos
        have hlen := csr.hl_len ⟨k / x.n, hv⟩ ⟨k % x.n, hj⟩
        have hdiv : (k / x.n) * x.n + k % x.n = k := by
          rw [mul_comm]; exact Nat.div_add_mod k x.n
        dsimp only at hlen
        rw [hdiv] at hlen
        rw [Nat.succ_mul]
        omega
    rw [hq]; exact hstep (x.n * x.n) le_rfl
  have hEY_end : x.ey + x.n * x.n ≤ fr := le_trans hpre.belowEY (le_trans (Nat.le_add_right _ _) hpre.belowOut)
  have hEY_mem : ∀ i j : Fin x.n,
      μ1 (x.ey + j.val * x.n + i.val) = if srRootEyMask x i j = true then 1 else 0 := by
    intro i j
    have hij : j.val * x.n + i.val < x.n * x.n := by
      have := Nat.mul_le_mul_right x.n j.isLt; rw [Nat.succ_mul] at this; omega
    have haddr : x.ey + j.val * x.n + i.val < fr := by omega
    rw [hpres1 _ haddr, add_assoc]
    have hseg := hpre.segEY (j.val * x.n + i.val) (by rw [hpre.lenEY]; exact hij)
    have hbin := hpre.bitEY _ (List.getElem_mem (by rw [hpre.lenEY]; exact hij))
    have hget : mget x.EY x.n j.val i.val = x.EY[j.val * x.n + i.val]'(by rw [hpre.lenEY]; exact hij) := by
      unfold mget; rw [List.getD_eq_getElem _ _ (by rw [hpre.lenEY]; exact hij)]
    rw [hseg]
    unfold srRootEyMask
    rw [hget]
    rcases hbin with h0 | h1
    · simp [h0]
    · simp [h1]
  let initL : List ℤ := [(x.n : ℤ), x.q, x.K, ((w + 1 : ℕ) : ℤ), PARAM_OUT, csr.T_TAB,
    csr.E_OFF, csr.E_I, csr.E_D, csr.L_OFF, csr.L_VAL, POW2, SOLS_OUT, SCRATCH, x.ey]
  unfold srRootDirectFallbackBody srRootDirectFallbackSteps
  have hTr_m : Meets lim Prog iTransEy (dp + 1) [(x.n : ℤ), (x.ey : ℤ), (SCRATCH : ℤ)] μ1
      (srTransposeEySteps x.n) fun _ μ2 =>
        (∀ i j : Fin x.n, μ2 (SCRATCH + i.val * x.n + j.val) = if srRootEyMask x i j = true then 1 else 0) ∧
        (∀ a, a < SCRATCH ∨ SCRATCH + x.n * x.n ≤ a → μ2 a = μ1 a) := by
    refine Meets.of_body hpTrans ?_
    exact (srTransposeEy_ends (eyMask := srRootEyMask x) hEY_mem (by omega) hsp_Sc
      (fun a ha1 _ => Or.inr (by omega)) hsw (by omega)).mono le_rfl (fun σ h => ⟨h.2.1, h.2.2⟩)
  refine Ends.callThen hTr_m ?_
    ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl <;> exact trivial,
     by simp [frame]⟩ (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  intro r1 μ2 ⟨hEY2, hpres2⟩
  set loc1 := Function.update (frame initL) 15 r1
  let hcsr2 : SrListCsr (rootInstOfListInst x w) μ2 :=
    srListCsr_of_mem_eq csr
      (fun a ha1 ha2 => hpres2 a (Or.inl (by omega)))
      (fun a ha1 ha2 => hpres2 a (Or.inl (by omega)))
      (fun a ha1 ha2 => hpres2 a (Or.inl (by omega)))
      (fun a ha1 ha2 => hpres2 a (Or.inl (by omega)))
      (fun a ha1 ha2 => hpres2 a (Or.inl (by omega)))
      (fun a ha1 ha2 => hpres2 a (Or.inl (by omega)))
  have hDict_m : Meets lim Prog iDictM (dp + 1)
      [(x.n : ℤ), x.n, (2 ^ w : ℕ), (w + 1 : ℕ), csr.T_TAB, csr.E_OFF, csr.E_I, csr.E_D,
       csr.L_OFF, csr.L_VAL, SCRATCH, POW2, SOLS_OUT] μ2
      (srDirectDictMaskedSteps x.n x.n x.n w) fun res μ3 =>
        ∃ outList : List (SrSol x.n x.n x.n w),
          outList.Nodup ∧
          outList.toFinset = srListSolsMasked (rootInstOfListInst x w) (srRootEyMask x) ∧
          res = (outList.length : ℤ) ∧
          Seg μ3 SOLS_OUT (outList.flatMap srSolWords) ∧
          (∀ a, (a < POW2 ∨ POW2 + (w + 1) ≤ a) →
                (a < SOLS_OUT ∨ SOLS_OUT + 5 * outList.length ≤ a) → μ3 a = μ2 a) := by
    refine Meets.of_body hpDict ?_
    have hpow2w : ((2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word := by
      rw [pow_succ, mul_comm]; exact hw2Q
    have hLv_sp : csr.L_VAL + csr.lOff (x.n * x.n) + 2 ^ (w + 1) ≤ lim.space := by
      rw [pow_succ, mul_comm, ← hq]; omega
    have h5card : 5 * (srListSolsMasked (rootInstOfListInst x w) (srRootEyMask x)).card ≤
        5 * (x.n * x.n) * x.K := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 5 hcard_le
    exact (srDirectDictMasked_ends (dp := dp + 1) hcsr2 (eyMask := srRootEyMask x) hpPow2 hpBin
      (by omega) hsw hw5 hpow2w hEY2
      (by dsimp [hcsr2, srListCsr_of_mem_eq]; omega)
      (by dsimp [hcsr2, srListCsr_of_mem_eq]; omega)
      (by dsimp [hcsr2, srListCsr_of_mem_eq]; omega)
      (by dsimp [hcsr2, srListCsr_of_mem_eq]; omega)
      (by dsimp [hcsr2, srListCsr_of_mem_eq]; omega)
      (by dsimp [hcsr2, srListCsr_of_mem_eq]; exact hLv_sp)
      hsp_Sc (by omega) (by omega)
      (fun a ha1 ha2 => by dsimp [hcsr2, srListCsr_of_mem_eq]; exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega),
        Or.inr (by omega), Or.inr (by omega), Or.inl (by omega), Or.inl (by omega)⟩)
      (fun a ha1 ha2 => by dsimp [hcsr2, srListCsr_of_mem_eq]; exact ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega),
        Or.inr (by omega), Or.inr (by omega), Or.inl (by omega)⟩)).mono le_rfl
      fun σ h => h
  refine Ends.callLast hDict_m ?_
    ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial,
     by simp [loc1, initL, frame, hq]⟩ (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro res μ3 ⟨outList, hnd, hfin, hres, hseg, hpres3⟩
  refine ⟨outList, hnd, fun s => ?_, hres, hseg, fun a ha => ?_⟩
  · rw [← List.mem_toFinset, hfin, srRootEyMask_sols_eq]
  · dsimp only; rw [hpres3 a (Or.inl (by omega)) (Or.inl (by omega)), hpres2 a (Or.inl (by omega))]

/-! ## 4. Computable Prime-Window Exponent `srPrimeExpOf` -/

/-- Computable prime-window exponent `M_p = Nat.log2 (C_p * L^3 * (Nat.log2 L + 2)) + 1`. -/
def srPrimeExpOf (C_p L : ℕ) : ℕ :=
  Nat.log2 (C_p * L ^ 3 * (Nat.log2 L + 2)) + 1

lemma srPrimeExpOf_spec {C_p L : ℕ} (hCp : 0 < C_p) (hL : 2 ≤ L)
    (hex : ∃ M : ℕ, 2 ≤ M ∧ 2 ^ M ≤ C_p * L ^ 3 * (Nat.log 2 L + 2) ∧
      L ^ 3 ≤ (Nat.primesLE (2 ^ M - 1)).card) :
    let M_p := srPrimeExpOf C_p L
    2 ≤ M_p ∧
    2 ^ M_p ≤ 2 * C_p * L ^ 3 * (Nat.log2 L + 2) ∧
    L ^ 3 ≤ (Nat.primesLE (2 ^ M_p - 1)).card := by
  obtain ⟨M0, hM0_2, h2M0_le, hcard0⟩ := hex
  set X := C_p * L ^ 3 * (Nat.log2 L + 2)
  have hlog_eq : Nat.log 2 L = Nat.log2 L := (Nat.log2_eq_log_two).symm
  rw [hlog_eq] at h2M0_le
  have hX_pos : 0 < X := by
    have : 0 < L ^ 3 := Nat.pow_pos (by omega)
    exact Nat.mul_pos (Nat.mul_pos hCp this) (by omega)
  have hX_lt : X < 2 ^ (Nat.log2 X + 1) := Nat.lt_log2_self
  have h2M0_lt : 2 ^ M0 < 2 ^ (srPrimeExpOf C_p L) := lt_of_le_of_lt h2M0_le hX_lt
  have hM0_le : M0 ≤ srPrimeExpOf C_p L :=
    le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2M0_lt)
  have h2Mp_le : 2 ^ srPrimeExpOf C_p L ≤ 2 * X := by
    unfold srPrimeExpOf; rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))
  refine ⟨by omega, by dsimp only [X] at h2Mp_le; linarith, ?_⟩
  refine le_trans hcard0 (Finset.card_le_card fun p hp => ?_)
  have h1 := Nat.mem_primesLE.mp hp
  have hpow_le : 2 ^ M0 ≤ 2 ^ srPrimeExpOf C_p L := Nat.pow_le_pow_right (by norm_num) hM0_le
  exact Nat.mem_primesLE.mpr ⟨by omega, h1.2⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Root Primary `t`-Block Geometry, Sub-Pool Slicing & Multi-Frame Witness (`ModSrRootPrimaryPlanGeom`)

1. **Exact `srContactPrimary` Rational Inequalities (`srRootPlan_rat_ok`)**:
   Verifies `f < pa + xf`, `0 < pb`, `srPrimaryAxes.m < 1`, `srPrimaryAxes.r - srPrimaryAxes.d < 1`,
   and `srRootPrimaryB + p + price + margin ≤ 28536759 / 10^7`.
2. **Slack-Tolerant Outer-Bin Rate (`srRootPrimaryBins_rate_le_delta`)**:
   Extends `srRootPrimaryBins_rate_le` to allow `nBinOuter ≤ C_B * (log n + 1)^K_B * n^(srRootPrimaryB + δ)`
   for any `0 ≤ δ ≤ srContactMargin / 4`, still bounding `nBinOuter * T_IP ≤ (C_B * C0) * (log n + 1)^K_B * n^srCeilExp`.
3. **Balanced Sub-Pool Slicing (`SrSubPoolSlice`, `srBuildSubPoolSlice`)**:
   Slices any arbitrary pool map `p : ℕ → Fin nPools` into `nP_eff ≤ n / S_pool + nPools` balanced
   sub-pools of size `≤ S_pool`, proving exact `bucketCount` and `bucketSum` conservation.
4. **Multi-Frame Single-Block Witness (`SrRootMultiFrame`, `srRootMultiFrame_exists`)**:
   Using the first-moment method on `srRootF_sep_perm_le` and `srRootO_sep_perm_le`, constructs
   constant-size single-block frame families `(frameF, frameO)` whose pairwise separated averages
   satisfy the exact `srContactPrimary` separated bounds for all distinct label pairs simultaneously.
5. **Single-Block Prefix-Balanced Incidence & `t`-Block Lifting (`SrRootBlockGeom`, `srRootBlockGeom_exists`)**:
   Instantiates `srRootPrimary_singleBlock_witness_exists` at scale `M_blk = K * 10^14` with
   `kBal = max 16 (M_blk + 1)` and `nKeys = d.ABU / (2 * kBal)`, proving all 5 budget bounds.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset Light

/-! ## 1. Exact `srContactPrimary` Rational Inequalities -/


/-! ## 2. Slack-Tolerant Outer-Bin Rate (`srRootPrimaryBins_rate_le_delta`) -/


/-! ## 3. Balanced Sub-Pool Slicing (`SrSubPoolSlice`) -/

/-- Balanced sub-pool slicing of an arbitrary pool map `p : ℕ → Fin nPools` into `nP_eff`
sub-pools of size `≤ S_pool`, preserving exact `bucketCount` and `bucketSum` by summation. -/
structure SrSubPoolSlice (n nPools S_pool : ℕ) (p : ℕ → Fin nPools) where
  nP_eff : ℕ
  hnP_pos : 0 < nP_eff
  hnP_le : nP_eff ≤ n / S_pool + nPools
  origPool : Fin nP_eff → Fin nPools
  subPool : Fin n → Fin nP_eff
  jLocal : Fin n → Fin S_pool
  hcompat : ∀ j : Fin n, origPool (subPool j) = p j.val
  hinj : Function.Injective (fun j : Fin n => (subPool j, jLocal j))













/-! ## 4. Multi-Frame Single-Block Witness (`SrRootMultiFrame`) -/



/-! ## 5. Single-Block Prefix-Balanced Suffix Witness (`SrRootBlockGeom`) -/

/-- Complete single-block `srContactPrimary` witness instantiated at `M_ax = M_blk = K * 10^14`
with `kBal = max 16 (M_blk + 1)` and `nKeys = d.ABU / (2 * kBal)`, ready to embed as a constant-size
table in `P_solve`! -/
structure SrRootBlockGeom (K M_blk : ℕ) where
  hM_eq : M_blk = K * srRootQuotaDen
  hK : 1 ≤ K
  kBal : ℕ
  hkBal_eq : kBal = max 16 (M_blk + 1)
  nKeys : ℕ
  hnKeys_eq : nKeys = (ShareDims.ofAxes srPrimaryAxes M_blk).ABU / (2 * kBal)
  S : Fin nKeys → Finset (Fin ((ShareDims.ofAxes srPrimaryAxes M_blk).ACU *
    (ShareDims.ofAxes srPrimaryAxes M_blk).CU))
  wit : SrRootPrimaryBlockWitness.{0} K M_blk nKeys kBal S
  hnKeys_mul_le : nKeys * (2 * kBal) ≤ (ShareDims.ofAxes srPrimaryAxes M_blk).ABU



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Root Primary Debit Accumulator, Read-Index & Budget (`ModSrRootPrimaryPlanDebits`)

Provides the Light-RAM debit-side adapters and asymptotic work budget for `ModSrRootPrimaryPlan`:
1. **`srBuildReadIdxBody` / `srBuildReadIdxSteps` / `srBuildReadIdx_ends`**:
   Builds the `n × n` lookup table `READ_IDX[b * n + i] = r` (for each active read `r < R` with
   `READ_BLK[r] = b, READ_I[r] = i`, else `-1`) in `O(n^2 + R)` steps.
2.
3. **`srRootDebit_classSum_le`**:
   Combines `srRoot_childGroup_work_le` and `srRoot_directTail_work_le` across all 6 tuple classes
   and all `O(log n)` exchange levels into a single `C_deb * (Real.log n + 1)^K_D * n^srCeilExp`
   bound!
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Active-Read Lookup Table Builder (`srBuildReadIdxBody`) -/

/-- Populates `READ_IDX[0..n*n) := -1`, then for `r = 0..R-1` sets
`READ_IDX[READ_BLK[r] * n + READ_I[r]] := r`.
Args (`0..4`): `0: n, 1: R, 2: READ_BLK, 3: READ_I, 4: READ_IDX`. Scratch: `5: k, 6: nn`. -/
def srBuildReadIdxBody : Stmt :=
  .set 6 (v 0 *' v 0) ;;
  .set 5 (k 0) ;;
  .while (v 5 <' v 6)
    (.store (v 4 +' v 5) (k 0 -' k 1) ;;
     .set 5 (v 5 +' k 1)) ;;
  .set 5 (k 0) ;;
  .while (v 5 <' v 1)
    (.store (v 4 +' M (v 2 +' v 5) *' v 0 +' M (v 3 +' v 5)) (v 5) ;;
     .set 5 (v 5 +' k 1)) ;;
  .set 0 (v 1)

def srBuildReadIdxSteps (n R : ℕ) : ℕ :=
  32 * (n * n) + 46 * R + 40


/-! ## 2. 9-Arg Positive-Sign `(r, a)` Debit Accumulator (`srRootAccumToQBody`) -/




end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Root Primary Padded `t`-Block Geometry & Rate (`ModSrRootPrimaryPlanOuter`)

Pure-math `t`-block prime-17 outer-bin geometry for `ModSrRootPrimaryPlan`:
1. **`srRootPadded_rat_ok`** (`decide +kernel`):
   All 5 wire rates of `srPrimaryAxes` exceed `4 / 1000`, and the `1 / 10^10` section-padding
   overhead `srPrimaryAxes.price / 10^10` is strictly below `srContactMargin / 16`.
2. **`srRootPrimaryBins_rate_le_padded`**:
   Extends `srRootPrimaryBins_rate_le_delta` to `M_ax = M_blk + M_blk / 10^10` at
   `t = srTensorPower (Nat.log2 n) M_blk 1` for `0 ≤ δ ≤ srContactMargin / 16`:
   `nBinOuter * T_IP (incProdTask.pars x) ≤ (C_B * C0) * (Real.log n + 1)^K_B * n^srCeilExp`.
3. **`SrRootPaddedGeom`, `srRootPaddedGeom_exists`, `srRootPaddedGeom_rebind`**:
   Constructs the padded single-block witness (`M_blk = K * 10^14`, `M_ax = M_blk + K * 10^4`)
   with `≥ 40 * K` spare bits on EVERY one of the 6 wires (`BC, AB, AC, ACU, ABU, CU`), and
   supports rebinding `(σ, lookup, Φ_block)` to ANY `S_root` depending on `(T_F, T_FO, T_O, P_a, P_b, P_axf)`
   satisfying `∀ key, (S_root key).card ≤ d.ACU`!
4. **`srRootOuter_tBlock_decomp`**:
   Packages the `srRootPrimary_tBlock_witness` invocation across all `nBinOuter` outer bins
   and proves both exact own + foreign decomposition AND the 6-class `t`-block moment bounds.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light Filter

/-! ## 1. Exact Padded-Wire Rational Inequalities -/




/-! ## 2. Padded Outer-Bin Primary Incidence Rate (`srRootPrimaryBins_rate_le_padded`) -/


/-! ## 3. Padded Single-Block Witness & Dynamic Rebinding (`SrRootPaddedGeom`) -/

/-- Padded single-block witness bundle at `M_blk = K * 10^14`, `M_ax = M_blk + K * 10^4`,
giving `≥ 40 * K` spare bits on EVERY one of the 6 wires (`BC, AB, AC, ACU, ABU, CU`). -/
structure SrRootPaddedGeom (K : ℕ) where
  kBal : ℕ
  nKeys : ℕ
  S : Fin nKeys → Finset (Fin ((ShareDims.ofAxes srPrimaryAxes (K * srRootQuotaDen + K * 10 ^ 4)).ACU *
    (ShareDims.ofAxes srPrimaryAxes (K * srRootQuotaDen + K * 10 ^ 4)).CU))
  w : SrRootPrimaryBlockWitness.{0} K (K * srRootQuotaDen + K * 10 ^ 4) nKeys kBal S
  hkBal_ge : 16 ≤ kBal
  hKeys_mul : nKeys * (2 * kBal) ≤ (ShareDims.ofAxes srPrimaryAxes (K * srRootQuotaDen + K * 10 ^ 4)).ABU
  hBudget : nKeys * (ShareDims.ofAxes srPrimaryAxes (K * srRootQuotaDen + K * 10 ^ 4)).ACU ≤ 2 ^ (2 * (2 * kBal))
  hCU_pos : 0 < (ShareDims.ofAxes srPrimaryAxes (K * srRootQuotaDen + K * 10 ^ 4)).CU
  hACU_pos : 0 < (ShareDims.ofAxes srPrimaryAxes (K * srRootQuotaDen + K * 10 ^ 4)).ACU
  hABU_pos : 0 < (ShareDims.ofAxes srPrimaryAxes (K * srRootQuotaDen + K * 10 ^ 4)).ABU
  hLog : Real.logb 2 (srRootBlkConst (K * srRootQuotaDen)) / ((K * srRootQuotaDen : ℕ) : ℝ) <
    (srContactMargin : ℝ) / 16



/-! ## 4. Exact `t`-Block Wire Slack & Outer-Bin Count Bound -/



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
# Shared-Rows Root Primary Per-Bin Restricted CSR & Donor Builder (`ModSrRootPrimaryPlanDonors`)

Materializes the bin-restricted `SrListInst` (`L_ob b j = if outerOf (b, subPool j) = ob then inst.L b j else ∅`),
its CSR `(L_OFF_OB, L_VAL_OB)`, and its duplicate-free enabled-donor list `DONORS_OB` in ONE pass
of `O(nB * nJ + totalL_ob)` Light-RAM steps!
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Bin-Restricted `SrListInst` Definition & Lemmas -/

/-- Bin-restricted `SrListInst` for outer bin `ob`: keeps `inst.L b j` iff `outerOf (b, subPool j) = ob`. -/
def srBinRestrictInst {nB numI nJ w nP nBinOuter : ℕ}
    (inst : SrListInst nB numI nJ w) (subPool : Fin nJ → Fin nP)
    (outerOf : Fin nB × Fin nP → Fin nBinOuter) (ob : Fin nBinOuter) :
    SrListInst nB numI nJ w where
  T := inst.T
  E := inst.E
  L b j := if outerOf (b, subPool j) = ob then inst.L b j else ∅
  capA := inst.capA
  capB := inst.capB
  hcapA := inst.hcapA
  hcapB v := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (inst.hcapB v)
    split_ifs
    · exact le_rfl
    · simp

/-- Exact solution-set equivalence: for any query `(r, aEff)` belonging to outer bin `ob`,
`j ∈ srInstSolSetMasked (srBinRestrictInst ... ob) ... r` with `subPool j = aEff` iff
`j ∈ srInstSolSetMasked inst ... r` with `subPool j = aEff`! -/
lemma srBinRestrictInst_mem_solSet_iff {nB numI nJ w nP nBinOuter nR : ℕ}
    (inst : SrListInst nB numI nJ w) (eyMask : Fin numI → Fin nJ → Bool)
    (subPool : Fin nJ → Fin nP) (outerOf : Fin nB × Fin nP → Fin nBinOuter)
    (readBlk : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (ob : Fin nBinOuter) (r : Fin nR) (j : Fin nJ)
    (hob : outerOf (readBlk r, subPool j) = ob) :
    j.val ∈ srInstSolSetMasked (srBinRestrictInst inst subPool outerOf ob) eyMask readBlk readI readD r ↔
    j.val ∈ srInstSolSetMasked inst eyMask readBlk readI readD r := by
  simp only [srInstSolSetMasked, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j', hj', hval⟩
    have hEq : j' = j := Fin.ext hval
    subst hEq
    refine ⟨j', ?_, rfl⟩
    simpa [srBinRestrictInst, hob] using hj'
  · rintro ⟨j', hj', hval⟩
    have hEq : j' = j := Fin.ext hval
    subst hEq
    refine ⟨j', ?_, rfl⟩
    simpa [srBinRestrictInst, hob] using hj'

/-- Exact bucketCount / bucketSum preservation on any `(r, aEff)` with `outerOf (readBlk r, aEff) = ob`. -/
lemma srBinRestrictInst_buckets_eq {nB numI nJ w nP nBinOuter nR : ℕ}
    (inst : SrListInst nB numI nJ w) (eyMask : Fin numI → Fin nJ → Bool)
    (subPool : Fin nJ → Fin nP) (p : ℕ → Fin nP) (hp : ∀ j : Fin nJ, p j.val = subPool j)
    (outerOf : Fin nB × Fin nP → Fin nBinOuter)
    (readBlk : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (ob : Fin nBinOuter) (r : Fin nR) (a : Fin nP)
    (hob : outerOf (readBlk r, a) = ob) :
    bucketCount (srInstSolSetMasked (srBinRestrictInst inst subPool outerOf ob) eyMask readBlk readI readD) p r a =
      bucketCount (srInstSolSetMasked inst eyMask readBlk readI readD) p r a ∧
    bucketSum (srInstSolSetMasked (srBinRestrictInst inst subPool outerOf ob) eyMask readBlk readI readD) p r a =
      bucketSum (srInstSolSetMasked inst eyMask readBlk readI readD) p r a := by
  have hfilt : (srInstSolSetMasked (srBinRestrictInst inst subPool outerOf ob) eyMask readBlk readI readD r).filter
      (fun u => p u = a) =
      (srInstSolSetMasked inst eyMask readBlk readI readD r).filter (fun u => p u = a) := by
    ext u; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hu, hpa⟩
      have hu_lt : u < nJ := by
        simp only [srInstSolSetMasked, Finset.mem_image] at hu
        rcases hu with ⟨j', _, rfl⟩; exact j'.isLt
      let j : Fin nJ := ⟨u, hu_lt⟩
      have hsp : subPool j = a := (hp j).symm.trans hpa
      exact ⟨(srBinRestrictInst_mem_solSet_iff inst eyMask subPool outerOf readBlk readI readD ob r j (by rw [hsp]; exact hob)).mp hu, hpa⟩
    · rintro ⟨hu, hpa⟩
      have hu_lt : u < nJ := by
        simp only [srInstSolSetMasked, Finset.mem_image] at hu
        rcases hu with ⟨j', _, rfl⟩; exact j'.isLt
      let j : Fin nJ := ⟨u, hu_lt⟩
      have hsp : subPool j = a := (hp j).symm.trans hpa
      exact ⟨(srBinRestrictInst_mem_solSet_iff inst eyMask subPool outerOf readBlk readI readD ob r j (by rw [hsp]; exact hob)).mpr hu, hpa⟩
  unfold bucketCount bucketSum
  rw [hfilt]; exact ⟨rfl, rfl⟩

/-! ## 2. Light-RAM Single-Bin Restricted CSR & Donor Builder (`srBuildBinCsrBody`) -/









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
# Shared-Rows Root Primary Foreign-Tuple Compression & Debit-Sum Conservation (`ModSrRootPrimaryPlanForeign`)

1. **`srRootTransposedSols_bijection`**:
   Exact bijection between `srListSolsMasked (srRootTransposedChildInst ...) eyMaskT` and the
   compressed foreign-debit 5-tuples `(r', i', j', d, l)` matching `srCyclicForeignTupleSumMasked`.
2. **`srRootForeignPieces_sum_eq`**:
   Whenever `nPieces` compressed `(cut, rect, slab)` pieces partition the active foreign triples
   `(ob, τ, r, a, bj, l)`, summing `(+1, +(j.val + 1))` over `srListSolsMasked inst_p eyMask_p`
   gives `(accCnt q, accSum q - accCnt q) = ∑_ob ∑_τ srCyclicForeignTupleSumMasked ...` for
   EVERY query `q = r * nPools + a`!
3.
4. **`srRootChildOrder_ok`**:
   Discharges the exact `SrChildListRate` cyclic-order window
   `w_c ≤ w ∧ 2 ^ w_c ≤ 16 * srExpSize N (srFamOrder f x) ∧ srExpSize N (srFamOrder f x) ≤ 16 * 2 ^ w_c`
   at `w_c = srDyadicExp (Nat.log2 (srSubN n)) (srFamOrder f x)` whenever `n^srP ≤ 2^w`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## 1. Exact Transposed Child Solution Bijection & Foreign-Debit Conservation -/

/-- Exact membership characterization of `srListSolsMasked (srRootTransposedChildInst ...) eyMaskT`:
each solution `s : SrSol R_rect J_rect I_slab w` corresponds 1-to-1 to a compressed foreign-debit
5-tuple `(r', i', j', d, l)` with `eyMask (iMap i') (jMap j') = true`, `pred r' j' = true`,
`d ∈ inst.E (vRMap r') (iMap i')`, `l ∈ inst.L (vDMap r' j') (jMap j')`, and
`d + (l + delta r' j') = inst.T (iMap i') (jMap j')`! -/
theorem srRootTransposedSols_mem_iff {numR numI numJ w R_rect I_slab J_rect : ℕ}
    (inst : SrListInst numR numI numJ w)
    (eyMask : Fin numI → Fin numJ → Bool)
    (vRMap : Fin R_rect → Fin numR)
    (iMap : Fin I_slab → Fin numI) (hiMap_inj : Function.Injective iMap)
    (jMap : Fin J_rect → Fin numJ)
    (vDMap : Fin R_rect → Fin J_rect → Fin numR)
    (pred : Fin R_rect → Fin J_rect → Bool)
    (delta : Fin R_rect → Fin J_rect → ZMod (2 ^ w))
    (capA_child : ℕ)
    (hcapA_child : ∀ r' : Fin R_rect,
      (∑ j' : Fin J_rect, if pred r' j' then (inst.L (vDMap r' j') (jMap j')).card else 0) ≤ capA_child)
    (s : SrSol R_rect J_rect I_slab w) :
    let instT := srRootTransposedChildInst inst vRMap iMap hiMap_inj jMap vDMap pred delta capA_child hcapA_child
    let eyMaskT : Fin J_rect → Fin I_slab → Bool := fun j' i' => eyMask (iMap i') (jMap j')
    s ∈ srListSolsMasked instT eyMaskT ↔
      eyMask (iMap s.j) (jMap s.i) = true ∧
      pred s.v s.i = true ∧
      s.l ∈ inst.E (vRMap s.v) (iMap s.j) ∧
      (s.d - delta s.v s.i) ∈ inst.L (vDMap s.v s.i) (jMap s.i) ∧
      s.l + s.d = inst.T (iMap s.j) (jMap s.i) := by
  intro instT eyMaskT
  simp only [srListSolsMasked, Finset.mem_filter, eyMaskT, instT, srRootTransposedChildInst,
    srListTranspose, srExtractedChildInst, srListSols, SrListInst.swap, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hd_mem, hl_mem, hsum⟩, hey⟩
    split_ifs at hd_mem with hpred
    · simp only [Finset.mem_image] at hd_mem
      rcases hd_mem with ⟨l0, hl0, hld_eq⟩
      have hl0_eq : s.d - delta s.v s.i = l0 := by rw [← hld_eq]; ring
      exact ⟨hey, hpred, hl_mem, hl0_eq ▸ hl0, by rw [add_comm]; exact hsum⟩
    · simp at hd_mem
  · rintro ⟨hey, hpred, hl_mem, hl0_mem, hsum⟩
    refine ⟨⟨?_, hl_mem, by rw [add_comm]; exact hsum⟩, hey⟩
    simp only [hpred, ↓reduceIte, Finset.mem_image]
    exact ⟨s.d - delta s.v s.i, hl0_mem, by ring⟩


/-! ## 2. Exact 6-Class Rate & Child Cyclic-Order Lemmas -/





/-! ## 3. Complete Root Foreign-Debit Work Bound from `SrChildListRate` -/


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Root Primary Foreign-Tuple Map Builder (`ModSrRootPrimaryPlanTupRam`)
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Pure-Math Root Piece Map Definitions -/










/-! ## 2. Light-RAM Root Foreign-Tuple Map Builder (`srBuildRootTupMapsBody`) -/





/-- Disjointness bundle for `srBuildRootTupMaps_ends`: all 7 output arrays are pairwise disjoint
and disjoint from all 5 input arrays. -/
structure SrRootTupMapsDisj (nB numI nJ nP R_rect I_slab J_rect : ℕ)
    (SUB_POOL POINT_PHASE TUP_VD COL_OK COL_AD : ℕ)
    (VR_MAP I_MAP I_INV J_MAP VD_MAP PRED DELTA : ℕ) : Prop where
  hdisj : ∀ a,
    let inR :=
      (SUB_POOL ≤ a ∧ a < SUB_POOL + nJ) ∨
      (POINT_PHASE ≤ a ∧ a < POINT_PHASE + nB * nP) ∨
      (TUP_VD ≤ a ∧ a < TUP_VD + R_rect) ∨
      (COL_OK ≤ a ∧ a < COL_OK + J_rect) ∨
      (COL_AD ≤ a ∧ a < COL_AD + J_rect)
    let o1 := VR_MAP ≤ a ∧ a < VR_MAP + R_rect
    let o2 := I_MAP ≤ a ∧ a < I_MAP + I_slab
    let o3 := I_INV ≤ a ∧ a < I_INV + numI
    let o4 := J_MAP ≤ a ∧ a < J_MAP + J_rect
    let o5 := VD_MAP ≤ a ∧ a < VD_MAP + R_rect * J_rect
    let o6 := PRED ≤ a ∧ a < PRED + R_rect * J_rect
    let o7 := DELTA ≤ a ∧ a < DELTA + R_rect * J_rect
    ¬ (inR ∧ (o1 ∨ o2 ∨ o3 ∨ o4 ∨ o5 ∨ o6 ∨ o7)) ∧
    ¬ (o1 ∧ (o2 ∨ o3 ∨ o4 ∨ o5 ∨ o6 ∨ o7)) ∧
    ¬ (o2 ∧ (o3 ∨ o4 ∨ o5 ∨ o6 ∨ o7)) ∧
    ¬ (o3 ∧ (o4 ∨ o5 ∨ o6 ∨ o7)) ∧
    ¬ (o4 ∧ (o5 ∨ o6 ∨ o7)) ∧
    ¬ (o5 ∧ (o6 ∨ o7)) ∧
    ¬ (o6 ∧ o7)

/-! ## 3. Stage 1 & Stage 2 Proofs -/




/-! ## 4. Top-Level Specification (`srBuildRootTupMaps_ends`) -/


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
# Planner hub, R4 core: pieces partition the foreign incidences (`ModSr2HubPlanForeign`)

Standalone (independent of the `ModSr2HubDefs` record formats, which are being redesigned).

Setting: a list instance `inst` (the root, or a bin-restricted root), its `EY` mask, reads
`(readBlock, readI, readD)`, pools, phases and one transporter frame `(A, toPhys)`, exactly the
arguments of `srCyclicForeignTupleSumMasked`. A **piece** (`Sr2hpfPiece`) is a transposed child
(`srRootTransposedChildInst`) with child mask `eyMask (iMap i') (jMap j')` and a receiver pool
`aOf r'` per child row. A child solution `s` is charged, at every read `r` with
`readBlock r = vRMap s.v` and `readI r = iMap s.j`, to `(r, aOf s.v)` with name `jMap s.i`
(the donor name): the old `srRootAccumToQBody` rule
`q = READ_IDX[VR_MAP[v'] n + I_MAP[i']] · nPools + A_ORIG_MAP[v']`, name `J_MAP[j']`.

**Main theorem** `sr2hpf_pieces_eq_foreign`: if the active piece cells `(pc, r', j', r)` map
bijectively (through `r, aOf r', (vDMap r' j', jMap j')`) onto the foreign donor triples
`(r, a, (v', j))` that some transporter tuple accepts, and `delta` is the phase difference, then
for every weight `g` the total charge of all pieces equals the total foreign sum
`∑ r a τ (bj, l accepted) g r a j`. Specialized to `g r a j = Pi.single (slot r a) (1, j)` this is
R4 (`PiecesSem`) in the slot-carrying form (`sr2hpf_foreign_value`).

Needs `hreadE : inst.E (readBlock r) (readI r) = {readD r}` (reads are requested pairs carrying
their own `Z` value). For the root instance this is `RQ = 1` and `readD r = Z (readBlk r) (readI r)`
at every read.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Tau
variable {X K U V Inv Lbl : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder X]
  [AddCommGroup K] [Fintype K] [DecidableEq K] [LinearOrder K]
  [DecidableEq U] [LinearOrder U] [DecidableEq V] [LinearOrder V] [DecidableEq Inv] [DecidableEq Lbl]
  (A : TransporterAction X K U V)

omit [DecidableEq Inv] [DecidableEq Lbl] in
/-- At most one transporter tuple accepts a given ordered pair. -/
lemma sr2hpf_accepts_unique {τ₁ τ₂ : TransporterTuple Lbl X K} {D R : PhysPoint Inv Lbl U V}
    (h₁ : accepts A τ₁ D R) (h₂ : accepts A τ₂ D R) : τ₁ = τ₂ := by
  obtain ⟨_, hl1, hR1, hx1, hk1⟩ := h₁
  obtain ⟨_, hl2, hR2, hx2, hk2⟩ := h₂
  have e1 : R.lbl = τ₁.lblR := by rw [hR1]; rfl
  have e2 : R.lbl = τ₂.lblR := by rw [hR2]; rfl
  ext
  · exact hl1.symm.trans hl2
  · exact e1.symm.trans e2
  · exact hx1.symm.trans hx2
  · exact hk1.symm.trans hk2

/-- A sum over tuples of an acceptance indicator collapses to the existence of one. -/
lemma sr2hpf_sum_accepts [Fintype Lbl] {M : Type*} [AddCommMonoid M]
    (D R : PhysPoint Inv Lbl U V) (h : M) :
    (∑ τ : TransporterTuple Lbl X K, if accepts A τ D R then h else 0) =
      if ∃ τ : TransporterTuple Lbl X K, accepts A τ D R then h else 0 := by
  classical
  by_cases hex : ∃ τ : TransporterTuple Lbl X K, accepts A τ D R
  · obtain ⟨τ0, h0⟩ := hex
    rw [if_pos ⟨τ0, h0⟩, Finset.sum_eq_single τ0 (fun τ _ hτ => by
      rw [if_neg (fun h' => hτ (sr2hpf_accepts_unique A h' h0))]) (by simp), if_pos h0]
  · rw [if_neg hex]
    exact Finset.sum_eq_zero fun τ _ => by rw [if_neg (fun h' => hex ⟨τ, h'⟩)]

end Tau

/-! ## 1. Pieces -/

/-- One foreign piece over a list instance: transposed-child geometry plus the receiver pool of
each child row. -/
structure Sr2hpfPiece {nB numI nJ w : ℕ} (nP : ℕ) (inst : SrListInst nB numI nJ w) where
  R_rect : ℕ
  I_slab : ℕ
  J_rect : ℕ
  capA_child : ℕ
  vRMap : Fin R_rect → Fin nB
  iMap : Fin I_slab → Fin numI
  hiMap : Function.Injective iMap
  jMap : Fin J_rect → Fin nJ
  vDMap : Fin R_rect → Fin J_rect → Fin nB
  pred : Fin R_rect → Fin J_rect → Bool
  delta : Fin R_rect → Fin J_rect → ZMod (2 ^ w)
  hcapA : ∀ r' : Fin R_rect, (∑ j' : Fin J_rect,
    if pred r' j' then (inst.L (vDMap r' j') (jMap j')).card else 0) ≤ capA_child
  aOf : Fin R_rect → Fin nP

namespace Sr2hpfPiece

variable {nB numI nJ w nP : ℕ} {inst : SrListInst nB numI nJ w} (pc : Sr2hpfPiece nP inst)

/-- The transposed child instance. -/
def child : SrListInst pc.R_rect pc.J_rect pc.I_slab w :=
  srRootTransposedChildInst inst pc.vRMap pc.iMap pc.hiMap pc.jMap pc.vDMap pc.pred pc.delta
    pc.capA_child pc.hcapA

/-- Child mask: the root `EY` mask at the mapped cell. -/
def mask (eyMask : Fin numI → Fin nJ → Bool) : Fin pc.J_rect → Fin pc.I_slab → Bool :=
  fun j' i' => eyMask (pc.iMap i') (pc.jMap j')

/-- Masked child solutions. -/
def sols (eyMask : Fin numI → Fin nJ → Bool) : Finset (SrSol pc.R_rect pc.J_rect pc.I_slab w) :=
  srListSolsMasked pc.child (pc.mask eyMask)

lemma mem_sols (eyMask : Fin numI → Fin nJ → Bool) (s : SrSol pc.R_rect pc.J_rect pc.I_slab w) :
    s ∈ pc.sols eyMask ↔
      eyMask (pc.iMap s.j) (pc.jMap s.i) = true ∧ pc.pred s.v s.i = true ∧
      s.l ∈ inst.E (pc.vRMap s.v) (pc.iMap s.j) ∧
      (s.d - pc.delta s.v s.i) ∈ inst.L (pc.vDMap s.v s.i) (pc.jMap s.i) ∧
      s.l + s.d = inst.T (pc.iMap s.j) (pc.jMap s.i) :=
  srRootTransposedSols_mem_iff inst eyMask pc.vRMap pc.iMap pc.hiMap pc.jMap pc.vDMap pc.pred
    pc.delta pc.capA_child pc.hcapA s

/-- Total charge of a piece for the weight `g r a j` (sum over reads matching the solution). -/
def charge {nR : ℕ} {M : Type*} [AddCommMonoid M] (eyMask : Fin numI → Fin nJ → Bool)
    (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (g : Fin nR → Fin nP → ℕ → M) : M :=
  ∑ s ∈ pc.sols eyMask, ∑ r : Fin nR,
    if readBlock r = pc.vRMap s.v ∧ readI r = pc.iMap s.j then g r (pc.aOf s.v) (pc.jMap s.i).val
    else 0

end Sr2hpfPiece

/-! ## 2. The partition theorem -/

section Main

variable {nB numI nJ w nP nR : ℕ} {X K U V Inv Lbl : Type*}
  [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder X]
  [AddCommGroup K] [Fintype K] [DecidableEq K] [LinearOrder K]
  [DecidableEq U] [LinearOrder U] [DecidableEq V] [LinearOrder V]
  [DecidableEq Inv] [DecidableEq Lbl] [Fintype Lbl]
  (inst : SrListInst nB numI nJ w) (eyMask : Fin numI → Fin nJ → Bool)
  (pool : Fin nJ → Fin nP) (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
  (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
  (A : TransporterAction X K U V) (toPhys : Fin nB × Fin nP → PhysPoint Inv Lbl U V)
  (Q : Fin nR → Fin nP → Bool)

/-- An active piece cell: child row `r'` and donor column `j'` of piece `pc`, at read `r`. -/
def sr2hpfCellOK {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pcs : ι → Sr2hpfPiece nP inst)
    (c : (Σ pc : ι, Fin (pcs pc).R_rect × Fin (pcs pc).J_rect) × Fin nR) : Prop :=
  (pcs c.1.1).pred c.1.2.1 c.1.2.2 = true ∧ readBlock c.2 = (pcs c.1.1).vRMap c.1.2.1 ∧
    (∃ i', (pcs c.1.1).iMap i' = readI c.2) ∧
    eyMask (readI c.2) ((pcs c.1.1).jMap c.1.2.2) = true ∧
    (inst.L ((pcs c.1.1).vDMap c.1.2.1 c.1.2.2) ((pcs c.1.1).jMap c.1.2.2)).Nonempty

/-- The foreign donor triple of a cell: read, receiver pool, donor cell. -/
def sr2hpfCellImg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pcs : ι → Sr2hpfPiece nP inst)
    (c : (Σ pc : ι, Fin (pcs pc).R_rect × Fin (pcs pc).J_rect) × Fin nR) :
    Fin nR × Fin nP × (Fin nB × Fin nJ) :=
  (c.2, (pcs c.1.1).aOf c.1.2.1, ((pcs c.1.1).vDMap c.1.2.1 c.1.2.2, (pcs c.1.1).jMap c.1.2.2))

/-- **Partition hypotheses** (the planner's R4 obligation) for the queries `(r, a)` with
`Q r a` (e.g. the queries of one bin): active cells carry the phase difference, are accepted by
some tuple, land on queries in `Q`, map injectively, and cover every accepted foreign donor triple
of a query in `Q`. -/
structure Sr2hpfPartition {ι : Type*} [Fintype ι] [DecidableEq ι] (pcs : ι → Sr2hpfPiece nP inst) : Prop where
  hdelta : ∀ c, sr2hpfCellOK inst eyMask readBlock readI pcs c →
    (pcs c.1.1).delta c.1.2.1 c.1.2.2 =
      pointPhase (readBlock c.2, (pcs c.1.1).aOf c.1.2.1) -
        pointPhase ((pcs c.1.1).vDMap c.1.2.1 c.1.2.2, pool ((pcs c.1.1).jMap c.1.2.2))
  hQ : ∀ c, sr2hpfCellOK inst eyMask readBlock readI pcs c → Q c.2 ((pcs c.1.1).aOf c.1.2.1) = true
  hacc : ∀ c, sr2hpfCellOK inst eyMask readBlock readI pcs c →
    ∃ τ : TransporterTuple Lbl X K, accepts A τ
      (toPhys ((pcs c.1.1).vDMap c.1.2.1 c.1.2.2, pool ((pcs c.1.1).jMap c.1.2.2)))
      (toPhys (readBlock c.2, (pcs c.1.1).aOf c.1.2.1))
  hinj : ∀ c₁ c₂, sr2hpfCellOK inst eyMask readBlock readI pcs c₁ →
    sr2hpfCellOK inst eyMask readBlock readI pcs c₂ →
    sr2hpfCellImg inst pcs c₁ = sr2hpfCellImg inst pcs c₂ → c₁ = c₂
  hsurj : ∀ (r : Fin nR) (a : Fin nP) (bj : Fin nB × Fin nJ) (τ : TransporterTuple Lbl X K),
    Q r a = true → eyMask (readI r) bj.2 = true → (inst.L bj.1 bj.2).Nonempty →
    accepts A τ (toPhys (bj.1, pool bj.2)) (toPhys (readBlock r, a)) →
    ∃ c, sr2hpfCellOK inst eyMask readBlock readI pcs c ∧ sr2hpfCellImg inst pcs c = (r, a, bj)

/-- The foreign side for weight `g`, `τ`-free and flat: accepted donor triples with their
matching `L` value. -/
def sr2hpfFgnSet : Finset (Fin nR × Fin nP × (Fin nB × Fin nJ) × ZMod (2 ^ w)) :=
  Finset.univ.filter fun y => Q y.1 y.2.1 = true ∧
    eyMask (readI y.1) y.2.2.1.2 = true ∧ (inst.L y.2.2.1.1 y.2.2.1.2).Nonempty ∧
    (∃ τ : TransporterTuple Lbl X K,
      accepts A τ (toPhys (y.2.2.1.1, pool y.2.2.1.2)) (toPhys (readBlock y.1, y.2.1))) ∧
    y.2.2.2 ∈ inst.L y.2.2.1.1 y.2.2.1.2 ∧
    readD y.1 + (y.2.2.2 - pointPhase (y.2.2.1.1, pool y.2.2.1.2) + pointPhase (readBlock y.1, y.2.1)) =
      inst.T (readI y.1) y.2.2.1.2


lemma sr2hpf_fgn_flat {M : Type*} [AddCommMonoid M] (g : Fin nR → Fin nP → ℕ → M) :
    (∑ r : Fin nR, ∑ a : Fin nP, if Q r a = true then ∑ τ : TransporterTuple Lbl X K,
      ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
          eyMask (readI r) bj.2 = true ∧ (inst.L bj.1 bj.2).Nonempty ∧
          accepts A τ (toPhys (bj.1, pool bj.2)) (toPhys (readBlock r, a))),
        ∑ l ∈ (inst.L bj.1 bj.2).filter (fun l =>
            readD r + (l - pointPhase (bj.1, pool bj.2) + pointPhase (readBlock r, a)) =
              inst.T (readI r) bj.2),
          g r a bj.2.val else 0) =
      ∑ y ∈ sr2hpfFgnSet inst eyMask pool pointPhase readBlock readI readD A toPhys Q,
        g y.1 y.2.1 y.2.2.1.2.val := by
  classical
  rw [sr2hpfFgnSet, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hQ : Q r a = true
  swap
  · rw [if_neg hQ]; symm
    exact Finset.sum_eq_zero fun bj _ => Finset.sum_eq_zero fun l _ => by
      rw [if_neg]; rintro ⟨h, _⟩; exact hQ h
  rw [if_pos hQ]
  simp only [hQ, true_and]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun bj _ => ?_
  by_cases hP : eyMask (readI r) bj.2 = true ∧ (inst.L bj.1 bj.2).Nonempty
  · have hcol := sr2hpf_sum_accepts A (toPhys (bj.1, pool bj.2)) (toPhys (readBlock r, a))
      (∑ l ∈ inst.L bj.1 bj.2, if readD r + (l - pointPhase (bj.1, pool bj.2) +
          pointPhase (readBlock r, a)) = inst.T (readI r) bj.2 then g r a bj.2.val else 0)
    simp only [hP, true_and]
    rw [hcol]
    by_cases hex : ∃ τ : TransporterTuple Lbl X K,
        accepts A τ (toPhys (bj.1, pool bj.2)) (toPhys (readBlock r, a))
    · rw [if_pos hex]
      simp only [hex, true_and]
      rw [← Finset.sum_subset (Finset.subset_univ (inst.L bj.1 bj.2))
        (fun x _ hx => by rw [if_neg (fun h => hx h.1)])]
      exact Finset.sum_congr rfl fun x hx => by simp [hx]
    · rw [if_neg hex]
      symm; refine Finset.sum_eq_zero fun l _ => ?_
      rw [if_neg]; rintro ⟨h, _⟩; exact hex h
  · have h0 : ∀ τ : TransporterTuple Lbl X K, ¬ (eyMask (readI r) bj.2 = true ∧
        (inst.L bj.1 bj.2).Nonempty ∧
        accepts A τ (toPhys (bj.1, pool bj.2)) (toPhys (readBlock r, a))) :=
      fun τ h => hP ⟨h.1, h.2.1⟩
    rw [Finset.sum_eq_zero fun τ _ => if_neg (h0 τ)]
    symm; refine Finset.sum_eq_zero fun l _ => ?_
    rw [if_neg]; rintro ⟨h1, h2, _⟩; exact hP ⟨h1, h2⟩

/-- The piece side, flat: (piece, masked child solution, matching read). -/
def sr2hpfChgSet {ι : Type*} [Fintype ι] [DecidableEq ι] (pcs : ι → Sr2hpfPiece nP inst) :
    Finset ((Σ pc : ι, SrSol (pcs pc).R_rect (pcs pc).J_rect (pcs pc).I_slab w) × Fin nR) :=
  ((Finset.univ.sigma fun pc => (pcs pc).sols eyMask) ×ˢ Finset.univ).filter fun x =>
    readBlock x.2 = (pcs x.1.1).vRMap x.1.2.v ∧ readI x.2 = (pcs x.1.1).iMap x.1.2.j

lemma sr2hpf_charge_flat {ι : Type*} [Fintype ι] [DecidableEq ι] (pcs : ι → Sr2hpfPiece nP inst) {M : Type*}
    [AddCommMonoid M] (g : Fin nR → Fin nP → ℕ → M) :
    ∑ pc, (pcs pc).charge eyMask readBlock readI g =
      ∑ x ∈ sr2hpfChgSet inst eyMask readBlock readI pcs,
        g x.2 ((pcs x.1.1).aOf x.1.2.v) ((pcs x.1.1).jMap x.1.2.i).val := by
  rw [sr2hpfChgSet, Finset.sum_filter, Finset.sum_product, Finset.sum_sigma]
  rfl

lemma sr2hpf_sol_ext {a b c : ℕ} {s t : SrSol a b c w} (h1 : s.v = t.v) (h2 : s.i = t.i)
    (h3 : s.d = t.d) (h4 : s.j = t.j) (h5 : s.l = t.l) : s = t := by
  cases s; cases t; simp_all

/-- **R4 core.** Under the partition hypotheses, the pieces' total charge equals the foreign
sum (flat form, `sr2hpf_fgn_flat` gives the nested `srCyclicForeignTupleSumMasked` shape). -/
theorem sr2hpf_pieces_eq_fgnSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pcs : ι → Sr2hpfPiece nP inst)
    (hP : Sr2hpfPartition inst eyMask pool pointPhase readBlock readI A toPhys Q pcs)
    (hreadE : ∀ r, inst.E (readBlock r) (readI r) = {readD r})
    {M : Type*} [AddCommMonoid M] (g : Fin nR → Fin nP → ℕ → M) :
    ∑ pc, (pcs pc).charge eyMask readBlock readI g =
      ∑ y ∈ sr2hpfFgnSet inst eyMask pool pointPhase readBlock readI readD A toPhys Q,
        g y.1 y.2.1 y.2.2.1.2.val := by
  classical
  rw [sr2hpf_charge_flat]
  refine Finset.sum_bij (fun x _ => (x.2, (pcs x.1.1).aOf x.1.2.v,
      ((pcs x.1.1).vDMap x.1.2.v x.1.2.i, (pcs x.1.1).jMap x.1.2.i),
      x.1.2.d - (pcs x.1.1).delta x.1.2.v x.1.2.i)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨pc, s⟩, r⟩ hx
    simp only [sr2hpfChgSet, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
      Finset.mem_univ, true_and, and_true] at hx
    obtain ⟨hs, hb, hi⟩ := hx
    obtain ⟨hey, hpred, hE, hL, hsum⟩ := ((pcs pc).mem_sols eyMask s).1 hs
    have hl : s.l = readD r := by
      rw [← hb, ← hi, hreadE] at hE; exact Finset.mem_singleton.1 hE
    have hc : sr2hpfCellOK inst eyMask readBlock readI pcs (⟨pc, (s.v, s.i)⟩, r) :=
      ⟨hpred, hb, ⟨s.j, hi.symm⟩, by rw [hi]; exact hey, ⟨_, hL⟩⟩
    have hδ := hP.hdelta _ hc
    simp only at hδ
    simp only [sr2hpfFgnSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hP.hQ _ hc, by rw [hi]; exact hey, ⟨_, hL⟩, hP.hacc _ hc, hL, ?_⟩
    rw [hi, ← hsum, hδ, ← hl]; ring
  · rintro ⟨⟨pc₁, s₁⟩, r₁⟩ hx₁ ⟨⟨pc₂, s₂⟩, r₂⟩ hx₂ heq
    simp only [sr2hpfChgSet, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
      Finset.mem_univ, true_and, and_true] at hx₁ hx₂
    obtain ⟨hs₁, hb₁, hi₁⟩ := hx₁
    obtain ⟨hs₂, hb₂, hi₂⟩ := hx₂
    obtain ⟨hey₁, hpred₁, hE₁, hL₁, -⟩ := ((pcs pc₁).mem_sols eyMask s₁).1 hs₁
    obtain ⟨hey₂, hpred₂, hE₂, hL₂, -⟩ := ((pcs pc₂).mem_sols eyMask s₂).1 hs₂
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, ha, ⟨hv, hj⟩, hd⟩ := heq
    have hc₁ : sr2hpfCellOK inst eyMask readBlock readI pcs (⟨pc₁, (s₁.v, s₁.i)⟩, r₁) :=
      ⟨hpred₁, hb₁, ⟨s₁.j, hi₁.symm⟩, by rw [hi₁]; exact hey₁, ⟨_, hL₁⟩⟩
    have hc₂ : sr2hpfCellOK inst eyMask readBlock readI pcs (⟨pc₂, (s₂.v, s₂.i)⟩, r₁) :=
      ⟨hpred₂, hb₂, ⟨s₂.j, hi₂.symm⟩, by rw [hi₂]; exact hey₂, ⟨_, hL₂⟩⟩
    have hcc := hP.hinj _ _ hc₁ hc₂ (by
      simp only [sr2hpfCellImg]; rw [ha, hv, hj])
    simp only [Prod.mk.injEq, and_true] at hcc
    obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 hcc
    have hh' := eq_of_heq hh
    simp only [Prod.mk.injEq] at hh'
    obtain ⟨hvv, hii⟩ := hh'
    have hjj : s₁.j = s₂.j := (pcs pc₁).hiMap (hi₁.symm.trans hi₂)
    have hll : s₁.l = s₂.l := by
      rw [← hb₁, ← hi₁, hreadE] at hE₁
      rw [← hb₂, ← hi₂, hreadE] at hE₂
      exact (Finset.mem_singleton.1 hE₁).trans (Finset.mem_singleton.1 hE₂).symm
    have hdd : s₁.d = s₂.d := by rw [hvv, hii] at hd; exact sub_left_injective hd
    rw [sr2hpf_sol_ext hvv hii hdd hjj hll]
  · rintro ⟨r, a, ⟨v', j⟩, l⟩ hy
    simp only [sr2hpfFgnSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨hQra, hey, hne, ⟨τ, hτ⟩, hl, hph⟩ := hy
    obtain ⟨⟨⟨pc, r', j'⟩, r₀⟩, hc, himg⟩ := hP.hsurj r a (v', j) τ hQra hey hne hτ
    simp only [sr2hpfCellImg, Prod.mk.injEq] at himg
    obtain ⟨rfl, rfl, rfl, rfl⟩ := himg
    have hδ := hP.hdelta _ hc
    obtain ⟨hpred, hb, ⟨i', hi'⟩, -, -⟩ := hc
    simp only at hδ hpred hb hi'
    refine ⟨(⟨pc, ⟨r', j', l + (pcs pc).delta r' j', i', readD r₀⟩⟩, r₀), ?_, ?_⟩
    · simp only [sr2hpfChgSet, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
        Finset.mem_univ, true_and, and_true]
      refine ⟨((pcs pc).mem_sols eyMask _).2 ⟨?_, hpred, ?_, ?_, ?_⟩, hb, hi'.symm⟩
      · simp only; rw [hi']; exact hey
      · simp only; rw [← hb, hi', hreadE]; exact Finset.mem_singleton_self _
      · simp only [add_sub_cancel_right]; exact hl
      · simp only; rw [hi', ← hph, hδ]; ring
    · simp only [add_sub_cancel_right]

/-- **R4 core, nested form.** -/
theorem sr2hpf_pieces_eq_foreign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pcs : ι → Sr2hpfPiece nP inst)
    (hP : Sr2hpfPartition inst eyMask pool pointPhase readBlock readI A toPhys Q pcs)
    (hreadE : ∀ r, inst.E (readBlock r) (readI r) = {readD r})
    {M : Type*} [AddCommMonoid M] (g : Fin nR → Fin nP → ℕ → M) :
    ∑ pc, (pcs pc).charge eyMask readBlock readI g =
      ∑ r : Fin nR, ∑ a : Fin nP, if Q r a = true then ∑ τ : TransporterTuple Lbl X K,
        ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
            eyMask (readI r) bj.2 = true ∧ (inst.L bj.1 bj.2).Nonempty ∧
            accepts A τ (toPhys (bj.1, pool bj.2)) (toPhys (readBlock r, a))),
          ∑ l ∈ (inst.L bj.1 bj.2).filter (fun l =>
              readD r + (l - pointPhase (bj.1, pool bj.2) + pointPhase (readBlock r, a)) =
                inst.T (readI r) bj.2),
            g r a bj.2.val else 0 := by
  rw [sr2hpf_pieces_eq_fgnSet inst eyMask pool pointPhase readBlock readI readD A toPhys Q pcs hP
    hreadE g, sr2hpf_fgn_flat]

/-- **R4 core, value form.** Charging `(1, j)` at slot `slot r a`, the pieces add up to the
per-query foreign sums of the transporter frame (`srCyclicForeignTupleSumMasked`), which is the
foreign part of the suffix identity `srCyclicRawAnswer_eq_own_add_foreign_of_suffix`. -/
theorem sr2hpf_pieces_eq_foreign_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pcs : ι → Sr2hpfPiece nP inst)
    (hP : Sr2hpfPartition inst eyMask pool pointPhase readBlock readI A toPhys Q pcs)
    (hreadE : ∀ r, inst.E (readBlock r) (readI r) = {readD r})
    {κ : Type*} [DecidableEq κ] (slot : Fin nR → Fin nP → κ) :
    ∑ pc, (pcs pc).charge eyMask readBlock readI
        (fun r a j => Pi.single (slot r a) ((1 : ℤ), (j : ℤ))) =
      ∑ r : Fin nR, ∑ a : Fin nP, if Q r a = true then Pi.single (M := fun _ : κ => ℤ × ℤ)
        (slot r a) (∑ τ : TransporterTuple Lbl X K,
        srCyclicForeignTupleSumMasked inst eyMask pool pointPhase readBlock readI readD A toPhys
          τ r a) else 0 := by
  rw [sr2hpf_pieces_eq_foreign inst eyMask pool pointPhase readBlock readI readD A toPhys Q pcs
    hP hreadE]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs with hQ
  swap; · rfl
  have hφ : ∀ z : ℤ × ℤ, Pi.single (slot r a) z =
      AddMonoidHom.single (fun _ : κ => ℤ × ℤ) (slot r a) z := fun _ => rfl
  simp only [hφ, map_sum, srCyclicForeignTupleSumMasked]

end Main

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
# Read index with the "−1 off the reads" guarantee (`ModSr2RootReadIdx`)

`sr2ri_buildReadIdx_ends`: `srBuildReadIdx_ends` (ModSrRootPrimaryPlanDebits) plus the fact that
every `READ_IDX` cell not hit by a read holds `−1` (the body first fills the block with `−1`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

lemma sr2ri_lin_lt {b i n : ℕ} (hb : b < n) (hi : i < n) : b * n + i < n * n := by
  have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hb); rw [Nat.succ_mul] at this; omega

lemma sr2ri_lin_inj {b i b' i' n : ℕ} (_hb : b < n) (hi : i < n) (_hb' : b' < n) (hi' : i' < n)
    (h : b * n + i = b' * n + i') : b = b' ∧ i = i' := by
  have hn : 0 < n := by omega
  have h1 : (b * n + i) % n = (b' * n + i') % n := by rw [h]
  have h2 : (b * n + i) / n = (b' * n + i') / n := by rw [h]
  rw [mul_comm b n, mul_comm b' n, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hi'] at h1
  rw [mul_comm b n, mul_comm b' n, Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt hi,
    Nat.div_eq_of_lt hi'] at h2
  omega

theorem sr2ri_buildReadIdx_ends {lim : Limits} {Prog : Program}
    {dp n R READ_BLK READ_I READ_IDX : ℕ}
    {readBlk readI : Fin R → Fin n} {μ : ℕ → ℤ}
    (hinj : Function.Injective fun r : Fin R => (readBlk r, readI r))
    (hRB : ∀ r : Fin R, μ (READ_BLK + r.val) = ((readBlk r).val : ℤ))
    (hRI : ∀ r : Fin R, μ (READ_I + r.val) = ((readI r).val : ℤ))
    (hsp : READ_BLK + R ≤ lim.space ∧ READ_I + R ≤ lim.space ∧ READ_IDX + n * n ≤ lim.space)
    (hdisj : ∀ a, READ_IDX ≤ a → a < READ_IDX + n * n →
      (a < READ_BLK ∨ READ_BLK + R ≤ a) ∧ (a < READ_I ∨ READ_I + R ≤ a))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hwR : ((R + 1 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim Prog dp srBuildReadIdxBody
      ⟨frame [(n : ℤ), R, READ_BLK, READ_I, READ_IDX], μ⟩
      (srBuildReadIdxSteps n R) fun σ =>
        σ.loc 0 = (R : ℤ) ∧
        (∀ r : Fin R, σ.mem (READ_IDX + (readBlk r).val * n + (readI r).val) = (r.val : ℤ)) ∧
        (∀ a, a < READ_IDX ∨ READ_IDX + n * n ≤ a → σ.mem a = μ a) ∧
        (∀ b i : Fin n, (∀ r : Fin R, ¬(readBlk r = b ∧ readI r = i)) →
          σ.mem (READ_IDX + b.val * n + i.val) = -1) := by
  let initL : List ℤ := [(n : ℤ), R, READ_BLK, READ_I, READ_IDX]
  unfold srBuildReadIdxBody srBuildReadIdxSteps
  have hnn_sp : n * n ≤ lim.space := by omega
  refine sr_setThen ((n * n : ℕ) : ℤ) ?_
    (sr_gv_mulN (sr_gv_var (by simp [frame])) (sr_gv_var (by simp [frame])) (by omega)) (by light_time)
  set l1 := Function.update (frame initL) 6 ((n * n : ℕ) : ℤ)
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  set l2 := Function.update l1 5 (0 : ℤ)
  let I1 (k : ℕ) (σ : State) : Prop :=
    k ≤ n * n ∧ (∀ r < 5, σ.loc r = frame initL r) ∧ σ.loc 5 = (k : ℤ) ∧ σ.loc 6 = ((n * n : ℕ) : ℤ) ∧
    (∀ a, a < READ_IDX ∨ READ_IDX + n * n ≤ a → σ.mem a = μ a) ∧
    (∀ a, READ_IDX ≤ a → a < READ_IDX + k → σ.mem a = -1)
  refine sr_next (32 * (n * n) + 10)
    (Ends.mono (T := (n * n) * (3 + 1 + 28) + (3 + 1)) (Q := I1 (n * n))
      (Ends.whileConst I1 (n * n) 28 ?s1 ?r1 ?d1 (by simp [Cond.cost, Expr.cost]))
      (by omega) (fun _ h => h)) (by simp only [Expr.cost]; omega) ?_
  case s1 => exact ⟨Nat.zero_le _, fun r hr => by simp [l2, l1, initL, frame, Function.update_of_ne (by omega : r ≠ 5), Function.update_of_ne (by omega : r ≠ 6)],
    by simp [l2], by simp [l2, l1], fun _ _ => rfl, fun a h1 h2 => by omega⟩
  case r1 =>
    intro idx ⟨lock, μk⟩ hk ⟨_, hlock, h5k, h6k, hpresk, hneg⟩; dsimp only at hlock h5k h6k hpresk hneg
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5k, h6k]; omega, ?_⟩
    have hm1 : SrGives lim ⟨lock, μk⟩ (k 0 -' k 1) (-1 : ℤ) :=
      ⟨⟨by simp [Expr.Safe]; omega, by simp [Expr.Safe]; omega, by simp [Expr.val, Op.eval]; omega⟩, by simp [Expr.val, Op.eval]⟩
    refine sr_storeThen (READ_IDX + idx) (-1 : ℤ) ?_
      ⟨sr_gv_addN (sr_gv_var (by simpa [initL, frame] using hlock 4 (by omega))) (sr_gv_var h5k) (by omega), hm1, by omega⟩ (by light_time)
    refine sr_set ((idx + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var h5k) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
    exact ⟨hk, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 5), hlock r hr], by simp,
      by simp [h6k],
      fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresk a ha,
      fun a h1 h2 => by
        dsimp only
        by_cases hae : a = READ_IDX + idx
        · subst hae; exact Function.update_self _ _ _
        · rw [Function.update_of_ne hae]; exact hneg a h1 (by omega)⟩
  case d1 =>
    intro ⟨locf, μf⟩ hI; have ⟨_, _, h5f, h6f, _⟩ := hI; dsimp only at h5f h6f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5f, h6f]; omega, hI⟩
  rintro ⟨l3, μ3⟩ ⟨_, hl3, _, _, hpres3, hneg3⟩; dsimp only at hl3 hpres3 hneg3
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I2 (m : ℕ) (σ : State) : Prop :=
    m ≤ R ∧ (∀ r < 5, σ.loc r = frame initL r) ∧ σ.loc 5 = (m : ℤ) ∧
    (∀ r : Fin R, r.val < m → σ.mem (READ_IDX + (readBlk r).val * n + (readI r).val) = (r.val : ℤ)) ∧
    (∀ a, a < READ_IDX ∨ READ_IDX + n * n ≤ a → σ.mem a = μ a) ∧
    (∀ b i : Fin n, (∀ r : Fin R, r.val < m → ¬(readBlk r = b ∧ readI r = i)) →
      σ.mem (READ_IDX + b.val * n + i.val) = -1)
  refine sr_next (46 * R + 10)
    (Ends.mono (T := R * (3 + 1 + 42) + (3 + 1)) (Q := I2 R)
      (Ends.whileConst I2 R 42 ?s2 ?r2 ?d2 (by simp [Cond.cost, Expr.cost]))
      (by omega) (fun _ h => h)) (by simp only [Expr.cost]; omega) ?_
  case s2 => exact ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 5), hl3 r hr], by simp,
    fun _ h => by omega, hpres3, fun b i _ => hneg3 _ (by omega) (by have := sr2ri_lin_lt b.isLt i.isLt; omega)⟩
  case r2 =>
    intro m ⟨locm, μm⟩ hm ⟨_, hlocm, h5m, hdonem, hpresm, hnegm⟩; dsimp only at hlocm h5m hdonem hpresm hnegm
    let rF : Fin R := ⟨m, hm⟩
    have hbi_lt : (readBlk rF).val * n + (readI rF).val < n * n := by
      have := Nat.mul_le_mul_right n (readBlk rF).isLt; rw [Nat.succ_mul] at this; have := (readI rF).isLt; omega
    have hRB_m : μm (READ_BLK + m) = ((readBlk rF).val : ℤ) := by
      rw [hpresm _ (by by_contra h; push Not at h; have := (hdisj _ h.1 h.2).1; omega), hRB rF]
    have hRI_m : μm (READ_I + m) = ((readI rF).val : ℤ) := by
      rw [hpresm _ (by by_contra h; push Not at h; have := (hdisj _ h.1 h.2).2; omega), hRI rF]
    have h0m : locm 0 = (n : ℤ) := by simpa [initL, frame] using hlocm 0 (by omega)
    have h1m : locm 1 = (R : ℤ) := by simpa [initL, frame] using hlocm 1 (by omega)
    have h2m : locm 2 = (READ_BLK : ℤ) := by simpa [initL, frame] using hlocm 2 (by omega)
    have h3m : locm 3 = (READ_I : ℤ) := by simpa [initL, frame] using hlocm 3 (by omega)
    have h4m : locm 4 = (READ_IDX : ℤ) := by simpa [initL, frame] using hlocm 4 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5m, h1m]; omega, ?_⟩
    have haddr_gv : SrGives lim ⟨locm, μm⟩ (v 4 +' M (v 2 +' v 5) *' v 0 +' M (v 3 +' v 5))
        ((READ_IDX + (readBlk rF).val * n + (readI rF).val : ℕ) : ℤ) := by
      refine sr_gv_addN
        (sr_gv_addN (sr_gv_var h4m)
          (sr_gv_mulN (sr_gv_load (sr_gv_addN (sr_gv_var h2m) (sr_gv_var h5m) (by omega)) (by omega) hRB_m)
            (sr_gv_var h0m) (by omega)) (by omega))
        (sr_gv_load (sr_gv_addN (sr_gv_var h3m) (sr_gv_var h5m) (by omega)) (by omega) hRI_m) (by omega)
    refine sr_storeThen (READ_IDX + (readBlk rF).val * n + (readI rF).val) (m : ℤ) ?_
      ⟨haddr_gv, sr_gv_var h5m, by omega⟩ (by light_time)
    refine sr_set ((m + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var h5m) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
    refine ⟨hm, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 5), hlocm r hr], by simp,
      fun r hr => ?_, fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpresm a ha,
      fun bb ii hnot => ?_⟩
    swap
    · dsimp only
      have hne : READ_IDX + bb.val * n + ii.val ≠ READ_IDX + (readBlk rF).val * n + (readI rF).val := by
        intro h
        have hbi := sr2ri_lin_inj bb.isLt ii.isLt (readBlk rF).isLt (readI rF).isLt (by omega)
        exact hnot rF (show rF.val < m + 1 from Nat.lt_succ_self m) ⟨Fin.ext hbi.1.symm, Fin.ext hbi.2.symm⟩
      rw [Function.update_of_ne hne]
      exact hnegm bb ii (fun r hr => hnot r (by omega))
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · have hne : READ_IDX + (readBlk r).val * n + (readI r).val ≠ READ_IDX + (readBlk rF).val * n + (readI rF).val := by
        intro h
        have h1 : (readBlk r).val * n + (readI r).val = (readBlk rF).val * n + (readI rF).val := by omega
        have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (readI r).isLt
        have hi_eq : (readI r).val = (readI rF).val := by
          have := congrArg (· % n) h1
          rwa [mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt (readI r).isLt,
               mul_comm _ n, Nat.mul_add_mod, Nat.mod_eq_of_lt (readI rF).isLt] at this
        have hb_eq : (readBlk r).val = (readBlk rF).val := by
          have := congrArg (· / n) h1
          rwa [mul_comm _ n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt (readI r).isLt, add_zero,
               mul_comm _ n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt (readI rF).isLt, add_zero] at this
        have hreq : r = rF := hinj (Prod.ext (Fin.ext hb_eq) (Fin.ext hi_eq))
        have : r.val = m := congrArg Fin.val hreq; omega
      rw [Function.update_of_ne hne]; exact hdonem r hlt
    · have hrf : r = rF := Fin.ext heq; subst hrf; exact Function.update_self _ _ _
  case d2 =>
    intro ⟨locf, μf⟩ hI; have ⟨_, hlocf, h5f, _, _, _⟩ := hI; dsimp only at hlocf h5f
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h5f, by simpa [initL, frame] using hlocf 1 (by omega)]; omega, hI⟩
  rintro ⟨locf, μf⟩ ⟨_, hlocf, _, hdonef, hpresf, hnegf⟩; dsimp only at hlocf hdonef hpresf hnegf
  refine sr_set (R : ℤ) ?_ (sr_gv_var (by simpa [initL, frame] using hlocf 1 (by omega))) (by light_time)
  exact ⟨by simp, fun r => hdonef r r.isLt, hpresf, fun b i hnot => hnegf b i (fun r _ => hnot r)⟩

end APSPResearch.Modular.SharedRows

end
end

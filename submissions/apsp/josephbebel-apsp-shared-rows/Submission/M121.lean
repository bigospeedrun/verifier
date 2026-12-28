module

public meta import Submission.M3
public import Submission.M55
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
# Outer reduction for `2.8536759`: main `aeTask` driver (`sr2oMain_solves`, `srMain_polyNeed`)

Assembles all native procedures (`sr2oProcs`) and `sr2oMainBody` to solve `Light.Sec3.aeTask` with:
* Fast path (`srFastPathBody`) whenever `Sr2oValid C0 n (drH U)` holds (which holds eventually
  for every polynomial weight window `U ≤ n^degree` by `sr2oParams_valid_eventually`).
* Exact `O(n^3)` fallback (`srAeBruteBody`) for small `n` or out-of-window `U`.
-/

namespace APSPResearch
namespace Modular

open Finset Light

/-! ## 1. Helper lemmas: shifted flags & sieve prime windows -/

/-- The shifted-array exact-triangle flags equal `Light.Sec3.aeFlags`. -/
theorem sr2oShiftFlags_eq_ae {n U : ℕ} {AB BC AC : List ℤ} (hn : 1 ≤ n) :
    let X := (List.range (n * n)).map fun e => shiftF n U AB BC AC e
    let Y := (List.range (n * n)).map fun e => shiftF n U AB BC AC (n * n + e)
    let Z := (List.range (n * n)).map fun e => shiftF n U AB BC AC (2 * (n * n) + e)
    ((List.range (n * n)).map fun o =>
      ThreeSumApsp.flag (∃ k < n,
        mget X n (o / n) k + mget Y n k (o % n) = mget Z n (o / n) (o % n))) =
    Light.Sec3.aeFlags n AB BC AC := by
  intro X Y Z
  unfold Light.Sec3.aeFlags
  refine List.map_congr_left fun o ho => ?_
  have ho' : o < n * n := List.mem_range.mp ho
  have hi : o / n < n := Nat.div_lt_of_lt_mul ho'
  have hj : o % n < n := Nat.mod_lt o hn
  have ho_eq : o / n * n + o % n = o := Nat.div_add_mod' o n
  unfold ThreeSumApsp.flag
  congr 1; apply propext
  refine exists_congr fun k => and_congr_right fun hk => ?_
  have h1 : o / n * n + k < n * n := by
    have : (o / n + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h2 : k * n + o % n < n * n := by
    have : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hX : mget X n (o / n) k = shiftF n U AB BC AC (o / n * n + k) := by
    simp only [mget, X]; rw [List.getD_eq_getElem _ _ (by simp [h1])]; simp
  have hY : mget Y n k (o % n) = shiftF n U AB BC AC (n * n + (k * n + o % n)) := by
    simp only [mget, Y]; rw [List.getD_eq_getElem _ _ (by simp [h2])]; simp
  have hZ : mget Z n (o / n) (o % n) = shiftF n U AB BC AC (2 * (n * n) + (o / n * n + o % n)) := by
    simp only [mget, Z]; rw [List.getD_eq_getElem _ _ (by simp [ho_eq, ho'])]; simp
  rw [hX, hY, hZ, shift_equiv hi hj hk, ho_eq]

/-- Bit-width `H = ⌊log₂(4 U + 4)⌋ + 1` of the shifted arrays. -/
def sr2oH (U : ℕ) : ℕ := Nat.log 2 (4 * U + 4) + 1

/-- `Sieve.primesBelow (b + 1)` has the same cardinality as `(Finset.Ioc 0 b).filter Nat.Prime`. -/
theorem sr2oPrimesBelow_card_eq_Ioc (b : ℕ) :
    (Sieve.primesBelow (b + 1)).length = ((Finset.Ioc 0 b).filter Nat.Prime).card := by
  have hnd : (Sieve.primesBelow (b + 1)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext p
  simp only [List.mem_toFinset, Sieve.primesBelow, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩

theorem sr2oPrimesBelow_diff_eq_Ioc {g b : ℕ} (hgb : g ≤ b) :
    (Sieve.primesBelow (b + 1)).length - (Sieve.primesBelow (g + 1)).length =
      ((Finset.Ioc g b).filter Nat.Prime).card := by
  rw [sr2oPrimesBelow_card_eq_Ioc b, sr2oPrimesBelow_card_eq_Ioc g]
  have hsub : (Finset.Ioc 0 g).filter Nat.Prime ⊆ (Finset.Ioc 0 b).filter Nat.Prime := by
    intro p hp; simp only [mem_filter, mem_Ioc] at hp ⊢; exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  have hdiff : (Finset.Ioc 0 b).filter Nat.Prime \ (Finset.Ioc 0 g).filter Nat.Prime =
      (Finset.Ioc g b).filter Nat.Prime := by
    ext p; simp only [mem_sdiff, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hpb⟩, hp⟩, hnot⟩
      refine ⟨⟨?_, hpb⟩, hp⟩
      by_contra hle; exact hnot ⟨⟨hp.pos, by omega⟩, hp⟩
    · rintro ⟨⟨hgp, hpb⟩, hp⟩
      exact ⟨⟨⟨by omega, hpb⟩, hp⟩, fun h => by omega⟩
  rw [← hdiff, Finset.card_sdiff_of_subset hsub]

/-- `Sieve.primesBelow (b + 1)` is a prefix of `Sieve.primesBelow (m + 1)` when `b ≤ m`. -/
theorem sr2oPrimesBelow_prefix {b m : ℕ} (hbm : b ≤ m) :
    Sieve.primesBelow (b + 1) <+: Sieve.primesBelow (m + 1) := by
  have hr : List.range (m + 1) = List.range (b + 1) ++ (List.range (m - b)).map (b + 1 + ·) := by
    have : m + 1 = (b + 1) + (m - b) := by omega
    rw [this, List.range_add]
  unfold Sieve.primesBelow
  rw [hr, List.filter_append]
  exact List.prefix_append _ _

/-- Elements of `Sieve.primesBelow (m + 1)` before `π(b)` are `≤ b`, and from `π(b)` onward are `> b`. -/
theorem sr2oPrimesBelow_split_idx {b m : ℕ} (hbm : b ≤ m) :
    let L := Sieve.primesBelow (m + 1)
    let k := (Sieve.primesBelow (b + 1)).length
    k ≤ L.length ∧
    (∀ i (hi : i < k), L[i]'(lt_of_lt_of_le hi (sr2oPrimesBelow_prefix hbm).length_le) ≤ b) ∧
    (∀ i (hi : i < L.length), k ≤ i → b < L[i]'hi) := by
  intro L k
  have hpre := sr2oPrimesBelow_prefix hbm
  have hle : k ≤ L.length := hpre.length_le
  refine ⟨hle, fun i hi => ?_, fun i hi hki => ?_⟩
  · have heq : L[i]'(lt_of_lt_of_le hi hle) = (Sieve.primesBelow (b + 1))[i]'hi := by
      rw [hpre.getElem hi]
    rw [heq]
    have hmem : (Sieve.primesBelow (b + 1))[i]'hi ∈ Sieve.primesBelow (b + 1) := List.getElem_mem hi
    have hlt : (Sieve.primesBelow (b + 1))[i]'hi < b + 1 := by
      simp only [Sieve.primesBelow, List.mem_filter, List.mem_range] at hmem; exact hmem.1
    omega
  · have hr : List.range (m + 1) = List.range (b + 1) ++ (List.range (m - b)).map (b + 1 + ·) := by
      have : m + 1 = (b + 1) + (m - b) := by omega
      rw [this, List.range_add]
    have hL : L = Sieve.primesBelow (b + 1) ++
        ((List.range (m - b)).map (b + 1 + ·)).filter (fun q => decide (Nat.Prime q)) := by
      dsimp [L, Sieve.primesBelow]; rw [hr, List.filter_append]
    have hmem : L[i]'hi ∈ ((List.range (m - b)).map (b + 1 + ·)).filter (fun q => decide (Nat.Prime q)) := by
      have h1 : L[i]'hi = (Sieve.primesBelow (b + 1) ++
          ((List.range (m - b)).map (b + 1 + ·)).filter (fun q => decide (Nat.Prime q)))[i]'(by rwa [← hL]) := by
        simp [hL]
      rw [h1, List.getElem_append_right (by omega)]
      exact List.getElem_mem _
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hmem
    rcases hmem.1 with ⟨j, _, hj⟩
    omega

/-- Slice of `Sieve.primesBelow (m + 1)` between `iLo = π(g)` and `iHi = π(b)` for `g ≤ b ≤ m`. -/
theorem sr2oPrimesBelow_slice {m g b : ℕ} (hgb : g ≤ b) (hbm : b ≤ m) :
    let L := Sieve.primesBelow (m + 1)
    let iLo := (Sieve.primesBelow (g + 1)).length
    let iHi := (Sieve.primesBelow (b + 1)).length
    let S := (L.drop iLo).take (iHi - iLo)
    S.length = iHi - iLo ∧ S.Nodup ∧ (∀ r ∈ S, Nat.Prime r ∧ g < r ∧ r ≤ b) ∧
    ∀ {μ : ℕ → ℤ} {base : ℕ}, SegN μ base L → SegN μ (base + iLo) S := by
  intro L iLo iHi S
  have hle1 : iLo ≤ iHi := (sr2oPrimesBelow_prefix hgb).length_le
  have hle2 : iHi ≤ L.length := (sr2oPrimesBelow_prefix hbm).length_le
  have hndL : L.Nodup := List.nodup_range.filter _
  refine ⟨by simp [S]; omega, hndL.drop.take, ?_, ?_⟩
  · intro r hr
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    have hk_lt : k < iHi - iLo := by simp [S] at hk; omega
    have hidx : iLo + k < L.length := by omega
    have hget : S[k]'hk = L[iLo + k]'hidx := by
      simp only [S, List.getElem_take, List.getElem_drop]
    rw [hget]
    have hmem : L[iLo + k]'hidx ∈ L := List.getElem_mem hidx
    have hpr : Nat.Prime (L[iLo + k]'hidx) := by
      simp only [L, Sieve.primesBelow, List.mem_filter, decide_eq_true_eq] at hmem
      exact hmem.2
    have hgt : g < L[iLo + k]'hidx := (sr2oPrimesBelow_split_idx (by omega : g ≤ m)).2.2 (iLo + k) hidx (by omega)
    have hle_b : L[iLo + k]'hidx ≤ b := (sr2oPrimesBelow_split_idx hbm).2.1 (iLo + k) (by omega)
    exact ⟨hpr, hgt, hle_b⟩
  · intro μ base hseg i hi
    simp only [List.length_map] at hi
    have hi' : i < iHi - iLo := by simp [S] at hi; omega
    have h1 := hseg (iLo + i) (by simp; omega)
    simp only [List.getElem_map] at h1 ⊢
    rw [show base + iLo + i = base + (iLo + i) by omega, h1]
    congr 1; simp only [S, List.getElem_take, List.getElem_drop]

/-! ## 2. Validity predicate & program layout -/

/-- Parameter validity predicate for the fast path. -/
def Sr2oValid (C0 n H : ℕ) : Prop :=
  sr2oQp C0 n H ≤ n ∧ srQS C0 n H ≤ n ∧
  2 * (2 * srQS C0 n H) * (2 * sr2oQp C0 n H) * (2 * sr2oQp C0 n H) ≤ sr2oQ n ∧
  2 * (H + 2) * sr2oG C0 n H ≤ ((Finset.Ioc (sr2oG C0 n H) (2 * sr2oQp C0 n H)).filter Nat.Prime).card ∧
  H + 3 ≤ ((Finset.Ioc 0 (2 * srQS C0 n H)).filter Nat.Prime).card

/-- Procedure indices for the complete outer-reduction program. -/
structure Sr2oIx where
  pCnt : ℕ
  pLst : ℕ
  pTal : ℕ
  base : ℕ

def Sr2oIx.pBits (ix : Sr2oIx) : ℕ := ix.base
def Sr2oIx.pShift (ix : Sr2oIx) : ℕ := ix.base + 1
def Sr2oIx.pLog (ix : Sr2oIx) : ℕ := ix.base + 2
def Sr2oIx.pDiv (ix : Sr2oIx) : ℕ := ix.base + 3
def Sr2oIx.pPow (ix : Sr2oIx) : ℕ := ix.base + 4
def Sr2oIx.pSieve (ix : Sr2oIx) : ℕ := ix.base + 5
def Sr2oIx.pEmod (ix : Sr2oIx) : ℕ := ix.base + 6
def Sr2oIx.pAct (ix : Sr2oIx) : ℕ := ix.base + 7
def Sr2oIx.pMerge (ix : Sr2oIx) : ℕ := ix.base + 8
def Sr2oIx.pFill (ix : Sr2oIx) : ℕ := ix.base + 9
def Sr2oIx.pScan (ix : Sr2oIx) : ℕ := ix.base + 10
def Sr2oIx.pMod (ix : Sr2oIx) : ℕ := ix.base + 11
def Sr2oIx.pMin (ix : Sr2oIx) : ℕ := ix.base + 12
def Sr2oIx.pCovCnt (ix : Sr2oIx) : ℕ := ix.base + 13
def Sr2oIx.pBest (ix : Sr2oIx) : ℕ := ix.base + 14
def Sr2oIx.pCov (ix : Sr2oIx) : ℕ := ix.base + 15
def Sr2oIx.pPhA (ix : Sr2oIx) : ℕ := ix.base + 16
def Sr2oIx.pPhB (ix : Sr2oIx) : ℕ := ix.base + 17
def Sr2oIx.pOneS (ix : Sr2oIx) : ℕ := ix.base + 18
def Sr2oIx.pSub (ix : Sr2oIx) : ℕ := ix.base + 19
def Sr2oIx.pCls (ix : Sr2oIx) : ℕ := ix.base + 20
def Sr2oIx.pBruteK (ix : Sr2oIx) : ℕ := ix.base + 21
def Sr2oIx.pBrute (ix : Sr2oIx) : ℕ := ix.base + 22
def Sr2oIx.pInner (ix : Sr2oIx) : ℕ := ix.base + 23
def Sr2oIx.pP2 (ix : Sr2oIx) : ℕ := ix.base + 24
def Sr2oIx.pFast (ix : Sr2oIx) : ℕ := ix.base + 25
def Sr2oIx.pMain (ix : Sr2oIx) : ℕ := ix.base + 26

/-- Main `aeTask` procedure:
Args: 0 n, 1 U, 2 ab, 3 bc, 4 ac, 5 out, 6 fr.
Locals: 7 nn, 8 H, 9 B, 10 eQ, 11 q, 12 halfQ, 13 D, 14 g, 15 QS, 16 Qp, 17 R,
  18 F1, 19 F2, 20 m, 21 pCnt, 22 sLen, 23 iLo, 24 iHi, 25 trCap, 26 ok, 27 tmp. -/
def sr2oMainBody (C0 : ℕ) (ix : Sr2oIx) : Stmt :=
  .set 7 (v 0 *' v 0) ;;
  .call ix.pBits [k 4 *' v 1 +' k 4] 8 ;;
  .call ix.pLog [v 0] 9 ;;
  .call ix.pDiv [v 9 *' k 799647887 +' k 2499999999, k 2500000000] 10 ;;
  .call ix.pPow [v 10] 11 ;;
  .call ix.pDiv [v 10, k 2] 12 ;;
  .call ix.pPow [v 12] 12 ;;
  .set 13 (k (256 * (C0 + 1) * (C0 + 1)) *' (v 8 +' k 3) *' (v 8 +' k 3) *' v 9 *' v 9) ;;
  .call ix.pDiv [v 12, v 13] 14 ;;
  .ite (v 14 <' k 1) (.set 14 (k 1)) .skip ;;
  .set 15 (k (16 * (C0 + 1)) *' (v 8 +' k 3) *' v 9) ;;
  .set 16 (v 15 *' v 14) ;;
  .set 17 (k 2 *' v 9) ;;
  .call ix.pDiv [v 0, v 14] 18 ;;
  .set 18 (v 18 +' k 1) ;;
  .call ix.pDiv [k 2 *' v 18, v 14] 19 ;;
  .set 19 (v 19 +' k 1) ;;
  .set 26 (k 1) ;;
  .ite (v 0 <' v 16) (.set 26 (k 0)) .skip ;;
  .ite (v 0 <' v 15) (.set 26 (k 0)) .skip ;;
  .ite (Cond.eq (v 26) (k 1)) (
    .ite (v 11 <' k 16 *' v 15 *' v 16 *' v 16) (.set 26 (k 0)) .skip) .skip ;;
  .ite (Cond.eq (v 26) (k 1)) (
    .ite (v 15 <' v 16) (.set 20 (k 2 *' v 16)) (.set 20 (k 2 *' v 15)) ;;
    .call ix.pSieve [v 20, v 6, v 6 +' v 20 +' k 1] 21 ;;
    .call ix.pScan [v 6, v 21, k 2 *' v 15] 22 ;;
    .call ix.pScan [v 6, v 21, v 14] 23 ;;
    .call ix.pScan [v 6, v 21, k 2 *' v 16] 24 ;;
    .ite (v 24 -' v 23 <' k 2 *' (v 8 +' k 2) *' v 14) (.set 26 (k 0)) .skip ;;
    .ite (v 22 <' v 8 +' k 3) (.set 26 (k 0)) .skip) .skip ;;
  .ite (Cond.eq (v 26) (k 1)) (
    .set 25 (k 72 *' v 17 *' v 17 *' v 22 *' v 15 *' v 7 *' v 19) ;;
    .call ix.pShift [v 0, v 1 +' k 1, v 2, v 3, v 4, v 6 +' k 2 *' (v 20 +' k 1), v 6] 27 ;;
    .call ix.pFast [v 0, v 7, v 11, v 17, v 18, v 19, v 6 +' v 23, v 24 -' v 23,
      v 6, v 22, v 6 +' k 2 *' (v 20 +' k 1), v 5, v 25] 27) (
    .call ix.pShift [v 0, v 1 +' k 1, v 2, v 3, v 4, v 6, v 6] 27 ;;
    .call ix.pBrute [v 0, v 6, v 6 +' v 7, v 6 +' k 2 *' v 7, v 5] 27) ;;
  .set 0 (k 0)

/-- All 27 native outer-reduction procedures, appended after the external solvers. -/
def sr2oProcs (C0 : ℕ) (ix : Sr2oIx) : Program :=
  [ bitsBody,
    shiftBody,
    FlD.logBody,
    FlD.divBody,
    FlD.powBody,
    sieveBody,
    emodBody,
    FlD.actBody,
    FlD.mergeBody,
    srFillBody,
    srScanLeBody,
    srModArrBody ix.pEmod,
    srMinUpdBody,
    srCountCovBody,
    srBestIdxBody ix.pCovCnt,
    srCoverBody,
    srFilterPhaseABody ix.pFill ix.pMod ix.pCnt ix.pMin,
    srFilterPhaseBBody ix.pBest ix.pCov,
    srListOneSBody ix.pMod ix.pLst,
    srSubFlagBody,
    srListClassBody ix.pMod ix.pCnt ix.pMerge ix.pOneS,
    srAeBruteKBody,
    srAeBruteBody ix.pBruteK,
    srPass2InnerBody ix.pAct ix.pCls,
    srPass2LoopBody ix.pFill ix.pAct ix.pPhA ix.pPhB ix.pInner,
    srFastPathBody ix.pFill ix.pPhA ix.pPhB ix.pP2 ix.pTal ix.pSub,
    sr2oMainBody C0 ix ]

/-! ## 3. Need and fuel definitions -/

/-- Upper bound on the largest word/space quantity used by `sr2oMainBody`. -/
def sr2oNeedCells (C0 s0 k0 n U : ℕ) : ℕ :=
  let H := sr2oH U
  let B := srB n
  let nn := n * n
  let R := srR n
  let trCapMax := 72 * R * R * (2 * n + 1) * n * nn * (18 * (n + 1)) + 16
  let baseCells := 20 * nn + 8 * n + 4 * R + (2 * n + 1) * nn + trCapMax +
    (256 * (C0 + 1) * (C0 + 1) * (H + 3) * (H + 3) * B * B) * (n + 1) +
    16 * (C0 + 1) * (H + 3) * B * (n + 1) +
    16 * n * n * n + 2500000000 + 8 * U + 1000000000 * B + 1024
  let subC := polyBound s0 k0 [n, 4 * nn + 1]
  let subL := polyBound s0 k0 [n, 4 * n + 4, 18 * (n + 1)]
  let subT := polyBound s0 k0 [n, trCapMax]
  baseCells + subC + subL + subT

def sr2oNeed (C0 s0 k0 n U : ℕ) : Need :=
  let M := sr2oNeedCells C0 s0 k0 n U
  { word := 16 * M + 16 * (8 * U + 16) + 16 * (16 * n * n * n) + 1024
    cells := M
    depth := 32 + polyBound s0 k0 [n, 4 * (n * n) + 1] +
      polyBound s0 k0 [n, 4 * n + 4, 18 * (n + 1)] +
      polyBound s0 k0 [n, 72 * srR n * srR n * (2 * n + 1) * n * (n * n) * (18 * (n + 1)) + 16] }

/-- Fuel of the fast path (when `Sr2oValid C0 n (drH U)` holds). -/
noncomputable def sr2oFastMainT (C0 : ℕ) (TC TL TT : List ℕ → ℕ) (n U : ℕ) : ℕ :=
  let H := sr2oH U
  let B := srB n
  let nn := n * n
  let g := sr2oG C0 n H
  let QS := srQS C0 n H
  let Qp := sr2oQp C0 n H
  let R := srR n
  let F1 := n / g + 1
  let F2 := (2 * F1) / g + 1
  let m := max (2 * QS) (2 * Qp)
  let sLen := ((Finset.Ioc 0 (2 * QS)).filter Nat.Prime).card
  let psLen := ((Finset.Ioc g (2 * Qp)).filter Nat.Prime).card
  let V := 8 * U + 16 + 2 * (2 * QS) * (2 * Qp) * (2 * Qp)
  let tCnt := (Finset.range (4 * Qp * Qp + 1)).sup (fun M => if 1 ≤ M then TC [n, M] else 0)
  let tLst := TL [n, sr2oQ n, 6 * F2]
  let Nmax := R * (R * (sLen * (2 * (2 * QS) * (nn * (6 * F2)))))
  let tTal := (Finset.range (Nmax + 1)).sup (fun N => TT [n, N])
  bitsTime (4 * U + 4) + (40 * B + 40) + (30 * B + 100) + (40 * B + 100) +
  (30 * B + 100) + (40 * B + 100) + (30 * (2 ^ (sr2oExpQ n / 2)) + 100) +
  (30 * n + 100) + (30 * (2 * F1) + 100) +
  sieveTime m + 3 * srScanLeT (m + 1) + shiftTime n +
  srFastPathT nn R psLen sLen (2 * QS) V tCnt tLst tTal + 5000

/-- Fuel of the small-`n` / out-of-window fallback path. -/
noncomputable def sr2oBruteMainT (C0 n U : ℕ) : ℕ :=
  let H := sr2oH U
  let B := srB n
  let g := sr2oG C0 n H
  let F1 := n / g + 1
  bitsTime (4 * U + 4) + (40 * B + 40) + (30 * B + 100) + (40 * B + 100) +
  (30 * B + 100) + (40 * B + 100) + (30 * (2 ^ (sr2oExpQ n / 2)) + 100) +
  (30 * n + 100) + (30 * (2 * F1) + 100) +
  sieveTime (2 * n) + 3 * srScanLeT (2 * n + 1) + shiftTime n + srAeBruteT n + 5000

open Classical in
/-- Total fuel of `sr2oMainBody`: fast path when `Sr2oValid C0 n (drH U)`, brute-force otherwise. -/
noncomputable def sr2oMainFuel (C0 : ℕ) (TC TL TT : List ℕ → ℕ) (n U : ℕ) : ℕ :=
  if Sr2oValid C0 n (sr2oH U) then sr2oFastMainT C0 TC TL TT n U else sr2oBruteMainT C0 n U

/-! ## 4. Polynomial need -/

private def SrPB (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ n U, f n U ≤ 2 ^ c * ((n + 1) * (U + 1)) ^ d

private theorem srPB_const (a : ℕ) : SrPB fun _ _ => a :=
  ⟨a, 0, fun _ _ => by simpa using (Nat.lt_two_pow_self).le⟩

private theorem srPB_n : SrPB fun n _ => n :=
  ⟨0, 1, fun n U => by simp; nlinarith⟩

private theorem srPB_U : SrPB fun _ U => U :=
  ⟨0, 1, fun n U => by simp; nlinarith⟩

private theorem srPB_mono {f g : ℕ → ℕ → ℕ} (hg : SrPB g) (h : ∀ n U, f n U ≤ g n U) : SrPB f := by
  obtain ⟨c, d, hc⟩ := hg; exact ⟨c, d, fun n U => (h n U).trans (hc n U)⟩

private theorem srPB_add {f g : ℕ → ℕ → ℕ} (hf : SrPB f) (hg : SrPB g) :
    SrPB fun n U => f n U + g n U := by
  obtain ⟨c1, d1, h1⟩ := hf; obtain ⟨c2, d2, h2⟩ := hg
  refine ⟨c1 + c2 + 1, d1 + d2, fun n U => ?_⟩
  have hX : 0 < (n + 1) * (U + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have a1 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show c1 ≤ c1 + c2 by omega))
    (Nat.pow_le_pow_right hX (show d1 ≤ d1 + d2 by omega))
  have a2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show c2 ≤ c1 + c2 by omega))
    (Nat.pow_le_pow_right hX (show d2 ≤ d1 + d2 by omega))
  have := h1 n U; have := h2 n U
  calc f n U + g n U ≤ 2 * (2 ^ (c1 + c2) * ((n + 1) * (U + 1)) ^ (d1 + d2)) := by omega
    _ = 2 ^ (c1 + c2 + 1) * ((n + 1) * (U + 1)) ^ (d1 + d2) := by ring

private theorem srPB_mul {f g : ℕ → ℕ → ℕ} (hf : SrPB f) (hg : SrPB g) :
    SrPB fun n U => f n U * g n U := by
  obtain ⟨c1, d1, h1⟩ := hf; obtain ⟨c2, d2, h2⟩ := hg
  refine ⟨c1 + c2, d1 + d2, fun n U => ?_⟩
  calc f n U * g n U ≤ (2 ^ c1 * ((n + 1) * (U + 1)) ^ d1) * (2 ^ c2 * ((n + 1) * (U + 1)) ^ d2) :=
        Nat.mul_le_mul (h1 n U) (h2 n U)
    _ = 2 ^ (c1 + c2) * ((n + 1) * (U + 1)) ^ (d1 + d2) := by ring

private theorem srPB_pow {f : ℕ → ℕ → ℕ} (hf : SrPB f) (k : ℕ) : SrPB fun n U => f n U ^ k := by
  induction k with
  | zero => simpa using srPB_const 1
  | succ k ih => simpa [pow_succ] using srPB_mul ih hf

private theorem srPB_polyBound {s k : ℕ} {fs : List (ℕ → ℕ → ℕ)} (hfs : ∀ f ∈ fs, SrPB f) :
    SrPB fun n U => polyBound s k (fs.map fun f => f n U) := by
  have hprod : SrPB fun n U => ((fs.map fun f => f n U).map (· + 1)).prod := by
    induction fs with
    | nil => simpa using srPB_const 1
    | cons f rest ih =>
      simp only [List.map_cons, List.prod_cons]
      exact srPB_mul (srPB_add (hfs f (by simp)) (srPB_const 1))
        (ih fun g hg => hfs g (by simp [hg]))
  simpa [polyBound] using srPB_mul (srPB_const (2 ^ s)) (srPB_pow hprod k)

theorem sr2oNeed_poly (C0 s0 k0 : ℕ) : PolyNeed (sr2oNeed C0 s0 k0) := by
  have hB : SrPB fun n _ => srB n :=
    srPB_mono (srPB_add srPB_n (srPB_const 1)) (fun n _ => Nat.succ_le_succ (Nat.log_le_self 2 n))
  have hH : SrPB fun _ U => sr2oH U :=
    srPB_mono (srPB_add (srPB_mul (srPB_const 4) srPB_U) (srPB_const 5))
      (fun _ U => Nat.succ_le_succ (Nat.log_le_self 2 (4 * U + 4)))
  have hR : SrPB fun n _ => srR n := srPB_mul (srPB_const 2) hB
  have hnn : SrPB fun n _ => n * n := srPB_mul srPB_n srPB_n
  have htr : SrPB fun n U => 72 * srR n * srR n * (2 * n + 1) * n * (n * n) * (18 * (n + 1)) + 16 := by
    refine srPB_add ?_ (srPB_const 16)
    exact srPB_mul (srPB_mul (srPB_mul (srPB_mul (srPB_mul (srPB_mul (srPB_const 72) hR) hR)
      (srPB_add (srPB_mul (srPB_const 2) srPB_n) (srPB_const 1))) srPB_n) hnn)
      (srPB_mul (srPB_const 18) (srPB_add srPB_n (srPB_const 1)))
  have hsubC : SrPB fun n U => polyBound s0 k0 [n, 4 * (n * n) + 1] :=
    srPB_polyBound (fs := [fun n _ => n, fun n _ => 4 * (n * n) + 1]) (by
      intro f hf; simp at hf; rcases hf with rfl | rfl
      · exact srPB_n
      · exact srPB_add (srPB_mul (srPB_const 4) hnn) (srPB_const 1))
  have hsubL : SrPB fun n U => polyBound s0 k0 [n, 4 * n + 4, 18 * (n + 1)] :=
    srPB_polyBound (fs := [fun n _ => n, fun n _ => 4 * n + 4, fun n _ => 18 * (n + 1)]) (by
      intro f hf; simp at hf; rcases hf with rfl | rfl | rfl
      · exact srPB_n
      · exact srPB_add (srPB_mul (srPB_const 4) srPB_n) (srPB_const 4)
      · exact srPB_mul (srPB_const 18) (srPB_add srPB_n (srPB_const 1)))
  have hsubT : SrPB fun n U => polyBound s0 k0 [n, 72 * srR n * srR n * (2 * n + 1) * n * (n * n) * (18 * (n + 1)) + 16] :=
    srPB_polyBound (fs := [fun n _ => n, fun n U => 72 * srR n * srR n * (2 * n + 1) * n * (n * n) * (18 * (n + 1)) + 16]) (by
      intro f hf; simp at hf; rcases hf with rfl | rfl
      · exact srPB_n
      · exact htr)
  have hM : SrPB (sr2oNeedCells C0 s0 k0) := by
    unfold sr2oNeedCells
    dsimp only
    have h1 : SrPB fun n U => 20 * (n * n) + 8 * n + 4 * srR n + (2 * n + 1) * (n * n) :=
      srPB_add (srPB_add (srPB_add (srPB_mul (srPB_const 20) hnn) (srPB_mul (srPB_const 8) srPB_n))
        (srPB_mul (srPB_const 4) hR)) (srPB_mul (srPB_add (srPB_mul (srPB_const 2) srPB_n) (srPB_const 1)) hnn)
    have h2 : SrPB fun n U => (256 * (C0 + 1) * (C0 + 1) * (sr2oH U + 3) * (sr2oH U + 3) * srB n * srB n) * (n + 1) :=
      srPB_mul (srPB_mul (srPB_mul (srPB_mul (srPB_mul (srPB_const (256 * (C0 + 1) * (C0 + 1)))
        (srPB_add hH (srPB_const 3))) (srPB_add hH (srPB_const 3))) hB) hB) (srPB_add srPB_n (srPB_const 1))
    have h3 : SrPB fun n U => 16 * (C0 + 1) * (sr2oH U + 3) * srB n * (n + 1) :=
      srPB_mul (srPB_mul (srPB_mul (srPB_const (16 * (C0 + 1))) (srPB_add hH (srPB_const 3))) hB)
        (srPB_add srPB_n (srPB_const 1))
    have h4 : SrPB fun n U => 16 * n * n * n :=
      srPB_mul (srPB_mul (srPB_mul (srPB_const 16) srPB_n) srPB_n) srPB_n
    exact srPB_add (srPB_add (srPB_add (srPB_add (srPB_add (srPB_add (srPB_add
      (srPB_add (srPB_add (srPB_add (srPB_add h1 htr) h2) h3) h4)
      (srPB_const 2500000000)) (srPB_mul (srPB_const 8) srPB_U))
      (srPB_mul (srPB_const 1000000000) hB)) (srPB_const 1024)) hsubC) hsubL) hsubT
  have hW : SrPB fun n U => (sr2oNeed C0 s0 k0 n U).word := by
    dsimp [sr2oNeed]
    exact srPB_add (srPB_add (srPB_add (srPB_mul (srPB_const 16) hM)
      (srPB_mul (srPB_const 16) (srPB_add (srPB_mul (srPB_const 8) srPB_U) (srPB_const 16))))
      (srPB_mul (srPB_const 16) (srPB_mul (srPB_mul (srPB_mul (srPB_const 16) srPB_n) srPB_n) srPB_n)))
      (srPB_const 1024)
  have hD : SrPB fun n U => (sr2oNeed C0 s0 k0 n U).depth := by
    dsimp [sr2oNeed]
    exact srPB_add (srPB_add (srPB_add (srPB_const 32) hsubC) hsubL) hsubT
  obtain ⟨c1, d1, h1⟩ := hW
  obtain ⟨c2, d2, h2⟩ := hM
  obtain ⟨c3, d3, h3⟩ := hD
  refine ⟨c1 + c2 + c3, d1 + d2 + d3, fun n U => ?_⟩
  have hX : 0 < (n + 1) * (U + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  refine ⟨(h1 n U).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega))
      (Nat.pow_le_pow_right hX (by omega))),
    (h2 n U).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega))
      (Nat.pow_le_pow_right hX (by omega))),
    (h3 n U).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega))
      (Nat.pow_le_pow_right hX (by omega)))⟩

/-! ## 5. Program lookup & main correctness (`sr2oMain_solves`) -/

theorem sr2oGetElem_of_append {Q : Program} {L : Program} {i : ℕ} {s : Stmt}
    (h : L[i]? = some s) (R : Program) : ((Q ++ L) ++ R)[Q.length + i]? = some s := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact getElem?_append_of_eq_some h R

theorem sr2oExpQ_le_B (n : ℕ) : sr2oExpQ n ≤ srB n := by
  unfold sr2oExpQ; have := srB_pos n; omega

theorem sr2oQ_le_two_n {n : ℕ} (hn : 1 ≤ n) : sr2oQ n ≤ 2 * n := by
  have h1 : sr2oQ n ≤ 2 ^ srB n := Nat.pow_le_pow_right (by norm_num) (sr2oExpQ_le_B n)
  have h2 : 2 ^ srB n = 2 * 2 ^ Nat.log 2 n := by unfold srB; rw [pow_succ']
  have h3 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  omega

theorem sr2oPolyBound_mono_pars {s k : ℕ} {ps ps' : List ℕ}
    (h : List.Forall₂ (· ≤ ·) ps ps') : polyBound s k ps ≤ polyBound s k ps' := by
  have hprod : ∀ {a b : List ℕ}, List.Forall₂ (· ≤ ·) a b →
      (a.map (· + 1)).prod ≤ (b.map (· + 1)).prod := by
    intro a b hab
    induction hab with
    | nil => exact le_rfl
    | cons h1 _ ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul (by omega) ih
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hprod h) _)

theorem sr2oNeedOk_of_poly {need : List ℕ → Need} {s0 k0 : ℕ} {ps ps' : List ℕ}
    {lim : Limits} {fr d : ℕ}
    (hbd : ∀ q, (need q).word ≤ polyBound s0 k0 q ∧ (need q).cells ≤ polyBound s0 k0 q ∧
      (need q).depth ≤ polyBound s0 k0 q)
    (hpar : List.Forall₂ (· ≤ ·) ps ps')
    (hsp : fr + polyBound s0 k0 ps' ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : d + polyBound s0 k0 ps' ≤ lim.depth) :
    (need ps).Ok lim fr d := by
  have hm := sr2oPolyBound_mono_pars (s := s0) (k := k0) hpar
  have h := hbd ps
  refine ⟨le_trans (by exact_mod_cast (show (need ps).word ≤ lim.space by omega)) hsw,
    by omega, hsw, by omega⟩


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


namespace APSPResearch
namespace Modular

open Finset Light
open scoped Classical

private theorem srEndsSeqB {lim : Limits} {P : Program} {d : ℕ} {s1 s2 : Stmt}
    {σ : State} {T1 T : ℕ} {Q R : State → Prop}
    (h1 : Ends lim P d s1 σ T1 Q) (hT : T1 ≤ T)
    (h2 : ∀ σ', Q σ' → Ends lim P d s2 σ' (T - T1) R) :
    Ends lim P d (s1 ;; s2) σ T R :=
  Ends.seq T1 (T - T1) (h1.mono le_rfl h2) (by omega)

local macro "sr_costB" : tactic => `(tactic| (
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]
  omega))

private theorem srNeedCells_ge (C0 s0 k0 n U : ℕ) :
    20 * (n * n) + 8 * n + 4 * srR n + (2 * n + 1) * (n * n) +
      (72 * srR n * srR n * (2 * n + 1) * n * (n * n) * (18 * (n + 1)) + 16) +
      16 * n * n * n + 8 * U + 1024 +
      polyBound s0 k0 [n, 4 * (n * n) + 1] +
      polyBound s0 k0 [n, 4 * n + 4, 18 * (n + 1)] +
      polyBound s0 k0 [n, 72 * srR n * srR n * (2 * n + 1) * n * (n * n) * (18 * (n + 1)) + 16] ≤
      sr2oNeedCells C0 s0 k0 n U := by
  unfold sr2oNeedCells; dsimp only; omega

/-- Final branch of `sr2oMainBody`: fast path when `Sr2oValid C0 n H`, brute-force fallback otherwise. -/
def sr2oMainBranchStmt (ix : Sr2oIx) : Stmt :=
  .ite (Cond.eq (v 26) (k 1)) (
    .set 25 (k 72 *' v 17 *' v 17 *' v 22 *' v 15 *' v 7 *' v 19) ;;
    .call ix.pShift [v 0, v 1 +' k 1, v 2, v 3, v 4, v 6 +' k 2 *' (v 20 +' k 1), v 6] 27 ;;
    .call ix.pFast [v 0, v 7, v 11, v 17, v 18, v 19, v 6 +' v 23, v 24 -' v 23,
      v 6, v 22, v 6 +' k 2 *' (v 20 +' k 1), v 5, v 25] 27) (
    .call ix.pShift [v 0, v 1 +' k 1, v 2, v 3, v 4, v 6, v 6] 27 ;;
    .call ix.pBrute [v 0, v 6, v 6 +' v 7, v 6 +' k 2 *' v 7, v 5] 27) ;;
  .set 0 (k 0)

/-- Time budget of `sr2oMainBranchStmt`. -/
noncomputable def sr2oMainBranchT (C0 : ℕ) (TC TL TT : List ℕ → ℕ) (n U : ℕ) : ℕ :=
  let H := sr2oH U
  let g := sr2oG C0 n H
  let QS := srQS C0 n H
  let Qp := sr2oQp C0 n H
  let R := srR n
  let F1 := n / g + 1
  let F2 := (2 * F1) / g + 1
  let sLen := (Sieve.primesBelow (2 * QS + 1)).length
  let iLo := (Sieve.primesBelow (g + 1)).length
  let iHi := (Sieve.primesBelow (2 * Qp + 1)).length
  if Sr2oValid C0 n H then
    shiftTime n + srFastPathT (n * n) R (iHi - iLo) sLen (2 * QS)
      (8 * U + 16 + 2 * (2 * QS) * (2 * Qp) * (2 * Qp))
      ((Finset.range (4 * Qp * Qp + 1)).sup fun M => if 1 ≤ M then TC [n, M] else 0)
      (TL [n, sr2oQ n, 6 * F2])
      ((Finset.range (R * (R * (sLen * (2 * (2 * QS) * ((n * n) * (6 * F2))))) + 1)).sup
        fun N => TT [n, N]) + 150
  else shiftTime n + srAeBruteT n + 150

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem sr2oMainBranch_meets {C0 s0 k0 : ℕ} {Q Rext : Program} {ix : Sr2oIx}
    {TC TL TT : List ℕ → ℕ} {needC needL needT : List ℕ → Need}
    {lim : Limits} {d n U ab bc ac out fr mv pcv slv ilv ihv : ℕ}
    {AB BC AC : List ℤ} {μ μ1 : ℕ → ℤ}
    (hbase : Q.length = ix.base)
    (hCnt : SolvesN countTask Q ix.pCnt TC needC)
    (hLst : SolvesN listTask Q ix.pLst TL needL)
    (hTal : SolvesN tallyTask Q ix.pTal TT needT)
    (hbdC : ∀ q, (needC q).word ≤ polyBound s0 k0 q ∧ (needC q).cells ≤ polyBound s0 k0 q ∧
      (needC q).depth ≤ polyBound s0 k0 q)
    (hbdL : ∀ q, (needL q).word ≤ polyBound s0 k0 q ∧ (needL q).cells ≤ polyBound s0 k0 q ∧
      (needL q).depth ≤ polyBound s0 k0 q)
    (hbdT : ∀ q, (needT q).word ≤ polyBound s0 k0 q ∧ (needT q).cells ≤ polyBound s0 k0 q ∧
      (needT q).depth ≤ polyBound s0 k0 q)
    (hpre : Light.Sec3.aeTask.Pre ⟨⟨n, U, ab, bc, ac, AB, BC, AC⟩, out⟩ μ fr)
    (hword_ok : ((sr2oNeed C0 s0 k0 n U).word : ℤ) ≤ lim.word)
    (hcells_ok : fr + (sr2oNeed C0 s0 k0 n U).cells ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hdepth_ok : d + (sr2oNeed C0 s0 k0 n U).depth ≤ lim.depth)
    (hkept1 : ∀ a < fr, μ1 a = μ a)
    (hvalid_sv : Sr2oValid C0 n (sr2oH U) →
      mv = max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)) ∧
      slv = (Sieve.primesBelow (2 * srQS C0 n (sr2oH U) + 1)).length ∧
      ilv = (Sieve.primesBelow (sr2oG C0 n (sr2oH U) + 1)).length ∧
      ihv = (Sieve.primesBelow (2 * sr2oQp C0 n (sr2oH U) + 1)).length ∧
      SegN μ1 fr (Sieve.primesBelow (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)) + 1))) :
    Ends lim ((Q ++ sr2oProcs C0 ix) ++ Rext) d (sr2oMainBranchStmt ix)
      ⟨frame [(n : ℤ), U, ab, bc, ac, out, fr, (n * n : ℕ), sr2oH U, srB n,
        sr2oExpQ n, sr2oQ n, 2 ^ (sr2oExpQ n / 2), srD C0 n (sr2oH U), sr2oG C0 n (sr2oH U),
        srQS C0 n (sr2oH U), sr2oQp C0 n (sr2oH U), srR n,
        n / sr2oG C0 n (sr2oH U) + 1, (2 * (n / sr2oG C0 n (sr2oH U) + 1)) / sr2oG C0 n (sr2oH U) + 1,
        mv, pcv, slv, ilv, ihv, 0, if Sr2oValid C0 n (sr2oH U) then (1 : ℕ) else 0], μ1⟩
      (sr2oMainBranchT C0 TC TL TT n U + 20)
      (fun σ => Seg σ.mem out (Light.Sec3.aeFlags n AB BC AC) ∧ KeptBut μ σ.mem fr out (n * n)) := by
  have hn := hpre.n_pos; have hU := hpre.U_pos
  have hbAB := hpre.belowAB; have hbBC := hpre.belowBC; have hbAC := hpre.belowAC
  have hbOut := hpre.belowOut
  simp only at hn hU hbAB hbBC hbAC hbOut
  set Pprog := (Q ++ sr2oProcs C0 ix) ++ Rext
  have hCnt' : SolvesN countTask Pprog ix.pCnt TC needC := (hCnt.append _).append _
  have hLst' : SolvesN listTask Pprog ix.pLst TL needL := (hLst.append _).append _
  have hTal' : SolvesN tallyTask Pprog ix.pTal TT needT := (hTal.append _).append _
  have hp1 : Pprog[ix.pShift]? = some shiftBody := by rw [Sr2oIx.pShift, ← hbase]; exact sr2oGetElem_of_append (i := 1) rfl Rext
  have hp6 : Pprog[ix.pEmod]? = some emodBody := by rw [Sr2oIx.pEmod, ← hbase]; exact sr2oGetElem_of_append (i := 6) rfl Rext
  have hp7 : Pprog[ix.pAct]? = some FlD.actBody := by rw [Sr2oIx.pAct, ← hbase]; exact sr2oGetElem_of_append (i := 7) rfl Rext
  have hp8 : Pprog[ix.pMerge]? = some FlD.mergeBody := by rw [Sr2oIx.pMerge, ← hbase]; exact sr2oGetElem_of_append (i := 8) rfl Rext
  have hp9 : Pprog[ix.pFill]? = some srFillBody := by rw [Sr2oIx.pFill, ← hbase]; exact sr2oGetElem_of_append (i := 9) rfl Rext
  have hp11 : Pprog[ix.pMod]? = some (srModArrBody ix.pEmod) := by rw [Sr2oIx.pMod, ← hbase]; exact sr2oGetElem_of_append (i := 11) rfl Rext
  have hp12 : Pprog[ix.pMin]? = some srMinUpdBody := by rw [Sr2oIx.pMin, ← hbase]; exact sr2oGetElem_of_append (i := 12) rfl Rext
  have hp13 : Pprog[ix.pCovCnt]? = some srCountCovBody := by rw [Sr2oIx.pCovCnt, ← hbase]; exact sr2oGetElem_of_append (i := 13) rfl Rext
  have hp14 : Pprog[ix.pBest]? = some (srBestIdxBody ix.pCovCnt) := by rw [Sr2oIx.pBest, ← hbase]; exact sr2oGetElem_of_append (i := 14) rfl Rext
  have hp15 : Pprog[ix.pCov]? = some srCoverBody := by rw [Sr2oIx.pCov, ← hbase]; exact sr2oGetElem_of_append (i := 15) rfl Rext
  have hp16 : Pprog[ix.pPhA]? = some (srFilterPhaseABody ix.pFill ix.pMod ix.pCnt ix.pMin) := by rw [Sr2oIx.pPhA, ← hbase]; exact sr2oGetElem_of_append (i := 16) rfl Rext
  have hp17 : Pprog[ix.pPhB]? = some (srFilterPhaseBBody ix.pBest ix.pCov) := by rw [Sr2oIx.pPhB, ← hbase]; exact sr2oGetElem_of_append (i := 17) rfl Rext
  have hp18 : Pprog[ix.pOneS]? = some (srListOneSBody ix.pMod ix.pLst) := by rw [Sr2oIx.pOneS, ← hbase]; exact sr2oGetElem_of_append (i := 18) rfl Rext
  have hp19 : Pprog[ix.pSub]? = some srSubFlagBody := by rw [Sr2oIx.pSub, ← hbase]; exact sr2oGetElem_of_append (i := 19) rfl Rext
  have hp20 : Pprog[ix.pCls]? = some (srListClassBody ix.pMod ix.pCnt ix.pMerge ix.pOneS) := by rw [Sr2oIx.pCls, ← hbase]; exact sr2oGetElem_of_append (i := 20) rfl Rext
  have hp21 : Pprog[ix.pBruteK]? = some srAeBruteKBody := by rw [Sr2oIx.pBruteK, ← hbase]; exact sr2oGetElem_of_append (i := 21) rfl Rext
  have hp22 : Pprog[ix.pBrute]? = some (srAeBruteBody ix.pBruteK) := by rw [Sr2oIx.pBrute, ← hbase]; exact sr2oGetElem_of_append (i := 22) rfl Rext
  have hp23 : Pprog[ix.pInner]? = some (srPass2InnerBody ix.pAct ix.pCls) := by rw [Sr2oIx.pInner, ← hbase]; exact sr2oGetElem_of_append (i := 23) rfl Rext
  have hp24 : Pprog[ix.pP2]? = some (srPass2LoopBody ix.pFill ix.pAct ix.pPhA ix.pPhB ix.pInner) := by rw [Sr2oIx.pP2, ← hbase]; exact sr2oGetElem_of_append (i := 24) rfl Rext
  have hp25 : Pprog[ix.pFast]? = some (srFastPathBody ix.pFill ix.pPhA ix.pPhB ix.pP2 ix.pTal ix.pSub) := by rw [Sr2oIx.pFast, ← hbase]; exact sr2oGetElem_of_append (i := 25) rfl Rext
  set nn := n * n with hnn_def; set H := sr2oH U with hH_def; set B := srB n with hB_def
  set eQ := sr2oExpQ n with heQ_def; set q := sr2oQ n with hq_def
  set g := sr2oG C0 n H with hg_def; set QS := srQS C0 n H with hQS_def; set Qp := sr2oQp C0 n H with hQp_def
  set R := srR n with hR_def; set F1 := n / g + 1 with hF1_def; set F2 := (2 * F1) / g + 1 with hF2_def
  set m := max (2 * QS) (2 * Qp) with hm_def
  set sLen := (Sieve.primesBelow (2 * QS + 1)).length with hsLen_def
  set iLo := (Sieve.primesBelow (g + 1)).length with hiLo_def
  set iHi := (Sieve.primesBelow (2 * Qp + 1)).length with hiHi_def
  set trCapMax := 72 * R * R * (2 * n + 1) * n * nn * (18 * (n + 1)) + 16
  set subC := polyBound s0 k0 [n, 4 * nn + 1]
  set subL := polyBound s0 k0 [n, 4 * n + 4, 18 * (n + 1)]
  set subT := polyBound s0 k0 [n, trCapMax]
  set M := sr2oNeedCells C0 s0 k0 n U
  set Tbr := sr2oMainBranchT C0 TC TL TT n U with hTbr_def
  have hB_pos : 1 ≤ B := srB_pos n
  have hq_le : q ≤ 2 * n := sr2oQ_le_two_n hn
  have hg_pos : 1 ≤ g := sr2oG_pos C0 n H
  have hF1_le : F1 ≤ n + 1 := by rw [hF1_def]; have := Nat.div_le_self n g; omega
  have hF2_le : F2 ≤ 2 * n + 3 := by rw [hF2_def]; have := Nat.div_le_self (2 * F1) g; omega
  have hQS_eq : QS = 16 * (C0 + 1) * (H + 3) * B := by dsimp [QS, srQS]
  have hQp_eq : Qp = QS * g := by dsimp [Qp, sr2oQp, QS, srQS]; ring
  have hQS_pos : 1 ≤ QS := by rw [hQS_eq]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB_pos
  have hg_le_2Qp : g ≤ 2 * Qp := by rw [hQp_eq]; exact (Nat.le_mul_of_pos_left _ hQS_pos).trans (by omega)
  have hM_ge : 20 * nn + 8 * n + 4 * R + (2 * n + 1) * nn + trCapMax +
      16 * n * n * n + 8 * U + 1024 + subC + subL + subT ≤ M := srNeedCells_ge C0 s0 k0 n U
  have hM_small : 20 * nn + 8 * n + 8 * U + 1024 ≤ M := by omega
  have hM_sp : fr + M ≤ lim.space := hcells_ok
  have hW_eq : (16 * M + 16 * (8 * U + 16) + 16 * (16 * n * n * n) + 1024 : ℕ) ≤ lim.word := hword_ok
  have hD_eq : d + (32 + subC + subL + subT) ≤ lim.depth := hdepth_ok
  have hsp_w : ∀ a, a ≤ lim.space → (a : ℤ) ≤ lim.word := fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hM_w : ∀ a, a ≤ M → (a : ℤ) ≤ lim.word := fun a ha => hsp_w a (by omega)
  have hw1 : (1 : ℤ) ≤ lim.word := hM_w 1 (by omega)
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hRw : (R : ℤ) ≤ lim.word := hM_w R (by omega)
  let X := (List.range nn).map fun e => shiftF n (U + 1) AB BC AC e
  let Y := (List.range nn).map fun e => shiftF n (U + 1) AB BC AC (nn + e)
  let Z := (List.range nn).map fun e => shiftF n (U + 1) AB BC AC (2 * nn + e)
  have hinXYZ : ∀ L ∈ [X, Y, Z], ∀ v ∈ L, 0 ≤ v ∧ v < (2 : ℤ) ^ H := by
    intro L hL v hv
    have hlt2H : ((2 ^ (Nat.log 2 (4 * (U + 1)) + 1) : ℕ) : ℤ) = (2 : ℤ) ^ H := by
      dsimp [H, sr2oH]; push_cast; ring_nf
    have hAB : ∀ w ∈ AB, |w| ≤ ((U + 1 : ℕ) : ℤ) := fun w hw => by have := hpre.leAB w hw; simp only at this; push_cast; omega
    have hBC : ∀ w ∈ BC, |w| ≤ ((U + 1 : ℕ) : ℤ) := fun w hw => by have := hpre.leBC w hw; simp only at this; push_cast; omega
    have hAC : ∀ w ∈ AC, |w| ≤ ((U + 1 : ℕ) : ℤ) := fun w hw => by have := hpre.leAC w hw; simp only at this; push_cast; omega
    rcases (by simpa using hL : L = X ∨ L = Y ∨ L = Z) with rfl | rfl | rfl
    · simp only [X, List.mem_map, List.mem_range] at hv; rcases hv with ⟨e, _, rfl⟩
      have hr := shiftF_range (n := n) hAB hBC hAC e; exact ⟨hr.1, hlt2H ▸ hr.2⟩
    · simp only [Y, List.mem_map, List.mem_range] at hv; rcases hv with ⟨e, _, rfl⟩
      have hr := shiftF_range (n := n) hAB hBC hAC (nn + e); exact ⟨hr.1, hlt2H ▸ hr.2⟩
    · simp only [Z, List.mem_map, List.mem_range] at hv; rcases hv with ⟨e, _, rfl⟩
      have hr := shiftF_range (n := n) hAB hBC hAC (2 * nn + e); exact ⟨hr.1, hlt2H ▸ hr.2⟩
  unfold sr2oMainBranchStmt
  refine srEndsSeqB (T1 := Tbr + 10)
    (Q := fun σ => ∃ ls μ', σ = ⟨frame ls, μ'⟩ ∧ Seg μ' out (Light.Sec3.aeFlags n AB BC AC) ∧ KeptBut μ μ' fr out nn)
    (Ends.ite Tbr (by simp only [Cond.Safe, Expr.Safe]; exact ⟨trivial, hw1⟩)
      (fun heq => ?_) (fun hne => ?_) (by sr_costB))
    (by omega) (by rintro _ ⟨ls, μ', rfl, hseg, hkept⟩; exact Ends.setTo 0 ⟨hseg, hkept⟩ (by simp only [Expr.Gives, Expr.Safe, Expr.val]; exact ⟨hw0, rfl⟩) (by sr_costB))
  · -- Fast branch: Sr2oValid C0 n H holds
    simp only [Cond.Holds, Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ] at heq
    have hval : Sr2oValid C0 n H := by split_ifs at heq with hv <;> [exact hv; omega]
    have hTbr_fast : Tbr = shiftTime n + srFastPathT nn R (iHi - iLo) sLen (2 * QS)
        (8 * U + 16 + 2 * (2 * QS) * (2 * Qp) * (2 * Qp))
        ((Finset.range (4 * Qp * Qp + 1)).sup fun M => if 1 ≤ M then TC [n, M] else 0)
        (TL [n, q, 6 * F2])
        ((Finset.range (R * (R * (sLen * (2 * (2 * QS) * (nn * (6 * F2))))) + 1)).sup
          fun N => TT [n, N]) + 150 := by
      rw [hTbr_def]; unfold sr2oMainBranchT; dsimp only; rw [if_pos hval]
    obtain ⟨rfl, rfl, rfl, rfl, hseg_sv⟩ := hvalid_sv hval
    have hm_le : m ≤ 2 * n := max_le (Nat.mul_le_mul_left 2 hval.2.1) (Nat.mul_le_mul_left 2 hval.1)
    have hsLen_le : sLen ≤ 2 * n + 1 := by
      have h1 : sLen ≤ (List.range (2 * QS + 1)).length := List.length_filter_le _ _
      rw [List.length_range] at h1
      have h2 := hval.2.1; omega
    have hpsLen_le : iHi - iLo ≤ 2 * n + 1 := by
      have h1 : iHi ≤ (List.range (2 * Qp + 1)).length := List.length_filter_le _ _
      rw [List.length_range] at h1
      have h2 := hval.1; omega
    set trCap := 72 * R * R * sLen * QS * nn * F2 with htrCap_def
    have htrCap_eq : trCap = 3 * (R * (R * (sLen * (2 * (2 * QS) * (nn * (6 * F2)))))) := by
      rw [htrCap_def]; ring
    have htrCap_le : trCap ≤ trCapMax := by
      rw [htrCap_def]
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (72 * R * R) hsLen_le) hval.2.1)
        (Nat.mul_le_mul_left nn (by omega : F2 ≤ 18 * (n + 1)))
      calc 72 * R * R * sLen * QS * nn * F2 = 72 * R * R * sLen * QS * (nn * F2) := by ring
        _ ≤ 72 * R * R * (2 * n + 1) * n * (nn * (18 * (n + 1))) := h1
        _ ≤ trCapMax := by dsimp [trCapMax]; ring_nf; omega
    have htrCap_w : (trCap : ℤ) ≤ lim.word := hM_w trCap (by omega)
    refine Ends.setToThen (trCap : ℤ) ?_ ?_ (by rw [hTbr_fast]; sr_costB)
    swap
    · refine ⟨?_, by simp only [Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, htrCap_def]; push_cast [hF2_def, hF1_def]; ring⟩
      simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]
      have hR1 : 1 ≤ R := by dsimp [R, srR]; omega
      have hF21 : 1 ≤ F2 := by rw [hF2_def]; exact Nat.succ_pos _
      have hnn1 : 1 ≤ nn := Nat.mul_pos hn hn
      have hsL1 : 1 ≤ sLen := by have := hval.2.2.2.2; rw [← sr2oPrimesBelow_card_eq_Ioc, ← hsLen_def] at this; omega
      have htw (a : ℕ) (h : a ≤ trCap) : -(lim.word) ≤ (a : ℤ) ∧ (a : ℤ) ≤ lim.word :=
        ⟨by omega, le_trans (by exact_mod_cast h) htrCap_w⟩
      have ht5 : 72 * R * R * sLen * QS * nn ≤ trCap := by rw [htrCap_def]; exact Nat.le_mul_of_pos_right _ hF21
      have ht4 : 72 * R * R * sLen * QS ≤ trCap := (Nat.le_mul_of_pos_right _ hnn1).trans ht5
      have ht3 : 72 * R * R * sLen ≤ trCap := (Nat.le_mul_of_pos_right _ hQS_pos).trans ht4
      have ht2 : 72 * R * R ≤ trCap := (Nat.le_mul_of_pos_right _ hsL1).trans ht3
      have ht1 : 72 * R ≤ trCap := (Nat.le_mul_of_pos_right _ hR1).trans ht2
      have hF2Z : (2 * ((n : ℤ) / g + 1) / g + 1 : ℤ) = (F2 : ℤ) := by
        rw [hF2_def, hF1_def]; push_cast; rfl
      refine ⟨⟨⟨⟨⟨⟨hM_w 72 (by omega), trivial, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using htw _ ht1⟩,
        trivial, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using htw _ ht2⟩,
        trivial, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using htw _ ht3⟩,
        trivial, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using htw _ ht4⟩,
        trivial, by simpa only [Nat.cast_mul, Nat.cast_ofNat] using htw _ ht5⟩,
        trivial, by rw [hF2Z]; simpa only [Nat.cast_mul, Nat.cast_ofNat, htrCap_def] using htw _ le_rfl⟩
    simp only [setLocal]
    set xBase := fr + 2 * (m + 1) with hxBase_def
    have hxBase_ge : fr ≤ xBase := Nat.le_add_right _ _
    have hxBase_le : xBase ≤ fr + 4 * n + 2 := by
      have h1 : 2 * (m + 1) ≤ 4 * n + 2 := by linarith [hm_le]
      rw [hxBase_def]; linarith
    have hxBase_sp : xBase + 3 * nn ≤ lim.space := by linarith [hxBase_le, hM_small, hM_sp]
    have hW_U : ((8 * (U + 1) + 16 : ℕ) : ℤ) ≤ lim.word := by
      have h1 : 8 * (U + 1) + 16 ≤ 16 * M + 16 * (8 * U + 16) + 16 * (16 * n * n * n) + 1024 :=
        (show 8 * (U + 1) + 16 ≤ 16 * (8 * U + 16) by omega).trans
          ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      exact le_trans (Nat.cast_le.2 h1) hW_eq
    have hshPre : ShiftPre lim μ1 n (U + 1) ab bc ac xBase AB BC AC :=
      ⟨hn, by omega, hpre.lenAB, hpre.lenBC, hpre.lenAC,
        fun i hi => by rw [hkept1 (ab + i) (by rw [hpre.lenAB] at hi; simp only at hi; omega)]; exact hpre.segAB i hi,
        fun i hi => by rw [hkept1 (bc + i) (by rw [hpre.lenBC] at hi; simp only at hi; omega)]; exact hpre.segBC i hi,
        fun i hi => by rw [hkept1 (ac + i) (by rw [hpre.lenAC] at hi; simp only at hi; omega)]; exact hpre.segAC i hi,
        fun v hv => by have := hpre.leAB v hv; simp only at this; push_cast; omega,
        fun v hv => by have := hpre.leBC v hv; simp only at this; push_cast; omega,
        fun v hv => by have := hpre.leAC v hv; simp only at this; push_cast; omega,
        hbAB.trans hxBase_ge, hbBC.trans hxBase_ge, hbAC.trans hxBase_ge,
        hxBase_sp, by push_cast at hW_U ⊢; linarith, hsw⟩
    have hsh := shift_meets (d := d + 1) (fr := fr) hp1 hshPre
    refine Ends.callToThen hsh ?_ ?_ (by omega) (by rw [hTbr_fast]; sr_costB)
    swap
    · refine ⟨?_, by simp only [Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, hxBase_def, List.map_cons, List.map_nil]; push_cast; ring_nf⟩
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]; try trivial)
      · exact ⟨trivial, hw1, ⟨by push_cast; linarith, by have := hM_w (U + 1) (by linarith [hM_small]); push_cast at this ⊢; linarith⟩⟩
      · have hxBw : (xBase : ℤ) ≤ lim.word := hsp_w xBase (by linarith [hxBase_le, hM_small, hM_sp])
        have hm1w : ((m + 1 : ℕ) : ℤ) ≤ lim.word := hM_w (m + 1) (by linarith [hm_le, hM_small])
        have h2m1w : ((2 * (m + 1) : ℕ) : ℤ) ≤ lim.word := hM_w (2 * (m + 1)) (by linarith [hm_le, hM_small])
        push_cast [hxBase_def] at hxBw hm1w h2m1w ⊢
        exact ⟨trivial, ⟨hM_w 2 (by linarith [hM_small]), ⟨trivial, hw1, by linarith, by linarith⟩, by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩⟩
    rintro _ μ2 hμ2
    simp only [setLocal]
    have h2QS_le_m : 2 * QS ≤ m := le_max_left _ _
    have h2Qp_le_m : 2 * Qp ≤ m := le_max_right _ _
    have hiHi_le_m1 : iHi ≤ m + 1 := (sr2oPrimesBelow_prefix h2Qp_le_m).length_le.trans
      (by have := List.length_filter_le (fun q => decide (Nat.Prime q)) (List.range (m + 1)); simpa [Sieve.primesBelow] using this)
    have hsLen_le_m1 : sLen ≤ m + 1 := (sr2oPrimesBelow_prefix h2QS_le_m).length_le.trans
      (by have := List.length_filter_le (fun q => decide (Nat.Prime q)) (List.range (m + 1)); simpa [Sieve.primesBelow] using this)
    have hiLo_le_iHi : iLo ≤ iHi := (sr2oPrimesBelow_prefix hg_le_2Qp).length_le
    obtain ⟨hPs_len, hPs_nd, hPs_pr, hPs_seg⟩ := sr2oPrimesBelow_slice (m := m) (g := g) (b := 2 * Qp)
      hg_le_2Qp h2Qp_le_m
    obtain ⟨hS_len, hS_nd, hS_pr, hS_seg⟩ := sr2oPrimesBelow_slice (m := m) (g := 0) (b := 2 * QS)
      (Nat.zero_le _) h2QS_le_m
    have h0len : (Sieve.primesBelow 1).length = 0 := by decide
    simp only [h0len, Nat.sub_zero, Nat.add_zero] at hS_len hS_seg
    set Ps := ((Sieve.primesBelow (m + 1)).drop iLo).take (iHi - iLo)
    set Slist := ((Sieve.primesBelow (m + 1)).drop 0).take sLen
    set V := 8 * U + 16 + 2 * (2 * QS) * (2 * Qp) * (2 * Qp)
    have h16n3 : 2 * (2 * QS) * (2 * Qp) * (2 * Qp) ≤ 16 * n * n * n := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hval.2.1) hval.1) hval.1
      linarith
    have hV_ge_2H : (2 : ℤ) ^ H ≤ (8 * U + 16 : ℕ) := by
      have h1 : 2 ^ Nat.log 2 (4 * U + 4) ≤ 4 * U + 4 := Nat.pow_log_le_self 2 (by omega)
      have h2 : 2 ^ H ≤ 8 * U + 8 := by dsimp [H, sr2oH]; rw [pow_succ']; omega
      exact_mod_cast (show 2 ^ H ≤ 8 * U + 16 by omega)
    have hlogV_le : Nat.log 2 (V + 1) + 2 ≤ 8 * U + 16 + 16 * n * n * n + 16 := by
      have h1 : Nat.log 2 (V + 1) ≤ V + 1 := Nat.log_le_self 2 _
      dsimp [V] at h1; linarith
    have hps_nn : (iHi - iLo) * (n * n) ≤ (2 * n + 1) * nn := Nat.mul_le_mul_right nn hpsLen_le
    have hFastPre : SrFastPre lim needC needL needT TC TL TT (d + 1) μ2 n H q g R F1 F2
        (fr + iLo) (iHi - iLo) fr sLen (2 * QS) (2 * Qp) xBase out trCap V
        ((Finset.range (4 * Qp * Qp + 1)).sup fun M => if 1 ≤ M then TC [n, M] else 0)
        ((Finset.range (R * (R * (sLen * (2 * (2 * QS) * (nn * (6 * F2))))) + 1)).sup fun N => TT [n, N])
        X Y Z Ps Slist :=
      { n_pos := hn, q_pow := ⟨eQ, rfl⟩, g_pos := hg_pos, R_eq := rfl, R_pos := by dsimp [R, srR]; omega
        F1_eq := rfl, F2_ge := by rw [hF2_def]; omega
        psLen_pos := by
          have h1 := hval.2.2.2.1; rw [← sr2oPrimesBelow_diff_eq_Ioc hg_le_2Qp, ← hiHi_def, ← hiLo_def] at h1
          exact Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) hg_pos) h1
        lenPs := hPs_len, Ps_nodup := hPs_nd
        Ps_card := by have := hval.2.2.2.1; rwa [← sr2oPrimesBelow_diff_eq_Ioc hg_le_2Qp, ← hiHi_def, ← hiLo_def] at this
        Ps_prime := hPs_pr
        segPs := fun i hi => by
          rw [hμ2, wrote_rest (Or.inl (by
            simp only [List.length_map] at hi; rw [hPs_len, ← hiHi_def, ← hiLo_def] at hi
            have h1 : iLo + i < iHi := Nat.add_lt_of_lt_sub' hi
            linarith [hiHi_le_m1, hxBase_def]))]
          exact hPs_seg hseg_sv i hi
        lenS := hS_len, S_nodup := hS_nd
        S_card := by have := hval.2.2.2.2; rwa [← sr2oPrimesBelow_card_eq_Ioc, ← hsLen_def] at this
        S_prime := fun s hs => ⟨(hS_pr s hs).1, (hS_pr s hs).2.2⟩
        segS := fun i hi => by
          rw [hμ2, wrote_rest (Or.inl (by
            simp only [List.length_map] at hi; rw [hS_len, ← hsLen_def] at hi
            linarith [hsLen_le_m1, hxBase_def]))]
          exact hS_seg hseg_sv i hi
        lenX := by simp only [X, List.length_map, List.length_range, hnn_def]
        lenY := by simp only [Y, List.length_map, List.length_range, hnn_def]
        lenZ := by simp only [Z, List.length_map, List.length_range, hnn_def]
        segX := fun i hi => by simp only [X, List.length_map, List.length_range] at hi; rw [hμ2, wrote_done (by omega)]; simp only [X, List.getElem_map, List.getElem_range]
        segY := fun i hi => by simp only [Y, List.length_map, List.length_range] at hi; rw [hμ2, show xBase + n * n + i = xBase + (nn + i) by rw [← hnn_def]; ring, wrote_done (by omega)]; simp only [Y, List.getElem_map, List.getElem_range]
        segZ := fun i hi => by simp only [Z, List.length_map, List.length_range] at hi; rw [hμ2, show xBase + 2 * (n * n) + i = xBase + (2 * nn + i) by rw [← hnn_def]; ring, wrote_done (by omega)]; simp only [Z, List.getElem_map, List.getElem_range]
        inX := hinXYZ X (by simp), inY := hinXYZ Y (by simp), inZ := hinXYZ Z (by simp)
        mod_le_q := fun s hs => by
          have hs_le := (hS_pr s hs).2.2
          have h1 : 2 * s * (2 * Qp * (2 * Qp)) ≤ 2 * (2 * QS) * (2 * Qp) * (2 * Qp) := by
            have := Nat.mul_le_mul_right (2 * Qp * (2 * Qp)) (Nat.mul_le_mul_left 2 hs_le); linarith
          exact h1.trans hval.2.2.1
        out_x := by linarith [hbOut, hxBase_ge]
        ps_x := by rw [Nat.add_assoc, Nat.add_sub_of_le hiLo_le_iHi]; linarith [hiHi_le_m1, hxBase_def]
        s_x := by linarith [hsLen_le_m1, hxBase_def]
        room := by rw [htrCap_eq, ← hnn_def]
        hV_ge := by
          have h1 : 2 * QS * (2 * Qp * (2 * Qp)) ≤ 2 * (2 * QS) * (2 * Qp) * (2 * Qp) := by
            calc 2 * QS * (2 * Qp * (2 * Qp)) ≤ 2 * (2 * QS * (2 * Qp * (2 * Qp))) := Nat.le_mul_of_pos_left _ (by norm_num)
              _ = 2 * (2 * QS) * (2 * Qp) * (2 * Qp) := by ring
          have h1Z : ((2 * QS * (2 * Qp * (2 * Qp)) : ℕ) : ℤ) ≤ ((2 * (2 * QS) * (2 * Qp) * (2 * Qp) : ℕ) : ℤ) :=
            Nat.cast_le.2 h1
          dsimp [V]; push_cast at h1Z hV_ge_2H ⊢; linarith only [hV_ge_2H, h1Z]
        hsw := hsw
        hword := by
          have h1 : 4 * V + 4 * (2 * QS * (2 * Qp * (2 * Qp))) + 16 ≤
              16 * M + 16 * (8 * U + 16) + 16 * (16 * n * n * n) + 1024 := by
            have h0 : 2 * QS * (2 * Qp * (2 * Qp)) ≤ 2 * (2 * QS) * (2 * Qp) * (2 * Qp) := by
              calc 2 * QS * (2 * Qp * (2 * Qp)) ≤ 2 * (2 * QS * (2 * Qp * (2 * Qp))) := Nat.le_mul_of_pos_left _ (by norm_num)
                _ = 2 * (2 * QS) * (2 * Qp) * (2 * Qp) := by ring
            have := Nat.zero_le M; dsimp [V]; linarith [h16n3]
          have h2 := le_trans (Nat.cast_le.2 h1) hW_eq
          push_cast at h2 ⊢; linarith
        hqw := by
          have h1 : 8 * q + 100 ≤ 16 * M + 16 * (8 * U + 16) + 16 * (16 * n * n * n) + 1024 := by
            have := Nat.zero_le (16 * n * n * n); linarith [hM_small, hq_le]
          have h2 := le_trans (Nat.cast_le.2 h1) hW_eq
          push_cast at h2 ⊢; linarith
        hRw := hRw
        hF1w := hM_w (n + F1 + 2) (by have h0 := Nat.zero_le nn; have h1 := Nat.zero_le U; linarith only [hF1_le, hM_small, h0, h1])
        hF2w := hM_w (n + 6 * F2 + 2) (by
          have hnn_ge : n ≤ nn := by rw [hnn_def]; exact Nat.le_mul_of_pos_left n hn
          have h1 := Nat.zero_le U; linarith only [hF2_le, hM_small, hnn_ge, h1])
        hsp := by
          have h01 := Nat.zero_le subC; have h02 := Nat.zero_le subL; have h03 := Nat.zero_le subT
          have h04 := Nat.zero_le R; have h05 := Nat.zero_le nn; have h06 := Nat.zero_le n
          rw [← hnn_def] at hps_nn ⊢
          linarith only [hxBase_le, hps_nn, htrCap_le, hlogV_le, hM_ge, hM_sp, h01, h02, h03, h04, h05, h06]
        hcntT := fun M hM1 hM2 => by
          have hM_le : M ≤ 4 * Qp * Qp := by linarith only [hM2]
          have hmem : M ∈ Finset.range (4 * Qp * Qp + 1) := Finset.mem_range.mpr (by omega)
          have hsup := Finset.le_sup (f := fun M => if 1 ≤ M then TC [n, M] else 0) hmem
          simpa [hM1] using hsup
        hcntNeed := fun M hM1 hM2 => sr2oNeedOk_of_poly (ps' := [n, 4 * nn + 1]) hbdC
          (List.Forall₂.cons le_rfl (List.Forall₂.cons (by
            have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hval.1) hval.1
            have h2 : 4 * n * n = 4 * nn := by rw [hnn_def]; ring
            have h3 : 2 * Qp * (2 * Qp) = 4 * Qp * Qp := by ring
            linarith only [hM2, h1, h2, h3]) List.Forall₂.nil))
          (by
            have h01 := Nat.zero_le subL; have h02 := Nat.zero_le subT; have h03 := Nat.zero_le (16 * n * n * n)
            have h04 := Nat.zero_le (8 * U); have h05 := Nat.zero_le R; have h06 := Nat.zero_le nn; have h07 := Nat.zero_le n
            rw [← hnn_def] at hps_nn ⊢
            linarith only [hxBase_le, hps_nn, htrCap_le, hM_ge, hM_sp, h01, h02, h03, h04, h05, h06, h07]) hsw
          (by have h01 := Nat.zero_le subL; have h02 := Nat.zero_le subT; linarith only [hD_eq, h01, h02])
        hlstNeed := sr2oNeedOk_of_poly (ps' := [n, 4 * n + 4, 18 * (n + 1)]) hbdL
          (List.Forall₂.cons le_rfl (List.Forall₂.cons (by linarith only [hq_le]) (List.Forall₂.cons (by linarith only [hF2_le]) List.Forall₂.nil)))
          (by
            have h01 := Nat.zero_le subC; have h02 := Nat.zero_le subT; have h03 := Nat.zero_le (16 * n * n * n)
            have h04 := Nat.zero_le (8 * U); have h05 := Nat.zero_le R; have h06 := Nat.zero_le nn; have h07 := Nat.zero_le n
            rw [← hnn_def] at hps_nn ⊢
            linarith only [hxBase_le, hps_nn, htrCap_le, hM_ge, hM_sp, h01, h02, h03, h04, h05, h06, h07]) hsw
          (by have h01 := Nat.zero_le subC; have h02 := Nat.zero_le subT; linarith only [hD_eq, h01, h02])
        htalT := fun N hN => by
          rw [← hnn_def] at hN
          exact Finset.le_sup (f := fun N => TT [n, N]) (Finset.mem_range.mpr (by omega))
        htalNeed := fun N hN => sr2oNeedOk_of_poly (ps' := [n, trCapMax]) hbdT
          (List.Forall₂.cons le_rfl (List.Forall₂.cons (by rw [← hnn_def] at hN; linarith only [hN, htrCap_eq, htrCap_le]) List.Forall₂.nil))
          (by
            have h01 := Nat.zero_le subC; have h02 := Nat.zero_le subL; have h03 := Nat.zero_le (16 * n * n * n)
            have h04 := Nat.zero_le (8 * U); have h05 := Nat.zero_le R; have h06 := Nat.zero_le nn; have h07 := Nat.zero_le n
            rw [← hnn_def] at hps_nn ⊢
            linarith only [hxBase_le, hps_nn, htrCap_le, hM_ge, hM_sp, h01, h02, h03, h04, h05, h06, h07]) hsw
          (by have h01 := Nat.zero_le subC; have h02 := Nat.zero_le subL; linarith only [hD_eq, h01, h02])
        hdepth := by have h01 := Nat.zero_le subC; have h02 := Nat.zero_le subL; have h03 := Nat.zero_le subT; linarith only [hD_eq, h01, h02, h03] }
    have hfast := srFastPath_meets (lim := lim) (Pprog := Pprog) (d := d + 1)
      hp25 hp9 hp16 hp17 hp24 hTal' hp19 hp7 hp23 hp11 hp6 hCnt' hp12 hp14 hp13 hp15 hp20 hp8 hp18 hLst' hFastPre
    rw [← hnn_def] at hfast
    refine Ends.callLast hfast ?_ ?_ (by omega) (by rw [hTbr_fast]; sr_costB)
    swap
    · refine ⟨?_, by
        have hi_sub : (iHi : ℤ) - (iLo : ℤ) = ((iHi - iLo : ℕ) : ℤ) := by
          have := (sr2oPrimesBelow_prefix hg_le_2Qp).length_le; omega
        simp only [Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil, hxBase_def, hi_sub]
        push_cast [hF2_def, hF1_def]; ring_nf⟩
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]; try trivial)
      · have hfrlo : fr + iLo ≤ lim.space := by
          have hiLo_m1 : iLo ≤ m + 1 := hiLo_le_iHi.trans hiHi_le_m1
          have h0 := Nat.zero_le nn; have h1 := Nat.zero_le U
          linarith only [hiLo_m1, hm_le, hM_small, hM_sp, h0, h1]
        have hfrloZ := hsp_w _ hfrlo; push_cast at hfrloZ
        have hfr0 : (0 : ℤ) ≤ fr := Int.natCast_nonneg fr
        have hiLo0 : (0 : ℤ) ≤ iLo := Int.natCast_nonneg iLo
        exact ⟨trivial, trivial, by linarith only [hfr0, hiLo0, hw0], by linarith only [hfrloZ]⟩
      · have h1 : (iHi : ℤ) ≤ lim.word := hM_w iHi (by
          have h0 := Nat.zero_le nn; have h2 := Nat.zero_le U
          linarith only [hiHi_le_m1, hm_le, hM_small, h0, h2])
        have hiLo0 : (0 : ℤ) ≤ iLo := Int.natCast_nonneg iLo
        have hiLo_leZ : (iLo : ℤ) ≤ (iHi : ℤ) := Nat.cast_le.2 hiLo_le_iHi
        exact ⟨trivial, trivial, by linarith only [hiLo_leZ, hw0], by linarith only [h1, hiLo0]⟩
      · have hxBw : (xBase : ℤ) ≤ lim.word := hsp_w xBase (by have h0 := Nat.zero_le nn; have h1 := Nat.zero_le U; linarith only [hxBase_le, hM_small, hM_sp, h0, h1])
        have hm1w : ((m + 1 : ℕ) : ℤ) ≤ lim.word := hM_w (m + 1) (by have h0 := Nat.zero_le nn; have h1 := Nat.zero_le U; linarith only [hm_le, hM_small, h0, h1])
        have h2m1w : ((2 * (m + 1) : ℕ) : ℤ) ≤ lim.word := hM_w (2 * (m + 1)) (by have h0 := Nat.zero_le nn; have h1 := Nat.zero_le U; linarith only [hm_le, hM_small, h0, h1])
        have h2w : (2 : ℤ) ≤ lim.word := hM_w 2 (by have h0 := Nat.zero_le nn; have h1 := Nat.zero_le U; have h2 := Nat.zero_le n; linarith only [hM_small, h0, h1, h2])
        have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
        have hfr0 : (0 : ℤ) ≤ fr := Int.natCast_nonneg fr
        push_cast [hxBase_def] at hxBw hm1w h2m1w ⊢
        exact ⟨trivial, ⟨h2w, ⟨trivial, hw1, by linarith only [hm0, hw0], by linarith only [hm1w]⟩,
          by linarith only [hm0, hw0], by linarith only [h2m1w]⟩,
          ⟨by linarith only [hfr0, hm0, hw0], by linarith only [hxBw]⟩⟩
    rintro _ μ3 ⟨_, hseg3, hout3⟩
    exact ⟨_, μ3, by rw [update_frame_setLocal], by rw [← sr2oShiftFlags_eq_ae (U := U + 1) hn]; exact hseg3,
      fun a ⟨ha, hout'⟩ => by rw [hout3 a (Nat.lt_of_lt_of_le ha hxBase_ge) hout', hμ2, wrote_rest (Or.inl (Nat.lt_of_lt_of_le ha hxBase_ge)), hkept1 a ha]⟩
  · -- Brute-force fallback branch: ¬ Sr2oValid C0 n H
    simp only [Cond.Holds, Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ] at hne
    have hnot : ¬ Sr2oValid C0 n H := by intro hv; apply hne; rw [if_pos hv]
    have hTbr_br : Tbr = shiftTime n + srAeBruteT n + 150 := by
      rw [hTbr_def]; unfold sr2oMainBranchT; dsimp only; rw [if_neg hnot]
    have hW_U2 : ((8 * (U + 1) + 16 : ℕ) : ℤ) ≤ lim.word := by
      have h1 : 8 * (U + 1) + 16 ≤ 16 * M + 16 * (8 * U + 16) + 16 * (16 * n * n * n) + 1024 :=
        (show 8 * (U + 1) + 16 ≤ 16 * (8 * U + 16) by omega).trans
          ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      exact le_trans (Nat.cast_le.2 h1) hW_eq
    have hshPre : ShiftPre lim μ1 n (U + 1) ab bc ac fr AB BC AC :=
      ⟨hn, by omega, hpre.lenAB, hpre.lenBC, hpre.lenAC,
        fun i hi => by rw [hkept1 (ab + i) (by rw [hpre.lenAB] at hi; simp only at hi; omega)]; exact hpre.segAB i hi,
        fun i hi => by rw [hkept1 (bc + i) (by rw [hpre.lenBC] at hi; simp only at hi; omega)]; exact hpre.segBC i hi,
        fun i hi => by rw [hkept1 (ac + i) (by rw [hpre.lenAC] at hi; simp only at hi; omega)]; exact hpre.segAC i hi,
        fun v hv => by have := hpre.leAB v hv; simp only at this; push_cast; omega,
        fun v hv => by have := hpre.leBC v hv; simp only at this; push_cast; omega,
        fun v hv => by have := hpre.leAC v hv; simp only at this; push_cast; omega,
        hbAB, hbBC, hbAC,
        by have h0 := Nat.zero_le n; have h1 := Nat.zero_le U; rw [← hnn_def]; linarith only [hM_small, hM_sp, h0, h1],
        by push_cast at hW_U2 ⊢; linarith only [hW_U2], hsw⟩
    have hsh := shift_meets (d := d + 1) (fr := fr) hp1 hshPre
    refine Ends.callToThen hsh ?_ ?_ (by omega) (by rw [hTbr_br]; sr_costB)
    swap
    · refine ⟨?_, by simp only [Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]; push_cast; rfl⟩
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]; try trivial)
      exact ⟨trivial, hw1, ⟨by omega, by have := hM_w (U + 1) (by omega); push_cast at this; omega⟩⟩
    rintro _ μ2 hμ2
    simp only [setLocal]
    have hV_ge_2H : (2 : ℤ) ^ H ≤ (8 * U + 16 : ℕ) := by
      have h1 : 2 ^ Nat.log 2 (4 * U + 4) ≤ 4 * U + 4 := Nat.pow_log_le_self 2 (by omega)
      have h2 : 2 ^ H ≤ 8 * U + 8 := by dsimp [H, sr2oH]; rw [pow_succ']; omega
      exact_mod_cast (show 2 ^ H ≤ 8 * U + 16 by omega)
    have hbr := srAeBrute_meets (lim := lim) (P := Pprog) (d := d + 1) hp22 hp21
      (μ := μ2) (n := n) (x := fr) (y := fr + nn) (z := fr + 2 * nn) (out := out) (V := 8 * U + 16)
      (X := X) (Y := Y) (Z := Z) hn
      (by simp only [X, List.length_map, List.length_range, hnn_def])
      (by simp only [Y, List.length_map, List.length_range, hnn_def])
      (by simp only [Z, List.length_map, List.length_range, hnn_def])
      (fun i hi => by simp only [X, List.length_map, List.length_range] at hi; rw [hμ2, wrote_done (by omega)]; simp only [X, List.getElem_map, List.getElem_range])
      (fun i hi => by simp only [Y, List.length_map, List.length_range] at hi; rw [hμ2, show fr + nn + i = fr + (nn + i) by ring, wrote_done (by omega)]; simp only [Y, List.getElem_map, List.getElem_range])
      (fun i hi => by simp only [Z, List.length_map, List.length_range] at hi; rw [hμ2, show fr + 2 * nn + i = fr + (2 * nn + i) by ring, wrote_done (by omega)]; simp only [Z, List.getElem_map, List.getElem_range])
      (fun v hv => ⟨(hinXYZ X (by simp) v hv).1, by have := (hinXYZ X (by simp) v hv).2; omega⟩)
      (fun v hv => ⟨(hinXYZ Y (by simp) v hv).1, by have := (hinXYZ Y (by simp) v hv).2; omega⟩)
      (fun v hv => ⟨(hinXYZ Z (by simp) v hv).1, by have := (hinXYZ Z (by simp) v hv).2; omega⟩)
      hbOut (by rw [← hnn_def]) (by rw [← hnn_def]; omega)
      (by have h0 := Nat.zero_le n; have h1 := Nat.zero_le U; rw [← hnn_def]; linarith only [hM_small, hM_sp, h0, h1]) hsw
      (by
        have h1 : 8 * (8 * U + 16) + 8 * n + 100 ≤ 16 * M + 16 * (8 * U + 16) + 16 * (16 * n * n * n) + 1024 := by
          have h0 := Nat.zero_le nn; have h2 := Nat.zero_le (16 * n * n * n); linarith only [hM_small, h0, h2]
        have h2 := le_trans (Nat.cast_le.2 h1) hW_eq; push_cast at h2 ⊢; linarith only [h2])
      (by have h0 := Nat.zero_le subC; have h1 := Nat.zero_le subL; have h2 := Nat.zero_le subT; linarith only [hD_eq, h0, h1, h2])
    refine Ends.callLast hbr ?_ ?_ (by omega) (by rw [hTbr_br]; sr_costB)
    swap
    · refine ⟨?_, by simp only [Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]; push_cast; ring_nf⟩
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]; try trivial)
      · exact ⟨trivial, trivial, by omega, by have := hsp_w (fr + nn) (by omega); push_cast at this; omega⟩
      · exact ⟨trivial, ⟨hM_w 2 (by omega), trivial, ⟨by omega, by have := hM_w (2 * nn) (by omega); push_cast at this; omega⟩⟩,
          ⟨by omega, by have := hsp_w (fr + 2 * nn) (by omega); push_cast at this; omega⟩⟩
    rintro _ μ3 ⟨_, hseg3, hout3⟩
    exact ⟨_, μ3, by rw [update_frame_setLocal], by rw [← sr2oShiftFlags_eq_ae (U := U + 1) hn]; exact hseg3,
      fun a ⟨ha, hout'⟩ => by rw [hout3 a hout', hμ2, wrote_rest (Or.inl ha), hkept1 a ha]⟩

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


namespace APSPResearch
namespace Modular

open Finset Light
open scoped Classical

private theorem srEndsSeq {lim : Limits} {P : Program} {d : ℕ} {s1 s2 : Stmt}
    {σ : State} {T1 T : ℕ} {Q R : State → Prop}
    (h1 : Ends lim P d s1 σ T1 Q) (hT : T1 ≤ T)
    (h2 : ∀ σ', Q σ' → Ends lim P d s2 σ' (T - T1) R) :
    Ends lim P d (s1 ;; s2) σ T R :=
  Ends.seq T1 (T - T1) (h1.mono le_rfl h2) (by omega)

local macro "sr_cost" : tactic => `(tactic| (
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]
  clear * -; omega))

private theorem srNeedCells_base (C0 s0 k0 n U : ℕ) :
    20 * (n * n) + 8 * n + 4 * srR n + 16 * n * n * n + 2500000000 + 8 * U + 1000000000 * srB n + 1024 ≤
      sr2oNeedCells C0 s0 k0 n U := by
  unfold sr2oNeedCells; dsimp only; omega

/-- Final two validity `if`s after the sieve + 3 scans. -/
def sr2oMainSieveCheckStmt : Stmt :=
  .ite (v 24 -' v 23 <' k 2 *' (v 8 +' k 2) *' v 14) (.set 26 (k 0)) .skip ;;
  .ite (v 22 <' v 8 +' k 3) (.set 26 (k 0)) .skip

/-- The 3 `srScanLe` calls + final 2 validity checks after `sieve`. -/
def sr2oMainSieveScansStmt (ix : Sr2oIx) : Stmt :=
  .call ix.pScan [v 6, v 21, k 2 *' v 15] 22 ;;
  .call ix.pScan [v 6, v 21, v 14] 23 ;;
  .call ix.pScan [v 6, v 21, k 2 *' v 16] 24 ;;
  sr2oMainSieveCheckStmt

/-- Sieve + 3 scans + validity checks (the `if ok3 = 1` block of `sr2oMainBody`). -/
def sr2oMainSieveOnlyStmt (ix : Sr2oIx) : Stmt :=
  .ite (Cond.eq (v 26) (k 1)) (
    .ite (v 15 <' v 16) (.set 20 (k 2 *' v 16)) (.set 20 (k 2 *' v 15)) ;;
    .call ix.pSieve [v 20, v 6, v 6 +' v 20 +' k 1] 21 ;;
    sr2oMainSieveScansStmt ix) .skip

/-- Sieve + 3 scans + final branch of `sr2oMainBody`. -/
def sr2oMainSieveStmt (ix : Sr2oIx) : Stmt :=
  sr2oMainSieveOnlyStmt ix ;; sr2oMainBranchStmt ix

private theorem srMainSieveCheck_meets {C0 s0 k0 : ℕ} {P : Program}
    {lim : Limits} {d n U ab bc ac out fr : ℕ} {μ μ1 : ℕ → ℤ}
    (hcells_ok : fr + (sr2oNeed C0 s0 k0 n U).cells ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hQS_le_M : srQS C0 n (sr2oH U) ≤ sr2oNeedCells C0 s0 k0 n U)
    (hQp_le_word : (sr2oQp C0 n (sr2oH U) : ℤ) ≤ lim.word)
    (hpre3 : sr2oQp C0 n (sr2oH U) ≤ n ∧ srQS C0 n (sr2oH U) ≤ n ∧
      2 * (2 * srQS C0 n (sr2oH U)) * (2 * sr2oQp C0 n (sr2oH U)) * (2 * sr2oQp C0 n (sr2oH U)) ≤ sr2oQ n)
    (hseg_sv : SegN μ1 fr (Sieve.primesBelow (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)) + 1)))
    (hkept_sv : SameOutside2 μ μ1 fr (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)))
      (fr + max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)) + 1)
      (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)) + 1)) :
    let H := sr2oH U; let g := sr2oG C0 n H; let QS := srQS C0 n H; let Qp := sr2oQp C0 n H
    let m := max (2 * QS) (2 * Qp)
    let pCnt := (Sieve.primesBelow (m + 1)).length
    let sLen := (Sieve.primesBelow (2 * QS + 1)).length
    let iLo := (Sieve.primesBelow (g + 1)).length
    let iHi := (Sieve.primesBelow (2 * Qp + 1)).length
    let ok4 : ℕ := if Sr2oValid C0 n H then 1 else 0
    Ends lim P d sr2oMainSieveCheckStmt
      ⟨frame [(n : ℤ), U, ab, bc, ac, out, fr, (n * n : ℕ), H, srB n,
        sr2oExpQ n, sr2oQ n, ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℤ), srD C0 n H, g, QS, Qp, srR n,
        ((n / g + 1 : ℕ) : ℤ), (((2 * (n / g + 1)) / g + 1 : ℕ) : ℤ), m, pCnt, sLen, iLo, iHi, 0, (1 : ℕ)], μ1⟩
      40
      (fun σ => ∃ (mv pcv slv ilv ihv : ℕ) (μ2 : ℕ → ℤ),
        (Sr2oValid C0 n H → mv = m ∧ slv = sLen ∧ ilv = iLo ∧ ihv = iHi ∧
          SegN μ2 fr (Sieve.primesBelow (m + 1))) ∧
        Kept μ μ2 fr ∧
        σ = ⟨frame [(n : ℤ), U, ab, bc, ac, out, fr, (n * n : ℕ), H, srB n,
          sr2oExpQ n, sr2oQ n, ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℤ), srD C0 n H, g, QS, Qp, srR n,
          ((n / g + 1 : ℕ) : ℤ), (((2 * (n / g + 1)) / g + 1 : ℕ) : ℤ),
          mv, pcv, slv, ilv, ihv, 0, ok4], μ2⟩) := by
  intro H g QS Qp m pCnt sLen iLo iHi ok4
  have hB_pos : 1 ≤ srB n := srB_pos n
  have hg_pos : 1 ≤ g := sr2oG_pos C0 n H
  have hQS_eq : QS = 16 * (C0 + 1) * (H + 3) * srB n := by dsimp [QS, srQS]
  have hQp_eq : Qp = QS * g := by dsimp [Qp, sr2oQp, QS, srQS]; ring
  have hQS_pos : 1 ≤ QS := by rw [hQS_eq]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB_pos
  have hH3_le_QS : H + 3 ≤ QS := by
    rw [hQS_eq]; exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 16 * (C0 + 1))).trans (Nat.le_mul_of_pos_right _ hB_pos)
  have hg_le_2Qp : g ≤ 2 * Qp := by rw [hQp_eq]; exact (Nat.le_mul_of_pos_left _ hQS_pos).trans (by omega)
  have hM_base := srNeedCells_base C0 s0 k0 n U
  have hM_small : 20 * (n * n) + 8 * n + 1024 ≤ sr2oNeedCells C0 s0 k0 n U := by
    have h01 := Nat.zero_le (srR n); have h02 := Nat.zero_le (16 * n * n * n); have h03 := Nat.zero_le U; have h04 := Nat.zero_le (srB n)
    linarith only [hM_base, h01, h02, h03, h04]
  have hM_le : sr2oNeedCells C0 s0 k0 n U ≤ lim.space := by simp only [sr2oNeed] at hcells_ok; omega
  have hM_w : ∀ a, a ≤ sr2oNeedCells C0 s0 k0 n U → (a : ℤ) ≤ lim.word := fun a ha => le_trans (Nat.cast_le.2 (ha.trans hM_le)) hsw
  have hQSw : (QS : ℤ) ≤ lim.word := hM_w QS hQS_le_M
  have hw0 : (0 : ℤ) ≤ lim.word := by have := hM_w 1 (by have h01 := Nat.zero_le (n * n); have h02 := Nat.zero_le n; linarith only [hM_small, h01, h02]); linarith only [this]
  have h2w : (2 : ℤ) ≤ lim.word := hM_w 2 (by have h01 := Nat.zero_le (n * n); have h02 := Nat.zero_le n; linarith only [hM_small, h01, h02])
  have h3w : (3 : ℤ) ≤ lim.word := hM_w 3 (by have h01 := Nat.zero_le (n * n); have h02 := Nat.zero_le n; linarith only [hM_small, h01, h02])
  have hm_le : m ≤ 2 * n := max_le (Nat.mul_le_mul_left 2 hpre3.2.1) (Nat.mul_le_mul_left 2 hpre3.1)
  have hpCnt_le : pCnt ≤ m + 1 := by
    dsimp only [pCnt, Sieve.primesBelow]
    exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  have hiLo_le_iHi : iLo ≤ iHi := (sr2oPrimesBelow_prefix hg_le_2Qp).length_le
  have hps_eq : iHi - iLo = ((Finset.Ioc g (2 * Qp)).filter Nat.Prime).card := sr2oPrimesBelow_diff_eq_Ioc hg_le_2Qp
  have hsLen_eq : sLen = ((Finset.Ioc 0 (2 * QS)).filter Nat.Prime).card := sr2oPrimesBelow_card_eq_Ioc _
  let ok3b : ℕ := if 2 * (H + 2) * g ≤ iHi - iLo then 1 else 0
  have h2H2_le_QS : 2 * (H + 2) ≤ QS := by
    rw [hQS_eq]
    exact (Nat.mul_le_mul_left 2 (Nat.le_succ (H + 2))).trans
      ((Nat.mul_le_mul_right (H + 3) (by linarith only [Nat.zero_le C0] : 2 ≤ 16 * (C0 + 1))).trans (Nat.le_mul_of_pos_right _ hB_pos))
  have h2H2g_le_Qp : 2 * (H + 2) * g ≤ Qp := by rw [hQp_eq]; exact Nat.mul_le_mul_right g h2H2_le_QS
  have h2H2w : ((2 * (H + 2) : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 h2H2_le_QS) hQSw
  have h2H2g_w : ((2 * (H + 2) * g : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 h2H2g_le_Qp) hQp_le_word
  unfold sr2oMainSieveCheckStmt
  refine srEndsSeq (T1 := 24) (Q := fun σ => σ = ⟨frame [(n : ℤ), U, ab, bc, ac, out, fr, (n * n : ℕ), H, srB n,
      sr2oExpQ n, sr2oQ n, ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℤ), srD C0 n H, g, QS, Qp, srR n,
      ((n / g + 1 : ℕ) : ℤ), (((2 * (n / g + 1)) / g + 1 : ℕ) : ℤ), m, pCnt, sLen, iLo, iHi, 0, ok3b], μ1⟩)
    (Ends.ite 10 (by
      simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]
      push_cast at h2H2w h2H2g_w ⊢
      have hiHi_m1 : iHi ≤ m + 1 := (sr2oPrimesBelow_prefix (le_max_right _ _)).length_le.trans hpCnt_le
      have hiHi_w : (iHi : ℤ) ≤ lim.word := hM_w iHi (by have h01 := Nat.zero_le (n * n); linarith only [hiHi_m1, hm_le, hM_small, h01])
      have hiLo_leZ : (iLo : ℤ) ≤ iHi := Nat.cast_le.2 hiLo_le_iHi
      have hiLo0 : (0 : ℤ) ≤ iLo := Int.natCast_nonneg iLo
      have hH0 : (0 : ℤ) ≤ H := Int.natCast_nonneg H
      have hmul0 : (0 : ℤ) ≤ 2 * ((H : ℤ) + 2) * g := by positivity
      refine ⟨⟨trivial, trivial, by linarith only [hiLo_leZ, hw0], by linarith only [hiHi_w, hiLo0]⟩,
        ⟨⟨h2w, ⟨trivial, h2w, by linarith only [hH0, hw0], by linarith only [h2H2w, hH0]⟩,
          by linarith only [hH0, hw0], by linarith only [h2H2w]⟩,
          trivial, by linarith only [hmul0, hw0], by linarith only [h2H2g_w]⟩⟩)
      (fun hlt => ?_) (fun hge => ?_) (by sr_cost))
    (by clear * -; omega) ?_
  · simp only [Cond.Holds, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ] at hlt
    have hsubZ : ((iHi - iLo : ℕ) : ℤ) = (iHi : ℤ) - iLo := Int.ofNat_sub hiLo_le_iHi
    have hmulZ : ((2 * (H + 2) * g : ℕ) : ℤ) = 2 * ((H : ℤ) + 2) * g := by push_cast; ring
    have hltN : iHi - iLo < 2 * (H + 2) * g := Int.ofNat_lt.1 (by rw [hsubZ, hmulZ]; exact hlt)
    have hok3b : ok3b = 0 := by dsimp [ok3b]; rw [if_neg (Nat.not_le.2 hltN)]
    refine Ends.setTo (0 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe]; exact hw0) (by sr_cost)
    simp [setLocal, hok3b]
  · simp only [Cond.Holds, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ] at hge
    have hsubZ : ((iHi - iLo : ℕ) : ℤ) = (iHi : ℤ) - iLo := Int.ofNat_sub hiLo_le_iHi
    have hmulZ : ((2 * (H + 2) * g : ℕ) : ℤ) = 2 * ((H : ℤ) + 2) * g := by push_cast; ring
    have hgeN : 2 * (H + 2) * g ≤ iHi - iLo := Int.ofNat_le.1 (by rw [hsubZ, hmulZ]; exact not_lt.1 hge)
    have hok3b : ok3b = 1 := by dsimp [ok3b]; rw [if_pos hgeN]
    exact Ends.skip (by simp [hok3b])
  rintro σ rfl
  refine Ends.ite 10 (by
    simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]
    have hH3w : ((H + 3 : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 hH3_le_QS) hQSw
    push_cast at hH3w ⊢
    exact ⟨trivial, trivial, h3w, by linarith only [hw0, Int.natCast_nonneg H], by linarith only [hH3w]⟩)
    (fun hlt => ?_) (fun hge => ?_) (by sr_cost)
  · simp only [Cond.Holds, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ] at hlt
    have hnot : ¬ Sr2oValid C0 n H := by
      intro hv; have := hv.2.2.2.2; rw [← hsLen_eq] at this
      have hltN : sLen < H + 3 := Int.ofNat_lt.1 (by push_cast; exact hlt)
      exact Nat.not_le.2 hltN this
    have hok4_0 : ok4 = 0 := by dsimp [ok4]; rw [if_neg hnot]
    refine Ends.setTo (0 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe]; exact hw0) (by sr_cost)
    exact ⟨m, pCnt, sLen, iLo, iHi, μ1, fun hv => (hnot hv).elim,
      fun a ha => hkept_sv a ⟨Or.inl ha, Or.inl (Nat.lt_of_lt_of_le ha (Nat.le_succ_of_le (Nat.le_add_right _ _)))⟩, by simp [setLocal, hok4_0]⟩
  · simp only [Cond.Holds, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ] at hge
    have hok4_eq : ok4 = ok3b := by
      by_cases hc : 2 * (H + 2) * g ≤ iHi - iLo
      · have hv : Sr2oValid C0 n H := by
          refine ⟨hpre3.1, hpre3.2.1, hpre3.2.2, ?_, ?_⟩
          · rw [← hps_eq]; exact hc
          · rw [← hsLen_eq]; exact Int.ofNat_le.1 (by push_cast; exact not_lt.1 hge)
        show (if Sr2oValid C0 n H then 1 else 0) = (if 2 * (H + 2) * g ≤ iHi - iLo then 1 else 0)
        rw [if_pos hv, if_pos hc]
      · have hnv : ¬ Sr2oValid C0 n H := fun hv => hc (by rw [hps_eq]; exact hv.2.2.2.1)
        show (if Sr2oValid C0 n H then 1 else 0) = (if 2 * (H + 2) * g ≤ iHi - iLo then 1 else 0)
        rw [if_neg hnv, if_neg hc]
    exact Ends.skip ⟨m, pCnt, sLen, iLo, iHi, μ1, fun _ => ⟨rfl, rfl, rfl, rfl, hseg_sv⟩,
      fun a ha => hkept_sv a ⟨Or.inl ha, Or.inl (Nat.lt_of_lt_of_le ha (Nat.le_succ_of_le (Nat.le_add_right _ _)))⟩, by simp [hok4_eq]⟩

private theorem srScanPrimes_meets {lim : Limits} {P : Program} {idx d fr m bnd : ℕ} {μ1 : ℕ → ℤ}
    (hp10 : P[idx]? = some srScanLeBody)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hbnd_w : ((bnd + 1 : ℕ) : ℤ) ≤ lim.word)
    (hfr_pCnt : fr + (Sieve.primesBelow (m + 1)).length ≤ lim.space)
    (hbnd_le : bnd ≤ m)
    (hseg_sv : SegN μ1 fr (Sieve.primesBelow (m + 1))) :
    Meets lim P idx d [(fr : ℤ), ((Sieve.primesBelow (m + 1)).length : ℤ), (bnd : ℤ)] μ1
      (srScanLeT (m + 1))
      (fun r μ' => r = ((Sieve.primesBelow (bnd + 1)).length : ℤ) ∧ μ' = μ1) := by
  have hpCnt_le : (Sieve.primesBelow (m + 1)).length ≤ m + 1 := by
    rw [Sieve.primesBelow]
    exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  have hsp := sr2oPrimesBelow_split_idx hbnd_le
  refine (srScanLe_meets (lim := lim) (P := P) (d := d) (μ := μ1)
    (arr := fr) (len := (Sieve.primesBelow (m + 1)).length) (bnd := (bnd : ℤ))
    (k0 := (Sieve.primesBelow (bnd + 1)).length) hp10 hsw hw1
    (by rw [abs_of_nonneg (Int.natCast_nonneg bnd)]; simpa only [Nat.cast_add, Nat.cast_one] using hbnd_w)
    hfr_pCnt hsp.1
    (fun i hi => by
      have h1 := hseg_sv i (by simp only [List.length_map]; exact Nat.lt_of_lt_of_le hi hsp.1)
      simp only [List.getElem_map] at h1; rw [h1]
      exact Nat.cast_le.2 (hsp.2.1 i hi))
    (fun hlt => by
      have h1 := hseg_sv (Sieve.primesBelow (bnd + 1)).length (by simp only [List.length_map]; exact hlt)
      simp only [List.getElem_map] at h1; rw [h1]
      exact Nat.cast_lt.2 (hsp.2.2 _ hlt le_rfl))).mono_time
    (T' := srScanLeT (m + 1)) (by unfold srScanLeT; linarith only [hpCnt_le])

private theorem srMainSieveScans_meets {C0 s0 k0 : ℕ} {Q Rext : Program} {ix : Sr2oIx}
    {lim : Limits} {d n U ab bc ac out fr : ℕ} {μ μ1 : ℕ → ℤ}
    (hbase : Q.length = ix.base)
    (hcells_ok : fr + (sr2oNeed C0 s0 k0 n U).cells ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hdepth_ok : d + (sr2oNeed C0 s0 k0 n U).depth ≤ lim.depth)
    (hQS_le_M : srQS C0 n (sr2oH U) ≤ sr2oNeedCells C0 s0 k0 n U)
    (hQp_le_word : (sr2oQp C0 n (sr2oH U) : ℤ) ≤ lim.word)
    (hpre3 : sr2oQp C0 n (sr2oH U) ≤ n ∧ srQS C0 n (sr2oH U) ≤ n ∧
      2 * (2 * srQS C0 n (sr2oH U)) * (2 * sr2oQp C0 n (sr2oH U)) * (2 * sr2oQp C0 n (sr2oH U)) ≤ sr2oQ n)
    (hseg_sv : SegN μ1 fr (Sieve.primesBelow (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)) + 1)))
    (hkept_sv : SameOutside2 μ μ1 fr (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)))
      (fr + max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)) + 1)
      (max (2 * srQS C0 n (sr2oH U)) (2 * sr2oQp C0 n (sr2oH U)) + 1)) :
    let H := sr2oH U; let g := sr2oG C0 n H; let QS := srQS C0 n H; let Qp := sr2oQp C0 n H
    let m := max (2 * QS) (2 * Qp)
    let pCnt := (Sieve.primesBelow (m + 1)).length
    let sLen := (Sieve.primesBelow (2 * QS + 1)).length
    let iLo := (Sieve.primesBelow (g + 1)).length
    let iHi := (Sieve.primesBelow (2 * Qp + 1)).length
    let ok4 : ℕ := if Sr2oValid C0 n H then 1 else 0
    Ends lim ((Q ++ sr2oProcs C0 ix) ++ Rext) d (sr2oMainSieveScansStmt ix)
      ⟨frame [(n : ℤ), U, ab, bc, ac, out, fr, (n * n : ℕ), H, srB n,
        sr2oExpQ n, sr2oQ n, ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℤ), srD C0 n H, g, QS, Qp, srR n,
        ((n / g + 1 : ℕ) : ℤ), (((2 * (n / g + 1)) / g + 1 : ℕ) : ℤ), m, pCnt, 0, 0, 0, 0, (1 : ℕ)], μ1⟩
      (3 * srScanLeT (m + 1) + 120)
      (fun σ => ∃ (mv pcv slv ilv ihv : ℕ) (μ2 : ℕ → ℤ),
        (Sr2oValid C0 n H → mv = m ∧ slv = sLen ∧ ilv = iLo ∧ ihv = iHi ∧
          SegN μ2 fr (Sieve.primesBelow (m + 1))) ∧
        Kept μ μ2 fr ∧
        σ = ⟨frame [(n : ℤ), U, ab, bc, ac, out, fr, (n * n : ℕ), H, srB n,
          sr2oExpQ n, sr2oQ n, ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℤ), srD C0 n H, g, QS, Qp, srR n,
          ((n / g + 1 : ℕ) : ℤ), (((2 * (n / g + 1)) / g + 1 : ℕ) : ℤ),
          mv, pcv, slv, ilv, ihv, 0, ok4], μ2⟩) := by
  intro H g QS Qp m pCnt sLen iLo iHi ok4
  set Pprog := (Q ++ sr2oProcs C0 ix) ++ Rext
  have hp10 : Pprog[ix.pScan]? = some srScanLeBody := by rw [Sr2oIx.pScan, ← hbase]; exact sr2oGetElem_of_append (i := 10) rfl Rext
  have hB_pos : 1 ≤ srB n := srB_pos n
  have hg_pos : 1 ≤ g := sr2oG_pos C0 n H
  have hQS_eq : QS = 16 * (C0 + 1) * (H + 3) * srB n := by dsimp [QS, srQS]
  have hQp_eq : Qp = QS * g := by dsimp [Qp, sr2oQp, QS, srQS]; ring
  have hQS_pos : 1 ≤ QS := by rw [hQS_eq]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB_pos
  have hg_le_2Qp : g ≤ 2 * Qp := by rw [hQp_eq]; exact (Nat.le_mul_of_pos_left _ hQS_pos).trans (by omega)
  have hM_base := srNeedCells_base C0 s0 k0 n U
  have hM_small : 20 * (n * n) + 8 * n + 1024 ≤ sr2oNeedCells C0 s0 k0 n U := by
    have h01 := Nat.zero_le (srR n); have h02 := Nat.zero_le (16 * n * n * n); have h03 := Nat.zero_le U; have h04 := Nat.zero_le (srB n)
    linarith only [hM_base, h01, h02, h03, h04]
  have hM_le : sr2oNeedCells C0 s0 k0 n U ≤ lim.space := by simp only [sr2oNeed] at hcells_ok; omega
  have hM_w : ∀ a, a ≤ sr2oNeedCells C0 s0 k0 n U → (a : ℤ) ≤ lim.word := fun a ha => le_trans (Nat.cast_le.2 (ha.trans hM_le)) hsw
  have hdep_le : d + 12 ≤ lim.depth := by simp only [sr2oNeed] at hdepth_ok; omega
  have hw1 : (1 : ℤ) ≤ lim.word := hM_w 1 (by have h01 := Nat.zero_le (n * n); have h02 := Nat.zero_le n; linarith only [hM_small, h01, h02])
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith only [hw1]
  have h2w : (2 : ℤ) ≤ lim.word := hM_w 2 (by have h01 := Nat.zero_le (n * n); have h02 := Nat.zero_le n; linarith only [hM_small, h01, h02])
  have hd1 : d + 1 ≤ lim.depth := by linarith only [hdep_le]
  have hm_le : m ≤ 2 * n := max_le (Nat.mul_le_mul_left 2 hpre3.2.1) (Nat.mul_le_mul_left 2 hpre3.1)
  have hpCnt_le : pCnt ≤ m + 1 := by
    dsimp only [pCnt, Sieve.primesBelow]
    exact (List.length_filter_le _ _).trans (by rw [List.length_range])
  have hfr_2m : fr + 2 * (m + 1) ≤ lim.space := by
    have h01 := Nat.zero_le (n * n)
    have hsp : fr + sr2oNeedCells C0 s0 k0 n U ≤ lim.space := hcells_ok
    linarith only [hm_le, hM_small, hsp, h01]
  have hfr_pCnt : fr + pCnt ≤ lim.space := by linarith only [hpCnt_le, hfr_2m]
  unfold sr2oMainSieveScansStmt
  have hscan1 := srScanPrimes_meets (d := d + 1) hp10 hsw hw1
    (hM_w (2 * QS + 1) (by have h01 := Nat.zero_le (n * n); linarith only [hpre3.2.1, hM_small, h01]))
    hfr_pCnt (le_max_left _ _) hseg_sv
  refine Ends.callToThen hscan1 ?_ ?_ hd1
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; generalize srScanLeT (m + 1) = tsc; clear * -; omega)
  swap
  · refine ⟨?_, by simp only [Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]; push_cast; rfl⟩
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact trivial
    · exact trivial
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]
      have h2QSw : ((2 * QS : ℕ) : ℤ) ≤ lim.word := hM_w (2 * QS) (by have h01 := Nat.zero_le (n * n); linarith only [hpre3.2.1, hM_small, h01])
      push_cast at h2QSw ⊢
      exact ⟨h2w, trivial, by linarith only [hw0, Int.natCast_nonneg QS], by linarith only [h2QSw]⟩
  rintro _ μ' ⟨rfl, hμ'⟩; rw [hμ']
  simp only [setLocal]
  have hscan2 := srScanPrimes_meets (d := d + 1) hp10 hsw hw1
    (hM_w (g + 1) (by have h01 := Nat.zero_le (n * n); linarith only [hg_le_2Qp, hpre3.1, hM_small, h01]))
    hfr_pCnt (hg_le_2Qp.trans (le_max_right _ _)) hseg_sv
  refine Ends.callToThen hscan2 ?_ ?_ hd1
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; generalize srScanLeT (m + 1) = tsc; clear * -; omega)
  swap
  · refine ⟨?_, by simp only [Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]; rfl⟩
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp only [Expr.Safe]
  rintro _ μ' ⟨rfl, hμ'⟩; rw [hμ']
  simp only [setLocal]
  have hscan3 := srScanPrimes_meets (d := d + 1) hp10 hsw hw1
    (hM_w (2 * Qp + 1) (by have h01 := Nat.zero_le (n * n); linarith only [hpre3.1, hM_small, h01]))
    hfr_pCnt (le_max_right _ _) hseg_sv
  refine Ends.callToThen hscan3 ?_ ?_ hd1
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; generalize srScanLeT (m + 1) = tsc; clear * -; omega)
  swap
  · refine ⟨?_, by simp only [Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]; push_cast; rfl⟩
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact trivial
    · exact trivial
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]
      have h2Qpw : ((2 * Qp : ℕ) : ℤ) ≤ lim.word := hM_w (2 * Qp) (by have h01 := Nat.zero_le (n * n); linarith only [hpre3.1, hM_small, h01])
      push_cast at h2Qpw ⊢
      exact ⟨h2w, trivial, by linarith only [hw0, Int.natCast_nonneg Qp], by linarith only [h2Qpw]⟩
  rintro _ μ' ⟨rfl, hμ'⟩; rw [hμ']
  simp only [setLocal]
  exact (srMainSieveCheck_meets hcells_ok hsw hQS_le_M hQp_le_word hpre3 hseg_sv hkept_sv).mono
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; generalize srScanLeT (m + 1) = tsc; clear * -; omega)
    (fun _ h => h)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
private theorem srMainSieveOnly_meets {C0 s0 k0 : ℕ} {Q Rext : Program} {ix : Sr2oIx}
    {lim : Limits} {d n U ab bc ac out fr : ℕ}
    {AB BC AC : List ℤ} {μ : ℕ → ℤ}
    (hbase : Q.length = ix.base)
    (hpre : Light.Sec3.aeTask.Pre ⟨⟨n, U, ab, bc, ac, AB, BC, AC⟩, out⟩ μ fr)
    (hcells_ok : fr + (sr2oNeed C0 s0 k0 n U).cells ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hdepth_ok : d + (sr2oNeed C0 s0 k0 n U).depth ≤ lim.depth)
    (hQS_le_M : srQS C0 n (sr2oH U) ≤ sr2oNeedCells C0 s0 k0 n U)
    (hQp_le_word : (sr2oQp C0 n (sr2oH U) : ℤ) ≤ lim.word) :
    let H := sr2oH U; let g := sr2oG C0 n H; let QS := srQS C0 n H; let Qp := sr2oQp C0 n H
    let ok3 : ℕ := if Qp ≤ n ∧ QS ≤ n ∧ 2 * (2 * QS) * (2 * Qp) * (2 * Qp) ≤ sr2oQ n then 1 else 0
    let m := max (2 * QS) (2 * Qp)
    let Tsieve := sieveTime (if ok3 = 1 then m else 0) + 3 * srScanLeT ((if ok3 = 1 then m else 0) + 1) + 200
    let ok4 : ℕ := if Sr2oValid C0 n H then 1 else 0
    Ends lim ((Q ++ sr2oProcs C0 ix) ++ Rext) d (sr2oMainSieveOnlyStmt ix)
      ⟨frame [(n : ℤ), U, ab, bc, ac, out, fr, (n * n : ℕ), H, srB n,
        sr2oExpQ n, sr2oQ n, ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℤ), srD C0 n H, g, QS, Qp, srR n,
        ((n / g + 1 : ℕ) : ℤ), (((2 * (n / g + 1)) / g + 1 : ℕ) : ℤ), 0, 0, 0, 0, 0, 0, ok3], μ⟩
      (Tsieve + 10)
      (fun σ => ∃ (mv pcv slv ilv ihv : ℕ) (μ1 : ℕ → ℤ),
        (Sr2oValid C0 n H → mv = m ∧ slv = (Sieve.primesBelow (2 * QS + 1)).length ∧
          ilv = (Sieve.primesBelow (g + 1)).length ∧ ihv = (Sieve.primesBelow (2 * Qp + 1)).length ∧
          SegN μ1 fr (Sieve.primesBelow (m + 1))) ∧
        Kept μ μ1 fr ∧
        σ = ⟨frame [(n : ℤ), U, ab, bc, ac, out, fr, (n * n : ℕ), H, srB n,
          sr2oExpQ n, sr2oQ n, ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℤ), srD C0 n H, g, QS, Qp, srR n,
          ((n / g + 1 : ℕ) : ℤ), (((2 * (n / g + 1)) / g + 1 : ℕ) : ℤ),
          mv, pcv, slv, ilv, ihv, 0, ok4], μ1⟩) := by
  intro H g QS Qp ok3 m Tsieve ok4
  have hn := hpre.n_pos; have hU := hpre.U_pos
  simp only at hn hU
  set Pprog := (Q ++ sr2oProcs C0 ix) ++ Rext
  have hp5 : Pprog[ix.pSieve]? = some sieveBody := by rw [Sr2oIx.pSieve, ← hbase]; exact sr2oGetElem_of_append (i := 5) rfl Rext
  have hp10 : Pprog[ix.pScan]? = some srScanLeBody := by rw [Sr2oIx.pScan, ← hbase]; exact sr2oGetElem_of_append (i := 10) rfl Rext
  set nn := n * n with hnn_def; set B := srB n with hB_def; set eQ := sr2oExpQ n with heQ_def
  set q := sr2oQ n with hq_def; set halfQ := 2 ^ (eQ / 2) with hhalfQ_def; set D := srD C0 n H with hD_def
  set R := srR n with hR_def; set F1 := n / g + 1 with hF1_def; set F2 := (2 * F1) / g + 1 with hF2_def
  have hB_pos : 1 ≤ B := srB_pos n
  have hg_pos : 1 ≤ g := sr2oG_pos C0 n H
  have hQS_eq : QS = 16 * (C0 + 1) * (H + 3) * B := by dsimp [QS, srQS]
  have hQp_eq : Qp = QS * g := by dsimp [Qp, sr2oQp, QS, srQS]; ring
  have hQS_pos : 1 ≤ QS := by rw [hQS_eq]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB_pos
  have hH3_le_QS : H + 3 ≤ QS := by
    rw [hQS_eq]; exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 16 * (C0 + 1))).trans (Nat.le_mul_of_pos_right _ hB_pos)
  have hg_le_2Qp : g ≤ 2 * Qp := by rw [hQp_eq]; exact (Nat.le_mul_of_pos_left _ hQS_pos).trans (by omega)
  have hM_base : 20 * nn + 8 * n + 4 * R + 16 * n * n * n + 2500000000 + 8 * U + 1000000000 * B + 1024 ≤
      sr2oNeedCells C0 s0 k0 n U := srNeedCells_base C0 s0 k0 n U
  have hM_le : sr2oNeedCells C0 s0 k0 n U ≤ lim.space := by simp only [sr2oNeed] at hcells_ok; omega
  have hsp_w : ∀ a, a ≤ lim.space → (a : ℤ) ≤ lim.word := fun a ha => le_trans (Nat.cast_le.2 ha) hsw
  have hM_w : ∀ a, a ≤ sr2oNeedCells C0 s0 k0 n U → (a : ℤ) ≤ lim.word := fun a ha => hsp_w a (ha.trans hM_le)
  have hQSw : (QS : ℤ) ≤ lim.word := hM_w QS hQS_le_M
  have hdep_le : d + 12 ≤ lim.depth := by simp only [sr2oNeed] at hdepth_ok; omega
  have hM_small : 20 * nn + 8 * n + 1024 ≤ sr2oNeedCells C0 s0 k0 n U := by
    have h01 := Nat.zero_le R; have h02 := Nat.zero_le (16 * n * n * n); have h03 := Nat.zero_le U; have h04 := Nat.zero_le B
    linarith only [hM_base, h01, h02, h03, h04]
  have hw1 : (1 : ℤ) ≤ lim.word := hM_w 1 (by have h01 := Nat.zero_le nn; have h02 := Nat.zero_le n; linarith only [hM_small, h01, h02])
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith only [hw1]
  have h2w : (2 : ℤ) ≤ lim.word := hM_w 2 (by have h01 := Nat.zero_le nn; have h02 := Nat.zero_le n; linarith only [hM_small, h01, h02])
  have h3w : (3 : ℤ) ≤ lim.word := hM_w 3 (by have h01 := Nat.zero_le nn; have h02 := Nat.zero_le n; linarith only [hM_small, h01, h02])
  have hd1 : d + 1 ≤ lim.depth := by linarith only [hdep_le]
  let sLen := (Sieve.primesBelow (2 * QS + 1)).length
  let iLo := (Sieve.primesBelow (g + 1)).length
  let iHi := (Sieve.primesBelow (2 * Qp + 1)).length
  unfold sr2oMainSieveOnlyStmt
  refine Ends.ite Tsieve (by simp [Cond.Safe, Expr.Safe]; exact hw1)
    (fun heq => ?_) (fun hne => ?_) (by simp only [Cond.cost, Expr.cost]; clear * -; omega)
  swap
  · -- ok3 ≠ 1: skip sieve, ok4 = 0, μ unchanged
    simp only [Cond.Holds, Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ] at hne
    have hnot : ¬ Sr2oValid C0 n H := by
      intro hv; apply hne; dsimp [ok3]; rw [if_pos ⟨hv.1, hv.2.1, hv.2.2.1⟩]; rfl
    have hok4_0 : ok4 = 0 := by dsimp [ok4]; rw [if_neg hnot]
    have hok3_0 : ok3 = 0 := by
      show (if Qp ≤ n ∧ QS ≤ n ∧ 2 * (2 * QS) * (2 * Qp) * (2 * Qp) ≤ q then 1 else 0) = 0
      split_ifs with h'
      · exfalso; apply hne; show ((if Qp ≤ n ∧ QS ≤ n ∧ 2 * (2 * QS) * (2 * Qp) * (2 * Qp) ≤ q then 1 else 0 : ℕ) : ℤ) = 1; rw [if_pos h']; rfl
      · rfl
    exact Ends.skip ⟨0, 0, 0, 0, 0, μ, fun hv => (hnot hv).elim, fun _ _ => rfl, by simp [hok4_0, hok3_0]⟩
  · -- ok3 = 1: run sieve and 3 scans
    simp only [Cond.Holds, Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ] at heq
    have hok3_1 : ok3 = 1 := by
      show (if Qp ≤ n ∧ QS ≤ n ∧ 2 * (2 * QS) * (2 * Qp) * (2 * Qp) ≤ q then 1 else 0) = 1
      split_ifs with h'
      · rfl
      · exfalso; have h0 : ((if Qp ≤ n ∧ QS ≤ n ∧ 2 * (2 * QS) * (2 * Qp) * (2 * Qp) ≤ q then 1 else 0 : ℕ) : ℤ) = 0 := by rw [if_neg h']; rfl
        have : (0 : ℤ) = 1 := h0.symm.trans heq; norm_num at this
    have hpre3 : Qp ≤ n ∧ QS ≤ n ∧ 2 * (2 * QS) * (2 * Qp) * (2 * Qp) ≤ q := by
      by_contra h'
      have h0 : ok3 = 0 := by dsimp [ok3]; rw [if_neg h']
      have : (0 : ℕ) = 1 := h0.symm.trans hok3_1; norm_num at this
    have hm_le : m ≤ 2 * n := max_le (Nat.mul_le_mul_left 2 hpre3.2.1) (Nat.mul_le_mul_left 2 hpre3.1)
    have hm_w : (m : ℤ) ≤ lim.word := hM_w m (by have h01 := Nat.zero_le nn; linarith only [hm_le, hM_small, h01])
    have hTsieve_eq : Tsieve = sieveTime m + 3 * srScanLeT (m + 1) + 200 := by
      dsimp [Tsieve]; rw [if_pos hok3_1]
    rw [hTsieve_eq]
    refine srEndsSeq (T1 := 16) (Q := fun σ => σ = ⟨frame [(n : ℤ), U, ab, bc, ac, out, fr, nn, H, B,
        eQ, q, halfQ, D, g, QS, Qp, R, F1, F2, m, 0, 0, 0, 0, 0, ok3], μ⟩)
      (Ends.ite 10 (by simp [Cond.Safe, Expr.Safe]) (fun hlt => ?_) (fun hge => ?_) (by sr_cost))
      (by have h1 := Nat.zero_le (sieveTime m); have h2 := Nat.zero_le (srScanLeT (m + 1)); linarith only [h1, h2]) ?_
    · simp only [Cond.Holds, Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ] at hlt
      have hm_eq : m = 2 * Qp := max_eq_right (Nat.mul_le_mul_left 2 (Nat.le_of_lt (Int.ofNat_lt.1 hlt)))
      have h2Qpw : (2 : ℤ) * Qp ≤ lim.word := by rw [hm_eq] at hm_w; push_cast at hm_w; exact hm_w
      refine Ends.setTo (m : ℤ) ?_
        (by
          simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]
          push_cast [hm_eq] at hm_w ⊢
          exact ⟨⟨h2w, trivial, by linarith only [hw0, Int.natCast_nonneg Qp], by linarith only [h2Qpw]⟩, rfl⟩)
        (by sr_cost)
      simp [setLocal]
    · simp only [Cond.Holds, Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ] at hge
      have hm_eq : m = 2 * QS := max_eq_left (Nat.mul_le_mul_left 2 (Int.ofNat_le.1 (not_lt.1 hge)))
      have h2QSw : (2 : ℤ) * QS ≤ lim.word := by rw [hm_eq] at hm_w; push_cast at hm_w; exact hm_w
      refine Ends.setTo (m : ℤ) ?_
        (by
          simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]
          push_cast [hm_eq] at hm_w ⊢
          exact ⟨⟨h2w, trivial, by linarith only [hw0, Int.natCast_nonneg QS], by linarith only [h2QSw]⟩, rfl⟩)
        (by sr_cost)
      simp [setLocal]
    rintro σ rfl
    have hfr_2m : fr + 2 * (m + 1) ≤ lim.space := by
      have h01 := Nat.zero_le nn
      have hsp : fr + sr2oNeedCells C0 s0 k0 n U ≤ lim.space := hcells_ok
      linarith only [hm_le, hM_small, hsp, h01]
    have hsvPre : Sieve.Pre lim m fr (fr + m + 1) :=
      ⟨hsw, hM_w (2 * m + 2) (by have h01 := Nat.zero_le nn; linarith only [hm_le, hM_small, h01]),
        Nat.le_add_right _ _, by linarith only [hfr_2m]⟩
    have hsv := sieve_meets (d := d + 1) (μ := μ) hp5 hsvPre
    refine Ends.callToThen hsv ?_ ?_ hd1
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; generalize sieveTime m = ts; generalize srScanLeT (m + 1) = tsc; clear * -; omega)
    swap
    · refine ⟨?_, by simp only [Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil, Nat.cast_add, Nat.cast_one]⟩
      intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact trivial
      · exact trivial
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, abs_le]
        have hfrm : (fr + m : ℕ) ≤ lim.space := by linarith only [hfr_2m]
        have hfrm1 : (fr + m + 1 : ℕ) ≤ lim.space := by linarith only [hfr_2m]
        have hfrmZ := hsp_w _ hfrm; have hfrm1Z := hsp_w _ hfrm1
        have hfr0 : (0 : ℤ) ≤ fr := Int.natCast_nonneg fr; have hm0 : (0 : ℤ) ≤ m := Int.natCast_nonneg m
        push_cast at hfrmZ hfrm1Z ⊢
        exact ⟨⟨trivial, trivial, by linarith only [hfr0, hm0, hw0], by linarith only [hfrmZ]⟩, hw1,
          by linarith only [hfr0, hm0, hw0], by linarith only [hfrm1Z]⟩
    rintro r_sv μ1 ⟨hr_sv, hseg_sv, hkept_sv⟩
    rw [← Sieve.length_primesBelow] at hr_sv
    rw [Sieve.sort_primesLE] at hseg_sv
    subst hr_sv
    simp only [setLocal]
    rw [hok3_1]
    exact (srMainSieveScans_meets (Rext := Rext) hbase hcells_ok hsw hdepth_ok hQS_le_M hQp_le_word hpre3 hseg_sv hkept_sv).mono
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; generalize sieveTime m = ts; generalize srScanLeT (m + 1) = tsc; clear * -; omega)
      (fun _ h => h)

theorem sr2oMainSieve_meets {C0 s0 k0 : ℕ} {Q Rext : Program} {ix : Sr2oIx}
    {TC TL TT : List ℕ → ℕ} {needC needL needT : List ℕ → Need}
    {lim : Limits} {d n U ab bc ac out fr : ℕ}
    {AB BC AC : List ℤ} {μ : ℕ → ℤ}
    (hbase : Q.length = ix.base)
    (hCnt : SolvesN countTask Q ix.pCnt TC needC)
    (hLst : SolvesN listTask Q ix.pLst TL needL)
    (hTal : SolvesN tallyTask Q ix.pTal TT needT)
    (hbdC : ∀ q, (needC q).word ≤ polyBound s0 k0 q ∧ (needC q).cells ≤ polyBound s0 k0 q ∧
      (needC q).depth ≤ polyBound s0 k0 q)
    (hbdL : ∀ q, (needL q).word ≤ polyBound s0 k0 q ∧ (needL q).cells ≤ polyBound s0 k0 q ∧
      (needL q).depth ≤ polyBound s0 k0 q)
    (hbdT : ∀ q, (needT q).word ≤ polyBound s0 k0 q ∧ (needT q).cells ≤ polyBound s0 k0 q ∧
      (needT q).depth ≤ polyBound s0 k0 q)
    (hpre : Light.Sec3.aeTask.Pre ⟨⟨n, U, ab, bc, ac, AB, BC, AC⟩, out⟩ μ fr)
    (hword_ok : ((sr2oNeed C0 s0 k0 n U).word : ℤ) ≤ lim.word)
    (hcells_ok : fr + (sr2oNeed C0 s0 k0 n U).cells ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hdepth_ok : d + (sr2oNeed C0 s0 k0 n U).depth ≤ lim.depth)
    (hQS_le_M : srQS C0 n (sr2oH U) ≤ sr2oNeedCells C0 s0 k0 n U)
    (hQp_le_word : (sr2oQp C0 n (sr2oH U) : ℤ) ≤ lim.word) :
    let H := sr2oH U; let g := sr2oG C0 n H; let QS := srQS C0 n H; let Qp := sr2oQp C0 n H
    let ok3 : ℕ := if Qp ≤ n ∧ QS ≤ n ∧ 2 * (2 * QS) * (2 * Qp) * (2 * Qp) ≤ sr2oQ n then 1 else 0
    let m := max (2 * QS) (2 * Qp)
    let Tsieve := sieveTime (if ok3 = 1 then m else 0) + 3 * srScanLeT ((if ok3 = 1 then m else 0) + 1) + 200
    Ends lim ((Q ++ sr2oProcs C0 ix) ++ Rext) d (sr2oMainSieveStmt ix)
      ⟨frame [(n : ℤ), U, ab, bc, ac, out, fr, (n * n : ℕ), H, srB n,
        sr2oExpQ n, sr2oQ n, ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℤ), srD C0 n H, g, QS, Qp, srR n,
        ((n / g + 1 : ℕ) : ℤ), (((2 * (n / g + 1)) / g + 1 : ℕ) : ℤ), 0, 0, 0, 0, 0, 0, ok3], μ⟩
      (Tsieve + 20 + (sr2oMainBranchT C0 TC TL TT n U + 20))
      (fun σ => Seg σ.mem out (Light.Sec3.aeFlags n AB BC AC) ∧ KeptBut μ σ.mem fr out (n * n)) := by
  intro H g QS Qp ok3 m Tsieve
  unfold sr2oMainSieveStmt
  refine srEndsSeq (T1 := Tsieve + 10)
    (srMainSieveOnly_meets hbase hpre hcells_ok hsw hdepth_ok hQS_le_M hQp_le_word)
    (by have h1 := Nat.zero_le (sr2oMainBranchT C0 TC TL TT n U); linarith only [h1]) ?_
  rintro σ ⟨mv, pcv, slv, ilv, ihv, μ1, hvalid_sv, hkept1, rfl⟩
  have hbr := (sr2oMainBranch_meets (Rext := Rext) (pcv := pcv) hbase hCnt hLst hTal hbdC hbdL hbdT hpre hword_ok hcells_ok hsw hdepth_ok
    hkept1 hvalid_sv).mono
    (T' := Tsieve + 20 + (sr2oMainBranchT C0 TC TL TT n U + 20) - (Tsieve + 10))
    (by generalize Tsieve = ts; generalize sr2oMainBranchT C0 TC TL TT n U = tb; clear * -; omega)
    (fun _ h => h)
  have hF1Z : ((n : ℤ) / g + 1 : ℤ) = ((n / g + 1 : ℕ) : ℤ) := by push_cast; rfl
  have hF2Z : (2 * ((n : ℤ) / g + 1) / g + 1 : ℤ) = (((2 * (n / g + 1)) / g + 1 : ℕ) : ℤ) := by push_cast; rfl
  have hHQZ : ((2 : ℤ) ^ (sr2oExpQ n / 2)) = ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℤ) := by push_cast; rfl
  have hok4Z : (if Sr2oValid C0 n H then ((1 : ℕ) : ℤ) else 0) = ((if Sr2oValid C0 n H then 1 else 0 : ℕ) : ℤ) := by split_ifs <;> rfl
  rw [hF2Z, hF1Z, hHQZ, hok4Z] at hbr
  exact hbr

end Modular
end APSPResearch

end
end

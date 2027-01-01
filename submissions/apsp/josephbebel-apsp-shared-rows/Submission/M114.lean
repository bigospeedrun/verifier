module

public import Submission.M110
public import Submission.M111
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Shared-Rows Light-RAM Mask-Section Layout Builder (`ModSrRuntimeLayoutBuild`)

Constructs all 9 concrete mask-section layout & transporter tables in Light-RAM without division
or modulo:
1. `srBuildBinRowBody` / `srBuildBinRow_ends`: writes `BIN_IN` and `ROW_IN` in `O(nB * nP)` steps.
2. `srBuildMidBody` / `srBuildMid_ends`: writes `MID_IN` (`srMaskLeftMid`) in `O(nB * nJ)` steps.
3. `srBuildRblkRwBody` / `srBuildRblkRw_ends`: writes `RBLK_IN` (`srMaskReadBlock`) and `RW_IN`
   (`rightW = 1`) in `O(nR + nR * nJ * (qPh + 1))` steps.
4.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. `BIN_IN` and `ROW_IN` Builder (`srBuildBinRowBody`) -/




/-! ## 2. `MID_IN` Builder (`srBuildMidBody`) -/




/-! ## 3. Combined Concrete Mask-Section Layout Builder (`srBuildMaskLayoutBody`) -/

/-- Contiguous non-overlapping output arena for `srBuildMaskLayoutBody`:
inputs `POOL`, `SLOT`, `ABU_TAB` lie below `CX_TAB`, and the 9 output tables
(`CX_TAB`, `CK_TAB`, `F_TAB`, `O_TAB`, `BIN_IN`, `ROW_IN`, `MID_IN`, `RBLK_IN`, `RW_IN`)
lie sequentially in `[CX_TAB, limSp)`. -/
structure SrMaskLayoutArena (nA nB_orb qX qK numI nJ qPh limSp : ℕ) where
  POOL : ℕ
  SLOT : ℕ
  ABU_TAB : ℕ
  CX_TAB : ℕ
  CK_TAB : ℕ
  F_TAB : ℕ
  O_TAB : ℕ
  BIN_IN : ℕ
  ROW_IN : ℕ
  MID_IN : ℕ
  RBLK_IN : ℕ
  RW_IN : ℕ
  hin_p : POOL + nJ ≤ CX_TAB
  hin_s : SLOT + nJ ≤ CX_TAB
  hin_abu : ABU_TAB + nB_orb ≤ CX_TAB
  ho1 : CX_TAB + nA * (qX + 1) ≤ CK_TAB
  ho2 : CK_TAB + (nA * (qX + 1)) * (nB_orb * (qK + 1)) ≤ F_TAB
  ho3 : F_TAB + (qX + 1) * (nA * (qX + 1)) ≤ O_TAB
  ho4 : O_TAB + (qX + 1) * (qK + 1) * (nB_orb * (qK + 1)) ≤ BIN_IN
  ho5 : BIN_IN + (nB_orb * (qK + 1)) * (nA * (qX + 1)) ≤ ROW_IN
  ho6 : ROW_IN + (nB_orb * (qK + 1)) * (nA * (qX + 1)) ≤ MID_IN
  ho7 : MID_IN + (nB_orb * (qK + 1)) * nJ ≤ RBLK_IN
  ho8 : RBLK_IN + (nB_orb * (qK + 1)) * numI ≤ RW_IN
  ho9 : RW_IN + (nB_orb * (qK + 1)) * numI * nJ * (qPh + 1) ≤ limSp




end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Menu-Shape `Y`/`Q_POS` Packer & `Z` Extractor (`ModSrMenuIncYQ`)

1. **`srPackMenuYQBody` / `srPackMenuYQ_ends`**:
   Zeroes `Y_OUT[0 .. nBC * nAB * nABU * 2)` and for each query `q < nQueries` computes
   `Q_POS[q] = (((q * nAC + row / nCU) * nACU + bin) * nCU + row % nCU) * 3` and fills
   `Y_OUT[(q * (nAB * nABU) + mid) * 2]` in `O(|Y| + |Q|)` steps, matching `(srMenuIncInst ...).Y`.
2. **`srExtractMenuZBody` / `srExtractMenuZ_ends`**:
   Extracts `Z_OUT[Q_POS[q] + {0, 1}]` into `RAW_OUT[2 * q + {0, 1}]` in `O(nQueries)` steps,
   matching `rawProductAnswer P (qRead q) (qPool q)` via `srMenuIncInst_rawProductAnswer`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Menu-Shape Right-Array `Y` & Query-Position `Q_POS` Packer (`srPackMenuYQBody`) -/

def srPackMenuYQInner : Stmt :=
  .while (v 34 <' v 7)
    (.set 35 (M (v 17 +' v 29 *' v 7 +' v 34)) ;;
     .ite (v 35 <' k 0)
       (.set 36 (k 0))
       (.set 36 (M (v 18 +' (v 25 *' v 9 +' v 35) *' v 10 +' v 31))) ;;
     .set 37 (v 21 +' (v 24 *' v 23 +' v 34) *' k 2) ;;
     .store (v 37) (v 36) ;;
     .set 34 (v 34 +' k 1))

/-- **Menu-Shape Right-Array `Y` & Query-Position `Q_POS` Packer (`srPackMenuYQBody`)**:
zeroes `Y_OUT[0 .. nBC * nAB * nABU * 2)`, then for each query `q < nQueries` writes
`Q_POS[q] = (((q * nAC + row / nCU) * nACU + bin) * nCU + row % nCU) * 3` and fills
`Y_OUT[(q * (nAB * nABU) + mid) * 2]` for `mid < nMid` in `O(|Y| + |Q|)` steps.
Args (`0..22`): `0: nQueries`, `1: nBC`, `2: nAB`, `3: nAC`, `4: nACU`, `5: nABU`, `6: nCU`,
`7: nMid`, `8: nP`, `9: nJ`, `10: qPh1`, `11: Q_READ`, `12: Q_POOL`, `13: READ_BLK`,
`14: POINT_BIN`, `15: POINT_ROW`, `16: POINT_PHASE`, `17: DECODE`, `18: RIGHT_W`,
`19: ROW_QUOT`, `20: ROW_REM`, `21: Y_OUT`, `22: Q_POS`. -/
def srPackMenuYQBody : Stmt :=
  .set 23 (v 2 *' v 5) ;;
  .set 25 (v 1 *' v 23 *' k 2) ;;
  .set 24 (k 0) ;;
  .while (v 24 <' v 25)
    (.store (v 21 +' v 24) (k 0) ;;
     .set 24 (v 24 +' k 1)) ;;
  .set 24 (k 0) ;;
  .while (v 24 <' v 0)
    (.set 25 (M (v 11 +' v 24)) ;;
     .set 26 (M (v 12 +' v 24)) ;;
     .set 27 (M (v 13 +' v 25)) ;;
     .set 28 (v 27 *' v 8 +' v 26) ;;
     .set 29 (M (v 14 +' v 28)) ;;
     .set 30 (M (v 15 +' v 28)) ;;
     .set 31 (M (v 16 +' v 28)) ;;
     .set 32 (M (v 19 +' v 30)) ;;
     .set 33 (M (v 20 +' v 30)) ;;
     .store (v 22 +' v 24) ((((v 24 *' v 3 +' v 32) *' v 4 +' v 29) *' v 6 +' v 33) *' k 3) ;;
     .set 34 (k 0) ;;
     srPackMenuYQInner ;;
     .set 24 (v 24 +' k 1)) ;;
  .set 0 (v 0)

def srPackMenuYQSteps (nBC nAB nABU nQueries nMid : ℕ) : ℕ :=
  30 * (nBC * nAB * nABU * 2) + nQueries * (100 * nMid + 160) + 80



/-! ## 2. Menu-Shape `Z` Extractor (`srExtractMenuZBody` + `srExtractMenuZ_ends`) -/

/-- **Menu-Shape `Z` Extractor (`srExtractMenuZBody`)**:
reads `pos = Q_POS[q]` and copies `(Z_OUT[pos], Z_OUT[pos + 1])` into
`(RAW_OUT[2 * q], RAW_OUT[2 * q + 1])` for `q < nQueries` in `O(nQueries)` steps.
Args (`0..3`): `0: nQueries`, `1: Z_OUT`, `2: Q_POS`, `3: RAW_OUT`. -/
def srExtractMenuZBody : Stmt :=
  .set 4 (k 0) ;;
  .while (v 4 <' v 0)
    (.set 5 (M (v 2 +' v 4)) ;;
     .set 6 (v 3 +' k 2 *' v 4) ;;
     .store (v 6) (M (v 1 +' v 5)) ;;
     .store (v 6 +' k 1) (M (v 1 +' v 5 +' k 1)) ;;
     .set 4 (v 4 +' k 1)) ;;
  .set 0 (v 0)

def srExtractMenuZSteps (nQueries : ℕ) : ℕ := 50 * nQueries + 30


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Menu-Shape `IncProdInst` Native & Dense Matrix-Multiply Wrapper (`ModSrMenuIncNative`)

1.
2. **End-to-End Menu-Shape Call (`srMenuIncCallBody` + `srMenuIncCall_ends` +
   `srMenuIncCall_unified_quarterMargin`)**:
   Composes `srPackMenuIncBody` → `iIP` (`P_IP` from `srUnifiedContact_incProdRate_quarterMargin`)
   → `srExtractMenuZBody`, producing exact 2-word `[cnt, sum]` records in `RAW_OUT` matching
   `rawProductAnswer P (qRead q) (qPool q)` in
   `O(|X| + |Y| + |Φ| + |donors| + |Q| + nRow + nMid + T_IP (incProdTask.pars x))` steps.
3. **Light-RAM Dense / Rectangular Matrix-Multiply Wrapper (`srDenseMMBody` + `srDenseMM_ends` +
   `srDenseMM_quarterMargin` + `srDenseMM_degHist_eq`)**:
   Computes exact integer matrix product `A * B` (and degree histogram `T_{ij} - l`) on ANY
   dense/rectangular shape `([.dense l w c 1], M)` in `srDenseMenu Ms` (all 284 `srDense` /
   `srRectangular` shapes of `srContactCert`) in `O(|A| + |B| + |C| + |X| + |Y| + T_IP ...)` steps.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Menu-Shape `srMenuIncInst` Packer (`srPackMenuIncBody` + `srPackMenuInc_ends`) -/

/-- Contiguous non-overlapping memory arena for packing `srMenuIncInst`, running `iIP`,
and extracting `RAW_OUT`. All input buffers lie below `ROW_QUOT`; all scratch/output buffers
lie sequentially in `[ROW_QUOT, limSp)`. -/
structure SrMenuPackArena (nB nJ nP nBin nRow nMid nR qPh nQueries nDonors : ℕ)
    (d : ShareDims) (t limSp : ℕ) where
  POOL : ℕ
  POINT_BIN : ℕ
  POINT_ROW : ℕ
  POINT_PHASE : ℕ
  LEFT_MID : ℕ
  DECODE : ℕ
  READ_BLK : ℕ
  RIGHT_W : ℕ
  DONORS : ℕ
  Q_READ : ℕ
  Q_POOL : ℕ
  PHI_IN : ℕ
  ROW_QUOT : ℕ
  ROW_REM : ℕ
  MID_QUOT : ℕ
  MID_REM : ℕ
  PHI_OUT : ℕ
  X_OUT : ℕ
  Y_OUT : ℕ
  Q_POS : ℕ
  Z_OUT : ℕ
  ipFr : ℕ
  RAW_OUT : ℕ
  hin_P : POOL + nJ ≤ ROW_QUOT
  hin_PB : POINT_BIN + nB * nP ≤ ROW_QUOT
  hin_PR : POINT_ROW + nB * nP ≤ ROW_QUOT
  hin_PP : POINT_PHASE + nB * nP ≤ ROW_QUOT
  hin_LM : LEFT_MID + nB * nJ ≤ ROW_QUOT
  hin_DEC : DECODE + nBin * nMid ≤ ROW_QUOT
  hin_RB : READ_BLK + nR ≤ ROW_QUOT
  hin_RW : RIGHT_W + nR * nJ * (qPh + 1) ≤ ROW_QUOT
  hin_DON : DONORS + 4 * nDonors ≤ ROW_QUOT
  hin_QR : Q_READ + nQueries ≤ ROW_QUOT
  hin_QP : Q_POOL + nQueries ≤ ROW_QUOT
  hin_PHI : PHI_IN + d.ACU * d.ABU * d.CU ≤ ROW_QUOT
  ho1 : ROW_QUOT + nRow ≤ ROW_REM
  ho2 : ROW_REM + nRow ≤ MID_QUOT
  ho3 : MID_QUOT + nMid ≤ MID_REM
  ho4 : MID_REM + nMid ≤ PHI_OUT
  ho5 : PHI_OUT + d.ACU * d.ABU * d.CU ≤ X_OUT
  ho6 : X_OUT + d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t * 2 ≤ Y_OUT
  ho7 : Y_OUT + d.BC ^ t * d.AB ^ t * d.ABU ^ t * 2 ≤ Q_POS
  ho8 : Q_POS + nQueries ≤ Z_OUT
  ho9 : Z_OUT + d.BC ^ t * d.AC ^ t * d.ACU ^ t * d.CU ^ t * 3 ≤ ipFr
  ho10 : ipFr ≤ RAW_OUT
  ho11 : RAW_OUT + 2 * nQueries ≤ limSp

/-- **Combined Menu-Shape `srMenuIncInst` Packer (`srPackMenuIncBody`)**:
builds `ROW_QUOT`/`ROW_REM`, `MID_QUOT`/`MID_REM`, copies `Φ_block` (`PHI_IN → PHI_OUT`),
packs `X_OUT`, and packs `Y_OUT` + `Q_POS` in `O(|X| + |Y| + |Φ| + |donors| + |Q| + nRow + nMid)` steps. -/
def srPackMenuIncBody (iDivMod iCopy iPackX iPackYQ : ℕ) : Stmt :=
  .call iDivMod [v 0, v 12, v 26, v 27] 34 ;;
  .call iDivMod [v 1, v 11, v 28, v 29] 34 ;;
  .call iCopy [v 13, v 25, v 30] 34 ;;
  .call iPackX [v 8, v 9, v 10, v 11, v 2, v 3, v 5, v 14, v 15, v 16, v 18, v 22, v 26, v 28, v 29, v 31] 34 ;;
  .call iPackYQ [v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 1, v 2, v 3, v 4, v 23, v 24, v 20, v 15, v 16, v 17, v 19, v 21, v 26, v 27, v 32, v 33] 0

def srPackMenuIncSteps (d : ShareDims) (t nRow nMid nDonors nQueries : ℕ) : ℕ :=
  srDivModTabSteps nRow + srDivModTabSteps nMid + srCopyArrSteps (d.ACU * d.ABU * d.CU) +
  srPackMenuXSteps (d.AB ^ t) (d.AC ^ t) (d.ACU ^ t) (d.ABU ^ t) nDonors +
  srPackMenuYQSteps (d.BC ^ t) (d.AB ^ t) (d.ABU ^ t) nQueries nMid + 160



/-! ## 2. End-to-End Menu-Shape Call (`srMenuIncCallBody` + `srMenuIncCall_ends`) -/

/-- **End-to-End Menu-Shape Incidence-Product Call (`srMenuIncCallBody`)**:
composes `iPack` (`srPackMenuIncBody`) → `iIP` (`P_IP` from `srUnifiedContact_incProdRate_quarterMargin`)
→ `iExtract` (`srExtractMenuZBody`), writing exact 2-word `[cnt, sum]` records into `RAW_OUT`. -/
def srMenuIncCallBody (iPack iIP iExtract : ℕ) : Stmt :=
  .call iPack ((List.range 34).map Expr.var) 45 ;;
  .call iIP [v 34, v 35, v 36, v 37, v 38, v 39, v 40, k 2, v 41, v 30, v 31, v 32, v 42, v 43] 45 ;;
  .call iExtract [v 6, v 42, v 33, v 44] 0

def srMenuIncCallSteps (d : ShareDims) (t nRow nMid nDonors nQueries tIP : ℕ) : ℕ :=
  srPackMenuIncSteps d t nRow nMid nDonors nQueries + tIP + srExtractMenuZSteps nQueries + 120



/-! ## 3. Light-RAM Dense / Rectangular Matrix-Multiply Wrapper (`srDenseMMBody`) -/






end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Dynamic Tuple/NDESC Builder, Multi-Tuple Debit Router & Frame-Preserving Menu Call (`ModSrRawDebSub`)

1. **Dynamic Foreign-Tuple Descriptor & 4-Level `NDESC` Builder (`srBuildTupleDescsBody`,
   `srBuildTupleDescsSteps`, `srBuildTupleDescs_ends`)**:
   Populates `TUP_EXCH[0..nTuples)`, 2-word family descriptors `FDESC_OUT[0..2*nTuples)`
   (`[depth_t, inner_t]` for `depth_t ∈ {0, 1, 2, 3, 4}`), `TUP_DESC[0..nTuples)` (`FDESC_OUT + 2*t`),
   12-word direct-dict descriptors `TAIL_DESC[0..12*nTail)`, and all 67-word `NDESC`s at
   `NDESC_OUT[0..67*nNdesc)` via `srWriteNonRootDescBody` in `O(nTuples + nTail + nNdesc)` steps,
   preserving all memory outside the five output buffers.
2.
3.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Dynamic Foreign-Tuple Descriptor & 4-Level `NDESC` Builder (`srBuildTupleDescsBody`) -/

/-- **Dynamic Foreign-Tuple Descriptor & 4-Level `NDESC` Builder (`srBuildTupleDescsBody`)**:
1. Loops `t = 0 .. nTuples - 1`: writes `TUP_EXCH[t] := SRC_EXCH[t]`, builds the 2-word family
   descriptor `FDESC_OUT[2*t] := SRC_DEPTH[t]` (`∈ {0..4}`), `FDESC_OUT[2*t + 1] := SRC_INNER[t]`,
   and sets `TUP_DESC[t] := FDESC_OUT + 2 * t`.
2. Loops `k = 0 .. 12 * nTail - 1`: copies the 12-word direct-dict descriptors from
   `SRC_TAIL_DESC` into `TAIL_DESC`.
3. Loops `k = 0 .. nNdesc - 1`: materializes each 67-word `NDESC` at `NDESC_OUT + 67 * k` via
   `iWriteDesc` (`srWriteNonRootDescBody`).
Returns `nTuples` in `v 0`.

Args (`0..12`):
`0: nTuples`, `1: nTail`, `2: nNdesc`, `3: SRC_EXCH`, `4: SRC_DEPTH`, `5: SRC_INNER`,
`6: SRC_TAIL_DESC`, `7: SRC_NDESC`, `8: TUP_EXCH`, `9: FDESC_OUT`, `10: TUP_DESC`,
`11: TAIL_DESC`, `12: NDESC_OUT`.
Scratch: `13: t`, `14: fbase`, `15: nTail12`, `16: tmp`. -/
def srBuildTupleDescsBody (iWriteDesc : ℕ) : Stmt :=
  .set 13 (k 0) ;;
  .while (v 13 <' v 0)
    (.store (v 8 +' v 13) (M (v 3 +' v 13)) ;;
     .set 14 (v 9 +' k 2 *' v 13) ;;
     .store (v 14) (M (v 4 +' v 13)) ;;
     .store (v 14 +' k 1) (M (v 5 +' v 13)) ;;
     .store (v 10 +' v 13) (v 14) ;;
     .set 13 (v 13 +' k 1)) ;;
  .set 15 (k 12 *' v 1) ;;
  .set 13 (k 0) ;;
  .while (v 13 <' v 15)
    (.store (v 11 +' v 13) (M (v 6 +' v 13)) ;;
     .set 13 (v 13 +' k 1)) ;;
  .set 13 (k 0) ;;
  .while (v 13 <' v 2)
    (.call iWriteDesc [v 7, v 13, v 12 +' k srNonRootDescStride *' v 13] 16 ;;
     .set 13 (v 13 +' k 1)) ;;
  .set 0 (v 0)


/-- Disjointness bundle for `srBuildTupleDescs_ends`:
the 5 output regions (`TUP_EXCH`, `FDESC_OUT`, `TUP_DESC`, `TAIL_DESC`, `NDESC_OUT`) are
pairwise disjoint and disjoint from all 5 input tables (`SRC_EXCH`, `SRC_DEPTH`, `SRC_INNER`,
`SRC_TAIL_DESC`, `SRC_NDESC`). -/
structure SrBuildTupleDescsDisj
    (nTuples nTail nNdesc SRC_EXCH SRC_DEPTH SRC_INNER SRC_TAIL_DESC SRC_NDESC
     TUP_EXCH FDESC_OUT TUP_DESC TAIL_DESC NDESC_OUT : ℕ) : Prop where
  hdisj : ∀ a,
    let inR :=
      (SRC_EXCH ≤ a ∧ a < SRC_EXCH + nTuples) ∨
      (SRC_DEPTH ≤ a ∧ a < SRC_DEPTH + nTuples) ∨
      (SRC_INNER ≤ a ∧ a < SRC_INNER + nTuples) ∨
      (SRC_TAIL_DESC ≤ a ∧ a < SRC_TAIL_DESC + 12 * nTail) ∨
      (SRC_NDESC ≤ a ∧ a < SRC_NDESC + srNonRootDescStride * nNdesc)
    let o1 := TUP_EXCH ≤ a ∧ a < TUP_EXCH + nTuples
    let o2 := FDESC_OUT ≤ a ∧ a < FDESC_OUT + 2 * nTuples
    let o3 := TUP_DESC ≤ a ∧ a < TUP_DESC + nTuples
    let o4 := TAIL_DESC ≤ a ∧ a < TAIL_DESC + 12 * nTail
    let o5 := NDESC_OUT ≤ a ∧ a < NDESC_OUT + srNonRootDescStride * nNdesc
    ¬ (inR ∧ (o1 ∨ o2 ∨ o3 ∨ o4 ∨ o5)) ∧
    ¬ (o1 ∧ (o2 ∨ o3 ∨ o4 ∨ o5)) ∧
    ¬ (o2 ∧ (o3 ∨ o4 ∨ o5)) ∧
    ¬ (o3 ∧ (o4 ∨ o5)) ∧
    ¬ (o4 ∧ o5)


/-! ## 2. Multi-Tuple Debit Routing Loop (`srRouteAllTuplesBody`) -/

/-- **Multi-Tuple Debit Routing Loop (`srRouteAllTuplesBody`)**:
loops `t = 0 .. nTuples - 1`, invoking `iChildPipe` (`srChildFilterRouteBody`) on
`[PDESC_TAB + srChildPipeDescStride * t, debCur]`, threading `debCur` across all active foreign
tuples and returning the total emitted debit count `nDebits` in `v 0`.
Args (`0..1`): `0: nTuples`, `1: PDESC_TAB`. Scratch: `2: t`, `3: debCur`, `4: pdesc`. -/
def srRouteAllTuplesBody (iChildPipe : ℕ) : Stmt :=
  .set 2 (k 0) ;;
  .set 3 (k 0) ;;
  .while (v 2 <' v 0)
    (.set 4 (v 1 +' k srChildPipeDescStride *' v 2) ;;
     .call iChildPipe [v 4, v 3] 3 ;;
     .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 3)



/-! ## 3. Frame-Preserving Menu-Shape Call (`srMenuIncCall_ends_pres`) -/


end APSPResearch.Modular.SharedRows

end
end

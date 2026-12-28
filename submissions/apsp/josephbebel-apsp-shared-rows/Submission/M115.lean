module

public import Submission.M109
public import Submission.M111
public import Submission.M112
public import Submission.M114
public meta import Submission.M3
public import Submission.M34
public import Submission.M53
public import Submission.M54
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# ModSrTallyGlueTabs: Static `SrTallyCtx` & Depth-1 `ThreeKeyProducer` Table Builder

- `SrTallyCtx`, `SrTallyCtxMem`: static 37-word descriptor block stored at `TALLY_CTX[0..37)`.
- `srListCsr_transfer`: transfers `SrListCsr inst μ₁` to `SrListCsr inst μ₂` when memories agree
  on all CSR cells.
- `srBuildTabsFromCtxStmt` / `srBuildTabsFromCtx_ends`: invokes all 11 leaf table-building
  procedures of `srBuildThreeKeyTabsBody` directly at depth `d` (needing only `d < lim.depth`
  and preserving `v 0 .. v 4` and all memory `< ctx.ar.POOL_CNT`).
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-- Static 37-word context descriptor stored at `TALLY_CTX[0..37)` inside `tallyStatic`. -/
structure SrTallyCtx (n B R nS nP_phys nB nBin nMid qPh limSp : ℕ) where
  ar : SrTabsArena nB n nP_phys nBin nMid R qPh limSp
  RAW_OUT : ℕ
  DEBIT_IN : ℕ
  PHYS_OUT : ℕ
  LOG_OUT : ℕ
  SUB_OWNER : ℕ
  CUR_SUB : ℕ
  CUR_FILL : ℕ
  nDebitsCap : ℕ
  hcap_phys : 2 ^ B + n / nS ≤ nP_phys
  hnS_pos : 0 < nS
  hsp_raw : RAW_OUT + 2 * (R * nP_phys) ≤ limSp
  hsp_deb : DEBIT_IN + 3 * nDebitsCap ≤ limSp
  hsp_ph : PHYS_OUT + 2 * (R * nP_phys) ≤ limSp
  hsp_lo : LOG_OUT + 2 * (R * 2 ^ B) ≤ limSp
  hsp_ow : SUB_OWNER + nP_phys ≤ limSp
  hsp_cs : CUR_SUB + 2 ^ B ≤ limSp
  hsp_cf : CUR_FILL + 2 ^ B ≤ limSp






end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# ModSrTallyGlue: Variable-`nPools` Concrete `SrTallySpec` Instantiator
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## Section 1: Backend Contracts & Disjointness Bundle -/



/-- Disjointness & containment bundle for `srConcreteTally_spec`. -/
structure SrConcreteTallyDisj {n B R nS nP_phys nB nBin nMid qPh limSp : ℕ}
    (ctx : SrTallyCtx n B R nS nP_phys nB nBin nMid qPh limSp)
    (TALLY_CTX BUCKETS : ℕ) (tallyStatic tallyOut : ℕ → Prop) : Prop where
  hctx_sp : TALLY_CTX + 37 ≤ limSp
  hbuck_sp : BUCKETS + 3 * (R * 2 ^ B) ≤ limSp
  hctx_static : ∀ j < 37, tallyStatic (TALLY_CTX + j)
  hout_pool : ∀ j < n, tallyOut (ctx.ar.POOL + j)
  hout_tabs : ∀ x, ctx.ar.POOL_CNT ≤ x → tallyOut x
  hout_ph : ∀ x, ctx.PHYS_OUT ≤ x ∧ x < ctx.PHYS_OUT + 2 * (R * nP_phys) → tallyOut x
  hout_lo : ∀ x, ctx.LOG_OUT ≤ x ∧ x < ctx.LOG_OUT + 2 * (R * 2 ^ B) → tallyOut x
  hout_ow : ∀ x, ctx.SUB_OWNER ≤ x ∧ x < ctx.SUB_OWNER + nP_phys → tallyOut x
  hout_cs : ∀ x, ctx.CUR_SUB ≤ x ∧ x < ctx.CUR_SUB + 2 ^ B → tallyOut x
  hout_cf : ∀ x, ctx.CUR_FILL ≤ x ∧ x < ctx.CUR_FILL + 2 ^ B → tallyOut x
  hout_buck : ∀ x, BUCKETS ≤ x ∧ x < BUCKETS + 3 * (R * 2 ^ B) → tallyOut x
  hstatic_disj_out : ∀ x, tallyStatic x → ¬ tallyOut x
  hdisj_part :
    let rP (x : ℕ) := ctx.ar.POOL ≤ x ∧ x < ctx.ar.POOL + n
    let rO (x : ℕ) := ctx.SUB_OWNER ≤ x ∧ x < ctx.SUB_OWNER + nP_phys
    let rS (x : ℕ) := ctx.CUR_SUB ≤ x ∧ x < ctx.CUR_SUB + 2 ^ B
    let rF (x : ℕ) := ctx.CUR_FILL ≤ x ∧ x < ctx.CUR_FILL + 2 ^ B
    ∀ x, ¬ (rP x ∧ (rO x ∨ rS x ∨ rF x)) ∧ ¬ (rO x ∧ (rS x ∨ rF x)) ∧ ¬ (rS x ∧ rF x)
  hsub_ow_lt_pc : ctx.SUB_OWNER + nP_phys ≤ ctx.ar.POOL_CNT
  hdisj_raw_ph : ctx.RAW_OUT + 2 * (R * nP_phys) ≤ ctx.PHYS_OUT ∨ ctx.PHYS_OUT + 2 * (R * nP_phys) ≤ ctx.RAW_OUT
  hdisj_deb_ph : ctx.DEBIT_IN + 3 * ctx.nDebitsCap ≤ ctx.PHYS_OUT ∨ ctx.PHYS_OUT + 2 * (R * nP_phys) ≤ ctx.DEBIT_IN
  hdisj_ow_ph : ctx.SUB_OWNER + nP_phys ≤ ctx.PHYS_OUT ∨ ctx.PHYS_OUT + 2 * (R * nP_phys) ≤ ctx.SUB_OWNER
  hdisj_ow_lo : ctx.SUB_OWNER + nP_phys ≤ ctx.LOG_OUT ∨ ctx.LOG_OUT + 2 * (R * 2 ^ B) ≤ ctx.SUB_OWNER
  hdisj_ph_lo : ctx.PHYS_OUT + 2 * (R * nP_phys) ≤ ctx.LOG_OUT ∨ ctx.LOG_OUT + 2 * (R * 2 ^ B) ≤ ctx.PHYS_OUT
  hdisj_lo_buck : ctx.LOG_OUT + 2 * (R * 2 ^ B) ≤ BUCKETS ∨ BUCKETS + 3 * (R * 2 ^ B) ≤ ctx.LOG_OUT

/-! ## Section 2: Variable-`nPools` Concrete `SrTallySpec` Instantiator -/




end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Concrete `iEvalRawDeb` Instantiator (`ModSrRawDebImpl`)

1. **Stage 1 (`iMenu` = `srMenuIncCallBody`)**:
   Runs `srPackMenuIncBody` → `iIP` (`srUnifiedContact_incProdRate_quarterMargin` on
   `s ∈ srAllContactMenu Ms`) → `srExtractMenuZBody`, populating `RAW_OUT` with exact
   `rawProductAnswer P (qRead q) (qPool q)` while preserving all memory `< ar.ROW_QUOT`.
2.
3. **Stage 3 (`iRootSched` = `srRootScheduleBody`)**:
   Runs `srRootSlabDecompBody` + `srFamilyDispatchBody` (instantiated with concrete
   `srFamHandlerBody` + `srDepthDispatchBody` + `srBatchBandLoopBody` + `srNonRootLayer_concrete_ends`
   + `srDenseMM_quarterMargin` at depths `4 → 3 → 2 → 1 → 0`, ending in `srDirectDictBody` /
   `srDirectDictSwappedBody`) across all active foreign tuples.
4.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Static Descriptor Slice Helpers & `srConcreteRawDebBody` -/

/-- Stride of the static raw-product / foreign-debit descriptor block stored at
`TALLY_CTX + 102 .. TALLY_CTX + 170` inside `tallyStatic` (disjoint from `TALLY_CTX[0..36]`
and `LAY_CTX = TALLY_CTX[37..101]`):
`45` (`srMenuIncCallBody`) + `13` (`srBuildTupleDescsBody`) +
`9` (`srRootScheduleBody`) + `2` (`srRouteAllTuplesBody`) = `69` words. -/
def srRawDebCtxStride : ℕ := 69






/-! ## 2. Concrete `SrRawDebEvalSpec` Specification -/

/-- Helper: canonical `(rF, aF)` decomposition of `q : Fin (R * nP_phys)`. -/
def srQueryRead {R nP_phys : ℕ} (q : Fin (R * nP_phys)) : Fin R :=
  ⟨q.val / nP_phys, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq q.isLt (Nat.mul_comm R nP_phys))⟩

/-- Helper: canonical pool coordinate `aF` of `q : Fin (R * nP_phys)`. -/
def srQueryPool {R nP_phys : ℕ} (q : Fin (R * nP_phys)) : Fin nP_phys :=
  have hPpos : 0 < nP_phys := Nat.pos_of_ne_zero fun h0 => by
    have := Nat.lt_of_lt_of_eq q.isLt (by rw [h0, mul_zero]); omega
  ⟨q.val % nP_phys, Nat.mod_lt _ hPpos⟩

/-- Per-call concrete execution bundle for `srConcreteRawDeb_ends`, wiring:
- Stage 1: `srMenuIncCallBody` (`srMenuIncCall_ends_pres` + `SolvesN incProdTask P_IP iIP T_IP need_IP`)
- Stage 2: `srBuildTupleDescsBody` (`srBuildTupleDescs_ends`)
- Stage 3: `srRootScheduleBody` (`srRootSchedule_ends` with 6-family / depth `4 → 0` dispatch)
- Stage 4: `srRouteAllTuplesBody` (`srRouteAllTuples_ends` with `srChildFilterRouteBody` +
  `srAllTupleDebits_eq_sum_foreignTupleSum`). -/
structure SrConcreteRawDebRun (lim : Limits) (P_IP R_prog : Program)
    (dp depthSlack iMenu iPack iIP iExtract iDivMod iCopy iPackX iPackYQ : ℕ)
    (iBuildDescs iWriteDesc iRootSched iRootDecomp iFamDispatch iRouteAll iChildPipe : ℕ)
    {T_IP : List ℕ → ℕ} {need_IP : List ℕ → Need}
    {n B R nS nP_phys nB numI w nBin nRow nMid qPh TALLY_CTX : ℕ}
    {X K U V Inv Lbl : Type*}
    [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder X]
    [AddCommGroup K] [Fintype K] [DecidableEq K] [LinearOrder K]
    [DecidableEq U] [LinearOrder U] [DecidableEq V] [LinearOrder V]
    [DecidableEq Inv] [DecidableEq Lbl] [Fintype Lbl]
    (ctx : SrTallyCtx n B R nS nP_phys nB nBin nMid qPh lim.space)
    (inst : SrListInst nB numI n w) (readBlock : Fin R → Fin nB)
    (rightW : Fin R → Fin n → ZMod (qPh + 1) → ℤ)
    (A : TransporterAction X K U V)
    (tallyStatic tallyOut : ℕ → Prop) (μ₀ μ : ℕ → ℤ)
    (physPool : Fin n → Fin nP_phys)
    (hcap : ∀ s : Fin nP_phys, (Finset.univ.filter fun j : Fin n => physPool j = s).card ≤ nS)
    (pointBin : Fin nB × Fin nP_phys → Fin nBin) (pointRow : Fin nB × Fin nP_phys → Fin nRow)
    (pointPhase : Fin nB × Fin nP_phys → ZMod (qPh + 1)) (leftMid : Fin nB → Fin n → Fin nMid)
    (hsound : SrLayoutSound inst physPool pointBin pointRow leftMid) where
  hIP : SolvesN incProdTask P_IP iIP T_IP need_IP
  s : List IncFactor × ℕ
  t : ℕ
  Φ_block : List ℤ
  Bd : ℕ
  donors : List (Fin nB × Fin n)
  hnd : donors.Nodup
  hen : ∀ bj : Fin nB × Fin n, bj ∈ donors ↔
    (srBuildThreeKeyProducer inst physPool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW).enabled bj.1 bj.2
  ar : SrMenuPackArena nB n nP_phys nBin nRow nMid R qPh (R * nP_phys) donors.length
    (incMixDims s.1 s.2) t lim.space
  hRAW_eq : ar.RAW_OUT = ctx.RAW_OUT
  hMenuP : (P_IP ++ R_prog)[iMenu]? = some (srMenuIncCallBody iPack iIP iExtract)
  hPackP : (P_IP ++ R_prog)[iPack]? = some (srPackMenuIncBody iDivMod iCopy iPackX iPackYQ)
  hExtractP : (P_IP ++ R_prog)[iExtract]? = some srExtractMenuZBody
  hDivModP : (P_IP ++ R_prog)[iDivMod]? = some srDivModTabBody
  hCopyP : (P_IP ++ R_prog)[iCopy]? = some srCopyArrBody
  hPackXP : (P_IP ++ R_prog)[iPackX]? = some srPackMenuXBody
  hPackYQP : (P_IP ++ R_prog)[iPackYQ]? = some srPackMenuYQBody
  hBuildP : (P_IP ++ R_prog)[iBuildDescs]? = some (srBuildTupleDescsBody iWriteDesc)
  hWriteP : (P_IP ++ R_prog)[iWriteDesc]? = some srWriteNonRootDescBody
  hRootP : (P_IP ++ R_prog)[iRootSched]? = some (srRootScheduleBody iRootDecomp iFamDispatch)
  hRouteP : (P_IP ++ R_prog)[iRouteAll]? = some (srRouteAllTuplesBody iChildPipe)
  -- Frame bounds: static/input tables below `ar.ROW_QUOT`, scratch/outputs in `tallyOut`
  hdp : dp + depthSlack ≤ lim.depth
  hslack_ge : 3 ≤ depthSlack
  hsw : (lim.space : ℤ) ≤ lim.word
  hw67 : (srNonRootDescStride : ℤ) ≤ lim.word
  hctx_sp : TALLY_CTX + 102 + srRawDebCtxStride ≤ lim.space
  hctx_lt_rq : TALLY_CTX + 102 + srRawDebCtxStride ≤ ar.ROW_QUOT
  hstatic_lt_rq : ∀ a, tallyStatic a → a < ar.ROW_QUOT
  hnot_out_lt_rq : ∀ a, ¬ tallyOut a → a < ar.ROW_QUOT
  hctx_static : ∀ j < srRawDebCtxStride, tallyStatic (TALLY_CTX + 102 + j)
  hPOOL_lt_rq : ctx.ar.POOL + n ≤ ar.ROW_QUOT
  hSLOT_lt_rq : ctx.ar.SLOT + n ≤ ar.ROW_QUOT
  hPB_lt_rq : ctx.ar.POINT_BIN + nB * nP_phys ≤ ar.ROW_QUOT
  hPR_lt_rq : ctx.ar.POINT_ROW + nB * nP_phys ≤ ar.ROW_QUOT
  hPP_lt_rq : ctx.ar.POINT_PHASE + nB * nP_phys ≤ ar.ROW_QUOT
  hLM_lt_rq : ctx.ar.LEFT_MID + nB * n ≤ ar.ROW_QUOT
  hDEC_lt_rq : ctx.ar.DECODE + nBin * nMid ≤ ar.ROW_QUOT
  hQR_lt_rq : ctx.ar.Q_READ + R * nP_phys ≤ ar.ROW_QUOT
  hQP_lt_rq : ctx.ar.Q_POOL + R * nP_phys ≤ ar.ROW_QUOT
  hOW_lt_rq : ctx.SUB_OWNER + nP_phys ≤ ar.ROW_QUOT
  -- Stage 1 (`srMenuIncCallBody`) preconditions
  hd_pos : 0 < (incMixDims s.1 s.2).BC ^ t ∧ 0 < (incMixDims s.1 s.2).AB ^ t ∧
    0 < (incMixDims s.1 s.2).AC ^ t ∧ 0 < (incMixDims s.1 s.2).ACU ^ t ∧
    0 < (incMixDims s.1 s.2).ABU ^ t ∧ 0 < (incMixDims s.1 s.2).CU ^ t
  hnQ : R * nP_phys ≤ (incMixDims s.1 s.2).BC ^ t
  hnBin : nBin ≤ (incMixDims s.1 s.2).ACU ^ t
  hnMid : nMid ≤ (incMixDims s.1 s.2).AB ^ t * (incMixDims s.1 s.2).ABU ^ t
  hnRow : nRow ≤ (incMixDims s.1 s.2).AC ^ t * (incMixDims s.1 s.2).CU ^ t
  hsplit : IncPhiSplit (incMixUs s.1 s.2) (incMixDims s.1 s.2) Φ_block
  hlenΦ : Φ_block.length = (incMixDims s.1 s.2).ACU * (incMixDims s.1 s.2).ABU * (incMixDims s.1 s.2).CU
  hbinΦ : ∀ v ∈ Φ_block, v = 0 ∨ v = 1
  hΦ_route :
    let P := srBuildThreeKeyProducer inst physPool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW
    let x := srMenuIncInst s t Φ_block P rightW srQueryRead srQueryPool Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
    let nABU := (incMixDims s.1 s.2).ABU ^ t; let nCU := (incMixDims s.1 s.2).CU ^ t
    ∀ (bin : Fin nBin) (row : Fin nRow) (mid : Fin nMid),
      (P.route bin mid = some row → incPhi x bin.val (mid.val % nABU) (row.val % nCU) = 1) ∧
      (incPhi x bin.val (mid.val % nABU) (row.val % nCU) ≠ 0 →
        ∀ b j, P.enabled b j → P.pointBin (b, P.pool j) = bin → P.leftMiddle b j = mid →
          (P.pointFullRow (b, P.pool j)).val / nCU = row.val / nCU → P.pointFullRow (b, P.pool j) = row)
  hPOOL_ar : ∀ j : Fin n, μ (ar.POOL + j.val) = ((physPool j).val : ℤ)
  hPB_ar : ∀ (b : Fin nB) (a : Fin nP_phys), μ (ar.POINT_BIN + b.val * nP_phys + a.val) = ((pointBin (b, a)).val : ℤ)
  hPR_ar : ∀ (b : Fin nB) (a : Fin nP_phys), μ (ar.POINT_ROW + b.val * nP_phys + a.val) = ((pointRow (b, a)).val : ℤ)
  hPP_ar : ∀ (b : Fin nB) (a : Fin nP_phys), μ (ar.POINT_PHASE + b.val * nP_phys + a.val) = ((pointPhase (b, a)).val : ℤ)
  hLM_ar : ∀ (b : Fin nB) (j : Fin n), μ (ar.LEFT_MID + b.val * n + j.val) = ((leftMid b j).val : ℤ)
  hDEC_ar : ∀ (bin : Fin nBin) (mid : Fin nMid),
    let P := srBuildThreeKeyProducer inst physPool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW
    μ (ar.DECODE + bin.val * nMid + mid.val) = match P.decode bin mid with | some j => (j.val : ℤ) | none => -1
  hRB_ar : ∀ r : Fin R, μ (ar.READ_BLK + r.val) = ((readBlock r).val : ℤ)
  hRW_ar : ∀ (r : Fin R) (j : Fin n) (ph : ZMod (qPh + 1)),
    μ (ar.RIGHT_W + (r.val * n + j.val) * (qPh + 1) + ph.val) = rightW r j ph
  hDON_ar : ∀ k (hk : k < donors.length),
    let P := srBuildThreeKeyProducer inst physPool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW
    let bj := donors[k]'hk
    μ (ar.DONORS + 4 * k) = (bj.1.val : ℤ) ∧ μ (ar.DONORS + 4 * k + 1) = (bj.2.val : ℤ) ∧
    μ (ar.DONORS + 4 * k + 2) = (P.donorVal bj.1 bj.2).1 ∧ μ (ar.DONORS + 4 * k + 3) = (P.donorVal bj.1 bj.2).2
  hQR_ar : ∀ q : Fin (R * nP_phys), μ (ar.Q_READ + q.val) = ((srQueryRead q).val : ℤ)
  hQP_ar : ∀ q : Fin (R * nP_phys), μ (ar.Q_POOL + q.val) = ((srQueryPool q).val : ℤ)
  hPHI_ar : Seg μ ar.PHI_IN Φ_block
  hCU_w : ((incMixDims s.1 s.2).CU ^ t : ℤ) ≤ lim.word
  hABU_w : ((incMixDims s.1 s.2).ABU ^ t : ℤ) ≤ lim.word
  hbdX : ∀ ac (bin : Fin nBin) (mid : Fin nMid),
    let P := srBuildThreeKeyProducer inst physPool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW
    |(srMenuLeftEntry P ((incMixDims s.1 s.2).CU ^ t) ac bin mid).1| ≤ Bd ∧
    |(srMenuLeftEntry P ((incMixDims s.1 s.2).CU ^ t) ac bin mid).2| ≤ Bd
  hbdY : ∀ (r : Fin R) (j : Fin n) (ph : ZMod (qPh + 1)), |rightW r j ph| ≤ Bd
  hwb : ∀ k ≤ donors.length, ∀ ac < (incMixDims s.1 s.2).AC ^ t,
    ∀ acu < (incMixDims s.1 s.2).ACU ^ t, ∀ ab < (incMixDims s.1 s.2).AB ^ t,
    ∀ abu < (incMixDims s.1 s.2).ABU ^ t,
    let P := srBuildThreeKeyProducer inst physPool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW
    |(srMenuDonorPref P ((incMixDims s.1 s.2).CU ^ t) ((incMixDims s.1 s.2).ABU ^ t) donors k ac acu ab abu).1| ≤ lim.word ∧
    |(srMenuDonorPref P ((incMixDims s.1 s.2).CU ^ t) ((incMixDims s.1 s.2).ABU ^ t) donors k ac acu ab abu).2| ≤ lim.word
  hwb_don : ∀ k (hk : k < donors.length),
    let P := srBuildThreeKeyProducer inst physPool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW
    |(P.donorVal (donors[k]'hk).1 (donors[k]'hk).2).1| ≤ lim.word ∧
    |(P.donorVal (donors[k]'hk).1 (donors[k]'hk).2).2| ≤ lim.word
  hneed : (need_IP (incProdTask.pars
    (srMenuIncInst s t Φ_block
      (srBuildThreeKeyProducer inst physPool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW)
      rightW srQueryRead srQueryPool Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT))).Ok
    lim ar.ipFr (dp + 2)
  tMenu : ℕ
  htMenu_ge :
    let d := incMixDims s.1 s.2
    let P := srBuildThreeKeyProducer inst physPool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW
    let x := srMenuIncInst s t Φ_block P rightW srQueryRead srQueryPool Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
    srMenuIncCallSteps d t nRow nMid donors.length (R * nP_phys) (T_IP (incProdTask.pars x)) ≤ tMenu
  -- Stage 2 (`srBuildTupleDescsBody`) parameters & memory
  (nTuples nTail nNdesc : ℕ)
  (SRC_EXCH SRC_DEPTH SRC_INNER SRC_TAIL_DESC SRC_NDESC : ℕ)
  (TUP_EXCH FDESC_OUT TUP_DESC TAIL_DESC NDESC_OUT : ℕ)
  (exch depthOf innerOf : Fin nTuples → ℕ)
  tailWord : Fin (12 * nTail) → ℤ
  ndescOf : Fin nNdesc → Fin srNonRootDescStride → ℤ
  hsp_desc_in :
    SRC_EXCH + nTuples ≤ ar.ROW_QUOT ∧ SRC_DEPTH + nTuples ≤ ar.ROW_QUOT ∧
    SRC_INNER + nTuples ≤ ar.ROW_QUOT ∧ SRC_TAIL_DESC + 12 * nTail ≤ ar.ROW_QUOT ∧
    SRC_NDESC + srNonRootDescStride * nNdesc ≤ ar.ROW_QUOT
  hsp_desc_out :
    TUP_EXCH + nTuples ≤ lim.space ∧ FDESC_OUT + 2 * nTuples ≤ lim.space ∧
    TUP_DESC + nTuples ≤ lim.space ∧ TAIL_DESC + 12 * nTail ≤ lim.space ∧
    NDESC_OUT + srNonRootDescStride * nNdesc ≤ lim.space
  hdesc_out_ge_raw :
    ctx.RAW_OUT + 2 * (R * nP_phys) ≤ TUP_EXCH ∧ ctx.RAW_OUT + 2 * (R * nP_phys) ≤ FDESC_OUT ∧
    ctx.RAW_OUT + 2 * (R * nP_phys) ≤ TUP_DESC ∧ ctx.RAW_OUT + 2 * (R * nP_phys) ≤ TAIL_DESC ∧
    ctx.RAW_OUT + 2 * (R * nP_phys) ≤ NDESC_OUT
  hdesc_disj : SrBuildTupleDescsDisj nTuples nTail nNdesc SRC_EXCH SRC_DEPTH SRC_INNER
    SRC_TAIL_DESC SRC_NDESC TUP_EXCH FDESC_OUT TUP_DESC TAIL_DESC NDESC_OUT
  hSrcExch : ∀ t : Fin nTuples, μ (SRC_EXCH + t.val) = (exch t : ℤ)
  hSrcDepth : ∀ t : Fin nTuples, μ (SRC_DEPTH + t.val) = (depthOf t : ℤ)
  hSrcInner : ∀ t : Fin nTuples, μ (SRC_INNER + t.val) = (innerOf t : ℤ)
  hSrcTail : ∀ k : Fin (12 * nTail), μ (SRC_TAIL_DESC + k.val) = tailWord k
  hSrcNdesc : ∀ (k : Fin nNdesc) (j : Fin srNonRootDescStride),
    μ (SRC_NDESC + srNonRootDescStride * k.val + j.val) = ndescOf k j
  -- Stage 3 (`srRootScheduleBody`) parameters & contracts
  (THRESH FAM_OF FAM_CNT TAIL_CNT decompSteps famSteps tailTotal : ℕ)
  famOf : Fin nTuples → Fin 7
  tupSols : Fin nTuples → ℕ
  QLoop : ℕ → (ℕ → ℤ) → Prop
  hfam_sp : FAM_OF + nTuples ≤ lim.space
  htot_w : ((tailTotal + ∑ t ∈ Finset.univ.filter (fun t : Fin nTuples => (famOf t).val < 6),
    tupSols t : ℕ) : ℤ) ≤ lim.word
  hDecomp : ∀ μ2,
    (∀ a, a < ar.ROW_QUOT → μ2 a = μ a) →
    (∀ q : Fin (R * nP_phys),
      let P := srBuildThreeKeyProducer inst physPool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW
      μ2 (ctx.RAW_OUT + 2 * q.val) = (rawProductAnswer P (srQueryRead q) (srQueryPool q)).1 ∧
      μ2 (ctx.RAW_OUT + 2 * q.val + 1) = (rawProductAnswer P (srQueryRead q) (srQueryPool q)).2) →
    (∀ t : Fin nTuples,
      μ2 (TUP_EXCH + t.val) = (exch t : ℤ) ∧
      μ2 (FDESC_OUT + 2 * t.val) = (depthOf t : ℤ) ∧
      μ2 (FDESC_OUT + 2 * t.val + 1) = (innerOf t : ℤ) ∧
      μ2 (TUP_DESC + t.val) = ((FDESC_OUT + 2 * t.val : ℕ) : ℤ)) →
    (∀ k : Fin (12 * nTail), μ2 (TAIL_DESC + k.val) = tailWord k) →
    (∀ (k : Fin nNdesc) (j : Fin srNonRootDescStride),
      μ2 (NDESC_OUT + srNonRootDescStride * k.val + j.val) = ndescOf k j) →
    Meets lim (P_IP ++ R_prog) iRootDecomp (dp + 2)
      [(nTuples : ℤ), THRESH, TUP_EXCH, FAM_OF, FAM_CNT, nTail, TAIL_DESC, TAIL_CNT] μ2 decompSteps
      fun res μ3 =>
        res = (tailTotal : ℤ) ∧ QLoop 0 μ3 ∧
        (∀ t : Fin nTuples, μ3 (FAM_OF + t.val) = ((famOf t).val : ℤ)) ∧
        (∀ t : Fin nTuples, μ3 (TUP_DESC + t.val) = ((FDESC_OUT + 2 * t.val : ℕ) : ℤ))
  hFamCall : ∀ t : Fin nTuples, (famOf t).val < 6 → ∀ μt, QLoop t.val μt →
    Meets lim (P_IP ++ R_prog) iFamDispatch (dp + 2)
      [((famOf t).val : ℤ), ((FDESC_OUT + 2 * t.val : ℕ) : ℤ)] μt famSteps
      fun res μt' =>
        res = (tupSols t : ℤ) ∧ QLoop (t.val + 1) μt' ∧
        (∀ u : Fin nTuples, μt' (FAM_OF + u.val) = ((famOf u).val : ℤ)) ∧
        (∀ u : Fin nTuples, μt' (TUP_DESC + u.val) = ((FDESC_OUT + 2 * u.val : ℕ) : ℤ))
  hSkip : ∀ t : Fin nTuples, ¬ ((famOf t).val < 6) → ∀ μt, QLoop t.val μt → QLoop (t.val + 1) μt
  -- Stage 4 (`srRouteAllTuplesBody` + `srChildFilterRouteBody`) parameters & debit correspondence
  (PDESC_TAB pipeSteps : ℕ)
  nAcc : Fin nTuples → ℕ
  QRoute : ℕ → ℕ → (ℕ → ℤ) → Prop
  hpdesc_sp : PDESC_TAB + srChildPipeDescStride * nTuples ≤ lim.space
  hQLoop_to_QRoute : ∀ μ3, QLoop nTuples μ3 → QRoute 0 0 μ3 ∧ ∀ a, a < ar.ROW_QUOT → μ3 a = μ a
  hPipe : ∀ (t : Fin nTuples) (debCur : ℕ) (μt : ℕ → ℤ),
    QRoute t.val debCur μt →
    Meets lim (P_IP ++ R_prog) iChildPipe (dp + 2)
      [((PDESC_TAB + srChildPipeDescStride * t.val : ℕ) : ℤ), (debCur : ℤ)] μt pipeSteps
      fun res μt' =>
        res = ((debCur + nAcc t : ℕ) : ℤ) ∧ QRoute (t.val + 1) (debCur + nAcc t) μt'
  -- Post-routing exactness & frame preservation
  toPhys : Fin nB × Fin nP_phys → PhysPoint Inv Lbl U V
  dIdx : Fin (∑ t : Fin nTuples, nAcc t) → Fin (R * nP_phys)
  dCnt : Fin (∑ t : Fin nTuples, nAcc t) → ℤ
  dSum : Fin (∑ t : Fin nTuples, nAcc t) → ℤ
  tupleOf : Fin (∑ t : Fin nTuples, nAcc t) → TransporterTuple Lbl X K
  hdeb_cap : (∑ t : Fin nTuples, nAcc t) ≤ ctx.nDebitsCap
  hto_inj : Function.Injective toPhys
  hrun_key : ∀ p₁ p₂,
    let P := srBuildThreeKeyProducer inst physPool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW
    sameRun P p₁ p₂ ↔ sameKey A (toPhys p₁) (toPhys p₂)
  htup_sum : ∀ (τ : TransporterTuple Lbl X K) (q : Fin (R * nP_phys)),
    let P := srBuildThreeKeyProducer inst physPool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW
    (∑ s ∈ Finset.univ.filter (fun s : Fin (∑ t : Fin nTuples, nAcc t) => tupleOf s = τ ∧ dIdx s = q),
      (dCnt s, dSum s)) =
    foreignTupleSum P A toPhys τ (srQueryRead q) (srQueryPool q)
  hword_b : ∀ (t : ℕ) (q : Fin (R * nP_phys)), t ≤ ∑ u : Fin nTuples, nAcc u →
    let P := srBuildThreeKeyProducer inst physPool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW
    let cur := rawProductAnswer P (srQueryRead q) (srQueryPool q) -
      ∑ s ∈ Finset.univ.filter (fun s : Fin (∑ u : Fin nTuples, nAcc u) => s.val < t ∧ dIdx s = q), (dCnt s, dSum s)
    |cur.1| ≤ lim.word ∧ |cur.2| ≤ lim.word
  hQRoute_post : ∀ μ4, QRoute nTuples (∑ t : Fin nTuples, nAcc t) μ4 →
    let P := srBuildThreeKeyProducer inst physPool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW
    (∀ q : Fin (R * nP_phys),
      μ4 (ctx.RAW_OUT + 2 * q.val) = (rawProductAnswer P (srQueryRead q) (srQueryPool q)).1 ∧
      μ4 (ctx.RAW_OUT + 2 * q.val + 1) = (rawProductAnswer P (srQueryRead q) (srQueryPool q)).2) ∧
    (∀ t : Fin (∑ u : Fin nTuples, nAcc u),
      μ4 (ctx.DEBIT_IN + 3 * t.val) = ((dIdx t).val : ℤ) ∧
      μ4 (ctx.DEBIT_IN + 3 * t.val + 1) = dCnt t ∧
      μ4 (ctx.DEBIT_IN + 3 * t.val + 2) = dSum t) ∧
    (∀ a, a < ar.ROW_QUOT → μ4 a = μ a)
  -- Static descriptor block at `TALLY_CTX + 102 .. TALLY_CTX + 170`
  hctx_mem :
    let d := incMixDims s.1 s.2
    ((List.range 45).map fun j => μ₀ (TALLY_CTX + 102 + j)) =
      [(nRow : ℤ), nMid, nP_phys, n, (qPh + 1 : ℕ), donors.length, (R * nP_phys : ℕ),
       d.BC ^ t, d.AB ^ t, d.AC ^ t, d.ACU ^ t, d.ABU ^ t, d.CU ^ t,
       d.ACU * d.ABU * d.CU,
       ar.POOL, ar.POINT_BIN, ar.POINT_ROW, ar.POINT_PHASE, ar.LEFT_MID, ar.DECODE,
       ar.READ_BLK, ar.RIGHT_W, ar.DONORS, ar.Q_READ, ar.Q_POOL, ar.PHI_IN,
       ar.ROW_QUOT, ar.ROW_REM, ar.MID_QUOT, ar.MID_REM, ar.PHI_OUT, ar.X_OUT,
       ar.Y_OUT, ar.Q_POS,
       d.BC, d.AB, d.AC, d.ACU, d.ABU, d.CU, t, Bd, ar.Z_OUT, ar.ipFr, ar.RAW_OUT] ∧
    ((List.range 13).map fun j => μ₀ (TALLY_CTX + 102 + 45 + j)) =
      [(nTuples : ℤ), nTail, nNdesc, SRC_EXCH, SRC_DEPTH, SRC_INNER, SRC_TAIL_DESC,
       SRC_NDESC, TUP_EXCH, FDESC_OUT, TUP_DESC, TAIL_DESC, NDESC_OUT] ∧
    ((List.range 9).map fun j => μ₀ (TALLY_CTX + 102 + 58 + j)) =
      [(nTuples : ℤ), THRESH, TUP_EXCH, FAM_OF, FAM_CNT, nTail, TAIL_DESC, TAIL_CNT, TUP_DESC] ∧
    ((List.range 2).map fun j => μ₀ (TALLY_CTX + 102 + 67 + j)) =
      [(nTuples : ℤ), PDESC_TAB]



/-! ## 3. Unified Quarter-Margin Sparse + Dense `P_IP` Bridge -/



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Prime-17 Realized Derandomization Witness & Cyclic Layout Bridge (`ModSrPrime17DerandSub`)

1. **Realized Prime-17 Derandomization Witness (`SrPrime17DerandWitness`, `srPrime17_derand_exists`,
   `srPrime17_derand_exists_of_six_class`)**:
   Simultaneously produces concrete realized coordinates `ωStar`, shift projections `(PF, PFO, PO)`,
   full-row-rank linear projection `P_lin` (`0` nonzero annihilators), and prefix-balancing
   `(σ, lookup)` satisfying:
   - All 6 realized class moment bounds (`SN, DN, SK, DK, DS, DD`) against `C_test * expectBound c`,
   - Orbit-count bounds `|orbits_X| ≤ 2 * 2^(17 * mF) / |X|` and `|orbits_K| ≤ 2 * 2^(17 * mO) / |K|`
     plus faithfulness of `PF` and `PO`,
   - Surjectivity (`Function.Surjective P_lin`) and bounded-orbit degree `≤ 2 ^ (n' + b')`,
   - Balanced prefix lookup (`< hOrd` neighbors per `(key, prefix)`, suffix recovery).
2. **Bridge to `SrCyclicThreeKey` / `srCyclicMenuCallBody` (`srPrime17ToPhys`, `srPrime17PointBin`,
   `srPrime17PointRow`, `srPrime17LookupRoute`, `srPrime17_cyclicLayout_sound`)**:
   Proves `Function.Injective srPrime17ToPhys`, `sameRun ↔ sameKey` (linking directly to
   `srPrime17_exact_partition` and `srCyclicRawAnswer_eq_own_add_foreign`), exact bin/row/middle
   cardinalities bounded by `srOrbit_card_le_two_div`, and `LOOKUP_TAB` functional-suffix routing
   validity for `srCyclicMenuCallBody`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## 1. `Fintype SrTupleClass`, Site-Space Cardinality & Greedy Existence -/

/-- Equivalence between the 6 tuple classes `(SN, DN, SK, DK, DS, DD)` and `Fin 6`. -/
def srTupleClassEquivFin6 : SrTupleClass ≃ Fin 6 where
  toFun
    | .SN => ⟨0, by omega⟩
    | .DN => ⟨1, by omega⟩
    | .SK => ⟨2, by omega⟩
    | .DK => ⟨3, by omega⟩
    | .DS => ⟨4, by omega⟩
    | .DD => ⟨5, by omega⟩
  invFun
    | ⟨0, _⟩ => .SN
    | ⟨1, _⟩ => .DN
    | ⟨2, _⟩ => .SK
    | ⟨3, _⟩ => .DK
    | ⟨4, _⟩ => .DS
    | ⟨5, _⟩ => .DD
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeSrTupleClass : Fintype SrTupleClass :=
  Fintype.ofEquiv (Fin 6) srTupleClassEquivFin6.symm


/-- Exact cardinality of the `m`-site prime-17 word space: `|SrSites17 m| = 2 ^ (17 * m)`. -/
lemma srSites17_card (m : ℕ) : Fintype.card (SrSites17 m) = 2 ^ (17 * m) := by
  unfold SrSites17 SrWord17
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, ZMod.card 17, Fintype.card_fin, ← pow_mul]

/-- Realized class moment sum for tuple class `c : SrTupleClass` at coordinate assignment `ω`. -/
noncomputable def srClassMomentSum {K D mF mO : ℕ} {ι_τ : Type*}
    (maskFS maskFT : Fin mF → ℕ) (maskOS maskOT : Fin mO → ℕ)
    (pop : SrTupleClass → Finset ι_τ) (u_c : SrTupleClass → ℚ)
    (gF : (Fin K → Fin D) → ι_τ → Fin mF → SrAff17)
    (gO : (Fin K → Fin D) → ι_τ → Fin mO → SrAff17)
    (c : SrTupleClass) (ω : Fin K → Fin D) : ℝ :=
  ∑ τ ∈ pop c,
    ((2 : ℝ) ^ (-(u_c c : ℝ))) ^
      (srPrime17Exch maskFS maskFT maskOS maskOT (gF ω τ) (gO ω τ))


/-- Canonical fixed-orbit finset `orbits_X ⊆ SrSites17 mF` of `srPrime17Action PF PFO PO`. -/
noncomputable def srPrime17OrbitsX {X Kgrp : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [LinearOrder X] [AddCommGroup Kgrp] [Fintype Kgrp] [DecidableEq Kgrp] [LinearOrder Kgrp]
    {mF mO : ℕ}
    (PF : X →+ (Fin mF → ZMod 17)) (PFO : X →+ (Fin mO → ZMod 17))
    (PO : Kgrp →+ (Fin mO → ZMod 17)) : Finset (SrSites17 mF) :=
  let _ := srSites17LinearOrder mF
  let _ := srSites17LinearOrder mO
  let A := srPrime17Action PF PFO PO
  Finset.univ.image fun u : SrSites17 mF => canonA A u

/-- Canonical pure-`K` orbit finset `orbits_K ⊆ SrSites17 mO` of `srPrime17Action PF PFO PO`. -/
noncomputable def srPrime17OrbitsK {X Kgrp : Type*} [AddCommGroup X]
    [AddCommGroup Kgrp] [Fintype Kgrp] [DecidableEq Kgrp] [LinearOrder Kgrp] {mF mO : ℕ}
    (PF : X →+ (Fin mF → ZMod 17)) (PFO : X →+ (Fin mO → ZMod 17))
    (PO : Kgrp →+ (Fin mO → ZMod 17)) : Finset (SrSites17 mO) :=
  let _ := srSites17LinearOrder mO
  let A := srPrime17Action PF PFO PO
  let orbK (v : SrSites17 mO) : Finset (SrSites17 mO) := Finset.univ.image fun k : Kgrp => A.O 0 k v
  let orbKNe (v : SrSites17 mO) : (orbK v).Nonempty :=
    ⟨v, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, A.O_zero v⟩⟩
  Finset.univ.image fun v : SrSites17 mO => (orbK v).min' (orbKNe v)

/-- Fixed-point fraction `b_X` for `X` acting on `SrSites17 mF` via `PF`. -/
noncomputable def srPrime17FixFracX {X Kgrp : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [AddCommGroup Kgrp] {mF mO : ℕ}
    (PF : X →+ (Fin mF → ZMod 17)) (PFO : X →+ (Fin mO → ZMod 17))
    (PO : Kgrp →+ (Fin mO → ZMod 17)) : ℝ :=
  (∑ x ∈ (Finset.univ : Finset X).erase 0,
    ((Finset.univ.filter fun w : SrSites17 mF =>
      (srPrime17Action PF PFO PO).F x w = w).card : ℝ)) /
    ((2 ^ (17 * mF) : ℕ) : ℝ)

/-- Fixed-point fraction `b_K` for `Kgrp` acting on `SrSites17 mO` via `PO`. -/
noncomputable def srPrime17FixFracK {X Kgrp : Type*} [AddCommGroup X]
    [AddCommGroup Kgrp] [Fintype Kgrp] [DecidableEq Kgrp] {mF mO : ℕ}
    (PF : X →+ (Fin mF → ZMod 17)) (PFO : X →+ (Fin mO → ZMod 17))
    (PO : Kgrp →+ (Fin mO → ZMod 17)) : ℝ :=
  (∑ k ∈ (Finset.univ : Finset Kgrp).erase 0,
    ((Finset.univ.filter fun w : SrSites17 mO =>
      (srPrime17Action PF PFO PO).O 0 k w = w).card : ℝ)) /
    ((2 ^ (17 * mO) : ℕ) : ℝ)






/-! ## 2. Deliverable 1: Pure-Math Realized Prime-17 Derandomization Witness -/

/-- **Pure-Math Realized Prime-17 Derandomization Witness (`SrPrime17DerandWitness`)**:
bundles a concrete realized coordinate assignment `ωStar`, shift projections `(PF, PFO, PO)`,
full-row-rank linear projection `P_lin`, and prefix-balancing `(σ, lookup)` simultaneously
satisfying:
1. All 6 realized class moment bounds (`SN, DN, SK, DK, DS, DD`),
2. Exact orbit-count upper bounds `|orbits_X| ≤ 2 * 2^(17 * mF) / |X|` and
   `|orbits_K| ≤ 2 * 2^(17 * mO) / |K|` plus faithfulness of `PF` and `PO`,
3. Full row rank (`Function.Surjective P_lin`, `0` nonzero annihilators) and bounded-orbit degree
   `≤ 2 ^ (n' + b')`,
4. Balanced prefix lookup (`< hOrd` neighbors per `(key, prefix)` and exact suffix recovery). -/
structure SrPrime17DerandWitness
    {K D mF mO y f_X a' x_f' n' b' A B hOrd : ℕ}
    {X Kgrp ι_τ ι_key : Type*}
    [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder X]
    [AddCommGroup Kgrp] [Fintype Kgrp] [DecidableEq Kgrp] [LinearOrder Kgrp]
    [Fintype ι_key]
    (maskFS maskFT : Fin mF → ℕ) (maskOS maskOT : Fin mO → ℕ)
    (pop : SrTupleClass → Finset ι_τ) (u_c : SrTupleClass → ℚ)
    (gF : (Fin K → Fin D) → ι_τ → Fin mF → SrAff17)
    (gO : (Fin K → Fin D) → ι_τ → Fin mO → SrAff17)
    (PF_cand : (Fin K → Fin D) → X →+ (Fin mF → ZMod 17))
    (PFO_cand : (Fin K → Fin D) → X →+ (Fin mO → ZMod 17))
    (PO_cand : (Fin K → Fin D) → Kgrp →+ (Fin mO → ZMod 17))
    (expectBound : SrTupleClass → ℝ) (C_test : ℝ)
    (S : ι_key → Finset (Fin (A * B))) where
  ωStar : Fin K → Fin D
  P_lin : (Fin (y + f_X) → ZMod 2) →ₗ[ZMod 2] (Fin (a' + x_f') → ZMod 2)
  σ : Equiv.Perm (Fin (A * B))
  lookup : ι_key → Fin A → ℕ → ℕ
  /-- 1. All 6 realized class moment bounds (`SN, DN, SK, DK, DS, DD`). -/
  hMoments : ∀ c : SrTupleClass,
    srClassMomentSum maskFS maskFT maskOS maskOT pop u_c gF gO c ωStar ≤
      C_test * expectBound c
  /-- 2a. Orbit-count bound & faithfulness for `X` acting on `SrSites17 mF`. -/
  hOrbitsX :
    ((srPrime17OrbitsX (PF_cand ωStar) (PFO_cand ωStar) (PO_cand ωStar)).card : ℝ) ≤
      2 * ((2 ^ (17 * mF) : ℕ) : ℝ) / (Fintype.card X : ℝ) ∧
    ∀ x : X, x ≠ 0 → ∃ w : SrSites17 mF,
      (srPrime17Action (PF_cand ωStar) (PFO_cand ωStar) (PO_cand ωStar)).F x w ≠ w
  /-- 2b. Orbit-count bound & faithfulness for `Kgrp` acting on `SrSites17 mO`. -/
  hOrbitsK :
    ((srPrime17OrbitsK (PF_cand ωStar) (PFO_cand ωStar) (PO_cand ωStar)).card : ℝ) ≤
      2 * ((2 ^ (17 * mO) : ℕ) : ℝ) / (Fintype.card Kgrp : ℝ) ∧
    ∀ k : Kgrp, k ≠ 0 → ∃ w : SrSites17 mO,
      (srPrime17Action (PF_cand ωStar) (PFO_cand ωStar) (PO_cand ωStar)).O 0 k w ≠ w
  /-- 3. Full row rank (`0` nonzero annihilators, surjective). -/
  hFullRank : Function.Surjective P_lin
  /-- 3b. Bounded-orbit degree `≤ 2 ^ (n' + b')` via `srOrbit_degree_bound`. -/
  hOrbitDeg : ∀ {α : Type*} (W : Finset α) (r : α → ℕ) (S_pkt : ℕ)
    (place : Fin (2 ^ b') → Fin (2 ^ n') → α) (neighbors : Finset ℕ),
    (∀ p ∈ neighbors, ∃ x ∈ W, a1Packet W r S_pkt x = p ∧
      ∃ tg : Fin (2 ^ b'), ∃ bt : Fin (2 ^ n'), r x = r (place tg bt)) →
    neighbors.card ≤ 2 ^ (n' + b')
  /-- 4. Balanced prefix lookup (`< hOrd` neighbors per `(key, prefix)`, exact suffix recovery). -/
  hLookupBound : ∀ key a u, lookup key a u ≤ B
  hPrefixBal : ∀ key a,
    ((S key).filter fun x => A1IncPrefix.preIx (σ x) = a).card < hOrd
  hLookupRec : ∀ key, ∀ x ∈ S key, ∃ u < hOrd,
    lookup key (A1IncPrefix.preIx (σ x)) u = (A1IncPrefix.suffix (σ x)).val + 1



/-! ## 3. Deliverable 3: Bridge to `SrCyclicThreeKey` / `srCyclicMenuCallBody` -/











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
# Shared-Rows Cyclic-Monomial Light-RAM Left-Array `X` Packer (`ModSrCyclicThreeKeyX`)

Light-RAM sub-procedure packing the cyclic-monomial left array `X_OUT` directly from `SrListCsr`
donor slices `L_OFF`/`L_VAL` + `POINT_PHASE` in `O(|X| + |L|)` steps (NO `allSols` oracle!):
- `srCyclicDonorPref`
- `srPackCyclicXBody` / `srPackCyclicXSteps` / `srPackCyclicX_ends`
- `sr2lcsX_ends`: the packer on a donor sub-list (`inst` agrees with the CSR instance `instC` on the
  donors); `srPackCyclicX_ends` is its case `inst = instC` (CONSOL M5: formerly a second copy of the
  proof, kept in `ModSr2LayCoreRamSubX`)
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-- Prefix sum of the first `k` donors of `donors` into cyclic `X` cell `(ac, acu, ab, abu, e₁)`. -/
def srCyclicDonorPref {nB numI nJ w nP nBin nRow nMid : ℕ}
    (inst : SrListInst nB numI nJ w)
    (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (nCU nABU : ℕ) (donors : List (Fin nB × Fin nJ)) (k : ℕ)
    (ac acu ab abu e₁ : ℕ) : ℤ × ℤ :=
  ∑ i ∈ Finset.range (min k donors.length),
    if h : i < donors.length then
      let bj := donors[i]'h
      if (pointBin (bj.1, pool bj.2)).val = acu ∧
         (pointFullRow (bj.1, pool bj.2)).val / nCU = ac ∧
         (leftMiddle bj.1 bj.2).val / nABU = ab ∧
         (leftMiddle bj.1 bj.2).val % nABU = abu then
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l => (-l + pointPhase (bj.1, pool bj.2)).val = e₁),
          ((1 : ℤ), (bj.2.val : ℤ))
      else 0
    else 0

/-- Inner loop of `srPackCyclicXBody`: iterates `p = lo .. hi - 1` over `L_VAL[p]`,
computing `e₁ = (-l + xi) mod Q` division-free and adding `(1, j)` to `X_OUT[base + 2*e₁ + {0,1}]`. -/
def srPackCyclicXInner : Stmt :=
  .while (v 29 <' v 30)
    (.set 31 (M (v 12 +' v 29)) ;;
     .ite (v 27 <' v 31)
       (.set 32 (v 27 +' v 4 -' v 31))
       (.set 32 (v 27 -' v 31)) ;;
     .set 33 (v 28 +' k 2 *' v 32) ;;
     .store (v 33) (M (v 33) +' k 1) ;;
     .store (v 33 +' k 1) (M (v 33 +' k 1) +' v 22) ;;
     .set 29 (v 29 +' k 1))

/-- **Cyclic Left-Array `X` Packer (`srPackCyclicXBody`)**:
zeroes `X_OUT[0 .. nAB * nAC * nACU * nABU * (2 * Q))` and scatters all donor residues `l ∈ L(b, j)`
from `L_OFF`/`L_VAL` + `POINT_PHASE` into `X_OUT` in `O(|X| + |L|)` steps.
Args (`0..19`): `0: nAB`, `1: nAC`, `2: nACU`, `3: nABU`, `4: Q`, `5: nP`, `6: nJ`, `7: nDonors`,
`8: POOL`, `9: POINT_BIN`, `10: POINT_ROW`, `11: POINT_PHASE`, `12: L_VAL`, `13: L_OFF`,
`14: LEFT_MID`, `15: DONORS`, `16: ROW_QUOT`, `17: MID_QUOT`, `18: MID_REM`, `19: X_OUT`. -/
def srPackCyclicXBody : Stmt :=
  .set 20 (v 0 *' v 1 *' v 2 *' v 3 *' (k 2 *' v 4)) ;;
  .set 21 (k 0) ;;
  .while (v 21 <' v 20)
    (.store (v 19 +' v 21) (k 0) ;;
     .set 21 (v 21 +' k 1)) ;;
  .set 20 (k 0) ;;
  .while (v 20 <' v 7)
    (.set 21 (M (v 15 +' k 2 *' v 20)) ;;
     .set 22 (M (v 15 +' k 2 *' v 20 +' k 1)) ;;
     .set 23 (M (v 8 +' v 22)) ;;
     .set 24 (v 21 *' v 5 +' v 23) ;;
     .set 25 (M (v 9 +' v 24)) ;;
     .set 26 (M (v 10 +' v 24)) ;;
     .set 27 (M (v 11 +' v 24)) ;;
     .set 28 (v 21 *' v 6 +' v 22) ;;
     .set 29 (M (v 13 +' v 28)) ;;
     .set 30 (M (v 13 +' v 28 +' k 1)) ;;
     .set 24 (M (v 14 +' v 28)) ;;
     .set 26 (M (v 16 +' v 26)) ;;
     .set 28 (M (v 17 +' v 24)) ;;
     .set 24 (M (v 18 +' v 24)) ;;
     .set 28 (v 19 +' (((v 28 *' v 1 +' v 26) *' v 2 +' v 25) *' v 3 +' v 24) *' (k 2 *' v 4)) ;;
     srPackCyclicXInner ;;
     .set 20 (v 20 +' k 1)) ;;
  .set 0 (v 0 *' v 1 *' v 2 *' v 3 *' (k 2 *' v 4))

def srPackCyclicXSteps (nAB nAC nACU nABU Q nDonors totalL : ℕ) : ℕ :=
  30 * (nAB * nAC * nACU * nABU * (2 * Q)) + 180 * nDonors + 100 * totalL + 100


/-- Copy of the inner loop of `srPackCyclicXBody` (definitionally equal; private upstream). -/
private def sr2lcsX_inner : Stmt :=
  .while (v 29 <' v 30)
    (.set 31 (M (v 12 +' v 29)) ;;
     .ite (v 27 <' v 31)
       (.set 32 (v 27 +' v 4 -' v 31))
       (.set 32 (v 27 -' v 31)) ;;
     .set 33 (v 28 +' k 2 *' v 32) ;;
     .store (v 33) (M (v 33) +' k 1) ;;
     .store (v 33 +' k 1) (M (v 33 +' k 1) +' v 22) ;;
     .set 29 (v 29 +' k 1))


private lemma sr2lcsX_pref_zero {nB numI nJ w nP nBin nRow nMid : ℕ}
    (inst : SrListInst nB numI nJ w) (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin) (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w)) (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (nCU nABU : ℕ) (donors : List (Fin nB × Fin nJ)) (ac acu ab abu e₁ : ℕ) :
    srCyclicDonorPref inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors 0 ac acu ab abu e₁ = (0, 0) := by
  simp [srCyclicDonorPref]; rfl

private lemma sr2lcsX_pref_succ {nB numI nJ w nP nBin nRow nMid : ℕ}
    (inst : SrListInst nB numI nJ w) (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin) (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w)) (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (nCU nABU : ℕ) (donors : List (Fin nB × Fin nJ)) {k : ℕ} (hk : k < donors.length)
    (ac acu ab abu e₁ : ℕ) :
    let bj := donors[k]'hk
    srCyclicDonorPref inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors (k + 1) ac acu ab abu e₁ =
      srCyclicDonorPref inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors k ac acu ab abu e₁ +
      if (pointBin (bj.1, pool bj.2)).val = acu ∧
         (pointFullRow (bj.1, pool bj.2)).val / nCU = ac ∧
         (leftMiddle bj.1 bj.2).val / nABU = ab ∧
         (leftMiddle bj.1 bj.2).val % nABU = abu then
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l => (-l + pointPhase (bj.1, pool bj.2)).val = e₁),
          ((1 : ℤ), (bj.2.val : ℤ))
      else 0 := by
  dsimp only; unfold srCyclicDonorPref
  rw [Nat.min_eq_left (Nat.succ_le_of_lt hk), Nat.min_eq_left (le_of_lt hk), Finset.sum_range_succ, dif_pos hk]

private lemma sr2lcsX_pref_full {nB numI nJ w nP nBin nRow nMid : ℕ}
    (inst : SrListInst nB numI nJ w) (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin) (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w)) (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (nCU nABU : ℕ) (donors : List (Fin nB × Fin nJ)) (hnd : donors.Nodup)
    (hen : ∀ bj : Fin nB × Fin nJ, bj ∈ donors ↔ (inst.L bj.1 bj.2).Nonempty)
    (hnABU : 0 < nABU) {ac acu ab abu e₁ : ℕ} (hacu : acu < nBin) (hmid : ab * nABU + abu < nMid)
    (habu : abu < nABU) :
    srCyclicDonorPref inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors donors.length ac acu ab abu e₁ =
      srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle nCU ac ⟨acu, hacu⟩ ⟨ab * nABU + abu, hmid⟩ e₁ := by
  unfold srCyclicDonorPref srCyclicLeftEntry
  rw [Nat.min_self]
  have hcond : ∀ bj : Fin nB × Fin nJ,
      ((pointBin (bj.1, pool bj.2)).val = acu ∧ (pointFullRow (bj.1, pool bj.2)).val / nCU = ac ∧
       (leftMiddle bj.1 bj.2).val / nABU = ab ∧ (leftMiddle bj.1 bj.2).val % nABU = abu) ↔
      (pointBin (bj.1, pool bj.2) = ⟨acu, hacu⟩ ∧ (pointFullRow (bj.1, pool bj.2)).val / nCU = ac ∧
       leftMiddle bj.1 bj.2 = ⟨ab * nABU + abu, hmid⟩) := fun bj => by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨Fin.ext h1, h2, Fin.ext ?_⟩
      dsimp only; rw [← h3, ← h4, mul_comm _ nABU, Nat.div_add_mod]
    · rintro ⟨h1, h2, h3⟩
      have h3v : (leftMiddle bj.1 bj.2).val = ab * nABU + abu := congrArg Fin.val h3
      refine ⟨congrArg Fin.val h1, h2, ?_, ?_⟩
      · rw [h3v, mul_comm ab nABU, Nat.mul_add_div hnABU, Nat.div_eq_of_lt habu, add_zero]
      · rw [h3v, mul_comm ab nABU, Nat.mul_add_mod, Nat.mod_eq_of_lt habu]
  have hrew : ∑ i ∈ Finset.range donors.length,
        (if h : i < donors.length then
          let bj := donors[i]'h
          if (pointBin (bj.1, pool bj.2)).val = acu ∧ (pointFullRow (bj.1, pool bj.2)).val / nCU = ac ∧
             (leftMiddle bj.1 bj.2).val / nABU = ab ∧ (leftMiddle bj.1 bj.2).val % nABU = abu then
            ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l => (-l + pointPhase (bj.1, pool bj.2)).val = e₁), ((1 : ℤ), (bj.2.val : ℤ))
          else 0
        else 0) =
      ∑ i ∈ (Finset.range donors.length).filter (fun i =>
          if h : i < donors.length then
            let bj := donors[i]'h
            (pointBin (bj.1, pool bj.2)).val = acu ∧ (pointFullRow (bj.1, pool bj.2)).val / nCU = ac ∧
            (leftMiddle bj.1 bj.2).val / nABU = ab ∧ (leftMiddle bj.1 bj.2).val % nABU = abu
          else False),
        if h : i < donors.length then
          let bj := donors[i]'h
          ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l => (-l + pointPhase (bj.1, pool bj.2)).val = e₁), ((1 : ℤ), (bj.2.val : ℤ))
        else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt := Finset.mem_range.mp hi; simp only [dif_pos hi_lt]
  rw [hrew]
  refine Finset.sum_bij (fun i hi => donors[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) ?_ ?_ ?_ ?_
  · intro i hi
    have h1 := Finset.mem_filter.mp hi; have hi_lt := Finset.mem_range.mp h1.1
    rw [dif_pos hi_lt] at h1
    have hc := (hcond _).mp h1.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hen _).mp (List.getElem_mem hi_lt), hc.1, hc.2.1, hc.2.2⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    exact (List.Nodup.getElem_inj_iff hnd).mp heq
  · intro bj hbj
    have hp := (Finset.mem_filter.mp hbj).2
    rcases List.getElem_of_mem ((hen bj).mpr hp.1) with ⟨i, hi, rfl⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, rfl⟩
    rw [dif_pos hi]; exact (hcond _).mpr hp.2
  · intro i hi
    have hi_lt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    simp only [dif_pos hi_lt]

private lemma sr2lcsX_pref_le {nB numI nJ w nP nBin nRow nMid : ℕ}
    (inst : SrListInst nB numI nJ w) (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin) (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w)) (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (nCU nABU : ℕ) (donors : List (Fin nB × Fin nJ)) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (ac acu ab abu e₁ : ℕ) :
    0 ≤ (srCyclicDonorPref inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors k₁ ac acu ab abu e₁).1 ∧
    (srCyclicDonorPref inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors k₁ ac acu ab abu e₁).1 ≤
      (srCyclicDonorPref inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors k₂ ac acu ab abu e₁).1 ∧
    0 ≤ (srCyclicDonorPref inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors k₁ ac acu ab abu e₁).2 ∧
    (srCyclicDonorPref inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors k₁ ac acu ab abu e₁).2 ≤
      (srCyclicDonorPref inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors k₂ ac acu ab abu e₁).2 := by
  unfold srCyclicDonorPref
  have hsub : Finset.range (min k₁ donors.length) ⊆ Finset.range (min k₂ donors.length) :=
    Finset.range_mono (by omega)
  have hnn1 : ∀ i, 0 ≤ (if h : i < donors.length then
      let bj := donors[i]'h
      if (pointBin (bj.1, pool bj.2)).val = acu ∧ (pointFullRow (bj.1, pool bj.2)).val / nCU = ac ∧
         (leftMiddle bj.1 bj.2).val / nABU = ab ∧ (leftMiddle bj.1 bj.2).val % nABU = abu then
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l => (-l + pointPhase (bj.1, pool bj.2)).val = e₁), ((1 : ℤ), (bj.2.val : ℤ))
      else 0 else 0).1 := fun i => by dsimp only; split_ifs <;> simp
  have hnn2 : ∀ i, 0 ≤ (if h : i < donors.length then
      let bj := donors[i]'h
      if (pointBin (bj.1, pool bj.2)).val = acu ∧ (pointFullRow (bj.1, pool bj.2)).val / nCU = ac ∧
         (leftMiddle bj.1 bj.2).val / nABU = ab ∧ (leftMiddle bj.1 bj.2).val % nABU = abu then
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l => (-l + pointPhase (bj.1, pool bj.2)).val = e₁), ((1 : ℤ), (bj.2.val : ℤ))
      else 0 else 0).2 := fun i => by dsimp only; split_ifs <;> simp; positivity
  rw [Prod.fst_sum, Prod.fst_sum, Prod.snd_sum, Prod.snd_sum]
  exact ⟨Finset.sum_nonneg fun i _ => hnn1 i, Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hnn1 i,
         Finset.sum_nonneg fun i _ => hnn2 i, Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hnn2 i⟩

/-- Partial sum over CSR slice indices `0 .. m - 1` of `L(b, j)` hitting cyclic residue `e₁`. -/
private def sr2lcsX_slice {w : ℕ} (μ : ℕ → ℤ) (L_VAL lo : ℕ) (xi : ZMod (2 ^ w))
    (jVal m e₁ : ℕ) : ℤ × ℤ :=
  ∑ t ∈ Finset.range m,
    let l : ZMod (2 ^ w) := ((μ (L_VAL + (lo + t))).toNat : ZMod (2 ^ w))
    if (-l + xi).val = e₁ then ((1 : ℤ), (jVal : ℤ)) else 0

private lemma sr2lcsX_slice_full {nB numI nJ w : ℕ} {inst : SrListInst nB numI nJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (hL_val : ∀ p < csr.lOff (nB * nJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (b : Fin nB) (j : Fin nJ) (xi : ZMod (2 ^ w)) (e₁ : ℕ) :
    let idx := b.val * nJ + j.val
    sr2lcsX_slice μ csr.L_VAL (csr.lOff idx) xi j.val (csr.lOff (idx + 1) - csr.lOff idx) e₁ =
      ∑ _l ∈ (inst.L b j).filter (fun l => (-l + xi).val = e₁), ((1 : ℤ), (j.val : ℤ)) := by
  dsimp only; unfold sr2lcsX_slice
  let idx := b.val * nJ + j.val
  have hidx_lt : idx < nB * nJ := by
    have := Nat.mul_le_mul_right nJ b.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
  have hmono : ∀ a b_, a ≤ b_ → b_ ≤ nB * nJ → csr.lOff a ≤ csr.lOff b_ := by
    intro a b_ hab hb; induction b_ with
    | zero => rw [Nat.eq_zero_of_le_zero hab]
    | succ b_ ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega) (by omega)) (csr.hlOff_mono b_ (by omega))
  have hhi_le : csr.lOff (idx + 1) ≤ csr.lOff (nB * nJ) := hmono (idx + 1) (nB * nJ) (by omega) le_rfl
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ => (((μ (csr.L_VAL + (csr.lOff idx + t))).toNat : ℕ) : ZMod (2 ^ w)))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    have h1 := Finset.mem_filter.mp ht
    have ht_lt : t < csr.lOff (b.val * nJ + j.val + 1) - csr.lOff (b.val * nJ + j.val) := Finset.mem_range.mp h1.1
    have hp_lt : csr.lOff (b.val * nJ + j.val) + t < csr.lOff (b.val * nJ + j.val + 1) := by omega
    have hval := hL_val (csr.lOff (b.val * nJ + j.val) + t) (lt_of_lt_of_le hp_lt hhi_le)
    have hnat_lt : (μ (csr.L_VAL + (csr.lOff (b.val * nJ + j.val) + t))).toNat < 2 ^ w := by omega
    have hcast : (((μ (csr.L_VAL + (csr.lOff (b.val * nJ + j.val) + t))).toNat : ZMod (2 ^ w)).val : ℤ) =
        μ (csr.L_VAL + (csr.lOff (b.val * nJ + j.val) + t)) := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hnat_lt]; omega
    refine Finset.mem_filter.mpr ⟨(csr.hl_mem_iff b j _).mpr ⟨csr.lOff (b.val * nJ + j.val) + t, by omega, hp_lt, hcast.symm⟩, h1.2⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : t₁ < csr.lOff (b.val * nJ + j.val + 1) - csr.lOff (b.val * nJ + j.val) := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
    have h2 : t₂ < csr.lOff (b.val * nJ + j.val + 1) - csr.lOff (b.val * nJ + j.val) := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
    have hhi_le' : csr.lOff (b.val * nJ + j.val + 1) ≤ csr.lOff (nB * nJ) := hhi_le
    have hv1 := hL_val (csr.lOff (b.val * nJ + j.val) + t₁) (by omega)
    have hv2 := hL_val (csr.lOff (b.val * nJ + j.val) + t₂) (by omega)
    have hveq : μ (csr.L_VAL + (csr.lOff (b.val * nJ + j.val) + t₁)) = μ (csr.L_VAL + (csr.lOff (b.val * nJ + j.val) + t₂)) := by
      dsimp only [idx] at heq
      have h := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hveq (ne_of_lt (csr.hl_sorted b j (csr.lOff (b.val * nJ + j.val) + t₁) (csr.lOff (b.val * nJ + j.val) + t₂) (by omega) (by omega) (by omega)))
    · exact absurd hveq.symm (ne_of_lt (csr.hl_sorted b j (csr.lOff (b.val * nJ + j.val) + t₂) (csr.lOff (b.val * nJ + j.val) + t₁) (by omega) (by omega) (by omega)))
  · intro l hl
    have h1 := Finset.mem_filter.mp hl
    rcases (csr.hl_mem_iff b j l).mp h1.1 with ⟨p, hplo, hphi, hpmem⟩
    have htoNat : (μ (csr.L_VAL + (csr.lOff (b.val * nJ + j.val) + (p - csr.lOff (b.val * nJ + j.val))))).toNat = l.val := by
      rw [show csr.lOff (b.val * nJ + j.val) + (p - csr.lOff (b.val * nJ + j.val)) = p by omega, hpmem, Int.toNat_natCast]
    refine ⟨p - csr.lOff (b.val * nJ + j.val), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
    · rw [htoNat, ZMod.natCast_zmod_val]; exact h1.2
    · rw [htoNat, ZMod.natCast_zmod_val]

/-- The `L` slice of `(b, j)` has exactly `|L(b, j)|` records. -/
lemma sr2lcsX_lcard {nB numI nJ w : ℕ} {inst : SrListInst nB numI nJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (hL_val : ∀ p < csr.lOff (nB * nJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (b : Fin nB) (j : Fin nJ) :
    csr.lOff (b.val * nJ + j.val + 1) - csr.lOff (b.val * nJ + j.val) = (inst.L b j).card := by
  let idx := b.val * nJ + j.val
  have hidx_lt : idx < nB * nJ := by
    have := Nat.mul_le_mul_right nJ b.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
  have hmono : ∀ a b_, a ≤ b_ → b_ ≤ nB * nJ → csr.lOff a ≤ csr.lOff b_ := by
    intro a b_ hab hb; induction b_ with
    | zero => rw [Nat.eq_zero_of_le_zero hab]
    | succ b_ ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega) (by omega)) (csr.hlOff_mono b_ (by omega))
  have hhi_le : csr.lOff (idx + 1) ≤ csr.lOff (nB * nJ) := hmono (idx + 1) (nB * nJ) (by omega) le_rfl
  rw [← Finset.card_range (csr.lOff (b.val * nJ + j.val + 1) - csr.lOff (b.val * nJ + j.val))]
  refine Finset.card_bij (fun t _ => (((μ (csr.L_VAL + (csr.lOff idx + t))).toNat : ℕ) : ZMod (2 ^ w)))
    ?_ ?_ ?_
  · intro t ht
    have ht_lt : t < csr.lOff (b.val * nJ + j.val + 1) - csr.lOff (b.val * nJ + j.val) := Finset.mem_range.mp ht
    have hp_lt : csr.lOff (b.val * nJ + j.val) + t < csr.lOff (b.val * nJ + j.val + 1) := by omega
    have hval := hL_val (csr.lOff (b.val * nJ + j.val) + t) (lt_of_lt_of_le hp_lt hhi_le)
    have hnat_lt : (μ (csr.L_VAL + (csr.lOff (b.val * nJ + j.val) + t))).toNat < 2 ^ w := by omega
    have hcast : (((μ (csr.L_VAL + (csr.lOff (b.val * nJ + j.val) + t))).toNat : ZMod (2 ^ w)).val : ℤ) =
        μ (csr.L_VAL + (csr.lOff (b.val * nJ + j.val) + t)) := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hnat_lt]; omega
    exact (csr.hl_mem_iff b j _).mpr ⟨csr.lOff (b.val * nJ + j.val) + t, by omega, hp_lt, hcast.symm⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : t₁ < csr.lOff (b.val * nJ + j.val + 1) - csr.lOff (b.val * nJ + j.val) := Finset.mem_range.mp ht₁
    have h2 : t₂ < csr.lOff (b.val * nJ + j.val + 1) - csr.lOff (b.val * nJ + j.val) := Finset.mem_range.mp ht₂
    have hhi_le' : csr.lOff (b.val * nJ + j.val + 1) ≤ csr.lOff (nB * nJ) := hhi_le
    have hv1 := hL_val (csr.lOff (b.val * nJ + j.val) + t₁) (by omega)
    have hv2 := hL_val (csr.lOff (b.val * nJ + j.val) + t₂) (by omega)
    have hveq : μ (csr.L_VAL + (csr.lOff (b.val * nJ + j.val) + t₁)) = μ (csr.L_VAL + (csr.lOff (b.val * nJ + j.val) + t₂)) := by
      dsimp only [idx] at heq
      have h := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hveq (ne_of_lt (csr.hl_sorted b j (csr.lOff (b.val * nJ + j.val) + t₁) (csr.lOff (b.val * nJ + j.val) + t₂) (by omega) (by omega) (by omega)))
    · exact absurd hveq.symm (ne_of_lt (csr.hl_sorted b j (csr.lOff (b.val * nJ + j.val) + t₂) (csr.lOff (b.val * nJ + j.val) + t₁) (by omega) (by omega) (by omega)))
  · intro l hl
    rcases (csr.hl_mem_iff b j l).mp hl with ⟨p, hplo, hphi, hpmem⟩
    have htoNat : (μ (csr.L_VAL + (csr.lOff (b.val * nJ + j.val) + (p - csr.lOff (b.val * nJ + j.val))))).toNat = l.val := by
      rw [show csr.lOff (b.val * nJ + j.val) + (p - csr.lOff (b.val * nJ + j.val)) = p by omega, hpmem, Int.toNat_natCast]
    refine ⟨p - csr.lOff (b.val * nJ + j.val), Finset.mem_range.mpr (by omega), ?_⟩
    rw [htoNat, ZMod.natCast_zmod_val]

/-- A range sum over list positions is the mapped list sum. -/
lemma sr2lcsX_sum_range_map {α : Type*} (f : α → ℕ) : ∀ l : List α,
    ∑ k ∈ Finset.range l.length, (if hk : k < l.length then f (l[k]'hk) else 0) = (l.map f).sum
  | [] => by simp
  | a :: l => by
    have h := sr2lcsX_sum_range_map f l
    simp only [List.length_cons, Finset.sum_range_succ', Nat.add_lt_add_iff_right,
      List.getElem_cons_succ, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero, List.map_cons,
      List.sum_cons, h]
    omega

set_option maxHeartbeats 1200000 in
private theorem sr2lcsX_inner_ends {lim : Limits} {Prog : Program}
    {dp w : ℕ} {L_VAL base lo hi jVal : ℕ} {xi : ZMod (2 ^ w)} {loc μ : ℕ → ℤ}
    (hle : lo ≤ hi) (hsw : (lim.space : ℤ) ≤ lim.word) (hw2 : (2 : ℤ) ≤ lim.word)
    (hQ2_w : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hLV_sp : L_VAL + hi ≤ lim.space) (hbase_sp : base + 2 * 2 ^ w ≤ lim.space)
    (hdisj : ∀ a, base ≤ a → a < base + 2 * 2 ^ w → a < L_VAL + lo ∨ L_VAL + hi ≤ a)
    (hL_val : ∀ p, lo ≤ p → p < hi → 0 ≤ μ (L_VAL + p) ∧ μ (L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (hwb_cell : ∀ e₁ < 2 ^ w,
      0 ≤ μ (base + 2 * e₁) ∧ μ (base + 2 * e₁) + (sr2lcsX_slice μ L_VAL lo xi jVal (hi - lo) e₁).1 ≤ lim.word ∧
      0 ≤ μ (base + 2 * e₁ + 1) ∧ μ (base + 2 * e₁ + 1) + (sr2lcsX_slice μ L_VAL lo xi jVal (hi - lo) e₁).2 ≤ lim.word)
    (hl4 : loc 4 = ((2 ^ w : ℕ) : ℤ)) (hl12 : loc 12 = (L_VAL : ℤ))
    (hl22 : loc 22 = (jVal : ℤ)) (hl27 : loc 27 = (xi.val : ℤ))
    (hl28 : loc 28 = (base : ℤ)) (hl29 : loc 29 = (lo : ℤ)) (hl30 : loc 30 = (hi : ℤ)) :
    Ends lim Prog dp sr2lcsX_inner ⟨loc, μ⟩ ((hi - lo) * 100 + 10) fun σ =>
      (∀ r < 29, σ.loc r = loc r) ∧
      (∀ e₁ < 2 ^ w,
        (σ.mem (base + 2 * e₁), σ.mem (base + 2 * e₁ + 1)) =
          (μ (base + 2 * e₁), μ (base + 2 * e₁ + 1)) +
          sr2lcsX_slice μ L_VAL lo xi jVal (hi - lo) e₁) ∧
      (∀ a, a < base ∨ base + 2 * 2 ^ w ≤ a → σ.mem a = μ a) := by
  unfold sr2lcsX_inner
  let Q := 2 ^ w
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hQ2_w' : ((2 * Q : ℕ) : ℤ) ≤ lim.word := hQ2_w
  have hbase_sp' : base + 2 * Q ≤ lim.space := hbase_sp
  have hxi_lt : xi.val < Q := ZMod.val_lt xi
  let Ip (m : ℕ) (σ : State) : Prop :=
    m ≤ hi - lo ∧ (∀ r < 29, σ.loc r = loc r) ∧ σ.loc 29 = ((lo + m : ℕ) : ℤ) ∧ σ.loc 30 = (hi : ℤ) ∧
    (∀ e₁ < Q,
      (σ.mem (base + 2 * e₁), σ.mem (base + 2 * e₁ + 1)) =
        (μ (base + 2 * e₁), μ (base + 2 * e₁ + 1)) + sr2lcsX_slice μ L_VAL lo xi jVal m e₁) ∧
    (∀ a, a < base ∨ base + 2 * Q ≤ a → σ.mem a = μ a)
  refine (Ends.whileConst (Q := Ip (hi - lo)) Ip (hi - lo) 92 ?sP ?rP ?dP
    (by have h1 : (hi - lo) * (3 + 1 + 92) ≤ (hi - lo) * 100 := Nat.mul_le_mul_left _ (by omega)
        simp only [Cond.cost, Expr.cost]; omega)).mono le_rfl
    fun σ ⟨_, hloc, _, _, hdone, hpres⟩ => ⟨hloc, hdone, hpres⟩
  case sP =>
    refine ⟨Nat.zero_le _, fun _ _ => rfl, by simpa using hl29, hl30, fun e₁ _ => ?_, fun _ _ => rfl⟩
    simp [sr2lcsX_slice]
  case rP =>
    intro m ⟨locm, μm⟩ hm ⟨_, hlocm, h29m, h30m, hdone, hpres⟩
    dsimp only at hlocm h29m h30m hdone hpres
    have hm4 : locm 4 = (Q : ℤ) := (hlocm 4 (by omega)).trans hl4
    have hm12 : locm 12 = (L_VAL : ℤ) := (hlocm 12 (by omega)).trans hl12
    have hm22 : locm 22 = (jVal : ℤ) := (hlocm 22 (by omega)).trans hl22
    have hm27 : locm 27 = (xi.val : ℤ) := (hlocm 27 (by omega)).trans hl27
    have hm28 : locm 28 = (base : ℤ) := (hlocm 28 (by omega)).trans hl28
    have hp_lt : lo + m < hi := by omega
    have hlv := hL_val (lo + m) (by omega) hp_lt
    set lNat : ℕ := (μ (L_VAL + (lo + m))).toNat
    have hlNat_lt : lNat < Q := by omega
    have hlNat_z : (lNat : ℤ) = μ (L_VAL + (lo + m)) := by omega
    have hμ_lv : μm (L_VAL + (lo + m)) = (lNat : ℤ) := by
      rw [hpres _ (by have := hdisj (L_VAL + (lo + m)); by_contra h; push Not at h; exact absurd (this h.1 h.2) (by omega))]
      exact hlNat_z.symm
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h29m, h30m]; omega, ?_⟩
    refine sr_setToThen (lNat : ℤ) ?_
      (by
        have hto : ((L_VAL : ℤ) + ((lo + m : ℕ) : ℤ)).toNat = L_VAL + (lo + m) := by omega
        simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, hm12, h29m, hto, hμ_lv, abs_le]
        exact ⟨⟨⟨trivial, trivial, by omega, by omega⟩, by omega, by omega⟩, trivial⟩)
      (by simp only [Expr.cost]; omega)
    set l1 := Function.update locm 31 (lNat : ℤ)
    let lZ : ZMod (2 ^ w) := (lNat : ZMod (2 ^ w))
    set e₁ : ℕ := (-lZ + xi).val
    have he₁_lt : e₁ < Q := ZMod.val_lt _
    have he₁_eq : e₁ = if xi.val < lNat then xi.val + Q - lNat else xi.val - lNat := by
      dsimp only [e₁]
      rw [show (-lZ + xi) = xi - lZ by abel, srZModSubVal]
      have hlZv : lZ.val = lNat := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlNat_lt]
      rw [hlZv]
    refine Ends.pieceThen (T₁ := 22) (R := fun σ =>
      μm = σ.mem ∧ (∀ r < 31, σ.loc r = locm r) ∧ σ.loc 32 = (e₁ : ℤ)) ?_ ?_
      (by simp only [Expr.cost]; omega)
    · refine Ends.iteLast (fun hlt => ?_) (fun hge => ?_)
        (by simp [Cond.Safe, Expr.Safe]) (by simp only [Cond.cost, Expr.cost]; omega)
      · have hlt' : xi.val < lNat := by
          simp only [l1, Cond.Holds, Expr.val, Function.update_of_ne (by omega : (27 : ℕ) ≠ 31),
            Function.update_self, hm27] at hlt; omega
        have he₁' : (e₁ : ℤ) = (xi.val : ℤ) + (Q : ℤ) - (lNat : ℤ) := by rw [he₁_eq, if_pos hlt']; omega
        refine Ends.setLast ?_
          (by simp only [l1, Expr.Safe, Expr.val, Op.eval, Function.update_of_ne (by omega : (27 : ℕ) ≠ 31),
                Function.update_of_ne (by omega : (4 : ℕ) ≠ 31), Function.update_self, hm27, hm4, abs_le]
              exact ⟨⟨trivial, trivial, by omega⟩, trivial, by omega⟩)
          (by simp only [Cond.cost, Expr.cost]; omega)
        refine ⟨rfl, fun r hr => by simp [l1, Function.update_of_ne (by omega : r ≠ 32), Function.update_of_ne (by omega : r ≠ 31)],
          by simp only [l1, Expr.val, Op.eval, Function.update_self, Function.update_of_ne (by omega : (27 : ℕ) ≠ 31),
               Function.update_of_ne (by omega : (4 : ℕ) ≠ 31), hm27, hm4, he₁']⟩
      · have hge' : ¬ (xi.val < lNat) := by
          simp only [l1, Cond.Holds, Expr.val, Function.update_of_ne (by omega : (27 : ℕ) ≠ 31),
            Function.update_self, hm27] at hge; omega
        have he₁' : (e₁ : ℤ) = (xi.val : ℤ) - (lNat : ℤ) := by rw [he₁_eq, if_neg hge']; omega
        refine Ends.setLast ?_
          (by simp only [l1, Expr.Safe, Expr.val, Op.eval, Function.update_of_ne (by omega : (27 : ℕ) ≠ 31),
                Function.update_self, hm27, abs_le]
              exact ⟨trivial, trivial, by omega⟩)
          (by simp only [Cond.cost, Expr.cost]; omega)
        refine ⟨rfl, fun r hr => by simp [l1, Function.update_of_ne (by omega : r ≠ 32), Function.update_of_ne (by omega : r ≠ 31)],
          by simp only [l1, Expr.val, Op.eval, Function.update_self, Function.update_of_ne (by omega : (27 : ℕ) ≠ 31),
               hm27, he₁']⟩
    · rintro ⟨loc2, μ2⟩ ⟨rfl, hloc2, h32⟩; dsimp only at hloc2 h32
      have h22_2 : loc2 22 = (jVal : ℤ) := (hloc2 22 (by omega)).trans hm22
      have h28_2 : loc2 28 = (base : ℤ) := (hloc2 28 (by omega)).trans hm28
      have h29_2 : loc2 29 = ((lo + m : ℕ) : ℤ) := (hloc2 29 (by omega)).trans h29m
      have h30_2 : loc2 30 = (hi : ℤ) := (hloc2 30 (by omega)).trans h30m
      have hpref_succ : sr2lcsX_slice μ L_VAL lo xi jVal (m + 1) e₁ =
          sr2lcsX_slice μ L_VAL lo xi jVal m e₁ + ((1 : ℤ), (jVal : ℤ)) := by
        unfold sr2lcsX_slice; rw [Finset.sum_range_succ]
        simp only [show (((μ (L_VAL + (lo + m))).toNat : ZMod (2 ^ w))) = lZ from rfl, e₁, ↓reduceIte]
      have hpref_le : ∀ e' < Q,
          0 ≤ (sr2lcsX_slice μ L_VAL lo xi jVal m e').1 ∧
          (sr2lcsX_slice μ L_VAL lo xi jVal (m + 1) e').1 ≤ (sr2lcsX_slice μ L_VAL lo xi jVal (hi - lo) e').1 ∧
          0 ≤ (sr2lcsX_slice μ L_VAL lo xi jVal m e').2 ∧
          (sr2lcsX_slice μ L_VAL lo xi jVal (m + 1) e').2 ≤ (sr2lcsX_slice μ L_VAL lo xi jVal (hi - lo) e').2 := by
        intro e' _; unfold sr2lcsX_slice
        rw [Prod.fst_sum, Prod.fst_sum, Prod.fst_sum, Prod.snd_sum, Prod.snd_sum, Prod.snd_sum]
        refine ⟨Finset.sum_nonneg fun _ _ => by dsimp only; split_ifs <;> norm_num,
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by dsimp only; split_ifs <;> norm_num,
          Finset.sum_nonneg fun _ _ => by dsimp only; split_ifs <;> simp,
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by dsimp only; split_ifs <;> simp⟩
      have hbd := hwb_cell e₁ he₁_lt; have hpl := hpref_le e₁ he₁_lt; have hcur := hdone e₁ he₁_lt
      have hcur1 : μm (base + 2 * e₁) = μ (base + 2 * e₁) + (sr2lcsX_slice μ L_VAL lo xi jVal m e₁).1 := congrArg Prod.fst hcur
      have hcur2 : μm (base + 2 * e₁ + 1) = μ (base + 2 * e₁ + 1) + (sr2lcsX_slice μ L_VAL lo xi jVal m e₁).2 := congrArg Prod.snd hcur
      have hps1 : (sr2lcsX_slice μ L_VAL lo xi jVal (m + 1) e₁).1 = (sr2lcsX_slice μ L_VAL lo xi jVal m e₁).1 + 1 := congrArg Prod.fst hpref_succ
      have hps2 : (sr2lcsX_slice μ L_VAL lo xi jVal (m + 1) e₁).2 = (sr2lcsX_slice μ L_VAL lo xi jVal m e₁).2 + (jVal : ℤ) := congrArg Prod.snd hpref_succ
      refine sr_setToThen ((base + 2 * e₁ : ℕ) : ℤ) ?_
        (by simp [Expr.Safe, Expr.val, Op.eval, h28_2, h32, abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      set l3 := Function.update loc2 33 ((base + 2 * e₁ : ℕ) : ℤ)
      have hto1 : ((base : ℤ) + 2 * (e₁ : ℤ)).toNat = base + 2 * e₁ := by omega
      have hto2 : ((base : ℤ) + 2 * (e₁ : ℤ) + 1).toNat = base + 2 * e₁ + 1 := by omega
      refine sr_storeToThen (base + 2 * e₁) (μm (base + 2 * e₁) + 1) ?_
        (by simp [l3, Expr.Safe, Expr.val, Op.eval, Limits.Addr, hto1, abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      set μ3 := Function.update μm (base + 2 * e₁) (μm (base + 2 * e₁) + 1)
      have hμ3_2 : μ3 (base + 2 * e₁ + 1) = μm (base + 2 * e₁ + 1) := Function.update_of_ne (by omega) _ _
      refine sr_storeToThen (base + 2 * e₁ + 1) (μm (base + 2 * e₁ + 1) + (jVal : ℤ)) ?_
        (by simp [l3, Expr.Safe, Expr.val, Op.eval, Limits.Addr, h22_2, hto2, hμ3_2, abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      refine Ends.setLast ?_
        (by simp [l3, Expr.Safe, Expr.val, Op.eval, h29_2, abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      refine ⟨hm, fun r hr => by simp [l3, Function.update_of_ne (by omega : r ≠ 29), Function.update_of_ne (by omega : r ≠ 33), hloc2 r (by omega), hlocm r hr],
        by simp [l3, Expr.val, Op.eval, h29_2]; omega, by simp [l3, h30_2], fun e' he' => ?_, fun a ha => ?_⟩
      · by_cases heq : e' = e₁
        · subst heq
          simp only [μ3, Function.update_of_ne (by omega : base + 2 * e₁ ≠ base + 2 * e₁ + 1), Function.update_self]
          rw [hcur1, hcur2, hpref_succ]; ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
        · have hne1 : base + 2 * e' ≠ base + 2 * e₁ + 1 := by omega
          have hne2 : base + 2 * e' ≠ base + 2 * e₁ := by omega
          have hne3 : base + 2 * e' + 1 ≠ base + 2 * e₁ + 1 := by omega
          have hne4 : base + 2 * e' + 1 ≠ base + 2 * e₁ := by omega
          simp only [μ3, Function.update_of_ne hne1, Function.update_of_ne hne2,
            Function.update_of_ne hne3, Function.update_of_ne hne4]
          rw [hdone e' he']
          have hps_ne : sr2lcsX_slice μ L_VAL lo xi jVal (m + 1) e' = sr2lcsX_slice μ L_VAL lo xi jVal m e' := by
            unfold sr2lcsX_slice; rw [Finset.sum_range_succ]
            have : (-(((μ (L_VAL + (lo + m))).toNat : ZMod (2 ^ w))) + xi).val ≠ e' := fun h => heq h.symm
            simp [this]
          rw [hps_ne]
      · simp only [μ3, Function.update_of_ne (by omega : a ≠ base + 2 * e₁ + 1),
          Function.update_of_ne (by omega : a ≠ base + 2 * e₁)]
        exact hpres a ha
  case dP =>
    intro ⟨locf, μf⟩ hI
    have h29f := hI.2.2.1; have h30f := hI.2.2.2.1; dsimp only at h29f h30f
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp only [Cond.Holds, Expr.val, h29f, h30f]; omega, hI⟩

set_option maxHeartbeats 1200000 in
/-- **Exact Light-RAM Specification of `srPackCyclicXBody`** in `O(|X| + |L|)` steps. -/
theorem sr2lcsX_ends {lim : Limits} {Prog : Program}
    {dp nB numI nJ w nP nBin nRow nMid nAB nAC nACU nABU nCU : ℕ}
    {instC : SrListInst nB numI nJ w} {μ₀ μ : ℕ → ℤ}
    (csr : SrListCsr instC μ₀) (inst : SrListInst nB numI nJ w)
    (hLV_mem : ∀ p < csr.lOff (nB * nJ), μ (csr.L_VAL + p) = μ₀ (csr.L_VAL + p))
    (hLO_mem : ∀ idx ≤ nB * nJ, μ (csr.L_OFF + idx) = (csr.lOff idx : ℤ))
    (hL_val : ∀ p < csr.lOff (nB * nJ), 0 ≤ μ₀ (csr.L_VAL + p) ∧ μ₀ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (donors : List (Fin nB × Fin nJ)) (hnd : donors.Nodup)
    (hen : ∀ bj : Fin nB × Fin nJ, bj ∈ donors ↔ (inst.L bj.1 bj.2).Nonempty)
    (hL' : ∀ bj ∈ donors, inst.L bj.1 bj.2 = instC.L bj.1 bj.2)
    {POOL POINT_BIN POINT_ROW POINT_PHASE LEFT_MID DONORS ROW_QUOT MID_QUOT MID_REM X_OUT : ℕ}
    (hnAB : 0 < nAB) (hnAC : 0 < nAC) (hnACU : 0 < nACU) (hnABU : 0 < nABU) (hnCU : 0 < nCU)
    (hnBin : nBin ≤ nACU) (hnMid : nMid ≤ nAB * nABU) (hnRow : nRow ≤ nAC * nCU)
    (hPOOL : ∀ j : Fin nJ, μ (POOL + j.val) = ((pool j).val : ℤ))
    (hPB : ∀ (b : Fin nB) (a : Fin nP), μ (POINT_BIN + b.val * nP + a.val) = ((pointBin (b, a)).val : ℤ))
    (hPR : ∀ (b : Fin nB) (a : Fin nP), μ (POINT_ROW + b.val * nP + a.val) = ((pointFullRow (b, a)).val : ℤ))
    (hPP : ∀ (b : Fin nB) (a : Fin nP), μ (POINT_PHASE + b.val * nP + a.val) = ((pointPhase (b, a)).val : ℤ))
    (hLM : ∀ (b : Fin nB) (j : Fin nJ), μ (LEFT_MID + b.val * nJ + j.val) = ((leftMiddle b j).val : ℤ))
    (hDON : ∀ k (hk : k < donors.length),
      μ (DONORS + 2 * k) = ((donors[k]'hk).1.val : ℤ) ∧ μ (DONORS + 2 * k + 1) = ((donors[k]'hk).2.val : ℤ))
    (hRQ : ∀ row < nRow, μ (ROW_QUOT + row) = ((row / nCU : ℕ) : ℤ))
    (hMQ : ∀ mid < nMid, μ (MID_QUOT + mid) = ((mid / nABU : ℕ) : ℤ))
    (hMR : ∀ mid < nMid, μ (MID_REM + mid) = ((mid % nABU : ℕ) : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw2 : (2 : ℤ) ≤ lim.word)
    (hQ2_w : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hP_sp : POOL + nJ ≤ lim.space) (hPB_sp : POINT_BIN + nB * nP ≤ lim.space)
    (hPR_sp : POINT_ROW + nB * nP ≤ lim.space) (hPP_sp : POINT_PHASE + nB * nP ≤ lim.space)
    (hLV_sp : csr.L_VAL + csr.lOff (nB * nJ) ≤ lim.space) (hLO_sp : csr.L_OFF + nB * nJ + 1 ≤ lim.space)
    (hLM_sp : LEFT_MID + nB * nJ ≤ lim.space) (hDON_sp : DONORS + 2 * donors.length ≤ lim.space)
    (hRQ_sp : ROW_QUOT + nRow ≤ lim.space) (hMQ_sp : MID_QUOT + nMid ≤ lim.space)
    (hMR_sp : MID_REM + nMid ≤ lim.space)
    (hX_sp : X_OUT + nAB * nAC * nACU * nABU * (2 * 2 ^ w) ≤ lim.space)
    (hdisj : ∀ a, X_OUT ≤ a → a < X_OUT + nAB * nAC * nACU * nABU * (2 * 2 ^ w) →
      (a < POOL ∨ POOL + nJ ≤ a) ∧ (a < POINT_BIN ∨ POINT_BIN + nB * nP ≤ a) ∧
      (a < POINT_ROW ∨ POINT_ROW + nB * nP ≤ a) ∧ (a < POINT_PHASE ∨ POINT_PHASE + nB * nP ≤ a) ∧
      (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (nB * nJ) ≤ a) ∧ (a < csr.L_OFF ∨ csr.L_OFF + nB * nJ + 1 ≤ a) ∧
      (a < LEFT_MID ∨ LEFT_MID + nB * nJ ≤ a) ∧ (a < DONORS ∨ DONORS + 2 * donors.length ≤ a) ∧
      (a < ROW_QUOT ∨ ROW_QUOT + nRow ≤ a) ∧ (a < MID_QUOT ∨ MID_QUOT + nMid ≤ a) ∧
      (a < MID_REM ∨ MID_REM + nMid ≤ a))
    (hbd : ∀ ac (bin : Fin nBin) (mid : Fin nMid) (e₁ : ℕ),
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle nCU ac bin mid e₁).1 ≤ lim.word ∧
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle nCU ac bin mid e₁).2 ≤ lim.word) :
    let Q := 2 ^ w
    let lenX := nAB * nAC * nACU * nABU * (2 * Q)
    Ends lim Prog dp srPackCyclicXBody
      ⟨frame [(nAB : ℤ), nAC, nACU, nABU, Q, nP, nJ, donors.length,
              POOL, POINT_BIN, POINT_ROW, POINT_PHASE, csr.L_VAL, csr.L_OFF,
              LEFT_MID, DONORS, ROW_QUOT, MID_QUOT, MID_REM, X_OUT], μ⟩
      (srPackCyclicXSteps nAB nAC nACU nABU Q donors.length
        ((donors.map fun bj => (instC.L bj.1 bj.2).card).sum)) fun σ =>
        σ.loc 0 = (lenX : ℤ) ∧
        (∀ ab < nAB, ∀ ac < nAC, ∀ acu < nACU, ∀ abu < nABU, ∀ e₁ < Q,
          let idx := (((ab * nAC + ac) * nACU + acu) * nABU + abu) * (2 * Q) + 2 * e₁
          (σ.mem (X_OUT + idx), σ.mem (X_OUT + idx + 1)) =
            if h : acu < nBin ∧ ab * nABU + abu < nMid then
              srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                nCU ac ⟨acu, h.1⟩ ⟨ab * nABU + abu, h.2⟩ e₁
            else (0, 0)) ∧
        (∀ a, a < X_OUT ∨ X_OUT + lenX ≤ a → σ.mem a = μ a) := by
  dsimp only; unfold srPackCyclicXBody srPackCyclicXSteps
  let Q := 2 ^ w; have hQ_pos : 0 < Q := Nat.two_pow_pos w
  set lenX := nAB * nAC * nACU * nABU * (2 * Q)
  let initL : List ℤ := [(nAB : ℤ), nAC, nACU, nABU, Q, nP, nJ, donors.length,
    POOL, POINT_BIN, POINT_ROW, POINT_PHASE, csr.L_VAL, csr.L_OFF,
    LEFT_MID, DONORS, ROW_QUOT, MID_QUOT, MID_REM, X_OUT]
  have hprod1 : nAB * nAC ≤ lenX := by
    have : 1 ≤ nACU * nABU * (2 * Q) := Nat.mul_pos (Nat.mul_pos hnACU hnABU) (by omega)
    simpa [lenX, mul_assoc] using Nat.mul_le_mul_left (nAB * nAC) this
  have hprod2 : nAB * nAC * nACU ≤ lenX := by
    have : 1 ≤ nABU * (2 * Q) := Nat.mul_pos hnABU (by omega)
    simpa [lenX, mul_assoc] using Nat.mul_le_mul_left (nAB * nAC * nACU) this
  have hprod3 : nAB * nAC * nACU * nABU ≤ lenX := Nat.le_mul_of_pos_right _ (by omega : 0 < 2 * Q)
  have hprod1_z : (nAB : ℤ) * nAC ≤ lenX := by exact_mod_cast hprod1
  have hprod2_z : (nAB : ℤ) * nAC * nACU ≤ lenX := by exact_mod_cast hprod2
  have hprod3_z : (nAB : ℤ) * nAC * nACU * nABU ≤ lenX := by exact_mod_cast hprod3
  have hprod1_nn : (0 : ℤ) ≤ (nAB : ℤ) * nAC := by positivity
  have hprod2_nn : (0 : ℤ) ≤ (nAB : ℤ) * nAC * nACU := by positivity
  have hprod3_nn : (0 : ℤ) ≤ (nAB : ℤ) * nAC * nACU * nABU := by positivity
  have h2w_nn : (0 : ℤ) ≤ (2 ^ w : ℤ) := by positivity
  have hQ2_z : (2 : ℤ) * (2 ^ w : ℤ) ≤ lim.word := by exact_mod_cast hQ2_w
  have hlenX_z : (nAB : ℤ) * nAC * nACU * nABU * (2 * (2 ^ w : ℤ)) = (lenX : ℤ) := by dsimp only [lenX, Q]; push_cast; ring
  refine sr_setToThen (lenX : ℤ) ?_
    (by simp [initL, frame, Expr.Safe, Expr.val, Op.eval, abs_le, hlenX_z]; omega)
    (by simp only [Expr.cost]; omega)
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega) (by simp only [Expr.cost]; omega)
  let Iz (i : ℕ) (σ : State) : Prop :=
    i ≤ lenX ∧ (∀ r < 20, σ.loc r = frame initL r) ∧ σ.loc 20 = (lenX : ℤ) ∧ σ.loc 21 = (i : ℤ) ∧
    (∀ j < i, σ.mem (X_OUT + j) = 0) ∧ (∀ a, a < X_OUT ∨ X_OUT + lenX ≤ a → σ.mem a = μ a)
  refine Ends.pieceThen (T₁ := lenX * 26 + 6) (R := Iz lenX)
    ((Ends.whileConst (Q := Iz lenX) Iz lenX 20 ?sZ ?rZ ?dZ
      (by have h1 : lenX * (3 + 1 + 20) ≤ lenX * 26 := Nat.mul_le_mul_left _ (by omega)
          simp only [Cond.cost, Expr.cost]; omega)).mono le_rfl (fun _ h => h)) ?_
    (by simp only [Expr.cost]; omega)
  case sZ =>
    exact ⟨Nat.zero_le _, fun r hr => by dsimp only; rw [Function.update_of_ne (by omega : r ≠ 21), Function.update_of_ne (by omega : r ≠ 20)],
      by simp, by simp, fun _ h => by omega, fun _ _ => rfl⟩
  case rZ =>
    intro i ⟨loci, μi⟩ hi ⟨_, hloc, h20, h21, hdone, hpres⟩; dsimp only at hloc h20 h21 hdone hpres
    have h19i : loci 19 = (X_OUT : ℤ) := by simpa [initL, frame] using hloc 19 (by omega)
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h21, h20]; omega, ?_⟩
    refine sr_storeToThen (X_OUT + i) 0 ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, h19i, h21, abs_le]; omega) (by simp only [Expr.cost]; omega)
    refine Ends.setLast ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, h21, abs_le]; omega) (by simp only [Expr.cost]; omega)
    refine ⟨hi, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 21), hloc r hr],
      by simp [h20], by simp [Expr.val, Op.eval, h21], fun j hj => by
        dsimp only; by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne (by omega)]; exact hdone j (by omega),
      fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres a ha⟩
  case dZ =>
    intro ⟨locf, μf⟩ hI
    have h20f := hI.2.2.1; have h21f := hI.2.2.2.1; dsimp only at h20f h21f
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp only [Cond.Holds, Expr.val, h20f, h21f]; omega, hI⟩
  rintro ⟨locZ, μZ⟩ ⟨_, hlocZ, _, _, hZ0, hZpres⟩; dsimp only at hlocZ hZ0 hZpres
  have hmono_lOff : ∀ a b_, a ≤ b_ → b_ ≤ nB * nJ → csr.lOff a ≤ csr.lOff b_ := by
    intro a b_ hab hb; induction b_ with
    | zero => rw [Nat.eq_zero_of_le_zero hab]
    | succ b_ ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (ih (by omega) (by omega)) (csr.hlOff_mono b_ (by omega))
  let sliceLen (k : ℕ) : ℕ :=
    if hk : k < donors.length then
      let bj := donors[k]'hk; let idx := bj.1.val * nJ + bj.2.val
      csr.lOff (idx + 1) - csr.lOff idx
    else 0
  have hsum_sliceLen : ∑ k ∈ Finset.range donors.length, sliceLen k =
      (donors.map fun bj => (instC.L bj.1 bj.2).card).sum := by
    rw [← sr2lcsX_sum_range_map (fun bj : Fin nB × Fin nJ => (instC.L bj.1 bj.2).card) donors]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    simp only [sliceLen, dif_pos hk']
    exact sr2lcsX_lcard csr hL_val _ _
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega) (by simp only [Expr.cost]; omega)
  let Id (k : ℕ) (σ : State) : Prop :=
    k ≤ donors.length ∧ (∀ r < 20, σ.loc r = frame initL r) ∧ σ.loc 20 = (k : ℤ) ∧
    (∀ ab < nAB, ∀ ac < nAC, ∀ acu < nACU, ∀ abu < nABU, ∀ e₁ < Q,
      let idx := (((ab * nAC + ac) * nACU + acu) * nABU + abu) * (2 * Q) + 2 * e₁
      (σ.mem (X_OUT + idx), σ.mem (X_OUT + idx + 1)) =
        srCyclicDonorPref inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors k ac acu ab abu e₁) ∧
    (∀ a, a < X_OUT ∨ X_OUT + lenX ≤ a → σ.mem a = μ a)
  let stepCost (k : ℕ) : ℕ := 170 + sliceLen k * 100
  have hsum_step : ∑ k ∈ Finset.range donors.length, (3 + 1 + stepCost k) + (3 + 1) ≤
      180 * donors.length + 100 * (donors.map fun bj => (instC.L bj.1 bj.2).card).sum + 10 := by
    have h1 : ∑ k ∈ Finset.range donors.length, (3 + 1 + stepCost k) =
        174 * donors.length + 100 * ∑ k ∈ Finset.range donors.length, sliceLen k := by
      simp only [stepCost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.sum_mul, mul_comm _ 100, Finset.mul_sum]; omega
    rw [h1]; omega
  refine Ends.pieceThen (T₁ := 180 * donors.length + 100 * (donors.map fun bj => (instC.L bj.1 bj.2).card).sum + 10) (R := Id donors.length)
    ((Ends.while (Q := Id donors.length) Id donors.length stepCost ?sD ?rD ?dD).mono
      (by simp only [Cond.cost, Expr.cost]; exact hsum_step) (fun _ h => h)) ?_
    (by simp only [Expr.cost]; omega)
  case sD =>
    refine ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 20), hlocZ r hr],
      by simp, fun ab hab ac hac acu hacu abu habu e₁ he₁ => ?_, hZpres⟩
    have h1 : ab * nAC + ac < nAB * nAC := by have := Nat.mul_le_mul_right nAC hab; rw [Nat.succ_mul] at this; omega
    have h2 : (ab * nAC + ac) * nACU + acu < nAB * nAC * nACU := by have := Nat.mul_le_mul_right nACU h1; rw [Nat.succ_mul] at this; omega
    have h3 : ((ab * nAC + ac) * nACU + acu) * nABU + abu < nAB * nAC * nACU * nABU := by
      have := Nat.mul_le_mul_right nABU h2; rw [Nat.succ_mul] at this; omega
    have hidx : (((ab * nAC + ac) * nACU + acu) * nABU + abu) * (2 * Q) + 2 * e₁ + 1 < lenX := by
      have := Nat.mul_le_mul_right (2 * Q) h3; rw [Nat.succ_mul] at this; dsimp only [lenX]; omega
    dsimp only; rw [hZ0 _ (by omega), show X_OUT + ((((ab * nAC + ac) * nACU + acu) * nABU + abu) * (2 * Q) + 2 * e₁) + 1 =
      X_OUT + ((((ab * nAC + ac) * nACU + acu) * nABU + abu) * (2 * Q) + 2 * e₁ + 1) by omega, hZ0 _ hidx, sr2lcsX_pref_zero]
  case rD =>
    intro k ⟨lock, μk⟩ hk ⟨_, hlock, h20k, hdone, hpres⟩; dsimp only at hlock h20k hdone hpres
    have h0k : lock 0 = (nAB : ℤ) := by simpa [initL, frame] using hlock 0 (by omega)
    have h1k : lock 1 = (nAC : ℤ) := by simpa [initL, frame] using hlock 1 (by omega)
    have h2k : lock 2 = (nACU : ℤ) := by simpa [initL, frame] using hlock 2 (by omega)
    have h3k : lock 3 = (nABU : ℤ) := by simpa [initL, frame] using hlock 3 (by omega)
    have h4k : lock 4 = (Q : ℤ) := by simpa [initL, frame] using hlock 4 (by omega)
    have h5k : lock 5 = (nP : ℤ) := by simpa [initL, frame] using hlock 5 (by omega)
    have h6k : lock 6 = (nJ : ℤ) := by simpa [initL, frame] using hlock 6 (by omega)
    have h7k : lock 7 = (donors.length : ℤ) := by simpa [initL, frame] using hlock 7 (by omega)
    have h8k : lock 8 = (POOL : ℤ) := by simpa [initL, frame] using hlock 8 (by omega)
    have h9k : lock 9 = (POINT_BIN : ℤ) := by simpa [initL, frame] using hlock 9 (by omega)
    have h10k : lock 10 = (POINT_ROW : ℤ) := by simpa [initL, frame] using hlock 10 (by omega)
    have h11k : lock 11 = (POINT_PHASE : ℤ) := by simpa [initL, frame] using hlock 11 (by omega)
    have h12k : lock 12 = (csr.L_VAL : ℤ) := by simpa [initL, frame] using hlock 12 (by omega)
    have h13k : lock 13 = (csr.L_OFF : ℤ) := by simpa [initL, frame] using hlock 13 (by omega)
    have h14k : lock 14 = (LEFT_MID : ℤ) := by simpa [initL, frame] using hlock 14 (by omega)
    have h15k : lock 15 = (DONORS : ℤ) := by simpa [initL, frame] using hlock 15 (by omega)
    have h16k : lock 16 = (ROW_QUOT : ℤ) := by simpa [initL, frame] using hlock 16 (by omega)
    have h17k : lock 17 = (MID_QUOT : ℤ) := by simpa [initL, frame] using hlock 17 (by omega)
    have h18k : lock 18 = (MID_REM : ℤ) := by simpa [initL, frame] using hlock 18 (by omega)
    have h19k : lock 19 = (X_OUT : ℤ) := by simpa [initL, frame] using hlock 19 (by omega)
    set bj := donors[k]'hk; set b := bj.1; set j := bj.2
    set a := pool j; set pt := b.val * nP + a.val
    set bin := pointBin (b, a); set row := pointFullRow (b, a); set xi := pointPhase (b, a)
    set bjIdx := b.val * nJ + j.val; set mid := leftMiddle b j
    set ac := row.val / nCU; set ab := mid.val / nABU; set abu := mid.val % nABU
    have hpt_lt : pt < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
    have hbj_lt : bjIdx < nB * nJ := by have := Nat.mul_le_mul_right nJ b.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
    have hac_lt : ac < nAC := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le row.isLt hnRow)
    have hab_lt : ab < nAB := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le mid.isLt hnMid)
    have habu_lt : abu < nABU := Nat.mod_lt _ hnABU
    have hbin_lt : bin.val < nACU := lt_of_lt_of_le bin.isLt hnBin
    have hflat_lt : ((ab * nAC + ac) * nACU + bin.val) * nABU + abu < nAB * nAC * nACU * nABU := by
      have h1 : ab * nAC + ac < nAB * nAC := by have := Nat.mul_le_mul_right nAC hab_lt; rw [Nat.succ_mul] at this; omega
      have h2 : (ab * nAC + ac) * nACU + bin.val < nAB * nAC * nACU := by have := Nat.mul_le_mul_right nACU h1; rw [Nat.succ_mul] at this; omega
      have h3 := Nat.mul_le_mul_right nABU h2; rw [Nat.succ_mul] at h3; omega
    set baseOff := (((ab * nAC + ac) * nACU + bin.val) * nABU + abu) * (2 * Q)
    have hbase_sp : X_OUT + baseOff + 2 * Q ≤ lim.space := by
      have h1 := Nat.mul_le_mul_right (2 * Q) hflat_lt; rw [Nat.succ_mul] at h1; dsimp only [lenX] at hX_sp; omega
    set lo := csr.lOff bjIdx; set hi := csr.lOff (bjIdx + 1)
    have hlo_le : lo ≤ hi := csr.hlOff_mono bjIdx hbj_lt
    have hhi_le : hi ≤ csr.lOff (nB * nJ) := hmono_lOff (bjIdx + 1) (nB * nJ) (by omega) le_rfl
    have hout : ∀ addr, ¬ (X_OUT ≤ addr ∧ addr < X_OUT + lenX) → μk addr = μ addr := fun addr h => hpres addr (by omega)
    have hμ_don0 : μk (DONORS + 2 * k) = (b.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.2.2.2.1; omega)]; exact (hDON k hk).1
    have hμ_don1 : μk (DONORS + 2 * k + 1) = (j.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.2.2.2.1; omega)]; exact (hDON k hk).2
    have hμ_pool : μk (POOL + j.val) = (a.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).1; have := j.isLt; omega)]; exact hPOOL j
    have hμ_pb : μk (POINT_BIN + pt) = (bin.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.1; omega)]; simpa [pt, add_assoc] using hPB b a
    have hμ_pr : μk (POINT_ROW + pt) = (row.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.1; omega)]; simpa [pt, add_assoc] using hPR b a
    have hμ_pp : μk (POINT_PHASE + pt) = (xi.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.1; omega)]; simpa [pt, add_assoc] using hPP b a
    have hμ_lo : μk (csr.L_OFF + bjIdx) = (lo : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.2.1; omega)]; exact hLO_mem bjIdx (by omega)
    have hμ_hi : μk (csr.L_OFF + bjIdx + 1) = (hi : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.2.1; omega)]; simpa [add_assoc] using hLO_mem (bjIdx + 1) (by omega)
    have hμ_lm : μk (LEFT_MID + bjIdx) = (mid.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.2.2.1; omega)]; simpa [bjIdx, add_assoc] using hLM b j
    have hμ_rq : μk (ROW_QUOT + row.val) = (ac : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.2.2.2.2.1; have := row.isLt; omega)]; exact hRQ row.val row.isLt
    have hμ_mq : μk (MID_QUOT + mid.val) = (ab : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.2.2.2.2.2.1; have := mid.isLt; omega)]; exact hMQ mid.val mid.isLt
    have hμ_mr : μk (MID_REM + mid.val) = (abu : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.2.2.2.2.2.2; have := mid.isLt; omega)]; exact hMR mid.val mid.isLt
    have hsl_eq : sliceLen k = hi - lo := by simp [sliceLen, hk]; rfl
    have hto_add : ∀ x y : ℕ, ((x : ℤ) + (y : ℤ)).toNat = x + y := fun x y => by omega
    have hto_add1 : ∀ x y : ℕ, ((x : ℤ) + (y : ℤ) + 1).toNat = x + y + 1 := fun x y => by omega
    have hto_2 : ∀ x y : ℕ, ((x : ℤ) + 2 * (y : ℤ)).toNat = x + 2 * y := fun x y => by omega
    have hto_21 : ∀ x y : ℕ, ((x : ℤ) + 2 * (y : ℤ) + 1).toNat = x + 2 * y + 1 := fun x y => by omega
    have hbp_z : (b.val : ℤ) * nP ≤ nB * nP := by exact_mod_cast (show b.val * nP ≤ nB * nP from Nat.mul_le_mul_right nP (le_of_lt b.isLt))
    have hbj_z : (b.val : ℤ) * nJ ≤ nB * nJ := by exact_mod_cast (show b.val * nJ ≤ nB * nJ from Nat.mul_le_mul_right nJ (le_of_lt b.isLt))
    have hab1_z : (ab : ℤ) * nAC + ac ≤ nAB * nAC := by
      have : ab * nAC + ac < nAB * nAC := by have := Nat.mul_le_mul_right nAC hab_lt; rw [Nat.succ_mul] at this; omega
      exact_mod_cast le_of_lt this
    have hab2_z : ((ab : ℤ) * nAC + ac) * nACU + bin.val ≤ nAB * nAC * nACU := by
      have h1 : ab * nAC + ac < nAB * nAC := by have := Nat.mul_le_mul_right nAC hab_lt; rw [Nat.succ_mul] at this; omega
      have h2 : (ab * nAC + ac) * nACU + bin.val < nAB * nAC * nACU := by have := Nat.mul_le_mul_right nACU h1; rw [Nat.succ_mul] at this; omega
      exact_mod_cast le_of_lt h2
    have hab3_z : (((ab : ℤ) * nAC + ac) * nACU + bin.val) * nABU + abu ≤ nAB * nAC * nACU * nABU := by exact_mod_cast le_of_lt hflat_lt
    have hab4_z : ((((ab : ℤ) * nAC + ac) * nACU + bin.val) * nABU + abu) * (2 * (2 ^ w : ℤ)) = (baseOff : ℤ) := by
      dsimp only [baseOff, Q]; push_cast; ring
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h20k, h7k]; omega, ?_⟩
    refine sr_setToThen (b.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h15k, h20k, hto_2, hμ_don0, abs_le]; omega) (by simp only [Expr.cost, stepCost]; omega)
    refine sr_setToThen (j.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h15k, h20k, hto_21, hμ_don1, abs_le]; omega) (by simp only [Expr.cost, stepCost]; omega)
    refine sr_setToThen (a.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h8k, hto_add, hμ_pool, abs_le]; have := j.isLt; omega) (by simp only [Expr.cost, stepCost]; omega)
    refine sr_setToThen (pt : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, h5k, pt, abs_le]; omega) (by simp only [Expr.cost, stepCost]; omega)
    refine sr_setToThen (bin.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h9k, hto_add, hμ_pb, abs_le]; omega) (by simp only [Expr.cost, stepCost]; omega)
    refine sr_setToThen (row.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h10k, hto_add, hμ_pr, abs_le]; omega) (by simp only [Expr.cost, stepCost]; omega)
    refine sr_setToThen (xi.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h11k, hto_add, hμ_pp, abs_le]; omega) (by simp only [Expr.cost, stepCost]; omega)
    refine sr_setToThen (bjIdx : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, h6k, bjIdx, abs_le]; omega) (by simp only [Expr.cost, stepCost]; omega)
    refine sr_setToThen (lo : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h13k, hto_add, hμ_lo, abs_le]; omega) (by simp only [Expr.cost, stepCost]; omega)
    refine sr_setToThen (hi : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h13k, hto_add1, hμ_hi, abs_le]; omega) (by simp only [Expr.cost, stepCost]; omega)
    refine sr_setToThen (mid.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h14k, hto_add, hμ_lm, abs_le]; omega) (by simp only [Expr.cost, stepCost]; omega)
    refine sr_setToThen (ac : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h16k, hto_add, hμ_rq, abs_le]; have := row.isLt; omega) (by simp only [Expr.cost, stepCost]; omega)
    refine sr_setToThen (ab : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h17k, hto_add, hμ_mq, abs_le]; have := mid.isLt; omega) (by simp only [Expr.cost, stepCost]; omega)
    refine sr_setToThen (abu : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h18k, hto_add, hμ_mr, abs_le]; have := mid.isLt; omega) (by simp only [Expr.cost, stepCost]; omega)
    have hac_nn : (0 : ℤ) ≤ (ac : ℤ) := Int.natCast_nonneg _
    have hbin_nn : (0 : ℤ) ≤ (bin.val : ℤ) := Int.natCast_nonneg _
    have habu_nn : (0 : ℤ) ≤ (abu : ℤ) := Int.natCast_nonneg _
    have hnn_ab : (0 : ℤ) ≤ (ab : ℤ) * nAC := by positivity
    have hnn_ab2 : (0 : ℤ) ≤ ((ab : ℤ) * nAC + ac) * nACU := by positivity
    have hnn_ab3 : (0 : ℤ) ≤ (((ab : ℤ) * nAC + ac) * nACU + bin.val) * nABU := by positivity
    have hab1_w : (ab : ℤ) * nAC ≤ lim.word := by
      have : ab * nAC ≤ lenX := le_trans (Nat.mul_le_mul_right nAC (le_of_lt hab_lt)) hprod1
      exact_mod_cast le_trans (Int.ofNat_le.mpr (le_trans this (by omega))) hsw
    have hab2_w : ((ab : ℤ) * nAC + ac) * nACU ≤ lim.word := by
      have h1 : ab * nAC + ac < nAB * nAC := by have := Nat.mul_le_mul_right nAC hab_lt; rw [Nat.succ_mul] at this; omega
      have h2 : (ab * nAC + ac) * nACU ≤ lenX := le_trans (Nat.mul_le_mul_right nACU (le_of_lt h1)) hprod2
      exact_mod_cast le_trans (Int.ofNat_le.mpr (le_trans h2 (by omega))) hsw
    have hab3_w : (((ab : ℤ) * nAC + ac) * nACU + bin.val) * nABU ≤ lim.word := by
      have h1 : ab * nAC + ac < nAB * nAC := by have := Nat.mul_le_mul_right nAC hab_lt; rw [Nat.succ_mul] at this; omega
      have h2 : (ab * nAC + ac) * nACU + bin.val < nAB * nAC * nACU := by have := Nat.mul_le_mul_right nACU h1; rw [Nat.succ_mul] at this; omega
      have h3 : ((ab * nAC + ac) * nACU + bin.val) * nABU ≤ lenX := le_trans (Nat.mul_le_mul_right nABU (le_of_lt h2)) hprod3
      exact_mod_cast le_trans (Int.ofNat_le.mpr (le_trans h3 (by omega))) hsw
    refine sr_setToThen ((X_OUT + baseOff : ℕ) : ℤ) ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, h19k, h1k, h2k, h3k, h4k, Q, hab4_z, abs_le, -abs_mul]; omega)
      (by simp only [Expr.cost, stepCost]; omega)
    have hL_val_k : ∀ p, lo ≤ p → p < hi → 0 ≤ μk (csr.L_VAL + p) ∧ μk (csr.L_VAL + p) < (Q : ℤ) := by
      intro p h1 h2; rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.1; omega), hLV_mem p (by omega)]; exact hL_val p (by omega)
    have hslice_eq : ∀ e₁ < Q,
        sr2lcsX_slice μk csr.L_VAL lo xi j.val (hi - lo) e₁ =
        ∑ _l ∈ (inst.L b j).filter (fun l => (-l + xi).val = e₁), ((1 : ℤ), (j.val : ℤ)) := by
      intro e₁ _
      have hcongr : sr2lcsX_slice μk csr.L_VAL lo xi j.val (hi - lo) e₁ =
          sr2lcsX_slice μ₀ csr.L_VAL lo xi j.val (hi - lo) e₁ := by
        unfold sr2lcsX_slice; refine Finset.sum_congr rfl fun t ht => ?_
        have ht' := Finset.mem_range.mp ht; rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.1; omega), hLV_mem _ (by omega)]
      rw [hcongr, sr2lcsX_slice_full csr hL_val b j xi e₁, hL' bj (List.getElem_mem hk)]
    have hwb_cell : ∀ e₁ < Q,
        0 ≤ μk (X_OUT + baseOff + 2 * e₁) ∧
        μk (X_OUT + baseOff + 2 * e₁) + (sr2lcsX_slice μk csr.L_VAL lo xi j.val (hi - lo) e₁).1 ≤ lim.word ∧
        0 ≤ μk (X_OUT + baseOff + 2 * e₁ + 1) ∧
        μk (X_OUT + baseOff + 2 * e₁ + 1) + (sr2lcsX_slice μk csr.L_VAL lo xi j.val (hi - lo) e₁).2 ≤ lim.word := by
      intro e₁ he₁
      have hcur := hdone ab hab_lt ac hac_lt bin.val hbin_lt abu habu_lt e₁ he₁
      have hcur1 : μk (X_OUT + (baseOff + 2 * e₁)) =
          (srCyclicDonorPref inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors k ac bin.val ab abu e₁).1 :=
        congrArg Prod.fst hcur
      have hcur2 : μk (X_OUT + (baseOff + 2 * e₁) + 1) =
          (srCyclicDonorPref inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors k ac bin.val ab abu e₁).2 :=
        congrArg Prod.snd hcur
      have haddr : X_OUT + baseOff + 2 * e₁ = X_OUT + (baseOff + 2 * e₁) := by omega
      rw [haddr, hcur1, hcur2, hslice_eq e₁ he₁]
      have hsucc := sr2lcsX_pref_succ inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors hk ac bin.val ab abu e₁
      have hcond_self : (pointBin (b, pool j)).val = bin.val ∧ (pointFullRow (b, pool j)).val / nCU = ac ∧
          (leftMiddle b j).val / nABU = ab ∧ (leftMiddle b j).val % nABU = abu := ⟨rfl, rfl, rfl, rfl⟩
      simp only [bj, b, j, hcond_self, and_self, ↓reduceIte] at hsucc
      have hle_k := sr2lcsX_pref_le inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors (le_of_lt hk) ac bin.val ab abu e₁
      have hle_k1 := sr2lcsX_pref_le inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors (Nat.succ_le_of_lt hk) ac bin.val ab abu e₁
      have hmid_eq : ab * nABU + abu = mid.val := by dsimp only [ab, abu]; rw [mul_comm, Nat.div_add_mod]
      have hfull := sr2lcsX_pref_full inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors hnd hen hnABU (ac := ac) (e₁ := e₁) bin.isLt (by rw [hmid_eq]; exact mid.isLt) habu_lt
      have hbd' := hbd ac bin ⟨ab * nABU + abu, by rw [hmid_eq]; exact mid.isLt⟩ e₁
      have hs1 := congrArg Prod.fst hsucc; have hs2 := congrArg Prod.snd hsucc
      simp only [Prod.fst_add] at hs1; simp only [Prod.snd_add] at hs2
      have hf1 := congrArg Prod.fst hfull; have hf2 := congrArg Prod.snd hfull
      exact ⟨hle_k.1, by linarith [hle_k1.2.1, hbd'.1], hle_k.2.2.1, by linarith [hle_k1.2.2.2, hbd'.2]⟩
    have hbase_le : baseOff + 2 * Q ≤ lenX := by
      have h1 := Nat.mul_le_mul_right (2 * Q) hflat_lt; rw [Nat.succ_mul] at h1; dsimp only [baseOff, lenX]; omega
    refine Ends.pieceThen (T₁ := (hi - lo) * 100 + 10)
      (sr2lcsX_inner_ends hlo_le hsw hw2 hQ2_w (by omega) hbase_sp
        (fun addr ha1 ha2 => by have := (hdisj addr (by omega) (by omega)).2.2.2.2.1; omega)
        hL_val_k hwb_cell (by simp [h4k, Q]) (by simp [h12k]) (by simp) (by simp) (by simp) (by simp) (by simp))
      ?_ (by simp only [Expr.cost, stepCost, hsl_eq]; omega)
    rintro ⟨loc3, μ3⟩ ⟨hloc3, hX3, hpres3⟩; dsimp only at hloc3 hX3 hpres3
    refine Ends.setLast ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, hloc3 20 (by omega), h20k, abs_le]; omega)
      (by simp only [Expr.cost, stepCost, hsl_eq]; omega)
    refine ⟨hk, fun r hr => by
        dsimp only; rw [Function.update_of_ne (by omega : r ≠ 20), hloc3 r (by omega)]
        simp [Function.update_of_ne (by omega : r ≠ 28), Function.update_of_ne (by omega : r ≠ 24),
          Function.update_of_ne (by omega : r ≠ 26), Function.update_of_ne (by omega : r ≠ 30),
          Function.update_of_ne (by omega : r ≠ 29), Function.update_of_ne (by omega : r ≠ 27),
          Function.update_of_ne (by omega : r ≠ 25), Function.update_of_ne (by omega : r ≠ 23),
          Function.update_of_ne (by omega : r ≠ 22), Function.update_of_ne (by omega : r ≠ 21), hlock r hr],
      by simp [Expr.val, Op.eval, hloc3 20 (by omega), h20k],
      fun ab' hab' ac' hac' acu' hacu' abu' habu' e₁ he₁ => ?_,
      fun addr haddr => by dsimp only; rw [hpres3 addr (by omega)]; exact hpres addr haddr⟩
    dsimp only
    set idx' := (((ab' * nAC + ac') * nACU + acu') * nABU + abu') * (2 * Q)
    rw [sr2lcsX_pref_succ inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors hk ac' acu' ab' abu' e₁]
    by_cases hmatch : acu' = bin.val ∧ ac' = ac ∧ ab' = ab ∧ abu' = abu
    · rcases hmatch with ⟨rfl, rfl, rfl, rfl⟩
      have h1 := hX3 e₁ he₁
      rw [show X_OUT + (idx' + 2 * e₁) = X_OUT + baseOff + 2 * e₁ by omega, h1, hslice_eq e₁ he₁]
      have hprev := hdone ab hab' ac hac' bin.val hacu' abu habu' e₁ he₁
      rw [show X_OUT + baseOff + 2 * e₁ = X_OUT + (baseOff + 2 * e₁) by omega, hprev]
      simp [bj, b, j, a, bin, row, mid, ac, ab, abu, xi]
    · have hne_flat : ((ab' * nAC + ac') * nACU + acu') * nABU + abu' ≠
          ((ab * nAC + ac) * nACU + bin.val) * nABU + abu := by
        intro heq
        have h_abu : abu' = abu := by have := congrArg (· % nABU) heq; simpa [mul_comm _ nABU, Nat.mul_add_mod, Nat.mod_eq_of_lt habu', Nat.mod_eq_of_lt habu_lt] using this
        have h1 : (ab' * nAC + ac') * nACU + acu' = (ab * nAC + ac) * nACU + bin.val := by have := congrArg (· / nABU) heq; simpa [mul_comm _ nABU, Nat.mul_add_div hnABU, Nat.div_eq_of_lt habu', Nat.div_eq_of_lt habu_lt] using this
        have h_acu : acu' = bin.val := by have := congrArg (· % nACU) h1; simpa [mul_comm _ nACU, Nat.mul_add_mod, Nat.mod_eq_of_lt hacu', Nat.mod_eq_of_lt hbin_lt] using this
        have h2 : ab' * nAC + ac' = ab * nAC + ac := by have := congrArg (· / nACU) h1; simpa [mul_comm _ nACU, Nat.mul_add_div hnACU, Nat.div_eq_of_lt hacu', Nat.div_eq_of_lt hbin_lt] using this
        have h_ac : ac' = ac := by have := congrArg (· % nAC) h2; simpa [mul_comm _ nAC, Nat.mul_add_mod, Nat.mod_eq_of_lt hac', Nat.mod_eq_of_lt hac_lt] using this
        have h_ab : ab' = ab := by have := congrArg (· / nAC) h2; simpa [mul_comm _ nAC, Nat.mul_add_div hnAC, Nat.div_eq_of_lt hac', Nat.div_eq_of_lt hac_lt] using this
        exact hmatch ⟨h_acu, h_ac, h_ab, h_abu⟩
      have hne_range : X_OUT + (idx' + 2 * e₁) < X_OUT + baseOff ∨ X_OUT + baseOff + 2 * Q ≤ X_OUT + (idx' + 2 * e₁) := by
        dsimp only [idx', baseOff]; rcases lt_or_gt_of_ne hne_flat with hlt | hgt
        · left; have := Nat.mul_le_mul_right (2 * Q) hlt; rw [Nat.succ_mul] at this; omega
        · right; have := Nat.mul_le_mul_right (2 * Q) hgt; rw [Nat.succ_mul] at this; omega
      have hne_range2 : X_OUT + (idx' + 2 * e₁) + 1 < X_OUT + baseOff ∨ X_OUT + baseOff + 2 * Q ≤ X_OUT + (idx' + 2 * e₁) + 1 := by
        dsimp only [idx', baseOff]; rcases lt_or_gt_of_ne hne_flat with hlt | hgt
        · left; have := Nat.mul_le_mul_right (2 * Q) hlt; rw [Nat.succ_mul] at this; omega
        · right; have := Nat.mul_le_mul_right (2 * Q) hgt; rw [Nat.succ_mul] at this; omega
      rw [hpres3 _ hne_range, hpres3 _ hne_range2, hdone ab' hab' ac' hac' acu' hacu' abu' habu' e₁ he₁]
      have hcond_f : ¬ ((pointBin ((donors[k]'hk).1, pool (donors[k]'hk).2)).val = acu' ∧
          (pointFullRow ((donors[k]'hk).1, pool (donors[k]'hk).2)).val / nCU = ac' ∧
          (leftMiddle (donors[k]'hk).1 (donors[k]'hk).2).val / nABU = ab' ∧
          (leftMiddle (donors[k]'hk).1 (donors[k]'hk).2).val % nABU = abu') := fun hc =>
        hmatch ⟨hc.1.symm, hc.2.1.symm, hc.2.2.1.symm, hc.2.2.2.symm⟩
      simp only [hcond_f, ↓reduceIte, add_zero]
  case dD =>
    intro ⟨locf, μf⟩ hI
    have h7f : locf 7 = (donors.length : ℤ) := by simpa [initL, frame] using hI.2.1 7 (by omega)
    have h20f := hI.2.2.1; dsimp only at h20f
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp only [Cond.Holds, Expr.val, h20f, h7f]; omega, hI⟩
  rintro ⟨locF, μF⟩ ⟨_, hlocF, _, hdoneF, hpresF⟩; dsimp only at hlocF hdoneF hpresF
  have h0F : locF 0 = (nAB : ℤ) := by simpa [initL, frame] using hlocF 0 (by omega)
  have h1F : locF 1 = (nAC : ℤ) := by simpa [initL, frame] using hlocF 1 (by omega)
  have h2F : locF 2 = (nACU : ℤ) := by simpa [initL, frame] using hlocF 2 (by omega)
  have h3F : locF 3 = (nABU : ℤ) := by simpa [initL, frame] using hlocF 3 (by omega)
  have h4F : locF 4 = (Q : ℤ) := by simpa [initL, frame] using hlocF 4 (by omega)
  refine Ends.setLast ?_
    (by simp [Expr.Safe, Expr.val, Op.eval, h0F, h1F, h2F, h3F, h4F, Q, hlenX_z, abs_le, -abs_mul]; omega)
    (by simp only [Expr.cost]; omega)
  refine ⟨by simp [Expr.val, Op.eval, h0F, h1F, h2F, h3F, h4F, Q, hlenX_z],
    fun ab hab ac hac acu hacu abu habu e₁ he₁ => ?_, hpresF⟩
  rw [hdoneF ab hab ac hac acu hacu abu habu e₁ he₁]
  split_ifs with h
  · exact sr2lcsX_pref_full inst pool pointBin pointFullRow pointPhase leftMiddle nCU nABU donors hnd hen hnABU h.1 h.2 habu
  · unfold srCyclicDonorPref; rw [Nat.min_self]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_lt := Finset.mem_range.mp hi; rw [dif_pos hi_lt]
    dsimp only; split_ifs with hc
    · exfalso; apply h
      exact ⟨hc.1 ▸ (pointBin _).isLt, by rw [← hc.2.2.1, ← hc.2.2.2, mul_comm _ nABU, Nat.div_add_mod]; exact (leftMiddle _ _).isLt⟩
    · rfl



/-- The donor slices fit in the CSR: `Σ_{donors} |L(b, j)| ≤ lOff (nB·nJ)` (donors distinct). -/
theorem srCyclicDonor_card_sum_le {nB numI nJ w : ℕ} {inst : SrListInst nB numI nJ w} {μ₀ : ℕ → ℤ}
    (csr : SrListCsr inst μ₀)
    (hL_val : ∀ p < csr.lOff (nB * nJ), 0 ≤ μ₀ (csr.L_VAL + p) ∧ μ₀ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (donors : List (Fin nB × Fin nJ)) (hnd : donors.Nodup) :
    (donors.map fun bj => (inst.L bj.1 bj.2).card).sum ≤ csr.lOff (nB * nJ) := by
  let sliceLen (k : ℕ) : ℕ :=
    if hk : k < donors.length then
      let bj := donors[k]'hk; let idx := bj.1.val * nJ + bj.2.val
      csr.lOff (idx + 1) - csr.lOff idx
    else 0
  have hsum_sliceLen : ∑ k ∈ Finset.range donors.length, sliceLen k ≤ csr.lOff (nB * nJ) := by
    have hbij : ∑ k ∈ Finset.range donors.length, sliceLen k =
        ∑ idx ∈ (Finset.range donors.length).image (fun k =>
            if hk : k < donors.length then (donors[k]'hk).1.val * nJ + (donors[k]'hk).2.val else 0),
          (csr.lOff (idx + 1) - csr.lOff idx) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k hk => ?_; have hk' := Finset.mem_range.mp hk; simp [sliceLen, hk']
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := Finset.mem_range.mp hk₁; have h2 := Finset.mem_range.mp hk₂
        simp only [dif_pos h1, dif_pos h2] at heq
        have hb1 := (donors[k₁]'h1).2.isLt; have hb2 := (donors[k₂]'h2).2.isLt
        have hbj : donors[k₁]'h1 = donors[k₂]'h2 := Prod.ext
          (Fin.ext (by have := congrArg (· / nJ) heq; simpa [mul_comm _ nJ, Nat.mul_add_div (by omega : 0 < nJ), Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2] using this))
          (Fin.ext (by have := congrArg (· % nJ) heq; simpa [mul_comm _ nJ, Nat.mul_add_mod, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] using this))
        exact (List.Nodup.getElem_inj_iff hnd).mp hbj
    rw [hbij]
    have hsub : (Finset.range donors.length).image (fun k =>
          if hk : k < donors.length then (donors[k]'hk).1.val * nJ + (donors[k]'hk).2.val else 0) ⊆
        Finset.range (nB * nJ) := by
      intro idx hidx; rcases Finset.mem_image.mp hidx with ⟨k, hk, rfl⟩
      have hk' := Finset.mem_range.mp hk; rw [dif_pos hk', Finset.mem_range]
      have := Nat.mul_le_mul_right nJ (donors[k]'hk').1.isLt; rw [Nat.succ_mul] at this
      have := (donors[k]'hk').2.isLt; omega
    calc ∑ idx ∈ _, (csr.lOff (idx + 1) - csr.lOff idx)
        ≤ ∑ idx ∈ Finset.range (nB * nJ), (csr.lOff (idx + 1) - csr.lOff idx) := Finset.sum_le_sum_of_subset hsub
      _ = csr.lOff (nB * nJ) := by
          have htele : ∀ m ≤ nB * nJ, ∑ idx ∈ Finset.range m, (csr.lOff (idx + 1) - csr.lOff idx) = csr.lOff m := by
            intro m hm; induction m with
            | zero => simp [csr.hlOff_zero]
            | succ m ih => rw [Finset.sum_range_succ, ih (by omega)]; have := csr.hlOff_mono m (by omega); omega
          exact htele (nB * nJ) le_rfl
  have heq : (donors.map fun bj => (inst.L bj.1 bj.2).card).sum = ∑ k ∈ Finset.range donors.length, sliceLen k := by
    rw [← sr2lcsX_sum_range_map]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    simp only [sliceLen, dif_pos hk']
    exact (sr2lcsX_lcard csr hL_val _ _).symm
  rw [heq]; exact hsum_sliceLen

/-- **Exact Light-RAM Specification of `srPackCyclicXBody`** in `O(|X| + |L|)` steps. -/
theorem srPackCyclicX_ends {lim : Limits} {Prog : Program}
    {dp nB numI nJ w nP nBin nRow nMid nAB nAC nACU nABU nCU : ℕ}
    {inst : SrListInst nB numI nJ w} {μ₀ μ : ℕ → ℤ}
    (csr : SrListCsr inst μ₀)
    (hLV_mem : ∀ p < csr.lOff (nB * nJ), μ (csr.L_VAL + p) = μ₀ (csr.L_VAL + p))
    (hLO_mem : ∀ idx ≤ nB * nJ, μ (csr.L_OFF + idx) = (csr.lOff idx : ℤ))
    (hL_val : ∀ p < csr.lOff (nB * nJ), 0 ≤ μ₀ (csr.L_VAL + p) ∧ μ₀ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (donors : List (Fin nB × Fin nJ)) (hnd : donors.Nodup)
    (hen : ∀ bj : Fin nB × Fin nJ, bj ∈ donors ↔ (inst.L bj.1 bj.2).Nonempty)
    {POOL POINT_BIN POINT_ROW POINT_PHASE LEFT_MID DONORS ROW_QUOT MID_QUOT MID_REM X_OUT : ℕ}
    (hnAB : 0 < nAB) (hnAC : 0 < nAC) (hnACU : 0 < nACU) (hnABU : 0 < nABU) (hnCU : 0 < nCU)
    (hnBin : nBin ≤ nACU) (hnMid : nMid ≤ nAB * nABU) (hnRow : nRow ≤ nAC * nCU)
    (hPOOL : ∀ j : Fin nJ, μ (POOL + j.val) = ((pool j).val : ℤ))
    (hPB : ∀ (b : Fin nB) (a : Fin nP), μ (POINT_BIN + b.val * nP + a.val) = ((pointBin (b, a)).val : ℤ))
    (hPR : ∀ (b : Fin nB) (a : Fin nP), μ (POINT_ROW + b.val * nP + a.val) = ((pointFullRow (b, a)).val : ℤ))
    (hPP : ∀ (b : Fin nB) (a : Fin nP), μ (POINT_PHASE + b.val * nP + a.val) = ((pointPhase (b, a)).val : ℤ))
    (hLM : ∀ (b : Fin nB) (j : Fin nJ), μ (LEFT_MID + b.val * nJ + j.val) = ((leftMiddle b j).val : ℤ))
    (hDON : ∀ k (hk : k < donors.length),
      μ (DONORS + 2 * k) = ((donors[k]'hk).1.val : ℤ) ∧ μ (DONORS + 2 * k + 1) = ((donors[k]'hk).2.val : ℤ))
    (hRQ : ∀ row < nRow, μ (ROW_QUOT + row) = ((row / nCU : ℕ) : ℤ))
    (hMQ : ∀ mid < nMid, μ (MID_QUOT + mid) = ((mid / nABU : ℕ) : ℤ))
    (hMR : ∀ mid < nMid, μ (MID_REM + mid) = ((mid % nABU : ℕ) : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw2 : (2 : ℤ) ≤ lim.word)
    (hQ2_w : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hP_sp : POOL + nJ ≤ lim.space) (hPB_sp : POINT_BIN + nB * nP ≤ lim.space)
    (hPR_sp : POINT_ROW + nB * nP ≤ lim.space) (hPP_sp : POINT_PHASE + nB * nP ≤ lim.space)
    (hLV_sp : csr.L_VAL + csr.lOff (nB * nJ) ≤ lim.space) (hLO_sp : csr.L_OFF + nB * nJ + 1 ≤ lim.space)
    (hLM_sp : LEFT_MID + nB * nJ ≤ lim.space) (hDON_sp : DONORS + 2 * donors.length ≤ lim.space)
    (hRQ_sp : ROW_QUOT + nRow ≤ lim.space) (hMQ_sp : MID_QUOT + nMid ≤ lim.space)
    (hMR_sp : MID_REM + nMid ≤ lim.space)
    (hX_sp : X_OUT + nAB * nAC * nACU * nABU * (2 * 2 ^ w) ≤ lim.space)
    (hdisj : ∀ a, X_OUT ≤ a → a < X_OUT + nAB * nAC * nACU * nABU * (2 * 2 ^ w) →
      (a < POOL ∨ POOL + nJ ≤ a) ∧ (a < POINT_BIN ∨ POINT_BIN + nB * nP ≤ a) ∧
      (a < POINT_ROW ∨ POINT_ROW + nB * nP ≤ a) ∧ (a < POINT_PHASE ∨ POINT_PHASE + nB * nP ≤ a) ∧
      (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (nB * nJ) ≤ a) ∧ (a < csr.L_OFF ∨ csr.L_OFF + nB * nJ + 1 ≤ a) ∧
      (a < LEFT_MID ∨ LEFT_MID + nB * nJ ≤ a) ∧ (a < DONORS ∨ DONORS + 2 * donors.length ≤ a) ∧
      (a < ROW_QUOT ∨ ROW_QUOT + nRow ≤ a) ∧ (a < MID_QUOT ∨ MID_QUOT + nMid ≤ a) ∧
      (a < MID_REM ∨ MID_REM + nMid ≤ a))
    (hbd : ∀ ac (bin : Fin nBin) (mid : Fin nMid) (e₁ : ℕ),
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle nCU ac bin mid e₁).1 ≤ lim.word ∧
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle nCU ac bin mid e₁).2 ≤ lim.word) :
    let Q := 2 ^ w
    let lenX := nAB * nAC * nACU * nABU * (2 * Q)
    Ends lim Prog dp srPackCyclicXBody
      ⟨frame [(nAB : ℤ), nAC, nACU, nABU, Q, nP, nJ, donors.length,
              POOL, POINT_BIN, POINT_ROW, POINT_PHASE, csr.L_VAL, csr.L_OFF,
              LEFT_MID, DONORS, ROW_QUOT, MID_QUOT, MID_REM, X_OUT], μ⟩
      (srPackCyclicXSteps nAB nAC nACU nABU Q donors.length (csr.lOff (nB * nJ))) fun σ =>
        σ.loc 0 = (lenX : ℤ) ∧
        (∀ ab < nAB, ∀ ac < nAC, ∀ acu < nACU, ∀ abu < nABU, ∀ e₁ < Q,
          let idx := (((ab * nAC + ac) * nACU + acu) * nABU + abu) * (2 * Q) + 2 * e₁
          (σ.mem (X_OUT + idx), σ.mem (X_OUT + idx + 1)) =
            if h : acu < nBin ∧ ab * nABU + abu < nMid then
              srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                nCU ac ⟨acu, h.1⟩ ⟨ab * nABU + abu, h.2⟩ e₁
            else (0, 0)) ∧
        (∀ a, a < X_OUT ∨ X_OUT + lenX ≤ a → σ.mem a = μ a) := by
  -- CONSOL M5: the general (donor sub-list) packer `sr2lcsX_ends` at `instC := inst`
  have h := sr2lcsX_ends (lim := lim) (Prog := Prog) (dp := dp) (instC := inst) csr inst hLV_mem hLO_mem hL_val pool pointBin pointFullRow pointPhase leftMiddle donors hnd hen (fun _ _ => rfl) hnAB hnAC hnACU hnABU hnCU hnBin hnMid hnRow hPOOL hPB hPR hPP hLM hDON hRQ hMQ hMR hsw hw2 hQ2_w hP_sp hPB_sp hPR_sp hPP_sp hLV_sp hLO_sp hLM_sp hDON_sp hRQ_sp hMQ_sp hMR_sp hX_sp hdisj hbd
  dsimp only at h ⊢
  refine h.mono ?_ (fun _ h' => h')
  have := srCyclicDonor_card_sum_le csr hL_val donors hnd
  unfold srPackCyclicXSteps; omega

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
# Shared-Rows Cyclic-Monomial Light-RAM Right-Array `Y` Packer & Two-Lift `Z` Extractor (`ModSrCyclicThreeKeyY`)

Light-RAM sub-procedures for the cyclic-monomial `IncProdInst` (`L = 2 * 2^w`):
1. **`srPackCyclicYBody` / `srPackCyclicYSteps` / `srPackCyclicY_ends`**:
   Packs `Y_OUT` directly from `T_TAB` + `DECODE` in `O(|Y| + numI * nMid)` steps (**ZERO `RW_IN`**!).
2. **`srExtractCyclicZBody` / `srExtractCyclicZSteps` / `srExtractCyclicZ_ends`**:
   Extracts the two lifts `target = (d + ξ_P).val` and (when `target + 1 < 2^w`) `target + 2^w`
   from `Z_OUT` into `RAW_OUT[2 * q + {0, 1}]` in `O(nQueries)` steps, reproducing
   `srCyclicRawAnswer` identically.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Light-RAM Right-Array `Y` Packer (`srPackCyclicYBody` + `srPackCyclicY_ends`) -/

/-- Inner loop of `srPackCyclicYBody`: for `mid = 0 .. nMid - 1`, if `DECODE[mid] = j ≥ 0` and
`T_TAB[i * nJ + j] ≥ 0` (non-masked entry), sets `Y_OUT[(i * (nAB * nABU) + mid) * (2 * Q) + 2 * T[i, j]] := 1`. -/
def srPackCyclicYInner : Stmt :=
  .while (v 13 <' v 5)
    (.set 14 (M (v 7 +' v 13)) ;;
     .ite (v 14 <' k 0)
       .skip
       (.set 15 (M (v 8 +' v 12 *' v 6 +' v 14)) ;;
        .ite (v 15 <' k 0)
          .skip
          (.store (v 9 +' (v 12 *' v 10 +' v 13) *' (k 2 *' v 4) +' k 2 *' v 15) (k 1))) ;;
     .set 13 (v 13 +' k 1))

/-- **Cyclic Right-Array `Y` Packer (`srPackCyclicYBody`)**:
zeroes `Y_OUT[0 .. nBC * nAB * nABU * (2 * Q))` and installs monomial `1` at `2 * T[i, j]`
for each `i < numI`, `mid < nMid` with `decodeMid mid = some j` in `O(|Y| + numI * nMid)` steps.
**ZERO `RW_IN`!**
Args (`0..9`): `0: numI`, `1: nBC`, `2: nAB`, `3: nABU`, `4: Q`, `5: nMid`, `6: nJ`,
`7: DECODE`, `8: T_TAB`, `9: Y_OUT`. -/
def srPackCyclicYBody : Stmt :=
  .set 10 (v 2 *' v 3) ;;
  .set 11 (v 1 *' v 10 *' (k 2 *' v 4)) ;;
  .set 12 (k 0) ;;
  .while (v 12 <' v 11)
    (.store (v 9 +' v 12) (k 0) ;;
     .set 12 (v 12 +' k 1)) ;;
  .set 12 (k 0) ;;
  .while (v 12 <' v 0)
    (.set 13 (k 0) ;;
     srPackCyclicYInner ;;
     .set 12 (v 12 +' k 1)) ;;
  .set 0 (v 11)

def srPackCyclicYSteps (nBC nAB nABU Q numI nMid : ℕ) : ℕ :=
  30 * (nBC * nAB * nABU * (2 * Q)) + numI * (80 * nMid + 30) + 80

set_option maxHeartbeats 1200000 in
/-- **Exact Masked Light-RAM Specification of `srPackCyclicYBody`** in `O(|Y| + numI * nMid)` steps
(ZERO `RW_IN`, ZERO `allSols`): skips `(i, mid)` whenever `eyMask i j = false` (encoded as
`T_TAB[i * nJ + j] = -1`). -/
theorem srPackCyclicY_ends_masked {lim : Limits} {Prog : Program}
    {dp nB numI nJ w nMid nBC nAB nABU : ℕ}
    {inst : SrListInst nB numI nJ w} {μ : ℕ → ℤ}
    (eyMask : Fin numI → Fin nJ → Bool)
    (decodeMid : Fin nMid → Option (Fin nJ))
    {DECODE T_TAB Y_OUT : ℕ}
    (hnBC : 0 < nBC) (hnAB : 0 < nAB) (hnABU : 0 < nABU) (hnI : numI ≤ nBC) (hnMid : nMid ≤ nAB * nABU)
    (hDEC : ∀ mid : Fin nMid, μ (DECODE + mid.val) = match decodeMid mid with | some j => (j.val : ℤ) | none => -1)
    (hT : ∀ (i : Fin numI) (j : Fin nJ),
      μ (T_TAB + i.val * nJ + j.val) = if eyMask i j then ((inst.T i j).val : ℤ) else -1)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw2 : (2 : ℤ) ≤ lim.word)
    (hQ2_w : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hDEC_sp : DECODE + nMid ≤ lim.space) (hT_sp : T_TAB + numI * nJ ≤ lim.space)
    (hY_sp : Y_OUT + nBC * nAB * nABU * (2 * 2 ^ w) ≤ lim.space)
    (hdisj : ∀ a, Y_OUT ≤ a → a < Y_OUT + nBC * nAB * nABU * (2 * 2 ^ w) →
      (a < DECODE ∨ DECODE + nMid ≤ a) ∧ (a < T_TAB ∨ T_TAB + numI * nJ ≤ a)) :
    let Q := 2 ^ w
    let lenY := nBC * nAB * nABU * (2 * Q)
    Ends lim Prog dp srPackCyclicYBody
      ⟨frame [(numI : ℤ), nBC, nAB, nABU, Q, nMid, nJ, DECODE, T_TAB, Y_OUT], μ⟩
      (srPackCyclicYSteps nBC nAB nABU Q numI nMid) fun σ =>
        σ.loc 0 = (lenY : ℤ) ∧
        (∀ k < lenY,
          let e := k % (2 * Q); let r := k / (2 * Q)
          let mid := r % (nAB * nABU); let bc := r / (nAB * nABU)
          σ.mem (Y_OUT + k) =
            if h : bc < numI ∧ mid < nMid then
              match decodeMid ⟨mid, h.2⟩ with
              | some j => if eyMask ⟨bc, h.1⟩ j = true ∧ e = 2 * (inst.T ⟨bc, h.1⟩ j).val then 1 else 0
              | none => 0
            else 0) ∧
        (∀ a, a < Y_OUT ∨ Y_OUT + lenY ≤ a → σ.mem a = μ a) := by
  dsimp only; unfold srPackCyclicYBody srPackCyclicYSteps
  let Q := 2 ^ w; have hQ_pos : 0 < Q := Nat.two_pow_pos w
  set nMP := nAB * nABU
  set lenY := nBC * nAB * nABU * (2 * Q)
  have hlenY_eq : lenY = nBC * nMP * (2 * Q) := by dsimp only [lenY, nMP]; ring
  have hY_sp' : Y_OUT + lenY ≤ lim.space := hY_sp
  have hMP_le : nMP ≤ lenY := by
    have : 1 ≤ nBC * (2 * Q) := Nat.mul_pos hnBC (by omega)
    simpa [hlenY_eq, mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left nMP this
  have hBCMP_le : nBC * nMP ≤ lenY := by rw [hlenY_eq]; exact Nat.le_mul_of_pos_right _ (by omega : 0 < 2 * Q)
  have hBC_le : nBC ≤ lenY := le_trans (Nat.le_mul_of_pos_right nBC (Nat.mul_pos hnAB hnABU)) hBCMP_le
  have hQ2_z : (2 : ℤ) * (2 ^ w : ℤ) ≤ lim.word := by exact_mod_cast hQ2_w
  have h2w_nn : (0 : ℤ) ≤ (2 ^ w : ℤ) := by positivity
  have hBCMP_z : (nBC : ℤ) * nMP ≤ lenY := by exact_mod_cast hBCMP_le
  have hBCMP_nn : (0 : ℤ) ≤ (nBC : ℤ) * nMP := by positivity
  have hlenY_z : (nBC : ℤ) * nMP * (2 * (2 ^ w : ℤ)) = (lenY : ℤ) := by rw [hlenY_eq]; dsimp only [Q]; push_cast; ring
  let initL : List ℤ := [(numI : ℤ), nBC, nAB, nABU, Q, nMid, nJ, DECODE, T_TAB, Y_OUT]
  refine sr_setToThen (nMP : ℤ) ?_ (by simp [initL, frame, Expr.Safe, Expr.val, Op.eval, nMP, abs_le]; omega) (by simp only [Expr.cost]; omega)
  refine sr_setToThen (lenY : ℤ) ?_ (by simp [initL, frame, Expr.Safe, Expr.val, Op.eval, Q, hlenY_z, abs_le, -abs_mul]; omega) (by simp only [Expr.cost]; omega)
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega) (by simp only [Expr.cost]; omega)
  let Iz (i : ℕ) (σ : State) : Prop :=
    i ≤ lenY ∧ (∀ r < 10, σ.loc r = frame initL r) ∧ σ.loc 10 = (nMP : ℤ) ∧ σ.loc 11 = (lenY : ℤ) ∧ σ.loc 12 = (i : ℤ) ∧
    (∀ j < i, σ.mem (Y_OUT + j) = 0) ∧ (∀ a, a < Y_OUT ∨ Y_OUT + lenY ≤ a → σ.mem a = μ a)
  refine Ends.pieceThen (T₁ := lenY * 26 + 6) (R := Iz lenY)
    ((Ends.whileConst (Q := Iz lenY) Iz lenY 20 ?sZ ?rZ ?dZ
      (by have h1 : lenY * (1 + 1 + 1 + 1 + 20) ≤ lenY * 26 := Nat.mul_le_mul_left _ (by omega)
          simp only [Cond.cost, Expr.cost]; omega)).mono le_rfl (fun _ h => h)) ?_
    (by simp only [Expr.cost]; omega)
  case sZ =>
    exact ⟨Nat.zero_le _, fun r hr => by dsimp only; rw [Function.update_of_ne (by omega : r ≠ 12), Function.update_of_ne (by omega : r ≠ 11), Function.update_of_ne (by omega : r ≠ 10)],
      by simp, by simp, by simp, fun _ h => by omega, fun _ _ => rfl⟩
  case rZ =>
    intro i ⟨loci, μi⟩ hi ⟨_, hloc, h10, h11, h12, hdone, hpres⟩; dsimp only at hloc h10 h11 h12 hdone hpres
    have h9i : loci 9 = (Y_OUT : ℤ) := by simpa [initL, frame] using hloc 9 (by omega)
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h12, h11]; omega, ?_⟩
    refine sr_storeToThen (Y_OUT + i) 0 ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, h9i, h12, abs_le]; omega) (by simp only [Expr.cost]; omega)
    refine Ends.setLast ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, h12, abs_le]; omega) (by simp only [Expr.cost]; omega)
    refine ⟨hi, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 12), hloc r hr],
      by simp [h10], by simp [h11], by simp [Expr.val, Op.eval, h12], fun j hj => by
        dsimp only; by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne (by omega)]; exact hdone j (by omega),
      fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres a ha⟩
  case dZ =>
    intro ⟨locf, μf⟩ hI
    have h11f := hI.2.2.2.1; have h12f := hI.2.2.2.2.1; dsimp only at h11f h12f
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp only [Cond.Holds, Expr.val, h11f, h12f]; omega, hI⟩
  rintro ⟨locZ, μZ⟩ ⟨_, hlocZ, h10Z, h11Z, _, hZ0, hZpres⟩; dsimp only at hlocZ h10Z h11Z hZ0 hZpres
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega) (by simp only [Expr.cost]; omega)
  let Io (i : ℕ) (σ : State) : Prop :=
    i ≤ numI ∧ (∀ r < 10, σ.loc r = frame initL r) ∧ σ.loc 10 = (nMP : ℤ) ∧ σ.loc 11 = (lenY : ℤ) ∧ σ.loc 12 = (i : ℤ) ∧
    (∀ k < lenY,
      let e := k % (2 * Q); let r := k / (2 * Q); let mid := r % nMP; let bc := r / nMP
      σ.mem (Y_OUT + k) =
        if h : bc < min i numI ∧ mid < nMid then
          match decodeMid ⟨mid, h.2⟩ with | some j => if eyMask ⟨bc, lt_of_lt_of_le h.1 (Nat.min_le_right _ _)⟩ j = true ∧ e = 2 * (inst.T ⟨bc, lt_of_lt_of_le h.1 (Nat.min_le_right _ _)⟩ j).val then 1 else 0 | none => 0
        else 0) ∧
    (∀ a, a < Y_OUT ∨ Y_OUT + lenY ≤ a → σ.mem a = μ a)
  refine Ends.pieceThen (T₁ := numI * (80 * nMid + 30) + 10) (R := Io numI)
    ((Ends.whileConst (Q := Io numI) Io numI (80 * nMid + 24) ?sO ?rO ?dO
      (by have h1 : numI * (1 + 1 + 1 + 1 + (80 * nMid + 24)) ≤ numI * (80 * nMid + 30) := Nat.mul_le_mul_left _ (by omega)
          simp only [Cond.cost, Expr.cost]; omega)).mono le_rfl (fun _ h => h)) ?_
    (by simp only [Expr.cost]; omega)
  case sO =>
    refine ⟨Nat.zero_le _, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 12), hlocZ r hr],
      by simp [h10Z], by simp [h11Z], by simp, fun k hk => by simp [hZ0 k hk], hZpres⟩
  case rO =>
    intro i ⟨loci, μi⟩ hi ⟨_, hloci, h10i, h11i, h12i, hdonei, hpresi⟩; dsimp only at hloci h10i h11i h12i hdonei hpresi
    have h0i : loci 0 = (numI : ℤ) := by simpa [initL, frame] using hloci 0 (by omega)
    have h4i : loci 4 = (Q : ℤ) := by simpa [initL, frame] using hloci 4 (by omega)
    have h5i : loci 5 = (nMid : ℤ) := by simpa [initL, frame] using hloci 5 (by omega)
    have h6i : loci 6 = (nJ : ℤ) := by simpa [initL, frame] using hloci 6 (by omega)
    have h7i : loci 7 = (DECODE : ℤ) := by simpa [initL, frame] using hloci 7 (by omega)
    have h8i : loci 8 = (T_TAB : ℤ) := by simpa [initL, frame] using hloci 8 (by omega)
    have h9i : loci 9 = (Y_OUT : ℤ) := by simpa [initL, frame] using hloci 9 (by omega)
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h12i, h0i]; omega, ?_⟩
    refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega) (by simp only [Expr.cost]; omega)
    let Im (m : ℕ) (σ : State) : Prop :=
      m ≤ nMid ∧ (∀ r < 13, σ.loc r = loci r) ∧ σ.loc 13 = (m : ℤ) ∧
      (∀ k < lenY,
        let e := k % (2 * Q); let r := k / (2 * Q); let mid := r % nMP; let bc := r / nMP
        σ.mem (Y_OUT + k) =
          if h : (bc < i ∨ (bc = i ∧ mid < m)) ∧ mid < nMid then
            have hbc : bc < numI := by rcases h.1 with h1 | h2 <;> dsimp only [bc, r] at * <;> omega
            match decodeMid ⟨mid, h.2⟩ with | some j => if eyMask ⟨bc, hbc⟩ j = true ∧ e = 2 * (inst.T ⟨bc, hbc⟩ j).val then 1 else 0 | none => 0
          else 0) ∧
      (∀ a, a < Y_OUT ∨ Y_OUT + lenY ≤ a → σ.mem a = μ a)
    refine Ends.pieceThen (T₁ := nMid * 76 + 6) (R := Im nMid)
      ((Ends.whileConst (Q := Im nMid) Im nMid 70 ?sM ?rM ?dM
        (by have h1 : nMid * (1 + 1 + 1 + 1 + 70) ≤ nMid * 76 := Nat.mul_le_mul_left _ (by omega)
            simp only [Cond.cost, Expr.cost]; omega)).mono le_rfl (fun _ h => h)) ?_
      (by simp only [Expr.cost]; omega)
    case sM =>
      refine ⟨Nat.zero_le _, fun r hr => by dsimp only; rw [Function.update_of_ne (by omega : r ≠ 13)], by simp,
        fun k hk => by dsimp only; rw [hdonei k hk]; split_ifs <;> first | rfl | omega, hpresi⟩
    case rM =>
      intro m ⟨locm, μm⟩ hm ⟨_, hlocm, h13m, hdonem, hpresm⟩; dsimp only at hlocm h13m hdonem hpresm
      have hm4 : locm 4 = (Q : ℤ) := (hlocm 4 (by omega)).trans h4i
      have hm5 : locm 5 = (nMid : ℤ) := (hlocm 5 (by omega)).trans h5i
      have hm6 : locm 6 = (nJ : ℤ) := (hlocm 6 (by omega)).trans h6i
      have hm7 : locm 7 = (DECODE : ℤ) := (hlocm 7 (by omega)).trans h7i
      have hm8 : locm 8 = (T_TAB : ℤ) := (hlocm 8 (by omega)).trans h8i
      have hm9 : locm 9 = (Y_OUT : ℤ) := (hlocm 9 (by omega)).trans h9i
      have hm10 : locm 10 = (nMP : ℤ) := (hlocm 10 (by omega)).trans h10i
      have hm12 : locm 12 = (i : ℤ) := (hlocm 12 (by omega)).trans h12i
      have hμ_dec : μm (DECODE + m) = match decodeMid ⟨m, hm⟩ with | some j => (j.val : ℤ) | none => -1 := by
        rw [hpresm _ (by by_contra h; push Not at h; have := (hdisj _ h.1 (by omega)).1; omega)]; exact hDEC ⟨m, hm⟩
      refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h13m, hm5]; omega, ?_⟩
      set dval : ℤ := match decodeMid ⟨m, hm⟩ with | some j => (j.val : ℤ) | none => -1
      have hto_dec : ((DECODE : ℤ) + (m : ℤ)).toNat = DECODE + m := by omega
      refine sr_setToThen dval ?_
        (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, hm7, h13m, hto_dec, hμ_dec, dval, abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      set l1 := Function.update locm 14 dval
      have hite_post : Ends lim Prog dp
          (.ite (v 14 <' k 0) .skip
            (.set 15 (M (v 8 +' v 12 *' v 6 +' v 14)) ;;
             .ite (v 15 <' k 0)
               .skip
               (.store (v 9 +' (v 12 *' v 10 +' v 13) *' (k 2 *' v 4) +' k 2 *' v 15) (k 1))))
          ⟨l1, μm⟩ 56 fun σ =>
            (∀ r < 14, σ.loc r = locm r) ∧
            (∀ k < lenY,
              let e := k % (2 * Q); let r := k / (2 * Q); let mid := r % nMP; let bc := r / nMP
              σ.mem (Y_OUT + k) =
                if h : (bc < i ∨ (bc = i ∧ mid < m + 1)) ∧ mid < nMid then
                  have hbc : bc < numI := by rcases h.1 with h1 | h2 <;> dsimp only [bc, r] at * <;> omega
                  match decodeMid ⟨mid, h.2⟩ with | some j => if eyMask ⟨bc, hbc⟩ j = true ∧ e = 2 * (inst.T ⟨bc, hbc⟩ j).val then 1 else 0 | none => 0
                else 0) ∧
            (∀ a, a < Y_OUT ∨ Y_OUT + lenY ≤ a → σ.mem a = μ a) := by
        refine Ends.iteLast (fun hlt => ?_) (fun hge => ?_)
          (by simp [Cond.Safe, Expr.Safe]; omega) (by simp only [Cond.cost, Expr.cost]; omega)
        · have hnone : decodeMid ⟨m, hm⟩ = none := by
            cases hdec : decodeMid ⟨m, hm⟩ with
            | none => rfl
            | some j => simp [l1, dval, hdec, Cond.Holds, Expr.val] at hlt; omega
          refine Ends.skip
            ⟨fun r hr => by dsimp only [l1]; rw [Function.update_of_ne (by omega : r ≠ 14)], fun k hk => ?_, hpresm⟩
          dsimp only; rw [hdonem k hk]
          by_cases hhit : k / (2 * Q) / nMP = i ∧ k / (2 * Q) % nMP = m
          · have h1 : ¬ ((k / (2 * Q) / nMP < i ∨ k / (2 * Q) / nMP = i ∧ k / (2 * Q) % nMP < m) ∧ k / (2 * Q) % nMP < nMid) := by omega
            have h2 : (k / (2 * Q) / nMP < i ∨ k / (2 * Q) / nMP = i ∧ k / (2 * Q) % nMP < m + 1) ∧ k / (2 * Q) % nMP < nMid := ⟨Or.inr ⟨hhit.1, by omega⟩, by omega⟩
            simp only [h1, h2, ↓reduceDIte]
            simp [show (⟨k / (2 * Q) % nMP, _⟩ : Fin nMid) = ⟨m, hm⟩ from Fin.ext hhit.2, hnone]
          · split_ifs <;> first | rfl | omega
        · cases hdec : decodeMid ⟨m, hm⟩ with
          | none => simp [l1, dval, hdec, Cond.Holds, Expr.val] at hge
          | some j =>
            have hdval : dval = (j.val : ℤ) := by simp [dval, hdec]
            set tij := (inst.T ⟨i, hi⟩ j).val
            have htij_lt : tij < Q := ZMod.val_lt _
            set tval : ℤ := if eyMask ⟨i, hi⟩ j then (tij : ℤ) else -1
            have hij_lt : i * nJ + j.val < numI * nJ := by have := Nat.mul_le_mul_right nJ hi; rw [Nat.succ_mul] at this; have := j.isLt; omega
            have hμ_t : μm (T_TAB + (i * nJ + j.val)) = tval := by
              rw [hpresm _ (by by_contra h; push Not at h; have := (hdisj _ h.1 (by omega)).2; omega)]
              rw [← add_assoc]; exact hT ⟨i, hi⟩ j
            have hinj_z : (i : ℤ) * nJ ≤ numI * nJ := by exact_mod_cast Nat.mul_le_mul_right nJ (le_of_lt hi)
            have hinj_nn : (0 : ℤ) ≤ (i : ℤ) * nJ := by positivity
            have hto_t : ((T_TAB : ℤ) + (i : ℤ) * nJ + j.val).toNat = T_TAB + (i * nJ + j.val) := by omega
            refine sr_setToThen tval ?_
              (by simp [l1, hdval, Expr.Safe, Expr.val, Op.eval, Limits.Addr, hm8, hm12, hm6, hto_t, hμ_t, abs_le, -abs_mul]; omega)
              (by simp only [Cond.cost, Expr.cost]; omega)
            refine Ends.iteLast (fun hneg => ?_) (fun hnonneg => ?_)
              (by simp [Cond.Safe, Expr.Safe]; omega) (by simp only [Cond.cost, Expr.cost]; omega)
            · have hmaskF : eyMask ⟨i, hi⟩ j = false := by
                cases hmf : eyMask ⟨i, hi⟩ j with
                | false => rfl
                | true => simp [tval, hmf, Cond.Holds, Expr.val] at hneg; omega
              refine Ends.skip
                ⟨fun r hr => by dsimp only [l1]; rw [Function.update_of_ne (by omega : r ≠ 15), Function.update_of_ne (by omega : r ≠ 14)],
                 fun k hk => ?_, hpresm⟩
              dsimp only; rw [hdonem k hk]
              by_cases hhit : k / (2 * Q) / nMP = i ∧ k / (2 * Q) % nMP = m
              · have h1 : ¬ ((k / (2 * Q) / nMP < i ∨ k / (2 * Q) / nMP = i ∧ k / (2 * Q) % nMP < m) ∧ k / (2 * Q) % nMP < nMid) := by omega
                have h2 : (k / (2 * Q) / nMP < i ∨ k / (2 * Q) / nMP = i ∧ k / (2 * Q) % nMP < m + 1) ∧ k / (2 * Q) % nMP < nMid := ⟨Or.inr ⟨hhit.1, by omega⟩, by omega⟩
                simp only [h1, h2, ↓reduceDIte]
                simp [show (⟨k / (2 * Q) % nMP, _⟩ : Fin nMid) = ⟨m, hm⟩ from Fin.ext hhit.2, hdec,
                  show (⟨k / (2 * Q) / nMP, _⟩ : Fin numI) = ⟨i, hi⟩ from Fin.ext hhit.1, hmaskF]
              · split_ifs <;> first | rfl | omega
            · have hmaskT : eyMask ⟨i, hi⟩ j = true := by
                cases hmt : eyMask ⟨i, hi⟩ j with
                | true => rfl
                | false => simp [tval, hmt, Cond.Holds, Expr.val] at hnonneg
              have htval_eq : tval = (tij : ℤ) := by simp [tval, hmaskT]
              have him_lt : i * nMP + m < nBC * nMP := by have := Nat.mul_le_mul_right nMP (lt_of_lt_of_le hi hnI); rw [Nat.succ_mul] at this; omega
              set k0 := (i * nMP + m) * (2 * Q) + 2 * tij
              have hk0_lt : k0 < lenY := by rw [hlenY_eq]; have := Nat.mul_le_mul_right (2 * Q) him_lt; rw [Nat.succ_mul] at this; dsimp only [k0]; omega
              have him_z : (i : ℤ) * nMP ≤ nBC * nMP := by exact_mod_cast Nat.mul_le_mul_right nMP (le_of_lt (lt_of_lt_of_le hi hnI))
              have him_nn : (0 : ℤ) ≤ (i : ℤ) * nMP := by positivity
              have hmul_k0 : ((i : ℤ) * nMP + m) * (2 * (Q : ℤ)) = (((i * nMP + m) * (2 * Q) : ℕ) : ℤ) := by push_cast; ring
              have haddr_k0 : (Expr.val ⟨Function.update l1 15 tval, μm⟩
                  (v 9 +' (v 12 *' v 10 +' v 13) *' (k 2 *' v 4) +' k 2 *' v 15)).toNat = Y_OUT + k0 := by
                simp only [l1, Expr.val, Op.eval, Function.update_self, htval_eq,
                  Function.update_of_ne (by omega : (9 : ℕ) ≠ 15), Function.update_of_ne (by omega : (9 : ℕ) ≠ 14),
                  Function.update_of_ne (by omega : (12 : ℕ) ≠ 15), Function.update_of_ne (by omega : (12 : ℕ) ≠ 14),
                  Function.update_of_ne (by omega : (10 : ℕ) ≠ 15), Function.update_of_ne (by omega : (10 : ℕ) ≠ 14),
                  Function.update_of_ne (by omega : (13 : ℕ) ≠ 15), Function.update_of_ne (by omega : (13 : ℕ) ≠ 14),
                  Function.update_of_ne (by omega : (4 : ℕ) ≠ 15), Function.update_of_ne (by omega : (4 : ℕ) ≠ 14),
                  hm9, hm12, hm10, h13m, hm4]
                rw [show ((2 : ℕ) : ℤ) = 2 by rfl, hmul_k0]; dsimp only [k0]; omega
              refine Ends.storeLast ?_
                (by simp only [l1, Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_self, htval_eq,
                      Function.update_of_ne (by omega : (9 : ℕ) ≠ 15), Function.update_of_ne (by omega : (9 : ℕ) ≠ 14),
                      Function.update_of_ne (by omega : (12 : ℕ) ≠ 15), Function.update_of_ne (by omega : (12 : ℕ) ≠ 14),
                      Function.update_of_ne (by omega : (10 : ℕ) ≠ 15), Function.update_of_ne (by omega : (10 : ℕ) ≠ 14),
                      Function.update_of_ne (by omega : (13 : ℕ) ≠ 15), Function.update_of_ne (by omega : (13 : ℕ) ≠ 14),
                      Function.update_of_ne (by omega : (4 : ℕ) ≠ 15), Function.update_of_ne (by omega : (4 : ℕ) ≠ 14),
                      hm9, hm12, hm10, h13m, hm4, abs_le]
                    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, hmul_k0]; dsimp only [k0] at hk0_lt
                    repeat' (first | constructor | trivial | omega))
                (by simp only [Cond.cost, Expr.cost]; omega)
              refine ⟨fun r hr => by dsimp only [l1]; rw [Function.update_of_ne (by omega : r ≠ 15), Function.update_of_ne (by omega : r ≠ 14)],
                fun k hk => ?_, fun a ha => by dsimp only; rw [haddr_k0, Function.update_of_ne (by omega)]; exact hpresm a ha⟩
              dsimp only; rw [haddr_k0]; simp only [Expr.val]
              by_cases hkk : k = k0
              · subst hkk
                have hmL : k0 % (2 * Q) = 2 * tij := by dsimp only [k0]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                have hdL : k0 / (2 * Q) = i * nMP + m := by dsimp only [k0]; rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
                have hmM : (i * nMP + m) % nMP = m := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                have hdM : (i * nMP + m) / nMP = i := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
                simp only [Function.update_self, hmL, hdL, hmM, hdM]
                have hc : (i < i ∨ i = i ∧ m < m + 1) ∧ m < nMid := ⟨Or.inr ⟨rfl, by omega⟩, hm⟩
                simp [hc, hdec, hmaskT, tij]
              · rw [Function.update_of_ne (by omega), hdonem k hk]
                by_cases hhit : k / (2 * Q) / nMP = i ∧ k / (2 * Q) % nMP = m
                · have h1 : ¬ ((k / (2 * Q) / nMP < i ∨ k / (2 * Q) / nMP = i ∧ k / (2 * Q) % nMP < m) ∧ k / (2 * Q) % nMP < nMid) := by omega
                  have h2 : (k / (2 * Q) / nMP < i ∨ k / (2 * Q) / nMP = i ∧ k / (2 * Q) % nMP < m + 1) ∧ k / (2 * Q) % nMP < nMid := ⟨Or.inr ⟨hhit.1, by omega⟩, by omega⟩
                  simp only [h1, h2, ↓reduceDIte]
                  simp only [show (⟨k / (2 * Q) % nMP, _⟩ : Fin nMid) = ⟨m, hm⟩ from Fin.ext hhit.2, hdec,
                    show (⟨k / (2 * Q) / nMP, _⟩ : Fin numI) = ⟨i, hi⟩ from Fin.ext hhit.1, hmaskT]
                  have hne_e : k % (2 * Q) ≠ 2 * tij := by
                    intro heq; apply hkk; dsimp only [k0]
                    have hdiv1 := Nat.div_add_mod k (2 * Q); have hdiv2 := Nat.div_add_mod (k / (2 * Q)) nMP
                    rw [hhit.1, hhit.2, mul_comm nMP i] at hdiv2; rw [heq, mul_comm (2 * Q), ← hdiv2] at hdiv1; exact hdiv1.symm
                  simp [tij, hne_e]
                · split_ifs <;> first | rfl | omega
      refine Ends.pieceThen (T₁ := 56) hite_post ?_ (by simp only [Expr.cost]; omega)
      rintro ⟨loc2, μ2⟩ ⟨hloc2, hdone2, hpres2⟩; dsimp only at hloc2 hdone2 hpres2
      refine Ends.setLast ?_
        (by simp [Expr.Safe, Expr.val, Op.eval, hloc2 13 (by omega), h13m, abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      exact ⟨hm, fun r hr => by dsimp only; rw [Function.update_of_ne (by omega : r ≠ 13), hloc2 r (by omega), hlocm r hr],
        by simp [Expr.val, Op.eval, hloc2 13 (by omega), h13m], hdone2, hpres2⟩
    case dM =>
      intro ⟨locf, μf⟩ hI
      have h13f := hI.2.2.1; have h5f : locf 5 = (nMid : ℤ) := (hI.2.1 5 (by omega)).trans h5i
      dsimp only at h13f
      exact ⟨by simp [Cond.Safe, Expr.Safe], by simp only [Cond.Holds, Expr.val, h13f, h5f]; omega, hI⟩
    rintro ⟨locM, μM⟩ ⟨_, hlocM, _, hdoneM, hpresM⟩; dsimp only at hlocM hdoneM hpresM
    refine Ends.setLast ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, hlocM 12 (by omega), h12i, abs_le]; omega)
      (by simp only [Expr.cost]; omega)
    refine ⟨hi, fun r hr => by dsimp only; rw [Function.update_of_ne (by omega : r ≠ 12), hlocM r (by omega), hloci r hr],
      by dsimp only; rw [Function.update_of_ne (by omega), hlocM 10 (by omega), h10i],
      by dsimp only; rw [Function.update_of_ne (by omega), hlocM 11 (by omega), h11i],
      by simp [Expr.val, Op.eval, hlocM 12 (by omega), h12i],
      fun k hk => by dsimp only; rw [hdoneM k hk]; split_ifs <;> first | rfl | omega, hpresM⟩
  case dO =>
    intro ⟨locf, μf⟩ hI
    have h0f : locf 0 = (numI : ℤ) := by simpa [initL, frame] using hI.2.1 0 (by omega)
    have h12f := hI.2.2.2.2.1; dsimp only at h12f
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp only [Cond.Holds, Expr.val, h12f, h0f]; omega, hI⟩
  rintro ⟨locF, μF⟩ ⟨_, _, _, h11F, _, hdoneF, hpresF⟩; dsimp only at h11F hdoneF hpresF
  refine Ends.setLast ?_ (by simp [Expr.Safe, Expr.val, h11F]) (by simp only [Expr.cost]; omega)
  exact ⟨by simp [Expr.val, h11F], fun k hk => by simpa [Nat.min_self] using hdoneF k hk, hpresF⟩


/-! ## 2. Light-RAM Two-Lift `Z_OUT` Extractor (`srExtractCyclicZBody` + `srExtractCyclicZ_ends`) -/

/-- **Two-Lift Cyclic `Z_OUT` Extractor (`srExtractCyclicZBody`)**:
for each query `q < nQueries`, computes `pos(q)` and `target = (d + ξ_P) mod Q` division-free,
reads lift 1 (`2 * target, 2 * target + 1`) and (when `target + 1 < Q`) lift 2
(`2 * (target + Q), 2 * (target + Q) + 1`) from `Z_OUT`, and writes their sum into
`RAW_OUT[2 * q .. 2 * q + 1]` in `O(nQueries)` steps.
Args (`0..17`): `0: nQueries`, `1: nAC`, `2: nACU`, `3: nCU`, `4: Q`, `5: nP`,
`6: Q_READ`, `7: Q_POOL`, `8: READ_BLK`, `9: READ_I`, `10: READ_D`,
`11: POINT_BIN`, `12: POINT_ROW`, `13: POINT_PHASE`, `14: ROW_QUOT`, `15: ROW_REM`,
`16: Z_OUT`, `17: RAW_OUT`. -/
def srExtractCyclicZBody : Stmt :=
  .set 18 (k 4 *' v 4 -' k 1) ;;
  .set 19 (k 0) ;;
  .while (v 19 <' v 0)
    (.set 20 (M (v 6 +' v 19)) ;;
     .set 21 (M (v 7 +' v 19)) ;;
     .set 22 (M (v 8 +' v 20)) ;;
     .set 23 (M (v 9 +' v 20)) ;;
     .set 24 (M (v 10 +' v 20)) ;;
     .set 25 (v 22 *' v 5 +' v 21) ;;
     .set 26 (M (v 11 +' v 25)) ;;
     .set 27 (M (v 12 +' v 25)) ;;
     .set 28 (M (v 13 +' v 25)) ;;
     .set 29 (M (v 14 +' v 27)) ;;
     .set 30 (M (v 15 +' v 27)) ;;
     .set 31 ((((v 23 *' v 1 +' v 29) *' v 2 +' v 26) *' v 3 +' v 30) *' v 18) ;;
     .set 32 (v 24 +' v 28) ;;
     .ite (v 32 <' v 4) .skip (.set 32 (v 32 -' v 4)) ;;
     .set 33 (M (v 16 +' v 31 +' k 2 *' v 32)) ;;
     .set 34 (M (v 16 +' v 31 +' k 2 *' v 32 +' k 1)) ;;
     .ite (v 32 +' k 1 <' v 4)
       (.set 35 (v 16 +' v 31 +' k 2 *' (v 32 +' v 4)) ;;
        .store (v 17 +' k 2 *' v 19) (v 33 +' M (v 35)) ;;
        .store (v 17 +' k 2 *' v 19 +' k 1) (v 34 +' M (v 35 +' k 1)))
       (.store (v 17 +' k 2 *' v 19) (v 33) ;;
        .store (v 17 +' k 2 *' v 19 +' k 1) (v 34)) ;;
     .set 19 (v 19 +' k 1)) ;;
  .set 0 (v 0)

def srExtractCyclicZSteps (nQueries : ℕ) : ℕ := 260 * nQueries + 50

set_option maxHeartbeats 2400000 in
/-- **Exact Light-RAM Specification of `srExtractCyclicZBody`** in `O(nQueries)` steps:
extracts the two cyclic lifts from `Z_OUT` (`Seg μ Z_OUT (incProdList x)`) into `RAW_OUT`,
matching `srCyclicRawAnswer x ... (qRead q) (qPool q)` identically. -/
theorem srExtractCyclicZ_ends {lim : Limits} {Prog : Program}
    {dp nB numI w nP nBin nRow nR nQueries : ℕ}
    (x : IncProdInst) (hxL : x.L = 2 * 2 ^ w)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (qRead : Fin nQueries → Fin nR) (qPool : Fin nQueries → Fin nP)
    {Q_READ Q_POOL READ_BLK READ_I READ_D POINT_BIN POINT_ROW POINT_PHASE ROW_QUOT ROW_REM Z_OUT RAW_OUT : ℕ}
    {μ : ℕ → ℤ}
    (hnI : numI ≤ x.nBC) (hnBin : nBin ≤ x.nACU) (hnRow : nRow ≤ x.nAC * x.nCU) (hnCU : 0 < x.nCU)
    (hZ : Seg μ Z_OUT (incProdList x))
    (hQR : ∀ q : Fin nQueries, μ (Q_READ + q.val) = ((qRead q).val : ℤ))
    (hQP : ∀ q : Fin nQueries, μ (Q_POOL + q.val) = ((qPool q).val : ℤ))
    (hRB : ∀ r : Fin nR, μ (READ_BLK + r.val) = ((readBlock r).val : ℤ))
    (hRI : ∀ r : Fin nR, μ (READ_I + r.val) = ((readI r).val : ℤ))
    (hRD : ∀ r : Fin nR, μ (READ_D + r.val) = ((readD r).val : ℤ))
    (hPB : ∀ (b : Fin nB) (a : Fin nP), μ (POINT_BIN + b.val * nP + a.val) = ((pointBin (b, a)).val : ℤ))
    (hPR : ∀ (b : Fin nB) (a : Fin nP), μ (POINT_ROW + b.val * nP + a.val) = ((pointFullRow (b, a)).val : ℤ))
    (hPP : ∀ (b : Fin nB) (a : Fin nP), μ (POINT_PHASE + b.val * nP + a.val) = ((pointPhase (b, a)).val : ℤ))
    (hRQ : ∀ row < nRow, μ (ROW_QUOT + row) = ((row / x.nCU : ℕ) : ℤ))
    (hRR : ∀ row < nRow, μ (ROW_REM + row) = ((row % x.nCU : ℕ) : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word)
    (hQ4_w : ((4 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hQR_sp : Q_READ + nQueries ≤ lim.space) (hQP_sp : Q_POOL + nQueries ≤ lim.space)
    (hRB_sp : READ_BLK + nR ≤ lim.space) (hRI_sp : READ_I + nR ≤ lim.space) (hRD_sp : READ_D + nR ≤ lim.space)
    (hPB_sp : POINT_BIN + nB * nP ≤ lim.space) (hPR_sp : POINT_ROW + nB * nP ≤ lim.space)
    (hPP_sp : POINT_PHASE + nB * nP ≤ lim.space) (hRQ_sp : ROW_QUOT + nRow ≤ lim.space)
    (hRR_sp : ROW_REM + nRow ≤ lim.space) (hZ_sp : Z_OUT + x.lenZ ≤ lim.space)
    (hRAW_sp : RAW_OUT + 2 * nQueries ≤ lim.space)
    (hdisj : ∀ a, RAW_OUT ≤ a → a < RAW_OUT + 2 * nQueries →
      (a < Q_READ ∨ Q_READ + nQueries ≤ a) ∧ (a < Q_POOL ∨ Q_POOL + nQueries ≤ a) ∧
      (a < READ_BLK ∨ READ_BLK + nR ≤ a) ∧ (a < READ_I ∨ READ_I + nR ≤ a) ∧
      (a < READ_D ∨ READ_D + nR ≤ a) ∧ (a < POINT_BIN ∨ POINT_BIN + nB * nP ≤ a) ∧
      (a < POINT_ROW ∨ POINT_ROW + nB * nP ≤ a) ∧ (a < POINT_PHASE ∨ POINT_PHASE + nB * nP ≤ a) ∧
      (a < ROW_QUOT ∨ ROW_QUOT + nRow ≤ a) ∧ (a < ROW_REM ∨ ROW_REM + nRow ≤ a) ∧
      (a < Z_OUT ∨ Z_OUT + x.lenZ ≤ a))
    (hwb_ans : ∀ q : Fin nQueries,
      let ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD (qRead q) (qPool q)
      |ans.1| ≤ lim.word ∧ |ans.2| ≤ lim.word) :
    let Q := 2 ^ w
    Ends lim Prog dp srExtractCyclicZBody
      ⟨frame [(nQueries : ℤ), x.nAC, x.nACU, x.nCU, Q, nP,
              Q_READ, Q_POOL, READ_BLK, READ_I, READ_D,
              POINT_BIN, POINT_ROW, POINT_PHASE, ROW_QUOT, ROW_REM, Z_OUT, RAW_OUT], μ⟩
      (srExtractCyclicZSteps nQueries) fun σ =>
        σ.loc 0 = (nQueries : ℤ) ∧
        (∀ q : Fin nQueries,
          let ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD (qRead q) (qPool q)
          σ.mem (RAW_OUT + 2 * q.val) = ans.1 ∧ σ.mem (RAW_OUT + 2 * q.val + 1) = ans.2) ∧
        (∀ a, a < RAW_OUT ∨ RAW_OUT + 2 * nQueries ≤ a → σ.mem a = μ a) := by
  dsimp only; unfold srExtractCyclicZBody srExtractCyclicZSteps
  let Q := 2 ^ w; have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hQ4_z : (4 : ℤ) * (2 ^ w : ℤ) ≤ lim.word := by exact_mod_cast hQ4_w
  have h2w_nn : (0 : ℤ) ≤ (2 ^ w : ℤ) := by positivity
  set stride := 4 * Q - 1
  have hstride_z : (4 : ℤ) * (2 ^ w : ℤ) - 1 = (stride : ℤ) := by
    have h1 : ((2 ^ w : ℕ) : ℤ) = (2 ^ w : ℤ) := by push_cast; rfl
    dsimp only [stride, Q]; omega
  have h2L : 2 * x.L - 1 = stride := by rw [hxL]; dsimp only [stride]; omega
  have hlenZ : x.lenZ = x.nBC * x.nAC * x.nACU * x.nCU * stride := by simp [IncProdInst.lenZ, h2L]
  let initL : List ℤ := [(nQueries : ℤ), x.nAC, x.nACU, x.nCU, Q, nP,
    Q_READ, Q_POOL, READ_BLK, READ_I, READ_D,
    POINT_BIN, POINT_ROW, POINT_PHASE, ROW_QUOT, ROW_REM, Z_OUT, RAW_OUT]
  refine sr_setToThen (stride : ℤ) ?_
    (by simp [initL, frame, Expr.Safe, Expr.val, Op.eval, Q, hstride_z, abs_le, -abs_mul]; omega)
    (by simp only [Expr.cost]; omega)
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega) (by simp only [Expr.cost]; omega)
  let Iq (q : ℕ) (σ : State) : Prop :=
    q ≤ nQueries ∧ (∀ r < 18, σ.loc r = frame initL r) ∧ σ.loc 18 = (stride : ℤ) ∧ σ.loc 19 = (q : ℤ) ∧
    (∀ qF : Fin nQueries, qF.val < q →
      let ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD (qRead qF) (qPool qF)
      σ.mem (RAW_OUT + 2 * qF.val) = ans.1 ∧ σ.mem (RAW_OUT + 2 * qF.val + 1) = ans.2) ∧
    (∀ a, a < RAW_OUT ∨ RAW_OUT + 2 * nQueries ≤ a → σ.mem a = μ a)
  refine Ends.pieceThen (T₁ := nQueries * 256 + 6) (R := Iq nQueries)
    ((Ends.whileConst (Q := Iq nQueries) Iq nQueries 250 ?sQ ?rQ ?dQ
      (by change nQueries * (3 + 1 + 250) + (3 + 1) ≤ nQueries * 256 + 6; omega)).mono le_rfl (fun _ h => h)) ?_
    (by simp only [Expr.cost]; omega)
  case sQ =>
    exact ⟨Nat.zero_le _, fun r hr => by dsimp only [initL, Q]; rw [Function.update_of_ne (by omega : r ≠ 19), Function.update_of_ne (by omega : r ≠ 18)]; norm_cast,
      by simp, by simp, fun _ h => by omega, fun _ _ => rfl⟩
  case rQ =>
    intro q ⟨locq, μq⟩ hq ⟨_, hlocq, h18q, h19q, hdone, hpres⟩; dsimp only at hlocq h18q h19q hdone hpres
    have h0q : locq 0 = (nQueries : ℤ) := by simpa [initL, frame] using hlocq 0 (by omega)
    have h1q : locq 1 = (x.nAC : ℤ) := by simpa [initL, frame] using hlocq 1 (by omega)
    have h2q : locq 2 = (x.nACU : ℤ) := by simpa [initL, frame] using hlocq 2 (by omega)
    have h3q : locq 3 = (x.nCU : ℤ) := by simpa [initL, frame] using hlocq 3 (by omega)
    have h4q : locq 4 = (Q : ℤ) := by simpa [initL, frame] using hlocq 4 (by omega)
    have h5q : locq 5 = (nP : ℤ) := by simpa [initL, frame] using hlocq 5 (by omega)
    have h6q : locq 6 = (Q_READ : ℤ) := by simpa [initL, frame] using hlocq 6 (by omega)
    have h7q : locq 7 = (Q_POOL : ℤ) := by simpa [initL, frame] using hlocq 7 (by omega)
    have h8q : locq 8 = (READ_BLK : ℤ) := by simpa [initL, frame] using hlocq 8 (by omega)
    have h9q : locq 9 = (READ_I : ℤ) := by simpa [initL, frame] using hlocq 9 (by omega)
    have h10q : locq 10 = (READ_D : ℤ) := by simpa [initL, frame] using hlocq 10 (by omega)
    have h11q : locq 11 = (POINT_BIN : ℤ) := by simpa [initL, frame] using hlocq 11 (by omega)
    have h12q : locq 12 = (POINT_ROW : ℤ) := by simpa [initL, frame] using hlocq 12 (by omega)
    have h13q : locq 13 = (POINT_PHASE : ℤ) := by simpa [initL, frame] using hlocq 13 (by omega)
    have h14q : locq 14 = (ROW_QUOT : ℤ) := by simpa [initL, frame] using hlocq 14 (by omega)
    have h15q : locq 15 = (ROW_REM : ℤ) := by simpa [initL, frame] using hlocq 15 (by omega)
    have h16q : locq 16 = (Z_OUT : ℤ) := by simpa [initL, frame] using hlocq 16 (by omega)
    have h17q : locq 17 = (RAW_OUT : ℤ) := by simpa [initL, frame] using hlocq 17 (by omega)
    let qF : Fin nQueries := ⟨q, hq⟩
    set r := qRead qF; set a := qPool qF; set b := readBlock r; set i := readI r; set d := readD r
    set pt := b.val * nP + a.val; set bin := pointBin (b, a); set row := pointFullRow (b, a); set xi := pointPhase (b, a)
    set ac := row.val / x.nCU; set cu := row.val % x.nCU
    have hpt_lt : pt < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
    have hi_lt : i.val < x.nBC := lt_of_lt_of_le i.isLt hnI
    have hbin_lt : bin.val < x.nACU := lt_of_lt_of_le bin.isLt hnBin
    have hac_lt : ac < x.nAC := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le row.isLt hnRow)
    have hcu_lt : cu < x.nCU := Nat.mod_lt _ hnCU
    have hflat_lt : ((i.val * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu < x.nBC * x.nAC * x.nACU * x.nCU := by
      have h1 : i.val * x.nAC + ac < x.nBC * x.nAC := by have := Nat.mul_le_mul_right x.nAC hi_lt; rw [Nat.succ_mul] at this; omega
      have h2 : (i.val * x.nAC + ac) * x.nACU + bin.val < x.nBC * x.nAC * x.nACU := by have := Nat.mul_le_mul_right x.nACU h1; rw [Nat.succ_mul] at this; omega
      have h3 := Nat.mul_le_mul_right x.nCU h2; rw [Nat.succ_mul] at h3; omega
    set pos := (((i.val * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu) * stride
    have hpos_le : pos + stride ≤ x.lenZ := by rw [hlenZ]; have := Nat.mul_le_mul_right stride hflat_lt; rw [Nat.succ_mul] at this; omega
    have hZ_sub : ∀ e' < stride, μq (Z_OUT + pos + e') = (incProdList x).getD (pos + e') 0 := by
      intro e' he'
      have hk_lt : pos + e' < x.lenZ := by omega
      rw [hpres _ (by by_contra h; push Not at h; have := (hdisj _ h.1 h.2).2.2.2.2.2.2.2.2.2.2; omega)]
      have hlen_list : (incProdList x).length = x.lenZ := by simp [incProdList]
      rw [show Z_OUT + pos + e' = Z_OUT + (pos + e') by omega, hZ (pos + e') (by omega)]
      rw [List.getD_eq_getElem _ _ (by omega)]
    have hout : ∀ addr, ¬ (RAW_OUT ≤ addr ∧ addr < RAW_OUT + 2 * nQueries) → μq addr = μ addr := fun addr h => hpres addr (by omega)
    have hμ_qr : μq (Q_READ + q) = (r.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).1; omega)]; exact hQR qF
    have hμ_qp : μq (Q_POOL + q) = (a.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.1; omega)]; exact hQP qF
    have hμ_rb : μq (READ_BLK + r.val) = (b.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.1; have := r.isLt; omega)]; exact hRB r
    have hμ_ri : μq (READ_I + r.val) = (i.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.1; have := r.isLt; omega)]; exact hRI r
    have hμ_rd : μq (READ_D + r.val) = (d.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.1; have := r.isLt; omega)]; exact hRD r
    have hμ_pb : μq (POINT_BIN + pt) = (bin.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.2.1; omega)]; simpa [pt, add_assoc] using hPB b a
    have hμ_pr : μq (POINT_ROW + pt) = (row.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.2.2.1; omega)]; simpa [pt, add_assoc] using hPR b a
    have hμ_pp : μq (POINT_PHASE + pt) = (xi.val : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.2.2.2.1; omega)]; simpa [pt, add_assoc] using hPP b a
    have hμ_rq : μq (ROW_QUOT + row.val) = (ac : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.2.2.2.2.1; have := row.isLt; omega)]; exact hRQ row.val row.isLt
    have hμ_rr : μq (ROW_REM + row.val) = (cu : ℤ) := by rw [hout _ (fun h => by have := (hdisj _ h.1 h.2).2.2.2.2.2.2.2.2.2.1; have := row.isLt; omega)]; exact hRR row.val row.isLt
    have hd_lt : d.val < Q := ZMod.val_lt d; have hxi_lt : xi.val < Q := ZMod.val_lt xi
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h19q, h0q]; omega, ?_⟩
    refine sr_setToThen (r.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h6q, h19q, hμ_qr, abs_le]; omega) (by simp only [Expr.cost]; omega)
    refine sr_setToThen (a.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h7q, h19q, hμ_qp, abs_le]; omega) (by simp only [Expr.cost]; omega)
    refine sr_setToThen (b.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h8q, hμ_rb, abs_le]; have := r.isLt; omega) (by simp only [Expr.cost]; omega)
    refine sr_setToThen (i.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h9q, hμ_ri, abs_le]; have := r.isLt; omega) (by simp only [Expr.cost]; omega)
    refine sr_setToThen (d.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h10q, hμ_rd, abs_le]; have := r.isLt; omega) (by simp only [Expr.cost]; omega)
    refine sr_setToThen (pt : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, h5q, pt, abs_le]; omega) (by simp only [Expr.cost]; omega)
    refine sr_setToThen (bin.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h11q, hμ_pb, abs_le]; omega) (by simp only [Expr.cost]; omega)
    refine sr_setToThen (row.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h12q, hμ_pr, abs_le]; omega) (by simp only [Expr.cost]; omega)
    refine sr_setToThen (xi.val : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h13q, hμ_pp, abs_le]; omega) (by simp only [Expr.cost]; omega)
    refine sr_setToThen (ac : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h14q, hμ_rq, abs_le]; have := row.isLt; omega) (by simp only [Expr.cost]; omega)
    refine sr_setToThen (cu : ℤ) ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h15q, hμ_rr, abs_le]; have := row.isLt; omega) (by simp only [Expr.cost]; omega)
    have hmul_le1 : i.val * x.nAC + ac ≤ x.lenZ := by
      have h1 : i.val * x.nAC + ac < x.nBC * x.nAC := by have := Nat.mul_le_mul_right x.nAC hi_lt; rw [Nat.succ_mul] at this; omega
      have h2 : x.nBC * x.nAC ≤ x.lenZ := by
        rw [hlenZ]; have : 1 ≤ x.nACU * x.nCU * stride := Nat.mul_pos (Nat.mul_pos (by omega) hnCU) (by dsimp only [stride]; omega)
        simpa [mul_assoc] using Nat.mul_le_mul_left (x.nBC * x.nAC) this
      omega
    have hmul_le2 : (i.val * x.nAC + ac) * x.nACU + bin.val ≤ x.lenZ := by
      have h1 : (i.val * x.nAC + ac) * x.nACU + bin.val < x.nBC * x.nAC * x.nACU := by
        have h0 : i.val * x.nAC + ac < x.nBC * x.nAC := by have := Nat.mul_le_mul_right x.nAC hi_lt; rw [Nat.succ_mul] at this; omega
        have := Nat.mul_le_mul_right x.nACU h0; rw [Nat.succ_mul] at this; omega
      have h2 : x.nBC * x.nAC * x.nACU ≤ x.lenZ := by
        rw [hlenZ]; have : 1 ≤ x.nCU * stride := Nat.mul_pos hnCU (by dsimp only [stride]; omega)
        simpa [mul_assoc] using Nat.mul_le_mul_left (x.nBC * x.nAC * x.nACU) this
      omega
    have hmul_le3 : ((i.val * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu ≤ x.lenZ := by
      have h2 : x.nBC * x.nAC * x.nACU * x.nCU ≤ x.lenZ := by
        rw [hlenZ]; exact Nat.le_mul_of_pos_right _ (by dsimp only [stride]; omega)
      omega
    have hac_nn : (0 : ℤ) ≤ (ac : ℤ) := Int.natCast_nonneg _
    have hbin_nn : (0 : ℤ) ≤ (bin.val : ℤ) := Int.natCast_nonneg _
    have hcu_nn : (0 : ℤ) ≤ (cu : ℤ) := Int.natCast_nonneg _
    have hmul_w1 : (i.val : ℤ) * x.nAC ≤ lim.word := by
      have : i.val * x.nAC ≤ x.lenZ := le_trans (by omega) hmul_le1
      exact_mod_cast le_trans (Int.ofNat_le.mpr (le_trans this (by omega))) hsw
    have hmul_w1b : (i.val : ℤ) * x.nAC + ac ≤ lim.word := by exact_mod_cast le_trans (Int.ofNat_le.mpr (le_trans hmul_le1 (by omega))) hsw
    have hmul_w2 : ((i.val : ℤ) * x.nAC + ac) * x.nACU ≤ lim.word := by
      have : (i.val * x.nAC + ac) * x.nACU ≤ x.lenZ := le_trans (by omega) hmul_le2
      exact_mod_cast le_trans (Int.ofNat_le.mpr (le_trans this (by omega))) hsw
    have hmul_w2b : ((i.val : ℤ) * x.nAC + ac) * x.nACU + bin.val ≤ lim.word := by exact_mod_cast le_trans (Int.ofNat_le.mpr (le_trans hmul_le2 (by omega))) hsw
    have hmul_w3 : (((i.val : ℤ) * x.nAC + ac) * x.nACU + bin.val) * x.nCU ≤ lim.word := by
      have : ((i.val * x.nAC + ac) * x.nACU + bin.val) * x.nCU ≤ x.lenZ := le_trans (by omega) hmul_le3
      exact_mod_cast le_trans (Int.ofNat_le.mpr (le_trans this (by omega))) hsw
    have hmul_w3b : (((i.val : ℤ) * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu ≤ lim.word := by exact_mod_cast le_trans (Int.ofNat_le.mpr (le_trans hmul_le3 (by omega))) hsw
    have hpos_z : ((((i.val : ℤ) * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu) * stride = (pos : ℤ) := by dsimp only [pos]; push_cast; ring
    have hnn1 : (0 : ℤ) ≤ (i.val : ℤ) * x.nAC := by positivity
    have hnn2 : (0 : ℤ) ≤ ((i.val : ℤ) * x.nAC + ac) * x.nACU := by positivity
    have hnn3 : (0 : ℤ) ≤ (((i.val : ℤ) * x.nAC + ac) * x.nACU + bin.val) * x.nCU := by positivity
    refine sr_setToThen (pos : ℤ) ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, h1q, h2q, h3q, h18q, hpos_z, abs_le, -abs_mul]; omega)
      (by simp only [Expr.cost]; omega)
    refine sr_setToThen ((d.val + xi.val : ℕ) : ℤ) ?_
      (by simp only [Expr.Safe, Expr.val, Op.eval, Function.update_self,
            Function.update_of_ne (by omega : (24 : ℕ) ≠ 31), Function.update_of_ne (by omega : (24 : ℕ) ≠ 30),
            Function.update_of_ne (by omega : (24 : ℕ) ≠ 29), Function.update_of_ne (by omega : (24 : ℕ) ≠ 28),
            Function.update_of_ne (by omega : (24 : ℕ) ≠ 27), Function.update_of_ne (by omega : (24 : ℕ) ≠ 26),
            Function.update_of_ne (by omega : (24 : ℕ) ≠ 25),
            Function.update_of_ne (by omega : (28 : ℕ) ≠ 31), Function.update_of_ne (by omega : (28 : ℕ) ≠ 30),
            Function.update_of_ne (by omega : (28 : ℕ) ≠ 29), abs_le]
          exact ⟨⟨trivial, trivial, by omega, by omega⟩, by omega⟩)
      (by simp only [Expr.cost]; omega)
    set target := (d + xi).val
    have htarget_lt : target < Q := ZMod.val_lt _
    have htarget_eq : target = if d.val + xi.val < Q then d.val + xi.val else d.val + xi.val - Q := srZModAddVal d xi
    refine Ends.pieceThen (T₁ := 16) (R := fun σ =>
      μq = σ.mem ∧ (∀ reg < 20, σ.loc reg = locq reg) ∧ σ.loc 31 = (pos : ℤ) ∧ σ.loc 32 = (target : ℤ)) ?_ ?_
      (by simp only [Expr.cost]; omega)
    · refine Ends.iteLast (fun hlt => ?_) (fun hge => ?_)
        (by simp [Cond.Safe, Expr.Safe]) (by simp only [Cond.cost, Expr.cost]; omega)
      · have hlt' : d.val + xi.val < Q := by
          simp only [Cond.Holds, Expr.val, Function.update_self,
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 32), Function.update_of_ne (by omega : (4 : ℕ) ≠ 31),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 30), Function.update_of_ne (by omega : (4 : ℕ) ≠ 29),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 28), Function.update_of_ne (by omega : (4 : ℕ) ≠ 27),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 26), Function.update_of_ne (by omega : (4 : ℕ) ≠ 25),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 24), Function.update_of_ne (by omega : (4 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 22), Function.update_of_ne (by omega : (4 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 20), h4q] at hlt; omega
        refine Ends.skip
          ⟨rfl, fun reg hreg => by simp [Function.update_of_ne (by omega : reg ≠ 32), Function.update_of_ne (by omega : reg ≠ 31),
            Function.update_of_ne (by omega : reg ≠ 30), Function.update_of_ne (by omega : reg ≠ 29),
            Function.update_of_ne (by omega : reg ≠ 28), Function.update_of_ne (by omega : reg ≠ 27),
            Function.update_of_ne (by omega : reg ≠ 26), Function.update_of_ne (by omega : reg ≠ 25),
            Function.update_of_ne (by omega : reg ≠ 24), Function.update_of_ne (by omega : reg ≠ 23),
            Function.update_of_ne (by omega : reg ≠ 22), Function.update_of_ne (by omega : reg ≠ 21),
            Function.update_of_ne (by omega : reg ≠ 20)],
            by simp, by dsimp only; rw [Function.update_self, htarget_eq, if_pos hlt']⟩
      · have hge' : ¬ (d.val + xi.val < Q) := by
          simp only [Cond.Holds, Expr.val, Function.update_self,
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 32), Function.update_of_ne (by omega : (4 : ℕ) ≠ 31),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 30), Function.update_of_ne (by omega : (4 : ℕ) ≠ 29),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 28), Function.update_of_ne (by omega : (4 : ℕ) ≠ 27),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 26), Function.update_of_ne (by omega : (4 : ℕ) ≠ 25),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 24), Function.update_of_ne (by omega : (4 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 22), Function.update_of_ne (by omega : (4 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 20), h4q] at hge; omega
        have ht' : (target : ℤ) = ((d.val + xi.val : ℕ) : ℤ) - (Q : ℤ) := by rw [htarget_eq, if_neg hge']; omega
        refine Ends.setLast ?_
          (by simp only [Expr.Safe, Expr.val, Op.eval, Function.update_self,
                Function.update_of_ne (by omega : (4 : ℕ) ≠ 32), Function.update_of_ne (by omega : (4 : ℕ) ≠ 31),
                Function.update_of_ne (by omega : (4 : ℕ) ≠ 30), Function.update_of_ne (by omega : (4 : ℕ) ≠ 29),
                Function.update_of_ne (by omega : (4 : ℕ) ≠ 28), Function.update_of_ne (by omega : (4 : ℕ) ≠ 27),
                Function.update_of_ne (by omega : (4 : ℕ) ≠ 26), Function.update_of_ne (by omega : (4 : ℕ) ≠ 25),
                Function.update_of_ne (by omega : (4 : ℕ) ≠ 24), Function.update_of_ne (by omega : (4 : ℕ) ≠ 23),
                Function.update_of_ne (by omega : (4 : ℕ) ≠ 22), Function.update_of_ne (by omega : (4 : ℕ) ≠ 21),
                Function.update_of_ne (by omega : (4 : ℕ) ≠ 20), h4q, abs_le]
              exact ⟨trivial, trivial, by omega, by omega⟩)
          (by simp only [Cond.cost, Expr.cost]; omega)
        refine ⟨rfl, fun reg hreg => by simp [Function.update_of_ne (by omega : reg ≠ 32), Function.update_of_ne (by omega : reg ≠ 31),
            Function.update_of_ne (by omega : reg ≠ 30), Function.update_of_ne (by omega : reg ≠ 29),
            Function.update_of_ne (by omega : reg ≠ 28), Function.update_of_ne (by omega : reg ≠ 27),
            Function.update_of_ne (by omega : reg ≠ 26), Function.update_of_ne (by omega : reg ≠ 25),
            Function.update_of_ne (by omega : reg ≠ 24), Function.update_of_ne (by omega : reg ≠ 23),
            Function.update_of_ne (by omega : reg ≠ 22), Function.update_of_ne (by omega : reg ≠ 21),
            Function.update_of_ne (by omega : reg ≠ 20)],
          by simp, by simp only [Expr.val, Op.eval, Function.update_self,
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 32), Function.update_of_ne (by omega : (4 : ℕ) ≠ 31),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 30), Function.update_of_ne (by omega : (4 : ℕ) ≠ 29),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 28), Function.update_of_ne (by omega : (4 : ℕ) ≠ 27),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 26), Function.update_of_ne (by omega : (4 : ℕ) ≠ 25),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 24), Function.update_of_ne (by omega : (4 : ℕ) ≠ 23),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 22), Function.update_of_ne (by omega : (4 : ℕ) ≠ 21),
            Function.update_of_ne (by omega : (4 : ℕ) ≠ 20), h4q, ht']⟩
    · rintro ⟨loc2, μ2⟩ ⟨rfl, hloc2, h31_2, h32_2⟩; dsimp only at hloc2 h31_2 h32_2
      have h4_2 : loc2 4 = (Q : ℤ) := (hloc2 4 (by omega)).trans h4q
      have h16_2 : loc2 16 = (Z_OUT : ℤ) := (hloc2 16 (by omega)).trans h16q
      have h17_2 : loc2 17 = (RAW_OUT : ℤ) := (hloc2 17 (by omega)).trans h17q
      have h19_2 : loc2 19 = (q : ℤ) := (hloc2 19 (by omega)).trans h19q
      set c1 := (incProdList x).getD (pos + 2 * target) 0
      set s1 := (incProdList x).getD (pos + 2 * target + 1) 0
      have hZ_c1 : μq (Z_OUT + pos + 2 * target) = c1 := hZ_sub (2 * target) (by dsimp only [stride]; omega)
      have hZ_s1 : μq (Z_OUT + pos + 2 * target + 1) = s1 := by
        simpa [s1, add_assoc] using hZ_sub (2 * target + 1) (by dsimp only [stride]; omega)
      have hto_c1 : ((Z_OUT : ℤ) + (pos : ℤ) + 2 * (target : ℤ)).toNat = Z_OUT + pos + 2 * target := by omega
      have hto_s1 : ((Z_OUT : ℤ) + (pos : ℤ) + 2 * (target : ℤ) + 1).toNat = Z_OUT + pos + 2 * target + 1 := by omega
      refine sr_setToThen c1 ?_
        (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h16_2, h31_2, h32_2, hto_c1, hZ_c1, abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      refine sr_setToThen s1 ?_
        (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h16_2, h31_2, h32_2, hto_s1, hZ_s1, abs_le]; omega)
        (by simp only [Expr.cost]; omega)
      set ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD r a
      have hans_bd : |ans.1| ≤ lim.word ∧ |ans.2| ≤ lim.word := hwb_ans qF
      have hbd1 : -lim.word ≤ ans.1 ∧ ans.1 ≤ lim.word := abs_le.mp hans_bd.1
      have hbd2 : -lim.word ≤ ans.2 ∧ ans.2 ≤ lim.word := abs_le.mp hans_bd.2
      refine Ends.pieceThen (T₁ := 50) (R := fun σ =>
        (∀ reg < 20, σ.loc reg = locq reg) ∧
        σ.mem (RAW_OUT + 2 * q) = ans.1 ∧ σ.mem (RAW_OUT + 2 * q + 1) = ans.2 ∧
        (∀ a', a' ≠ RAW_OUT + 2 * q → a' ≠ RAW_OUT + 2 * q + 1 → σ.mem a' = μq a')) ?_ ?_
        (by simp only [Expr.cost]; omega)
      · refine Ends.iteLast (fun hlt => ?_) (fun hge => ?_)
          (by simp [Cond.Safe, Expr.Safe, Expr.val, Op.eval, h32_2, abs_le]; omega)
          (by simp only [Cond.cost, Expr.cost]; omega)
        · have hlt' : target + 1 < Q := by simp [Cond.Holds, Expr.val, Op.eval, h32_2, h4_2] at hlt; omega
          set p2 := Z_OUT + pos + 2 * (target + Q)
          set c2 := (incProdList x).getD (pos + 2 * (target + Q)) 0
          set s2 := (incProdList x).getD (pos + 2 * (target + Q) + 1) 0
          have hZ_c2 : μq p2 = c2 := hZ_sub (2 * (target + Q)) (by dsimp only [stride]; omega)
          have hZ_s2 : μq (p2 + 1) = s2 := by simpa [p2, s2, add_assoc] using hZ_sub (2 * (target + Q) + 1) (by dsimp only [stride]; omega)
          have hans1 : ans.1 = c1 + c2 := by simp [ans, srCyclicRawAnswer, Q, r, a, b, i, d, xi, bin, row, ac, cu, pos, target, stride, hlt', c1, c2]
          have hans2 : ans.2 = s1 + s2 := by simp [ans, srCyclicRawAnswer, Q, r, a, b, i, d, xi, bin, row, ac, cu, pos, target, stride, hlt', s1, s2]
          have hto_p2 : ((p2 : ℕ) : ℤ).toNat = p2 := Int.toNat_natCast _
          have hto_p21 : ((p2 : ℤ) + 1).toNat = p2 + 1 := by omega
          have hto_r1 : ((RAW_OUT : ℤ) + 2 * (q : ℤ) + 1).toNat = RAW_OUT + 2 * q + 1 := by omega
          refine sr_setToThen (p2 : ℤ) ?_
            (by simp [Expr.Safe, Expr.val, Op.eval, h16_2, h31_2, h32_2, h4_2, p2, abs_le, -abs_mul]; omega)
            (by simp only [Cond.cost, Expr.cost]; omega)
          refine sr_storeToThen (RAW_OUT + 2 * q) (c1 + c2) ?_
            (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h17_2, h19_2, hto_p2, hZ_c2, ← hans1, abs_le, -abs_mul]; omega)
            (by simp only [Cond.cost, Expr.cost]; omega)
          have hμ_s2 : Function.update μq (RAW_OUT + 2 * q) (c1 + c2) (p2 + 1) = s2 := by
            rw [Function.update_of_ne (by
              have := (hdisj (RAW_OUT + 2 * q) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2
              dsimp only [p2]; omega)]
            exact hZ_s2
          refine Ends.storeLast ?_
            (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h17_2, h19_2, hto_p21, hμ_s2, ← hans2, abs_le, -abs_mul]; omega)
            (by simp only [Cond.cost, Expr.cost]; omega)
          refine ⟨fun reg hreg => by simp [Function.update_of_ne (by omega : reg ≠ 35), Function.update_of_ne (by omega : reg ≠ 34), Function.update_of_ne (by omega : reg ≠ 33), hloc2 reg hreg],
            by dsimp only; simp only [Expr.val, Op.eval, Function.update_of_ne (by omega : (17 : ℕ) ≠ 35), Function.update_of_ne (by omega : (17 : ℕ) ≠ 34), Function.update_of_ne (by omega : (17 : ℕ) ≠ 33), Function.update_of_ne (by omega : (19 : ℕ) ≠ 35), Function.update_of_ne (by omega : (19 : ℕ) ≠ 34), Function.update_of_ne (by omega : (19 : ℕ) ≠ 33), h17_2, h19_2, show ((2 : ℕ) : ℤ) = 2 by rfl, show ((1 : ℕ) : ℤ) = 1 by rfl, hto_r1, Function.update_of_ne (by omega : RAW_OUT + 2 * q ≠ RAW_OUT + 2 * q + 1), Function.update_self, hans1],
            by dsimp only; simp only [Expr.val, Op.eval, Function.update_self, Function.update_of_ne (by omega : (17 : ℕ) ≠ 35), Function.update_of_ne (by omega : (17 : ℕ) ≠ 34), Function.update_of_ne (by omega : (17 : ℕ) ≠ 33), Function.update_of_ne (by omega : (19 : ℕ) ≠ 35), Function.update_of_ne (by omega : (19 : ℕ) ≠ 34), Function.update_of_ne (by omega : (19 : ℕ) ≠ 33), Function.update_of_ne (by omega : (34 : ℕ) ≠ 35), h17_2, h19_2, show ((2 : ℕ) : ℤ) = 2 by rfl, show ((1 : ℕ) : ℤ) = 1 by rfl, hto_r1, hto_p21, hμ_s2, hans2],
            fun a' h1 h2 => by dsimp only; simp only [Expr.val, Op.eval, Function.update_of_ne (by omega : (17 : ℕ) ≠ 35), Function.update_of_ne (by omega : (17 : ℕ) ≠ 34), Function.update_of_ne (by omega : (17 : ℕ) ≠ 33), Function.update_of_ne (by omega : (19 : ℕ) ≠ 35), Function.update_of_ne (by omega : (19 : ℕ) ≠ 34), Function.update_of_ne (by omega : (19 : ℕ) ≠ 33), h17_2, h19_2, show ((2 : ℕ) : ℤ) = 2 by rfl, show ((1 : ℕ) : ℤ) = 1 by rfl, hto_r1, Function.update_of_ne h1, Function.update_of_ne h2]⟩
        · have hge' : ¬ (target + 1 < Q) := by simp [Cond.Holds, Expr.val, Op.eval, h32_2, h4_2] at hge; omega
          have hans1 : ans.1 = c1 := by simp [ans, srCyclicRawAnswer, Q, r, a, b, i, d, xi, bin, row, ac, cu, pos, target, stride, hge', c1]
          have hans2 : ans.2 = s1 := by simp [ans, srCyclicRawAnswer, Q, r, a, b, i, d, xi, bin, row, ac, cu, pos, target, stride, hge', s1]
          have hto_r1 : ((RAW_OUT : ℤ) + 2 * (q : ℤ) + 1).toNat = RAW_OUT + 2 * q + 1 := by omega
          refine sr_storeToThen (RAW_OUT + 2 * q) c1 ?_
            (by simp [Expr.Safe, Expr.val, Op.eval, h17_2, h19_2, ← hans1, abs_le, -abs_mul]; omega)
            (by simp only [Cond.cost, Expr.cost]; omega)
          refine Ends.storeLast ?_
            (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h17_2, h19_2, ← hans2, abs_le, -abs_mul]; omega)
            (by simp only [Cond.cost, Expr.cost]; omega)
          refine ⟨fun reg hreg => by simp [Function.update_of_ne (by omega : reg ≠ 34), Function.update_of_ne (by omega : reg ≠ 33), hloc2 reg hreg],
            by dsimp only; simp only [Expr.val, Op.eval, Function.update_of_ne (by omega : (17 : ℕ) ≠ 34), Function.update_of_ne (by omega : (17 : ℕ) ≠ 33), Function.update_of_ne (by omega : (19 : ℕ) ≠ 34), Function.update_of_ne (by omega : (19 : ℕ) ≠ 33), h17_2, h19_2, show ((2 : ℕ) : ℤ) = 2 by rfl, show ((1 : ℕ) : ℤ) = 1 by rfl, hto_r1, Function.update_of_ne (by omega : RAW_OUT + 2 * q ≠ RAW_OUT + 2 * q + 1), Function.update_self, hans1],
            by dsimp only; simp only [Expr.val, Op.eval, Function.update_self, Function.update_of_ne (by omega : (17 : ℕ) ≠ 34), Function.update_of_ne (by omega : (17 : ℕ) ≠ 33), Function.update_of_ne (by omega : (19 : ℕ) ≠ 34), Function.update_of_ne (by omega : (19 : ℕ) ≠ 33), h17_2, h19_2, show ((2 : ℕ) : ℤ) = 2 by rfl, show ((1 : ℕ) : ℤ) = 1 by rfl, hto_r1, hans2],
            fun a' h1 h2 => by dsimp only; simp only [Expr.val, Op.eval, Function.update_of_ne (by omega : (17 : ℕ) ≠ 34), Function.update_of_ne (by omega : (17 : ℕ) ≠ 33), Function.update_of_ne (by omega : (19 : ℕ) ≠ 34), Function.update_of_ne (by omega : (19 : ℕ) ≠ 33), h17_2, h19_2, show ((2 : ℕ) : ℤ) = 2 by rfl, show ((1 : ℕ) : ℤ) = 1 by rfl, hto_r1, Function.update_of_ne h1, Function.update_of_ne h2]⟩
      · rintro ⟨loc3, μ3⟩ ⟨hloc3, hR1, hR2, hpres3⟩; dsimp only at hloc3 hR1 hR2 hpres3
        refine Ends.setLast ?_
          (by simp [Expr.Safe, Expr.val, Op.eval, hloc3 19 (by omega), h19q, abs_le]; omega)
          (by simp only [Expr.cost]; omega)
        refine ⟨hq, fun reg hreg => by dsimp only; rw [Function.update_of_ne (by omega : reg ≠ 19), hloc3 reg (by omega), hlocq reg hreg],
          by dsimp only; rw [Function.update_of_ne (by omega), hloc3 18 (by omega), h18q],
          by simp [Expr.val, Op.eval, hloc3 19 (by omega), h19q], fun q' hq' => ?_,
          fun a' ha' => by dsimp only; rw [hpres3 a' (by omega) (by omega)]; exact hpres a' ha'⟩
        by_cases hqq : q'.val = q
        · have : q' = qF := Fin.ext hqq; subst this; exact ⟨hR1, hR2⟩
        · dsimp only; rw [hpres3 _ (by omega) (by omega), hpres3 _ (by omega) (by omega)]; exact hdone q' (by omega)
  case dQ =>
    intro ⟨locf, μf⟩ hI
    have h0f : locf 0 = (nQueries : ℤ) := by simpa [initL, frame] using hI.2.1 0 (by omega)
    have h19f := hI.2.2.2.1; dsimp only at h19f
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp only [Cond.Holds, Expr.val, h19f, h0f]; omega, hI⟩
  rintro ⟨locF, μF⟩ ⟨_, hlocF, _, _, hdoneF, hpresF⟩; dsimp only at hlocF hdoneF hpresF
  have h0F : locF 0 = (nQueries : ℤ) := by simpa [initL, frame] using hlocF 0 (by omega)
  refine Ends.setLast ?_ (by simp [Expr.Safe, Expr.val, h0F]) (by simp only [Expr.cost]; omega)
  exact ⟨by simp [Expr.val, h0F], fun qF => hdoneF qF qF.isLt, hpresF⟩

end APSPResearch.Modular.SharedRows

end
end

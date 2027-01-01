module

public import Submission.M117
public import Submission.M119
public import Submission.M129
public import Submission.M13
public import Submission.M131
public import Submission.M139
public import Submission.M140
public import Submission.M147
public import Submission.M152
public import Submission.M160
public import Submission.M171
public import Submission.M188
public import Submission.M195
public import Submission.M201
public meta import Submission.M3
public import Submission.M346
public import Submission.M50
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Shared-rows 2.8532298, outer-bin loop: definitions (`ModSr2LayCoreRamBinsDefs`)

* `Sr2lbCS packBody helpers`: the statement of `sr2lcmD_callSub` for a fixed pack body
  (`sr2lb_callSub : ∃ packBody helpers, Sr2lbCS packBody helpers`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The body of `sr2lcmD_callSub` for fixed `packBody`, `helpers`. -/
def Sr2lbCS (packBody : ℕ → Stmt) (helpers : List Stmt) : Prop :=
    ∀ {lim : Limits} {P_IP R : Program}
      {dp iPack iIP iExtract iH : ℕ} {T_IP : List ℕ → ℕ} {need_IP : List ℕ → Need}
      (_hIP : SolvesN incProdTask P_IP iIP T_IP need_IP)
      {nB numI nJ w nP nBin nRow nMid nR nQueries Bd : ℕ}
      (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
      {inst : SrListInst nB numI nJ w} {μ : ℕ → ℤ}
      (csr : SrListCsr inst μ)
      (inst' : SrListInst nB numI nJ w) (_hT' : inst'.T = inst.T)
      (_hL_val : ∀ p < csr.lOff (nB * nJ),
        0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
      (pool : Fin nJ → Fin nP)
      (pointBin : Fin nB × Fin nP → Fin nBin)
      (pointFullRow : Fin nB × Fin nP → Fin nRow)
      (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
      (leftMiddle : Fin nB → Fin nJ → Fin nMid)
      (decodeMid : Fin nMid → Option (Fin nJ))
      (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
      (qRead : Fin nQueries → Fin nR) (qPool : Fin nQueries → Fin nP)
      (donors : List (Fin nB × Fin nJ)) (_hnd : donors.Nodup)
      (_hen : ∀ bj : Fin nB × Fin nJ, bj ∈ donors ↔ (inst'.L bj.1 bj.2).Nonempty)
      (_hL' : ∀ bj ∈ donors, inst'.L bj.1 bj.2 = inst.L bj.1 bj.2)
      (ar : SrCyclicPackArena nB numI nJ w nP nBin nRow nMid nR nQueries donors.length
        (csr.lOff (nB * nJ)) (incMixDims s.1 s.2) t lim.space)
      (_hLV_eq : csr.L_VAL = ar.L_VAL) (_hLO_eq : csr.L_OFF = ar.L_OFF)
      (_hT_eq : csr.T_TAB = ar.T_TAB)
      (_hPack : (P_IP ++ R)[iPack]? = some (packBody iH))
      (_hHelp : ∀ q (hq : q < helpers.length), (P_IP ++ R)[iH + q]? = some (helpers[q]'hq))
      (_hExtract : (P_IP ++ R)[iExtract]? = some srExtractCyclicZBody)
      (_hdp : dp + 1 < lim.depth) (_hsw : (lim.space : ℤ) ≤ lim.word) (_hw4 : (4 : ℤ) ≤ lim.word)
      (_hQ4_w : ((4 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
      (_hBd_ge1 : 1 ≤ Bd) (_hBd_w : (Bd : ℤ) ≤ lim.word)
      (_hd_pos : 0 < (incMixDims s.1 s.2).BC ^ t ∧ 0 < (incMixDims s.1 s.2).AB ^ t ∧
        0 < (incMixDims s.1 s.2).AC ^ t ∧ 0 < (incMixDims s.1 s.2).ACU ^ t ∧
        0 < (incMixDims s.1 s.2).ABU ^ t ∧ 0 < (incMixDims s.1 s.2).CU ^ t)
      (_hnI : numI ≤ (incMixDims s.1 s.2).BC ^ t)
      (_hnBin : nBin ≤ (incMixDims s.1 s.2).ACU ^ t)
      (_hnMid : nMid ≤ (incMixDims s.1 s.2).AB ^ t * (incMixDims s.1 s.2).ABU ^ t)
      (_hnRow : nRow ≤ (incMixDims s.1 s.2).AC ^ t * (incMixDims s.1 s.2).CU ^ t)
      (_hsplit : IncPhiSplit (incMixUs s.1 s.2) (incMixDims s.1 s.2) Φ_block)
      (_hlenΦ : Φ_block.length =
        (incMixDims s.1 s.2).ACU * (incMixDims s.1 s.2).ABU * (incMixDims s.1 s.2).CU)
      (_hbinΦ : ∀ v ∈ Φ_block, v = 0 ∨ v = 1)
      (_hPOOL : ∀ j : Fin nJ, μ (ar.POOL + j.val) = ((pool j).val : ℤ))
      (_hPB : ∀ (b : Fin nB) (a : Fin nP),
        μ (ar.POINT_BIN + b.val * nP + a.val) = ((pointBin (b, a)).val : ℤ))
      (_hPR : ∀ (b : Fin nB) (a : Fin nP),
        μ (ar.POINT_ROW + b.val * nP + a.val) = ((pointFullRow (b, a)).val : ℤ))
      (_hPP : ∀ (b : Fin nB) (a : Fin nP),
        μ (ar.POINT_PHASE + b.val * nP + a.val) = ((pointPhase (b, a)).val : ℤ))
      (_hLM : ∀ (b : Fin nB) (j : Fin nJ),
        μ (ar.LEFT_MID + b.val * nJ + j.val) = ((leftMiddle b j).val : ℤ))
      (_hDON : ∀ k (hk : k < donors.length),
        μ (ar.DONORS + 2 * k) = ((donors[k]'hk).1.val : ℤ) ∧
          μ (ar.DONORS + 2 * k + 1) = ((donors[k]'hk).2.val : ℤ))
      (_hDEC : ∀ mid : Fin nMid, μ (ar.DECODE + mid.val) =
        match decodeMid mid with | some j => (j.val : ℤ) | none => -1)
      (_hQR : ∀ q : Fin nQueries, μ (ar.Q_READ + q.val) = ((qRead q).val : ℤ))
      (_hQP : ∀ q : Fin nQueries, μ (ar.Q_POOL + q.val) = ((qPool q).val : ℤ))
      (_hRB : ∀ r : Fin nR, μ (ar.READ_BLK + r.val) = ((readBlock r).val : ℤ))
      (_hRI : ∀ r : Fin nR, μ (ar.READ_I + r.val) = ((readI r).val : ℤ))
      (_hRD : ∀ r : Fin nR, μ (ar.READ_D + r.val) = ((readD r).val : ℤ))
      (_hPHI : Seg μ ar.PHI_IN Φ_block)
      (_hCU_w : ((incMixDims s.1 s.2).CU ^ t : ℤ) ≤ lim.word)
      (_hABU_w : ((incMixDims s.1 s.2).ABU ^ t : ℤ) ≤ lim.word)
      (_hbdX : ∀ ac (bin : Fin nBin) (mid : Fin nMid) (e₁ : ℕ),
        (srCyclicLeftEntry inst' pool pointBin pointFullRow pointPhase leftMiddle
          ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).1 ≤ Bd ∧
        (srCyclicLeftEntry inst' pool pointBin pointFullRow pointPhase leftMiddle
          ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).2 ≤ Bd)
      (_hwb_ans : ∀ q : Fin nQueries,
        let x := srCyclicMenuIncInst s t Φ_block inst' pool pointBin pointFullRow pointPhase
          leftMiddle decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
        let ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD
          (qRead q) (qPool q)
        |ans.1| ≤ lim.word ∧ |ans.2| ≤ lim.word)
      (_hneed : (need_IP (incProdTask.pars
        (srCyclicMenuIncInst s t Φ_block inst' pool pointBin pointFullRow pointPhase leftMiddle
          decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT))).Ok lim ar.ipFr (dp + 1)),
      let d := incMixDims s.1 s.2
      let Q : ℕ := 2 ^ w
      let x := srCyclicMenuIncInst s t Φ_block inst' pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
      Ends lim (P_IP ++ R) dp (srCyclicMenuCallBody iPack iIP iExtract)
        ⟨frame [(nRow : ℤ), nMid, numI, nP, nJ, Q, donors.length,
                d.BC ^ t, d.AB ^ t, d.AC ^ t, d.ACU ^ t, d.ABU ^ t, d.CU ^ t,
                d.ACU * d.ABU * d.CU,
                ar.POOL, ar.POINT_BIN, ar.POINT_ROW, ar.POINT_PHASE,
                ar.L_VAL, ar.L_OFF, ar.LEFT_MID, ar.DONORS, ar.DECODE, ar.T_TAB, ar.PHI_IN,
                ar.ROW_QUOT, ar.ROW_REM, ar.MID_QUOT, ar.MID_REM, ar.PHI_OUT, ar.X_OUT, ar.Y_OUT,
                d.BC, d.AB, d.AC, d.ACU, d.ABU, d.CU, t, Bd, ar.Z_OUT, ar.ipFr, ar.RAW_OUT,
                nQueries, ar.Q_READ, ar.Q_POOL, ar.READ_BLK, ar.READ_I, ar.READ_D], μ⟩
        (srCyclicMenuCallSteps d t w nRow nMid numI donors.length
          ((donors.map fun bj => (inst.L bj.1 bj.2).card).sum) nQueries
          (T_IP (incProdTask.pars x)))
        fun σ =>
          σ.loc 0 = (nQueries : ℤ) ∧
          (∀ q : Fin nQueries,
            let ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD
              (qRead q) (qPool q)
            σ.mem (ar.RAW_OUT + 2 * q.val) = ans.1 ∧ σ.mem (ar.RAW_OUT + 2 * q.val + 1) = ans.2) ∧
          ∀ a < ar.ROW_QUOT, σ.mem a = μ a


/-! ## The context of one bin step -/

/-- The values passed to the bin step (after the bin index `o`, which is argument `0`):
argument `k + 1` is the `k`-th field. -/
structure Sr2lbCtx where
  numR : ℕ
  numI : ℕ
  numJ : ℕ
  Q : ℕ
  nP : ℕ
  nE : ℕ
  nOut : ℕ
  nMid : ℕ
  nRow : ℕ
  TT : ℕ
  EI : ℕ
  ED : ℕ
  LO : ℕ
  LV : ℕ
  POOL : ℕ
  BK : ℕ
  ROW : ℕ
  MID : ℕ
  PHI : ℕ
  BC : ℕ
  AB : ℕ
  AC : ℕ
  ACU : ℕ
  ABU : ℕ
  CU : ℕ
  t : ℕ
  pBC : ℕ
  pAB : ℕ
  pAC : ℕ
  pACU : ℕ
  pABU : ℕ
  pCU : ℕ
  lenPhi : ℕ
  Bd : ℕ
  PB : ℕ
  PP : ℕ
  RB : ℕ
  QRA : ℕ
  QPA : ℕ
  SQ : ℕ
  CNTQ : ℕ
  DV : ℕ
  DJ : ℕ
  SD : ℕ
  CNTD : ℕ
  QREAD : ℕ
  QPOOL : ℕ
  DON : ℕ
  DEC : ℕ
  RQ : ℕ
  RR : ℕ
  MQ : ℕ
  MR : ℕ
  PHO : ℕ
  XO : ℕ
  YO : ℕ
  ZO : ℕ
  IPF : ℕ
  nPv : ℕ

/-- The arguments of the bin step for bin `o`. -/
def Sr2lbCtx.args (c : Sr2lbCtx) (o : ℕ) : List ℤ :=
  [(o : ℤ), (c.numR : ℤ), (c.numI : ℤ), (c.numJ : ℤ), (c.Q : ℤ), (c.nP : ℤ), (c.nE : ℤ), (c.nOut : ℤ), (c.nMid : ℤ), (c.nRow : ℤ), (c.TT : ℤ), (c.EI : ℤ), (c.ED : ℤ), (c.LO : ℤ), (c.LV : ℤ), (c.POOL : ℤ), (c.BK : ℤ), (c.ROW : ℤ), (c.MID : ℤ), (c.PHI : ℤ), (c.BC : ℤ), (c.AB : ℤ), (c.AC : ℤ), (c.ACU : ℤ), (c.ABU : ℤ), (c.CU : ℤ), (c.t : ℤ), (c.pBC : ℤ), (c.pAB : ℤ), (c.pAC : ℤ), (c.pACU : ℤ), (c.pABU : ℤ), (c.pCU : ℤ), (c.lenPhi : ℤ), (c.Bd : ℤ), (c.PB : ℤ), (c.PP : ℤ), (c.RB : ℤ), (c.QRA : ℤ), (c.QPA : ℤ), (c.SQ : ℤ), (c.CNTQ : ℤ), (c.DV : ℤ), (c.DJ : ℤ), (c.SD : ℤ), (c.CNTD : ℤ), (c.QREAD : ℤ), (c.QPOOL : ℤ), (c.DON : ℤ), (c.DEC : ℤ), (c.RQ : ℤ), (c.RR : ℤ), (c.MQ : ℤ), (c.MR : ℤ), (c.PHO : ℤ), (c.XO : ℤ), (c.YO : ℤ), (c.ZO : ℤ), (c.IPF : ℤ), (c.nPv : ℤ)]

@[simp] lemma Sr2lbCtx.fr_numR (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 1 = (c.numR : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_numI (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 2 = (c.numI : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_numJ (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 3 = (c.numJ : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_Q (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 4 = (c.Q : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_nP (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 5 = (c.nP : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_nE (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 6 = (c.nE : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_nOut (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 7 = (c.nOut : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_nMid (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 8 = (c.nMid : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_nRow (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 9 = (c.nRow : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_TT (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 10 = (c.TT : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_EI (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 11 = (c.EI : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_ED (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 12 = (c.ED : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_LO (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 13 = (c.LO : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_LV (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 14 = (c.LV : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_POOL (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 15 = (c.POOL : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_BK (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 16 = (c.BK : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_ROW (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 17 = (c.ROW : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_MID (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 18 = (c.MID : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_PHI (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 19 = (c.PHI : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_BC (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 20 = (c.BC : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_AB (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 21 = (c.AB : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_AC (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 22 = (c.AC : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_ACU (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 23 = (c.ACU : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_ABU (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 24 = (c.ABU : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_CU (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 25 = (c.CU : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_t (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 26 = (c.t : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_pBC (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 27 = (c.pBC : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_pAB (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 28 = (c.pAB : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_pAC (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 29 = (c.pAC : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_pACU (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 30 = (c.pACU : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_pABU (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 31 = (c.pABU : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_pCU (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 32 = (c.pCU : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_lenPhi (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 33 = (c.lenPhi : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_Bd (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 34 = (c.Bd : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_PB (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 35 = (c.PB : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_PP (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 36 = (c.PP : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_RB (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 37 = (c.RB : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_QRA (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 38 = (c.QRA : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_QPA (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 39 = (c.QPA : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_SQ (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 40 = (c.SQ : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_CNTQ (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 41 = (c.CNTQ : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_DV (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 42 = (c.DV : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_DJ (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 43 = (c.DJ : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_SD (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 44 = (c.SD : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_CNTD (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 45 = (c.CNTD : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_QREAD (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 46 = (c.QREAD : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_QPOOL (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 47 = (c.QPOOL : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_DON (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 48 = (c.DON : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_DEC (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 49 = (c.DEC : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_RQ (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 50 = (c.RQ : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_RR (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 51 = (c.RR : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_MQ (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 52 = (c.MQ : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_MR (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 53 = (c.MR : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_PHO (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 54 = (c.PHO : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_XO (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 55 = (c.XO : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_YO (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 56 = (c.YO : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_ZO (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 57 = (c.ZO : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_IPF (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 58 = (c.IPF : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_nPv (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 59 = (c.nPv : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_o (c : Sr2lbCtx) (o : ℕ) : frame (c.args o) 0 = (o : ℤ) := rfl
@[simp] lemma Sr2lbCtx.fr_hi (c : Sr2lbCtx) (o y : ℕ) (hy : 60 ≤ y) : frame (c.args o) y = 0 := by
  have hl : (c.args o).length = 60 := rfl
  simp only [frame, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (c.args o).length ≤ y),
    Option.getD_none]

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
# Shared-rows 2.8532298, outer-bin loop: the data of one bin (`ModSr2LayCoreRamBinsStepMath`)

For outer bin `o`, with the keys `Sr2lbKeys`: the donor list (`sr2lbDonors`), the decoder
(`sr2lbDecF`), the query maps, and the facts that `sr2lcmD_callSub` and `sr2lc_runsum` ask for.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-! ## What the bin step assumes -/

/-- The context values match the instance, the CSR and the frame. `LV` and `TT` may differ from the
CSR only when their arrays are empty (then they are `0`). -/
structure Sr2lbCtxOK {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (nP : ℕ) (F : Sr2lcFrame numR numJ nPv) (c : Sr2lbCtx) :
    Prop where
  hnPv : c.nPv = nPv
  hnumR : c.numR = numR
  hnumI : c.numI = numI
  hnumJ : c.numJ = numJ
  hQ : c.Q = 2 ^ w
  hnP : c.nP = nP
  hnE : c.nE = csr.eOff numR
  hnOut : c.nOut = F.nOut
  hnMid : c.nMid = F.nMid
  hnRow : c.nRow = F.nRow
  hEI : (0 < csr.eOff numR ∧ c.EI = csr.E_I) ∨ (csr.eOff numR = 0 ∧ c.EI = 0)
  hED : (0 < csr.eOff numR ∧ c.ED = csr.E_D) ∨ (csr.eOff numR = 0 ∧ c.ED = 0)
  hLO : c.LO = csr.L_OFF
  hLV : (0 < csr.lOff (numR * numJ) ∧ c.LV = csr.L_VAL) ∨ (csr.lOff (numR * numJ) = 0 ∧ c.LV = 0)
  hTT : (0 < numI * numJ ∧ c.TT = csr.T_TAB) ∨ (numI * numJ = 0 ∧ c.TT = 0)
  hBC : c.BC = F.dims.BC
  hAB : c.AB = F.dims.AB
  hAC : c.AC = F.dims.AC
  hACU : c.ACU = F.dims.ACU
  hABU : c.ABU = F.dims.ABU
  hCU : c.CU = F.dims.CU
  ht : c.t = F.t
  hpBC : c.pBC = F.dims.BC ^ F.t
  hpAB : c.pAB = F.dims.AB ^ F.t
  hpAC : c.pAC = F.dims.AC ^ F.t
  hpACU : c.pACU = F.dims.ACU ^ F.t
  hpABU : c.pABU = F.dims.ABU ^ F.t
  hpCU : c.pCU = F.dims.CU ^ F.t
  hlenPhi : c.lenPhi = F.dims.ACU * F.dims.ABU * F.dims.CU
  hphiLen : F.Φ.length = c.lenPhi
  hBd : c.Bd = max 1 (numR * numJ)

/-- The keys: the row `rb p` of a read, the outer bin `kq x` of query `x = p · nP + a`, and the
key `kd y` of donor `y = v · numJ + j` (`nOut` if disabled). -/
structure Sr2lbKeys {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (nP : ℕ) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rb kq kd : ℕ → ℕ) : Prop where
  hrb : ∀ p < csr.eOff numR, rb p < numR ∧ csr.eOff (rb p) ≤ p ∧ p < csr.eOff (rb p + 1)
  hkq : ∀ x < csr.eOff numR * nP, ∀ (hv : rb (x / nP) < numR) (ha : x % nP < nPv),
    kq x = (F.bin (⟨rb (x / nP), hv⟩, ⟨x % nP, ha⟩)).val / F.dims.ACU ^ F.t
  hkd : ∀ y < numR * numJ, ∀ (hv : y / numJ < numR) (hj : y % numJ < numJ),
    kd y = if (inst.L ⟨y / numJ, hv⟩ ⟨y % numJ, hj⟩).Nonempty then
      (F.bin (⟨y / numJ, hv⟩, π ⟨y % numJ, hj⟩)).val / F.dims.ACU ^ F.t else F.nOut

/-- The global tables of the bin loop in memory `μ` (the input memory is `μ0`). -/
structure Sr2lbMem {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (nP : ℕ) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w)) (c : Sr2lbCtx) (kq kd rb : ℕ → ℕ)
    (μ : ℕ → ℤ) : Prop where
  hcsr : ∀ a, sr2stIn csr a → μ a = μ0 a
  hpool : ∀ j : Fin numJ, μ (c.POOL + j.val) = ((π j).val : ℤ)
  hpb : ∀ (v : Fin numR) (a : Fin nPv),
    μ (c.PB + v.val * nPv + a.val) = (((F.bin (v, a)).val % F.dims.ACU ^ F.t : ℕ) : ℤ)
  hpp : ∀ (v : Fin numR) (a : Fin nPv),
    μ (c.PP + v.val * nPv + a.val) = ((ξ (F.cls (v, a)).val).val : ℤ)
  hrow : ∀ (v : Fin numR) (a : Fin nPv), μ (c.ROW + v.val * nPv + a.val) = ((F.row (v, a)).val : ℤ)
  hmid : ∀ (v : Fin numR) (j : Fin numJ), μ (c.MID + v.val * numJ + j.val) = ((F.mid v j).val : ℤ)
  hphi : Seg μ c.PHI F.Φ
  hrbm : ∀ p < csr.eOff numR, μ (c.RB + p) = (rb p : ℤ)
  hqra : ∀ x < csr.eOff numR * nP, μ (c.QRA + x) = ((x / nP : ℕ) : ℤ) ∧
    μ (c.QPA + x) = ((x % nP : ℕ) : ℤ)
  hsq : ∀ x < csr.eOff numR * nP, μ (c.SQ + sortPos kq (csr.eOff numR * nP) x) = (x : ℤ)
  hcntq : ∀ t ≤ F.nOut, μ (c.CNTQ + t) = (cntLt kq t (csr.eOff numR * nP) : ℤ)
  hdv : ∀ y < numR * numJ, μ (c.DV + y) = ((y / numJ : ℕ) : ℤ) ∧ μ (c.DJ + y) = ((y % numJ : ℕ) : ℤ)
  hsd : ∀ y < numR * numJ, μ (c.SD + sortPos kd (numR * numJ) y) = (y : ℤ)
  hcntd : ∀ t ≤ F.nOut + 1, μ (c.CNTD + t) = (cntLt kd t (numR * numJ) : ℤ)

/-- The layout of the bin loop above `BASE`. -/
structure Sr2lbLay (c : Sr2lbCtx) (space BASE : ℕ) : Prop where
  base : c.BK + 3 * (c.nE * c.nP) ≤ BASE ∧ c.POOL + c.numJ ≤ BASE
  g1 : BASE ≤ c.PB ∧ c.PB + c.numR * c.nPv ≤ c.PP ∧ c.PP + c.numR * c.nPv ≤ c.RB ∧
    c.RB + c.nE ≤ c.QRA ∧ c.QRA + c.nE * c.nP ≤ c.QPA ∧ c.QPA + c.nE * c.nP ≤ c.SQ ∧
    c.SQ + c.nE * c.nP ≤ c.CNTQ ∧ c.CNTQ + (c.nOut + 1) ≤ c.DV
  g2 : c.DV + c.numR * c.numJ ≤ c.DJ ∧ c.DJ + c.numR * c.numJ ≤ c.SD ∧
    c.SD + c.numR * c.numJ ≤ c.CNTD ∧ c.CNTD + (c.nOut + 2) ≤ c.ROW ∧
    c.ROW + c.numR * c.nPv ≤ c.MID ∧ c.MID + c.numR * c.numJ ≤ c.PHI ∧
    c.PHI + c.lenPhi ≤ c.QREAD
  b1 : c.QREAD + c.nE * c.nP ≤ c.QPOOL ∧ c.QPOOL + c.nE * c.nP ≤ c.DON ∧
    c.DON + 2 * (c.numR * c.numJ) + 1 ≤ c.DEC ∧ c.DEC + c.nMid ≤ c.RQ
  a1 : c.RQ + c.nRow ≤ c.RR ∧ c.RR + c.nRow ≤ c.MQ ∧ c.MQ + c.nMid ≤ c.MR ∧
    c.MR + c.nMid ≤ c.PHO ∧ c.PHO + c.lenPhi ≤ c.XO ∧
    c.XO + c.pAB * c.pAC * c.pACU * c.pABU * (2 * c.Q) ≤ c.YO ∧
    c.YO + c.pBC * c.pAB * c.pABU * (2 * c.Q) ≤ c.ZO ∧
    c.ZO + c.pBC * c.pAC * c.pACU * c.pCU * (4 * c.Q - 1) ≤ c.IPF ∧
    c.IPF + 2 * (c.nE * c.nP) ≤ space

/-! ## Index arithmetic -/

lemma sr2lb_div_lt {y a b : ℕ} (hy : y < a * b) : y / b < a := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp at hy
  · exact (Nat.div_lt_iff_lt_mul hb).mpr hy

lemma sr2lb_mod_lt {y a b : ℕ} (hy : y < a * b) : y % b < b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp at hy
  · exact Nat.mod_lt _ hb

lemma sr2lb_pos_right {y a b : ℕ} (hy : y < a * b) : 0 < b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp at hy
  · exact hb

/-! ## Donors of one bin -/

section Bin

variable {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
  (csr : SrListCsr inst μ0) (nP : ℕ) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv)
  (rb kq kd : ℕ → ℕ)

/-- Number of donors of bin `o`. -/
def sr2lbND (kd : ℕ → ℕ) (nRJ o : ℕ) : ℕ := cntLt kd (o + 1) nRJ - cntLt kd o nRJ

/-- The donors of outer bin `o`, in sorted order. -/
noncomputable def sr2lbDonors (kd : ℕ → ℕ) (o : ℕ) : List (Fin numR × Fin numJ) :=
  List.ofFn fun q : Fin (sr2lbND kd (numR * numJ) o) =>
    (⟨sr2lbSeg kd (numR * numJ) o q.val / numJ,
      sr2lb_div_lt (sr2lbSeg_spec kd q.isLt).1⟩,
     ⟨sr2lbSeg kd (numR * numJ) o q.val % numJ,
      sr2lb_mod_lt (sr2lbSeg_spec kd q.isLt).1⟩)

lemma sr2lbDonors_length (kd : ℕ → ℕ) (o : ℕ) :
    (sr2lbDonors (numR := numR) (numJ := numJ) kd o).length = sr2lbND kd (numR * numJ) o := by
  simp [sr2lbDonors]

lemma sr2lbDonors_get (kd : ℕ → ℕ) (o q : ℕ)
    (hq : q < (sr2lbDonors (numR := numR) (numJ := numJ) kd o).length) :
    ((sr2lbDonors (numR := numR) (numJ := numJ) kd o)[q]).1.val =
        sr2lbSeg kd (numR * numJ) o q / numJ ∧
      ((sr2lbDonors (numR := numR) (numJ := numJ) kd o)[q]).2.val =
        sr2lbSeg kd (numR * numJ) o q % numJ := by
  simp [sr2lbDonors]

lemma sr2lbDonors_nodup (kd : ℕ → ℕ) (o : ℕ) :
    (sr2lbDonors (numR := numR) (numJ := numJ) kd o).Nodup := by
  unfold sr2lbDonors
  rw [List.nodup_ofFn]
  intro q q' h
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  have hy := (sr2lbSeg_spec kd q.isLt).1
  have hn := sr2lb_pos_right hy
  have e : sr2lbSeg kd (numR * numJ) o q.val = sr2lbSeg kd (numR * numJ) o q'.val := by
    rw [← Nat.div_add_mod (sr2lbSeg kd (numR * numJ) o q.val) numJ,
      ← Nat.div_add_mod (sr2lbSeg kd (numR * numJ) o q'.val) numJ, h.1, h.2]
  exact Fin.ext (sr2lbSeg_inj kd q.isLt q'.isLt e)

/-- Membership in the donor list: the keys `kd` say "enabled and in outer bin `o`". -/
lemma sr2lbDonors_mem {kd : ℕ → ℕ} (hk : Sr2lbKeys csr nP π F rb kq kd) {o : ℕ}
    (ho : o < F.nOut) (bj : Fin numR × Fin numJ) :
    bj ∈ sr2lbDonors kd o ↔
      (inst.L bj.1 bj.2).Nonempty ∧ (F.bin (bj.1, π bj.2)).val / F.dims.ACU ^ F.t = o := by
  have hnJ : 0 < numJ := Nat.lt_of_le_of_lt (Nat.zero_le _) bj.2.isLt
  set y := bj.1.val * numJ + bj.2.val with hy
  have hylt : y < numR * numJ := by
    have h1 := bj.1.isLt; have h2 := bj.2.isLt
    calc y < bj.1.val * numJ + numJ := by omega
      _ = (bj.1.val + 1) * numJ := by ring
      _ ≤ numR * numJ := Nat.mul_le_mul_right _ h1
  have hdiv : y / numJ = bj.1.val := by rw [hy, Nat.add_comm, Nat.add_mul_div_right _ _ hnJ,
    Nat.div_eq_of_lt bj.2.isLt, zero_add]
  have hmod : y % numJ = bj.2.val := by rw [hy, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt bj.2.isLt]
  have hkd := hk.hkd y hylt (by rw [hdiv]; exact bj.1.isLt) (by rw [hmod]; exact bj.2.isLt)
  have e1 : (⟨y / numJ, by rw [hdiv]; exact bj.1.isLt⟩ : Fin numR) = bj.1 := Fin.ext hdiv
  have e2 : (⟨y % numJ, by rw [hmod]; exact bj.2.isLt⟩ : Fin numJ) = bj.2 := Fin.ext hmod
  rw [e1, e2] at hkd
  have hkey : kd y = o ↔ (inst.L bj.1 bj.2).Nonempty ∧
      (F.bin (bj.1, π bj.2)).val / F.dims.ACU ^ F.t = o := by
    rw [hkd]; split_ifs with hne
    · exact ⟨fun h => ⟨hne, h⟩, fun h => h.2⟩
    · exact ⟨fun h => absurd h (by omega), fun h => absurd h.1 hne⟩
  rw [← hkey]
  constructor
  · intro hm
    obtain ⟨⟨q, hq⟩, hqe⟩ := List.mem_ofFn.mp hm
    have hs := sr2lbSeg_spec kd hq
    have h1 : sr2lbSeg kd (numR * numJ) o q / numJ = bj.1.val := by rw [← hqe]
    have h2 : sr2lbSeg kd (numR * numJ) o q % numJ = bj.2.val := by rw [← hqe]
    have : sr2lbSeg kd (numR * numJ) o q = y := by
      rw [← Nat.div_add_mod (sr2lbSeg kd (numR * numJ) o q) numJ, h1, h2, hy]; ring
    rw [← this]; exact hs.2.2
  · intro hkyo
    obtain ⟨q, hq, hqe⟩ := sr2lbSeg_surj kd hylt hkyo
    refine List.mem_ofFn.mpr ⟨⟨q, hq⟩, ?_⟩
    simp only
    rw [Prod.ext_iff]
    exact ⟨Fin.ext (by simp [hqe, hdiv]), Fin.ext (by simp [hqe, hmod])⟩

/-- The middle of donor `y = v · numJ + j` (`0` out of range). -/
def sr2lbMidF (F : Sr2lcFrame numR numJ nPv) (y : ℕ) : ℕ :=
  if h : y < numR * numJ then (F.mid ⟨y / numJ, sr2lb_div_lt h⟩ ⟨y % numJ, sr2lb_mod_lt h⟩).val
  else 0

/-- The decoder of outer bin `o`: the name of a donor of `o` with middle `m`. -/
noncomputable def sr2lbDecF (kd : ℕ → ℕ) (o : ℕ) :
    Fin F.nMid → Option (Fin numJ) := fun m =>
  if h : ∃ q < sr2lbND kd (numR * numJ) o, sr2lbMidF F (sr2lbSeg kd (numR * numJ) o q) = m.val then
    some ⟨sr2lbSeg kd (numR * numJ) o (Classical.choose h) % numJ,
      sr2lb_mod_lt (sr2lbSeg_spec kd (Classical.choose_spec h).1).1⟩
  else none

/-- The decoder is right on the donors of `o` (by `func`). -/
lemma sr2lbDecF_spec {menu : List (List IncFactor × ℕ)} {kd : ℕ → ℕ}
    (hk : Sr2lbKeys csr nP π F rb kq kd) (hF : Sr2lcFrameOK menu inst π F)
    {o : ℕ} (ho : o < F.nOut) (v : Fin numR) (j : Fin numJ) (hne : (inst.L v j).Nonempty)
    (hb : (F.bin (v, π j)).val / F.dims.ACU ^ F.t = o) :
    sr2lbDecF F kd o (F.mid v j) = some j := by
  have hmem := (sr2lbDonors_mem csr nP π F rb kq hk ho (v, j)).mpr ⟨hne, hb⟩
  obtain ⟨⟨q, hq⟩, hqe⟩ := List.mem_ofFn.mp hmem
  simp only [Prod.mk.injEq] at hqe
  have hs := sr2lbSeg_spec kd hq
  have hmid : ∀ q' (hq' : q' < sr2lbND kd (numR * numJ) o),
      sr2lbMidF F (sr2lbSeg kd (numR * numJ) o q') =
        (F.mid ⟨sr2lbSeg kd (numR * numJ) o q' / numJ, sr2lb_div_lt (sr2lbSeg_spec kd hq').1⟩
          ⟨sr2lbSeg kd (numR * numJ) o q' % numJ, sr2lb_mod_lt (sr2lbSeg_spec kd hq').1⟩).val := by
    intro q' hq'; simp [sr2lbMidF, (sr2lbSeg_spec kd hq').1]
  have hex : ∃ q < sr2lbND kd (numR * numJ) o,
      sr2lbMidF F (sr2lbSeg kd (numR * numJ) o q) = (F.mid v j).val :=
    ⟨q, hq, by rw [hmid q hq, ← hqe.1, ← hqe.2]⟩
  unfold sr2lbDecF
  rw [dif_pos hex]
  congr 1
  have hc := Classical.choose_spec hex
  set q' := Classical.choose hex
  have hs' := sr2lbSeg_spec kd hc.1
  -- the chosen donor is enabled, in bin `o`, with the same middle
  set bj : Fin numR × Fin numJ :=
    (⟨sr2lbSeg kd (numR * numJ) o q' / numJ, sr2lb_div_lt hs'.1⟩,
      ⟨sr2lbSeg kd (numR * numJ) o q' % numJ, sr2lb_mod_lt hs'.1⟩) with hbj
  have hbmem : bj ∈ sr2lbDonors kd o := List.mem_ofFn.mpr ⟨⟨q', hc.1⟩, rfl⟩
  have hbj' := (sr2lbDonors_mem csr nP π F rb kq hk ho bj).mp hbmem
  have hmeq : F.mid bj.1 bj.2 = F.mid v j := Fin.ext (by rw [← hc.2, hmid q' hc.1])
  have := hF.func bj.1 v bj.2 j hbj'.1 hne (hbj'.2.trans hb.symm) hmeq
  rw [hbj] at this; exact this

/-- Donors of bin `o` with equal middles have equal names (by `func`). -/
lemma sr2lb_cons {menu : List (List IncFactor × ℕ)} {kd : ℕ → ℕ}
    (hk : Sr2lbKeys csr nP π F rb kq kd) (hF : Sr2lcFrameOK menu inst π F) {o : ℕ}
    (ho : o < F.nOut) (y : ℕ) (hy : y < numR * numJ) (y' : ℕ) (hy' : y' < numR * numJ)
    (h1 : kd y = o) (h2 : kd y' = o) (hm : sr2lbMidF F y = sr2lbMidF F y') :
    y % numJ = y' % numJ := by
  have key : ∀ z (hz : z < numR * numJ), kd z = o →
      (inst.L ⟨z / numJ, sr2lb_div_lt hz⟩ ⟨z % numJ, sr2lb_mod_lt hz⟩).Nonempty ∧
      (F.bin (⟨z / numJ, sr2lb_div_lt hz⟩, π ⟨z % numJ, sr2lb_mod_lt hz⟩)).val /
        F.dims.ACU ^ F.t = o := fun z hz hzo => by
    have := hk.hkd z hz (sr2lb_div_lt hz) (sr2lb_mod_lt hz)
    rw [hzo] at this
    split_ifs at this with hne
    · exact ⟨hne, this.symm⟩
    · omega
  obtain ⟨n1, b1⟩ := key y hy h1
  obtain ⟨n2, b2⟩ := key y' hy' h2
  have hmeq : F.mid ⟨y / numJ, sr2lb_div_lt hy⟩ ⟨y % numJ, sr2lb_mod_lt hy⟩ =
      F.mid ⟨y' / numJ, sr2lb_div_lt hy'⟩ ⟨y' % numJ, sr2lb_mod_lt hy'⟩ := by
    apply Fin.ext; simpa [sr2lbMidF, hy, hy'] using hm
  have := hF.func _ _ _ _ n1 n2 (b1.trans b2.symm) hmeq
  exact congrArg Fin.val this

/-- The middle table in the frame layout `v · numJ + j`, read at `y`. -/
lemma sr2lb_midF_spec (y : ℕ) (hy : y < numR * numJ) :
    sr2lbMidF F y < F.nMid ∧ ∃ (v : Fin numR) (j : Fin numJ), y = v.val * numJ + j.val ∧
      sr2lbMidF F y = (F.mid v j).val := by
  refine ⟨by simp [sr2lbMidF, hy], ⟨y / numJ, sr2lb_div_lt hy⟩, ⟨y % numJ, sr2lb_mod_lt hy⟩,
    by simp [Nat.div_add_mod'], by simp [sr2lbMidF, hy]⟩

/-- The `DECODE` table written by `sr2lb_binPre_ends` is that of `sr2lbDecF`. -/
lemma sr2lb_dec_eq (kd : ℕ → ℕ) (o : ℕ) (m : Fin F.nMid) :
    (if h : ∃ q < sr2lbND kd (numR * numJ) o, sr2lbMidF F (sr2lbSeg kd (numR * numJ) o q) = m.val
      then ((sr2lbSeg kd (numR * numJ) o (Classical.choose h) % numJ : ℕ) : ℤ) else -1) =
      match sr2lbDecF F kd o m with | some j => (j.val : ℤ) | none => -1 := by
  unfold sr2lbDecF
  split_ifs <;> rfl

/-- The donors of bin `o` are the nonempty lists of `sr2lcRestr`. -/
lemma sr2lb_restr_mem {kd : ℕ → ℕ} (hk : Sr2lbKeys csr nP π F rb kq kd) {o : ℕ}
    (ho : o < F.nOut) (bj : Fin numR × Fin numJ) :
    bj ∈ sr2lbDonors kd o ↔ ((sr2lcRestr inst π F o).L bj.1 bj.2).Nonempty := by
  rw [sr2lbDonors_mem csr nP π F rb kq hk ho]
  simp only [sr2lcRestr]
  split_ifs with h
  · exact ⟨fun h' => h'.1, fun h' => ⟨h', h⟩⟩
  · exact ⟨fun h' => absurd h'.2 h, fun h' => absurd h' Finset.not_nonempty_empty⟩

lemma sr2lb_restr_eq {kd : ℕ → ℕ} (hk : Sr2lbKeys csr nP π F rb kq kd) {o : ℕ}
    (ho : o < F.nOut) (bj : Fin numR × Fin numJ) (hb : bj ∈ sr2lbDonors kd o) :
    (sr2lcRestr inst π F o).L bj.1 bj.2 = inst.L bj.1 bj.2 := by
  have := ((sr2lbDonors_mem csr nP π F rb kq hk ho bj).mp hb).2
  simp only [sr2lcRestr, if_pos this]

end Bin

/-! ## The CSR in the current memory -/

/-- The CSR moved to memory `μ` (its regions unchanged), with `L_VAL`/`T_TAB` replaced by `LV`/`TT`
when their arrays are empty. -/
def sr2lbCsr {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 μ : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (h : ∀ a, sr2stIn csr a → μ a = μ0 a) (LV TT : ℕ)
    (hLV : (0 < csr.lOff (numR * numJ) ∧ LV = csr.L_VAL) ∨ csr.lOff (numR * numJ) = 0)
    (hTT : (0 < numI * numJ ∧ TT = csr.T_TAB) ∨ numI * numJ = 0) : SrListCsr inst μ :=
  let c1 := sr2nlCsrMove csr h
  { c1 with
    L_VAL := LV
    T_TAB := TT
    hT := fun i j => by
      rcases hTT with ⟨_, rfl⟩ | h0
      · exact c1.hT i j
      · exfalso
        have := sr2ma_cell_lt i.isLt j.isLt
        omega
    hl_sorted := fun v j p₁ p₂ h1 h2 h3 => by
      rcases hLV with ⟨_, rfl⟩ | h0
      · exact c1.hl_sorted v j p₁ p₂ h1 h2 h3
      · exfalso
        have := sr2ma_lOff_mono csr (sr2ma_slot_le v.isLt j.isLt) le_rfl
        change csr.lOff (v.val * numJ + j.val + 1) ≤ csr.lOff (numR * numJ) at this
        change csr.lOff (v.val * numJ + j.val) ≤ p₁ at h1
        change p₂ < csr.lOff (v.val * numJ + j.val + 1) at h3
        omega
    hl_mem_iff := fun v j l => by
      rcases hLV with ⟨_, rfl⟩ | h0
      · exact c1.hl_mem_iff v j l
      · have := sr2ma_lOff_mono csr (sr2ma_slot_le v.isLt j.isLt) le_rfl
        rw [csr.hl_mem_iff v j l]
        constructor
        · rintro ⟨p, h1, h2, _⟩; exfalso; omega
        · rintro ⟨p, h1, h2, _⟩; exfalso
          change csr.lOff (v.val * numJ + j.val) ≤ p at h1
          change p < csr.lOff (v.val * numJ + j.val + 1) at h2
          omega }


/-! ## The pool box -/

lemma sr2lb_cnt_cast {numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv)
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (v : Fin numR) (i : Fin numI)
    (e : ZMod (2 ^ w)) (a : Fin nP) :
    sr2stCnt inst (fun j => Fin.castLE hPv (π j)) v i e (Fin.castLE hPv a) =
        sr2stCnt inst π v i e a ∧
      sr2stSum inst (fun j => Fin.castLE hPv (π j)) v i e (Fin.castLE hPv a) =
        sr2stSum inst π v i e a := by
  have h : ∀ j, (Fin.castLE hPv (π j) = Fin.castLE hPv a) ↔ π j = a := fun j =>
    (Fin.castLE_injective hPv).eq_iff
  simp only [sr2stCnt, sr2stSum, h, and_self]

/-- A pool function on `ℕ` for `sr2lc_runsum`. -/
def sr2lbPoolN {numJ nPv : ℕ} (π : Fin numJ → Fin nPv) (h0 : 0 < nPv) (n : ℕ) : Fin nPv :=
  if h : n < numJ then π ⟨n, h⟩ else ⟨0, h0⟩

lemma sr2lbPoolN_spec {numJ nPv : ℕ} (π : Fin numJ → Fin nPv) (h0 : 0 < nPv) (j : Fin numJ) :
    sr2lbPoolN π h0 j.val = π j := by
  simp [sr2lbPoolN, j.isLt]

/-! ## The answer of a query -/

/-- The bucket values `(count, sum)` of query `x = p · nP + a`: own plus foreign at the box pool. -/
noncomputable def sr2lbVal {numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv)
    (inst : SrListInst numR numI numJ w) {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w)) (rb : ℕ → ℕ)
    (x : ℕ) : ℤ × ℤ :=
  if h : rb (x / nP) < numR ∧ x % nP < nP then
    Prod.mk
      ((sr2stCnt inst π ⟨rb (x / nP), h.1⟩ (csr.eI (x / nP)) (csr.eD (x / nP)) ⟨x % nP, h.2⟩ +
        (sr2lcFor inst (fun j => Fin.castLE hPv (π j)) F ξ ⟨rb (x / nP), h.1⟩ (csr.eI (x / nP))
          (csr.eD (x / nP)) (Fin.castLE hPv ⟨x % nP, h.2⟩)).card : ℕ) : ℤ)
      ((sr2stSum inst π ⟨rb (x / nP), h.1⟩ (csr.eI (x / nP)) (csr.eD (x / nP)) ⟨x % nP, h.2⟩ +
        ∑ q ∈ sr2lcFor inst (fun j => Fin.castLE hPv (π j)) F ξ ⟨rb (x / nP), h.1⟩ (csr.eI (x / nP))
          (csr.eD (x / nP)) (Fin.castLE hPv ⟨x % nP, h.2⟩), q.2.1.val : ℕ) : ℤ)
  else 0

lemma sr2lbVal_bd {numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv)
    (inst : SrListInst numR numI numJ w) {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w)) (rb : ℕ → ℕ)
    (x : ℕ) :
    0 ≤ (sr2lbVal hPv inst csr π F ξ rb x).1 ∧
      (sr2lbVal hPv inst csr π F ξ rb x).1 ≤ ((numJ + numR * numJ : ℕ) : ℤ) ∧
      0 ≤ (sr2lbVal hPv inst csr π F ξ rb x).2 ∧
      (sr2lbVal hPv inst csr π F ξ rb x).2 ≤ ((numJ * numJ + numR * numJ * numJ : ℕ) : ℤ) := by
  unfold sr2lbVal
  split_ifs with h
  · have h1 := sr2lb_own_le inst π ⟨rb (x / nP), h.1⟩ (csr.eI (x / nP)) (csr.eD (x / nP))
      ⟨x % nP, h.2⟩
    have h2 := sr2lb_for_le inst (fun j => Fin.castLE hPv (π j)) F ξ ⟨rb (x / nP), h.1⟩
      (csr.eI (x / nP)) (csr.eD (x / nP)) (Fin.castLE hPv ⟨x % nP, h.2⟩)
    refine ⟨by positivity, ?_, by positivity, ?_⟩
    · dsimp only; exact_mod_cast Nat.add_le_add h1.1 h2.1
    · dsimp only; exact_mod_cast Nat.add_le_add h1.2 h2.2
  · simp only [Prod.fst_zero, Prod.snd_zero, le_refl, true_and]; constructor <;> positivity


/-- Left entries are at most `max 1 (numR · numJ)`. -/
lemma sr2lb_leftEntry_bd {numR numI numJ w nP : ℕ} {menu : List (List IncFactor × ℕ)}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    (hF : Sr2lcFrameOK menu inst π F) (h : 0 < F.dims.ACU ^ F.t) (o : ℕ)
    (phase : Fin numR × Fin nP → ZMod (2 ^ w)) (nCU ac : ℕ)
    (bin : Fin (F.dims.ACU ^ F.t)) (mid : Fin F.nMid) (e₁ : ℕ) :
    (srCyclicLeftEntry (sr2lcRestr inst π F o) π (sr2lcInner F h) F.row phase F.mid nCU ac bin
        mid e₁).1 ≤ (max 1 (numR * numJ) : ℕ) ∧
      (srCyclicLeftEntry (sr2lcRestr inst π F o) π (sr2lcInner F h) F.row phase F.mid nCU ac bin
        mid e₁).2 ≤ (max 1 (numR * numJ) : ℕ) := by
  obtain ⟨h1, h2⟩ := sr2lb_leftEntry_le hF h o phase nCU ac bin mid e₁
  have hm : ((numR * numJ : ℕ) : ℤ) ≤ ((max 1 (numR * numJ) : ℕ) : ℤ) := by
    exact_mod_cast le_max_right _ _
  rcases Nat.eq_zero_or_pos numJ with hJ | hJ
  · subst hJ
    have : srCyclicLeftEntry (sr2lcRestr inst π F o) π (sr2lcInner F h) F.row phase F.mid nCU ac
        bin mid e₁ = 0 := by
      unfold srCyclicLeftEntry
      apply Finset.sum_eq_zero
      intro bj _; exact absurd bj.2.isLt (Nat.not_lt_zero _)
    rw [this]; simp
  · refine ⟨le_trans h1 (le_trans ?_ hm), le_trans h2 hm⟩
    exact_mod_cast Nat.le_mul_of_pos_right numR hJ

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
# Shared-rows 2.8532298, outer-bin loop: the per-bin tables (`ModSr2LayCoreRamBinsStepA`)

The first half of the bin step `sr2lbBinBody`: read the query and donor segments of bin `o` from
the counting-sort tables, gather the bin's queries (`Q_READ`, `Q_POOL`) and donors (`DONORS`),
fill `DECODE` with `-1` and write the donors' names at their middles (`sr2lb_binPre_ends`).
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-- `Meets.of_body` with the post kept as a state predicate. -/
theorem sr2lb_ofBody {lim : Limits} {P : Program} {p d : ℕ} {args : List ℤ} {μ : ℕ → ℤ} {T : ℕ}
    {body : Stmt} {Q' : State → Prop} (hp : P[p]? = some body)
    (h : Ends lim P d body ⟨frame args, μ⟩ T Q') :
    Meets lim P p d args μ T (fun _ m => ∃ σ : State, Q' σ ∧ σ.mem = m) :=
  Meets.of_body hp (h.mono le_rfl fun σ hσ => ⟨σ, hσ, rfl⟩)

/-- Arguments of a call: safe, with the given values. -/
macro "sr2lb_args" : tactic => `(tactic| (
  refine ⟨?_, ?_⟩
  · simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    and_intros <;> ((try light_norm [Sr2lbCtx.fr_numR, Sr2lbCtx.fr_numI, Sr2lbCtx.fr_numJ, Sr2lbCtx.fr_Q, Sr2lbCtx.fr_nP, Sr2lbCtx.fr_nE, Sr2lbCtx.fr_nOut, Sr2lbCtx.fr_nMid, Sr2lbCtx.fr_nRow, Sr2lbCtx.fr_TT, Sr2lbCtx.fr_EI, Sr2lbCtx.fr_ED, Sr2lbCtx.fr_LO, Sr2lbCtx.fr_LV, Sr2lbCtx.fr_POOL, Sr2lbCtx.fr_BK, Sr2lbCtx.fr_ROW, Sr2lbCtx.fr_MID, Sr2lbCtx.fr_PHI, Sr2lbCtx.fr_BC, Sr2lbCtx.fr_AB, Sr2lbCtx.fr_AC, Sr2lbCtx.fr_ACU, Sr2lbCtx.fr_ABU, Sr2lbCtx.fr_CU, Sr2lbCtx.fr_t, Sr2lbCtx.fr_pBC, Sr2lbCtx.fr_pAB, Sr2lbCtx.fr_pAC, Sr2lbCtx.fr_pACU, Sr2lbCtx.fr_pABU, Sr2lbCtx.fr_pCU, Sr2lbCtx.fr_lenPhi, Sr2lbCtx.fr_Bd, Sr2lbCtx.fr_PB, Sr2lbCtx.fr_PP, Sr2lbCtx.fr_RB, Sr2lbCtx.fr_QRA, Sr2lbCtx.fr_QPA, Sr2lbCtx.fr_SQ, Sr2lbCtx.fr_CNTQ, Sr2lbCtx.fr_DV, Sr2lbCtx.fr_DJ, Sr2lbCtx.fr_SD, Sr2lbCtx.fr_CNTD, Sr2lbCtx.fr_QREAD, Sr2lbCtx.fr_QPOOL, Sr2lbCtx.fr_DON, Sr2lbCtx.fr_DEC, Sr2lbCtx.fr_RQ, Sr2lbCtx.fr_RR, Sr2lbCtx.fr_MQ, Sr2lbCtx.fr_MR, Sr2lbCtx.fr_PHO, Sr2lbCtx.fr_XO, Sr2lbCtx.fr_YO, Sr2lbCtx.fr_ZO, Sr2lbCtx.fr_IPF, Sr2lbCtx.fr_nPv, Sr2lbCtx.fr_o, Sr2lbCtx.fr_hi, abs_le]) <;> try lb_close)
  · simp only [List.map_cons, List.map_nil]; try light_norm
    (try simp only [Sr2lbCtx.fr_numR, Sr2lbCtx.fr_numI, Sr2lbCtx.fr_numJ, Sr2lbCtx.fr_Q, Sr2lbCtx.fr_nP, Sr2lbCtx.fr_nE, Sr2lbCtx.fr_nOut, Sr2lbCtx.fr_nMid, Sr2lbCtx.fr_nRow, Sr2lbCtx.fr_TT, Sr2lbCtx.fr_EI, Sr2lbCtx.fr_ED, Sr2lbCtx.fr_LO, Sr2lbCtx.fr_LV, Sr2lbCtx.fr_POOL, Sr2lbCtx.fr_BK, Sr2lbCtx.fr_ROW, Sr2lbCtx.fr_MID, Sr2lbCtx.fr_PHI, Sr2lbCtx.fr_BC, Sr2lbCtx.fr_AB, Sr2lbCtx.fr_AC, Sr2lbCtx.fr_ACU, Sr2lbCtx.fr_ABU, Sr2lbCtx.fr_CU, Sr2lbCtx.fr_t, Sr2lbCtx.fr_pBC, Sr2lbCtx.fr_pAB, Sr2lbCtx.fr_pAC, Sr2lbCtx.fr_pACU, Sr2lbCtx.fr_pABU, Sr2lbCtx.fr_pCU, Sr2lbCtx.fr_lenPhi, Sr2lbCtx.fr_Bd, Sr2lbCtx.fr_PB, Sr2lbCtx.fr_PP, Sr2lbCtx.fr_RB, Sr2lbCtx.fr_QRA, Sr2lbCtx.fr_QPA, Sr2lbCtx.fr_SQ, Sr2lbCtx.fr_CNTQ, Sr2lbCtx.fr_DV, Sr2lbCtx.fr_DJ, Sr2lbCtx.fr_SD, Sr2lbCtx.fr_CNTD, Sr2lbCtx.fr_QREAD, Sr2lbCtx.fr_QPOOL, Sr2lbCtx.fr_DON, Sr2lbCtx.fr_DEC, Sr2lbCtx.fr_RQ, Sr2lbCtx.fr_RR, Sr2lbCtx.fr_MQ, Sr2lbCtx.fr_MR, Sr2lbCtx.fr_PHO, Sr2lbCtx.fr_XO, Sr2lbCtx.fr_YO, Sr2lbCtx.fr_ZO, Sr2lbCtx.fr_IPF, Sr2lbCtx.fr_nPv, Sr2lbCtx.fr_o, List.cons.injEq, and_true])
      <;> and_intros <;> (try push_cast) <;> try ring))

/-- The per-bin tables: segments, gathers, decode. Locals: `60 qs, 61 nQ, 62 ds, 63 nD`; call
results go to `64`. -/
def sr2lbBinPre (iG iF iD : ℕ) : Stmt :=
  .set 60 (M (v 41 +' v 0)) ;;
  .set 61 (M (v 41 +' v 0 +' k 1) -' v 60) ;;
  .set 62 (M (v 45 +' v 0)) ;;
  .set 63 (M (v 45 +' v 0 +' k 1) -' v 62) ;;
  .call iG [v 61, v 40 +' v 60, v 38, v 46, k 1] 64 ;;
  .call iG [v 61, v 40 +' v 60, v 39, v 47, k 1] 64 ;;
  .call iG [v 63, v 44 +' v 62, v 42, v 48, k 2] 64 ;;
  .call iG [v 63, v 44 +' v 62, v 43, v 48 +' k 1, k 2] 64 ;;
  .call iF [v 8, v 49, k 0 -' k 1] 64 ;;
  .call iD [v 63, v 44 +' v 62, v 18, v 43, v 49] 64

/-- The locals after `sr2lbBinPre`. -/
def sr2lbLocA (c : Sr2lbCtx) (o qs nQ ds nD : ℕ) (r : ℤ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (frame (c.args o)) 60 qs) 61 nQ) 62 ds) 63 nD) 64 r

/-- Time of `sr2lbBinPre`. -/
def sr2lbBinPreTime (nQ nD nMid : ℕ) : ℕ := 50 * nQ + 70 * nD + 13 * nMid + 200

/-- **Per-bin tables.** `kq`/`kd` are the query/donor keys, sorted into `SQ`/`SD` with bucket
starts at `CNTQ`/`CNTD`; `QRA, QPA` hold `x / nP, x % nP`; `DV, DJ` hold `y / numJ, y % numJ`;
`MID` the middles. Everything read lies below `QREAD`; the tables written are
`[QREAD, QREAD + nEP)`, `[QPOOL, QPOOL + nEP)`, `[DON, DON + 2 nRJ)`, `[DEC, DEC + nMid)`, in
this order below `RQ`. -/
theorem sr2lb_binPre_ends {lim : Limits} {P : Program} {dp iG iF iD : ℕ}
    (hG : P[iG]? = some sr2lbGather) (hF : P[iF]? = some sr2lbFill)
    (hD : P[iD]? = some sr2lbDecode) (hdp : dp < lim.depth)
    (c : Sr2lbCtx) (o : ℕ) (μ : ℕ → ℤ) (kq kd : ℕ → ℕ) (midf : ℕ → ℕ)
    (nEP nRJ : ℕ) (hnEP : nEP = c.nE * c.nP) (hnRJ : nRJ = c.numR * c.numJ)
    (ho : o < c.nOut)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : (2 : ℤ) ≤ lim.word)
    (hqra : ∀ x < nEP, μ (c.QRA + x) = ((x / c.nP : ℕ) : ℤ) ∧ μ (c.QPA + x) = ((x % c.nP : ℕ) : ℤ))
    (hsq : ∀ x < nEP, μ (c.SQ + sortPos kq nEP x) = (x : ℤ))
    (hcntq : ∀ t ≤ c.nOut, μ (c.CNTQ + t) = (cntLt kq t nEP : ℤ))
    (hdv : ∀ y < nRJ, μ (c.DV + y) = ((y / c.numJ : ℕ) : ℤ) ∧
      μ (c.DJ + y) = ((y % c.numJ : ℕ) : ℤ))
    (hsd : ∀ y < nRJ, μ (c.SD + sortPos kd nRJ y) = (y : ℤ))
    (hcntd : ∀ t ≤ c.nOut + 1, μ (c.CNTD + t) = (cntLt kd t nRJ : ℤ))
    (hmid : ∀ y < nRJ, μ (c.MID + y) = (midf y : ℤ) ∧ midf y < c.nMid)
    (hcons : ∀ y < nRJ, ∀ y' < nRJ, kd y = o → kd y' = o → midf y = midf y' →
      y % c.numJ = y' % c.numJ)
    (hlay : c.QRA + nEP ≤ c.QREAD ∧ c.QPA + nEP ≤ c.QREAD ∧ c.SQ + nEP ≤ c.QREAD ∧
      c.CNTQ + c.nOut + 1 ≤ c.QREAD ∧ c.DV + nRJ ≤ c.QREAD ∧ c.DJ + nRJ ≤ c.QREAD ∧
      c.SD + nRJ ≤ c.QREAD ∧ c.CNTD + c.nOut + 2 ≤ c.QREAD ∧ c.MID + nRJ ≤ c.QREAD ∧
      c.QREAD + nEP ≤ c.QPOOL ∧ c.QPOOL + nEP ≤ c.DON ∧ c.DON + 2 * nRJ + 1 ≤ c.DEC ∧
      c.DEC + c.nMid ≤ c.RQ ∧ c.RQ ≤ lim.space) :
    let qs := cntLt kq o nEP
    let nQ := cntLt kq (o + 1) nEP - cntLt kq o nEP
    let ds := cntLt kd o nRJ
    let nD := cntLt kd (o + 1) nRJ - cntLt kd o nRJ
    Ends lim P dp (sr2lbBinPre iG iF iD) ⟨frame (c.args o), μ⟩ (sr2lbBinPreTime nQ nD c.nMid)
      fun σ => (∃ r, σ.loc = sr2lbLocA c o qs nQ ds nD r) ∧
        (∀ q < nQ, σ.mem (c.QREAD + q) = ((sr2lbSeg kq nEP o q / c.nP : ℕ) : ℤ) ∧
          σ.mem (c.QPOOL + q) = ((sr2lbSeg kq nEP o q % c.nP : ℕ) : ℤ)) ∧
        (∀ q < nD, σ.mem (c.DON + 2 * q) = ((sr2lbSeg kd nRJ o q / c.numJ : ℕ) : ℤ) ∧
          σ.mem (c.DON + 2 * q + 1) = ((sr2lbSeg kd nRJ o q % c.numJ : ℕ) : ℤ)) ∧
        (∀ m < c.nMid, σ.mem (c.DEC + m) =
          if h : ∃ q < nD, midf (sr2lbSeg kd nRJ o q) = m then
            ((sr2lbSeg kd nRJ o (Classical.choose h) % c.numJ : ℕ) : ℤ) else -1) ∧
        (∀ a, (a < c.QREAD ∨ c.RQ ≤ a) → σ.mem a = μ a) := by
  intro qs nQ ds nD
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14⟩ := hlay
  have hsp0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  have qmono : qs ≤ cntLt kq (o + 1) nEP := sr2lb_cntLt_mono kq nEP (Nat.le_succ o)
  have qle : cntLt kq (o + 1) nEP ≤ nEP := cntLt_le (kf := kq) _ _
  have dmono : ds ≤ cntLt kd (o + 1) nRJ := sr2lb_cntLt_mono kd nRJ (Nat.le_succ o)
  have dle : cntLt kd (o + 1) nRJ ≤ nRJ := cntLt_le (kf := kd) _ _
  have hnQ : nQ ≤ nEP := by omega
  have hnD : nD ≤ nRJ := by omega
  have hqe : (cntLt kq (o + 1) nEP : ℤ) - qs = (nQ : ℤ) := by
    have : qs + nQ = cntLt kq (o + 1) nEP := by omega
    rw [← this]; push_cast; ring
  have hde : (cntLt kd (o + 1) nRJ : ℤ) - ds = (nD : ℤ) := by
    have : ds + nD = cntLt kd (o + 1) nRJ := by omega
    rw [← this]; push_cast; ring
  have m1 : μ (c.CNTQ + o) = (qs : ℤ) := hcntq o ho.le
  have m2 : μ (c.CNTQ + o + 1) = (cntLt kq (o + 1) nEP : ℤ) := hcntq (o + 1) (by omega)
  have m3 : μ (c.CNTD + o) = (ds : ℤ) := hcntd o (by omega)
  have m4 : μ (c.CNTD + o + 1) = (cntLt kd (o + 1) nRJ : ℤ) := hcntd (o + 1) (by omega)
  -- segments
  have sq : ∀ q < nQ, sr2lbSeg kq nEP o q < nEP ∧ μ (c.SQ + qs + q) = (sr2lbSeg kq nEP o q : ℤ) :=
    fun q hq => by
      have hs := sr2lbSeg_spec kq hq
      refine ⟨hs.1, ?_⟩
      rw [Nat.add_assoc, ← hs.2.1]; exact hsq _ hs.1
  have sd : ∀ q < nD, sr2lbSeg kd nRJ o q < nRJ ∧ μ (c.SD + ds + q) = (sr2lbSeg kd nRJ o q : ℤ) :=
    fun q hq => by
      have hs := sr2lbSeg_spec kd hq
      refine ⟨hs.1, ?_⟩
      rw [Nat.add_assoc, ← hs.2.1]; exact hsd _ hs.1
  have e1 : ((c.CNTQ : ℤ) + (o : ℤ) + 1) = ((c.CNTQ + o + 1 : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((c.CNTD : ℤ) + (o : ℤ) + 1) = ((c.CNTD + o + 1 : ℕ) : ℤ) := by push_cast; ring
  unfold sr2lbBinPre sr2lbBinPreTime
  refine Ends.setValThen (qs : ℤ) ?_ (by
    simp only [Expr.Gives]; light_norm [Sr2lbCtx.fr_CNTQ, Sr2lbCtx.fr_o, toNat_natCast_add_natCast, m1, Limits.Addr, abs_le]
    lb_close) (by simp)
  refine Ends.setValThen (nQ : ℤ) ?_ (by
    simp only [Expr.Gives]
    light_norm [Sr2lbCtx.fr_CNTQ, Sr2lbCtx.fr_o, e1, Int.toNat_natCast, m2, Limits.Addr, abs_le]
    (constructorm* _ ∧ _) <;> first | exact hqe | lb_close) (by simp)
  refine Ends.setValThen (ds : ℤ) ?_ (by
    simp only [Expr.Gives]; light_norm [Sr2lbCtx.fr_CNTD, Sr2lbCtx.fr_o, toNat_natCast_add_natCast, m3, Limits.Addr, abs_le]
    lb_close) (by simp)
  refine Ends.setValThen (nD : ℤ) ?_ (by
    simp only [Expr.Gives]
    light_norm [Sr2lbCtx.fr_CNTD, Sr2lbCtx.fr_o, e2, Int.toNat_natCast, m4, Limits.Addr, abs_le]
    (constructorm* _ ∧ _) <;> first | exact hde | lb_close) (by simp)
  have hdp1 : dp < lim.depth := hdp
  -- call 1: Q_READ
  refine Ends.callThen (sr2lb_ofBody hG (sr2lbGather_ends (lim := lim) (P := P) (d := dp + 1)
    (μ := μ) (n := nQ) (SRC := c.SQ + qs) (A := c.QRA) (D := c.QREAD) (s := 1)
    (fun q => sr2lbSeg kq nEP o q) hsw (by omega) (by omega) (fun q hq => (sq q hq).2)
    (fun q hq => ⟨by omega, by have := (sq q hq).1; omega, by omega⟩)
    (fun q hq q' hq' => ⟨by omega, by have := (sq q hq).1; omega⟩))) (fun r μ1 h1 => ?_)
    (by sr2lb_args) hdp (by simp only [sr2lbGatherTime, sr2lbFillTime, sr2lbDecodeTime]; light_time)
  obtain ⟨σ1, ⟨G1, K1⟩, hm1⟩ := h1
  rw [hm1] at G1 K1
  have K1' : ∀ a, (a < c.QREAD ∨ c.QREAD + nEP ≤ a) → μ1 a = μ a :=
    fun a ha => K1 a (fun q hq => by omega)
  -- call 2: Q_POOL
  refine Ends.callThen (sr2lb_ofBody hG (sr2lbGather_ends (lim := lim) (P := P) (d := dp + 1)
    (μ := μ1) (n := nQ) (SRC := c.SQ + qs) (A := c.QPA) (D := c.QPOOL) (s := 1)
    (fun q => sr2lbSeg kq nEP o q) hsw (by omega) (by omega)
    (fun q hq => by rw [K1' _ (by have := (sq q hq).1; omega)]; exact (sq q hq).2)
    (fun q hq => ⟨by omega, by have := (sq q hq).1; omega, by omega⟩)
    (fun q hq q' hq' => ⟨by omega, by have := (sq q hq).1; omega⟩))) (fun r μ2 h2 => ?_)
    (by sr2lb_args) hdp (by simp only [sr2lbGatherTime, sr2lbFillTime, sr2lbDecodeTime]; light_time)
  obtain ⟨σ2, ⟨G2, K2⟩, hm2⟩ := h2
  rw [hm2] at G2 K2
  have K2' : ∀ a, (a < c.QPOOL ∨ c.QPOOL + nEP ≤ a) → μ2 a = μ1 a :=
    fun a ha => K2 a (fun q hq => by omega)
  -- call 3: DONORS (v)
  refine Ends.callThen (sr2lb_ofBody hG (sr2lbGather_ends (lim := lim) (P := P) (d := dp + 1)
    (μ := μ2) (n := nD) (SRC := c.SD + ds) (A := c.DV) (D := c.DON) (s := 2)
    (fun q => sr2lbSeg kd nRJ o q) hsw (by omega) (by omega)
    (fun q hq => by
      rw [K2' _ (by have := (sd q hq).1; omega), K1' _ (by have := (sd q hq).1; omega)]
      exact (sd q hq).2)
    (fun q hq => ⟨by omega, by have := (sd q hq).1; omega, by omega⟩)
    (fun q hq q' hq' => ⟨by omega, by have := (sd q hq).1; omega⟩))) (fun r μ3 h3 => ?_)
    (by sr2lb_args) hdp (by simp only [sr2lbGatherTime, sr2lbFillTime, sr2lbDecodeTime]; light_time)
  obtain ⟨σ3, ⟨G3, K3⟩, hm3⟩ := h3
  rw [hm3] at G3 K3
  have K3' : ∀ a, (a < c.DON ∨ c.DON + 2 * nRJ ≤ a) → μ3 a = μ2 a :=
    fun a ha => K3 a (fun q hq => by omega)
  -- call 4: DONORS (j)
  refine Ends.callThen (sr2lb_ofBody hG (sr2lbGather_ends (lim := lim) (P := P) (d := dp + 1)
    (μ := μ3) (n := nD) (SRC := c.SD + ds) (A := c.DJ) (D := c.DON + 1) (s := 2)
    (fun q => sr2lbSeg kd nRJ o q) hsw (by omega) (by omega)
    (fun q hq => by
      rw [K3' _ (by have := (sd q hq).1; omega), K2' _ (by have := (sd q hq).1; omega),
        K1' _ (by have := (sd q hq).1; omega)]
      exact (sd q hq).2)
    (fun q hq => ⟨by omega, by have := (sd q hq).1; omega, by omega⟩)
    (fun q hq q' hq' => ⟨by omega, by have := (sd q hq).1; omega⟩))) (fun r μ4 h4 => ?_)
    (by sr2lb_args) hdp (by simp only [sr2lbGatherTime, sr2lbFillTime, sr2lbDecodeTime]; light_time)
  obtain ⟨σ4, ⟨G4, K4⟩, hm4⟩ := h4
  rw [hm4] at G4 K4
  have K4' : ∀ a, (a < c.DON ∨ c.DON + 2 * nRJ ≤ a) → μ4 a = μ3 a :=
    fun a ha => K4 a (fun q hq => by omega)
  -- call 5: fill DECODE
  refine Ends.callThen (sr2lb_ofBody hF (sr2lbFill_ends (lim := lim) (P := P) (d := dp + 1)
    (μ := μ4) (n := c.nMid) (D := c.DEC) (-1) hsw (by omega))) (fun r μ5 h5 => ?_)
    (by sr2lb_args) hdp (by simp only [sr2lbGatherTime, sr2lbFillTime, sr2lbDecodeTime]; light_time)
  obtain ⟨σ5, ⟨G5, K5⟩, hm5⟩ := h5
  rw [hm5] at G5 K5
  -- keep below QREAD up to μ5
  have Kall5 : ∀ a, (a < c.QREAD ∨ c.RQ ≤ a) → μ5 a = μ a := fun a ha => by
    rw [K5 a (by omega), K4' a (by omega), K3' a (by omega), K2' a (by omega), K1' a (by omega)]
  -- call 6: decode
  refine Ends.callLast (sr2lb_ofBody hD (sr2lbDecode_ends (lim := lim) (P := P) (d := dp + 1)
    (μ := μ5) (n := nD) (SRC := c.SD + ds) (MIDT := c.MID) (DJ := c.DJ) (DEC := c.DEC)
    (nDec := c.nMid) (fun q => sr2lbSeg kd nRJ o q) (fun q => midf (sr2lbSeg kd nRJ o q))
    hsw (by omega)
    (fun q hq => by rw [Kall5 _ (by have := (sd q hq).1; omega)]; exact (sd q hq).2)
    (fun q hq => by
      rw [Kall5 _ (by have := (sd q hq).1; omega)]; exact hmid _ (sd q hq).1)
    (fun q hq q' hq' he => by
      rw [Kall5 _ (by have := (sd q hq).1; omega), Kall5 _ (by have := (sd q' hq').1; omega),
        (hdv _ (sd q hq).1).2, (hdv _ (sd q' hq').1).2,
        hcons _ (sd q hq).1 _ (sd q' hq').1 (sr2lbSeg_spec kd hq).2.2 (sr2lbSeg_spec kd hq').2.2 he])
    (fun q hq => ⟨by omega, by have := (sd q hq).1; omega, by have := (sd q hq).1; omega⟩)
    (by omega)
    (fun q hq => by
      have := (sd q hq).1
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      omega))) (fun r μ6 h6 => ?_)
    (by sr2lb_args) hdp (by simp only [sr2lbGatherTime, sr2lbFillTime, sr2lbDecodeTime]; light_time)
  obtain ⟨σ6, ⟨G6, K6⟩, hm6⟩ := h6
  rw [hm6] at G6 K6
  have midlt : ∀ q < nD, midf (sr2lbSeg kd nRJ o q) < c.nMid := fun q hq => (hmid _ (sd q hq).1).2
  have K6' : ∀ a, (a < c.DEC ∨ c.DEC + c.nMid ≤ a) → μ6 a = μ5 a :=
    fun a ha => K6 a (fun q hq => by have := midlt q hq; omega)
  dsimp only
  refine ⟨⟨r, by simp only [sr2lbLocA, Function.update_idem]⟩, fun q hq => ?_, fun q hq => ?_, fun m hm => ?_, fun a ha => ?_⟩
  · have hx := (sq q hq).1
    constructor
    · rw [K6' _ (by omega), K5 _ (by omega), K4' _ (by omega), K3' _ (by omega), K2' _ (by omega)]
      have := G1 q hq; rw [Nat.one_mul] at this; rw [this]; exact (hqra _ hx).1
    · rw [K6' _ (by omega), K5 _ (by omega), K4' _ (by omega), K3' _ (by omega)]
      have := G2 q hq; rw [Nat.one_mul] at this; rw [this, K1' _ (by omega)]; exact (hqra _ hx).2
  · have hy := (sd q hq).1
    constructor
    · rw [K6' _ (by omega), K5 _ (by omega), K4 _ (fun q' _ => by omega), G3 q hq, K2' _ (by omega),
        K1' _ (by omega)]
      exact (hdv _ hy).1
    · rw [K6' _ (by omega), K5 _ (by omega), show c.DON + 2 * q + 1 = c.DON + 1 + 2 * q by omega,
        G4 q hq, K3' _ (by omega), K2' _ (by omega), K1' _ (by omega)]
      exact (hdv _ hy).2
  · split_ifs with h
    · have hc := Classical.choose_spec h
      have e : c.DEC + m = c.DEC + midf (sr2lbSeg kd nRJ o (Classical.choose h)) := by rw [hc.2]
      rw [e, G6 _ hc.1, Kall5 _ (by have := (sd _ hc.1).1; omega)]
      exact (hdv _ (sd _ hc.1).1).2
    · push_neg at h
      rw [K6 _ (fun q hq => by have := h q hq; omega)]
      exact G5 m hm
  · rw [K6 _ (fun q hq => by have := midlt q hq; omega)]
    exact Kall5 a ha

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
# Shared-rows 2.8532298, outer-bin loop: product and bucket writes (`ModSr2LayCoreRamBinsStepB`)

The second half of the bin step: run `sr2lcmD_callSub` on the restricted instance of bin `o`
(`sr2lcRestr`), then write `(p, count, sum)` of every query of `o` into its bucket. By
`sr2lc_runsum` each bucket holds own plus `sr2lcFor` (`sr2lb_binPost_ends`).
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-- The 49 frame words of `srCyclicMenuCallBody`, from the bin-step locals. -/
def sr2lbCSArgs : List Expr :=
  [v 9, v 8, v 2, v 59, v 3, v 4, v 63, v 27, v 28, v 29, v 30, v 31, v 32, v 33, v 15, v 35,
    v 17, v 36, v 14, v 13, v 18, v 48, v 49, v 10, v 19, v 50, v 51, v 52, v 53, v 54, v 55,
    v 56, v 20, v 21, v 22, v 23, v 24, v 25, v 26, v 34, v 57, v 58, v 58, v 61, v 46, v 47,
    v 37, v 11, v 12]

/-- Product call, bucket writes. -/
def sr2lbBinPost (iC iS : ℕ) : Stmt :=
  .call iC sr2lbCSArgs 64 ;;
  .call iS [v 61, v 40 +' v 60, v 38, v 58, v 16] 64 ;;
  .set 0 (k 0)

/-- The `IncProdInst` parameters of every bin's product (they do not depend on the bin). -/
def sr2lbPars {numR numJ nPv : ℕ} (F : Sr2lcFrame numR numJ nPv) (w Bd : ℕ) : List ℕ :=
  [F.dims.BC, F.dims.AB, F.dims.AC, F.dims.ACU, F.dims.ABU, F.dims.CU, F.t, 2 * 2 ^ w, Bd,
    incSize F.dims F.t (2 * 2 ^ w)] ++ incUsPars (incMixUs F.ent.1 F.ent.2)


/-- The memory tables survive writes at or above `QREAD`. -/
lemma sr2lbMem_keep {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} {csr : SrListCsr inst μ0} {nP : ℕ} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {ξ : ℕ → ZMod (2 ^ w)} {c : Sr2lbCtx} {kq kd rb : ℕ → ℕ}
    {μ μ' : ℕ → ℤ} {lim : Limits} {BASE : ℕ} (hc : Sr2lbCtxOK csr nP F c)
    (hm : Sr2lbMem csr nP π F ξ c kq kd rb μ) (hlay : Sr2lbLay c lim.space BASE)
    (hroom : Sr2Room csr lim BASE) (h : ∀ a < c.QREAD, μ' a = μ a) :
    Sr2lbMem csr nP π F ξ c kq kd rb μ' := by
  obtain ⟨⟨b1, b2⟩, ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩, ⟨g9, g10, g11, g12, g13, g14, g15⟩⟩ :=
    (⟨hlay.base, hlay.g1, hlay.g2⟩ : _ ∧ _ ∧ _)
  have hR := hc.hnumR; have hJ := hc.hnumJ; have hP := hc.hnPv; have hE := hc.hnE; have hO := hc.hnOut
  have hnp := hc.hnP
  subst hR hJ hP
  have eEP : c.nE * c.nP = csr.eOff c.numR * nP := by rw [hE, hnp]
  have cellv : ∀ (v : Fin c.numR) (a n : ℕ), a < n → v.val * n + a < c.numR * n := fun v a n ha =>
    by have := Nat.mul_le_mul_right n v.isLt; rw [Nat.succ_mul] at this; omega
  refine ⟨fun a ha => (h a ?_).trans (hm.hcsr a ha), fun j => ?_, fun v a => ?_, fun v a => ?_,
    fun v a => ?_, fun v j => ?_, fun i hi => ?_, fun p hp => ?_, fun x hx => ?_, fun x hx => ?_,
    fun t ht => ?_, fun y hy => ?_, fun y hy => ?_, fun t ht => ?_⟩
  · have := hroom.below a ha; omega
  · rw [h _ (by have := j.isLt; omega)]; exact hm.hpool j
  · rw [h _ (by have := cellv v a.val _ a.isLt; omega)]; exact hm.hpb v a
  · rw [h _ (by have := cellv v a.val _ a.isLt; omega)]; exact hm.hpp v a
  · rw [h _ (by have := cellv v a.val _ a.isLt; omega)]; exact hm.hrow v a
  · rw [h _ (by have := cellv v j.val _ j.isLt; omega)]; exact hm.hmid v j
  · rw [h _ (by have := hc.hphiLen; omega)]; exact hm.hphi i hi
  · rw [h _ (by omega)]; exact hm.hrbm p hp
  · rw [h _ (by omega), h _ (by omega)]; exact hm.hqra x hx
  · have := sortPos_lt kq hx
    rw [h _ (by omega)]; exact hm.hsq x hx
  · rw [h _ (by omega)]; exact hm.hcntq t ht
  · rw [h _ (by omega), h _ (by omega)]; exact hm.hdv y hy
  · have := sortPos_lt kd hy
    rw [h _ (by omega)]; exact hm.hsd y hy
  · rw [h _ (by omega)]; exact hm.hcntd t ht

/-- Time of `sr2lbBinPost`. -/
def sr2lbPostTime {numR numJ nPv : ℕ} (F : Sr2lcFrame numR numJ nPv) (w numI nQ nD sumL tIP : ℕ) :
    ℕ :=
  srCyclicMenuCallSteps F.dims F.t w F.nRow F.nMid numI nD sumL nQ tIP + 81 * nQ + 70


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
# Shared-rows 2.8532298, outer-bin loop: one bin step (`ModSr2LayCoreRamBinsStep`)

`sr2lb_binStep_ends`: the bin step `sr2lbBinBody = sr2lbBinPre ;; sr2lbBinPost` (StepA, then
StepB) as a procedure body on the frame `c.args o`.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-- The body of one bin step. -/
def sr2lbBinBody (iG iF iD iC iS : ℕ) : Stmt := sr2lbBinPre iG iF iD ;; sr2lbBinPost iC iS

/-- Time of one bin step. -/
def sr2lbStepTime {numR numJ nPv : ℕ} (F : Sr2lcFrame numR numJ nPv) (w numI nQ nD sumL tIP : ℕ) :
    ℕ :=
  sr2lbBinPreTime nQ nD F.nMid + sr2lbPostTime F w numI nQ nD sumL tIP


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
# Shared-rows 2.8532298, outer-bin loop: the loop over the outer bins (`ModSr2LayCoreRamBinsLoop`)

`sr2lbLoopBody iStep`, on the frame `c.args 0`: `for o < nOut: call iStep (c.args o)`. The
invariant `Sr2lbInv`: the tables `Sr2lbMem` hold, the buckets of the queries of the bins `< o` are
written, and memory below `QREAD` outside the bucket region is unchanged (`sr2lb_loop_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-- The arguments of a bin step: the counter, then the context fields. -/
def sr2lbStepArgs : List Expr := [v 60, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 15, v 16, v 17, v 18, v 19, v 20, v 21, v 22, v 23, v 24, v 25, v 26, v 27, v 28, v 29, v 30, v 31, v 32, v 33, v 34, v 35, v 36, v 37, v 38, v 39, v 40, v 41, v 42, v 43, v 44, v 45, v 46, v 47, v 48, v 49, v 50, v 51, v 52, v 53, v 54, v 55, v 56, v 57, v 58, v 59]

lemma sr2lbStepArgs_cost : (sr2lbStepArgs.map Expr.cost).sum = 60 := by rfl

/-- The loop over the outer bins (frame `c.args 0`, counter `60`, results to `61`). -/
def sr2lbLoopBody (iStep : ℕ) : Stmt := Stmt.for 60 (v 7) (.call iStep sr2lbStepArgs 61)

/-- The memory tables survive writes at or above `QREAD` and in the bucket region. -/
lemma sr2lbMem_keepB {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} {csr : SrListCsr inst μ0} {nP : ℕ} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {ξ : ℕ → ZMod (2 ^ w)} {c : Sr2lbCtx} {kq kd rb : ℕ → ℕ}
    {μ μ' : ℕ → ℤ} {lim : Limits} {BASE : ℕ} (hc : Sr2lbCtxOK csr nP F c)
    (hm : Sr2lbMem csr nP π F ξ c kq kd rb μ) (hlay : Sr2lbLay c lim.space BASE)
    (hroom : Sr2Room csr lim BASE)
    (hbk : ∀ a, (sr2stIn csr a ∨ (c.POOL ≤ a ∧ a < c.POOL + numJ)) →
      a < c.BK ∨ c.BK + 3 * (csr.eOff numR * nP) ≤ a)
    (h : ∀ a < c.QREAD, (a < c.BK ∨ c.BK + 3 * (csr.eOff numR * nP) ≤ a) → μ' a = μ a) :
    Sr2lbMem csr nP π F ξ c kq kd rb μ' := by
  obtain ⟨⟨b1, b2⟩, ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩, ⟨g9, g10, g11, g12, g13, g14, g15⟩⟩ :=
    (⟨hlay.base, hlay.g1, hlay.g2⟩ : _ ∧ _ ∧ _)
  have hR := hc.hnumR; have hJ := hc.hnumJ; have hP := hc.hnPv; have hE := hc.hnE; have hO := hc.hnOut
  have hnp := hc.hnP
  subst hR hJ hP
  have eEP : c.nE * c.nP = csr.eOff c.numR * nP := by rw [hE, hnp]
  rw [← eEP] at hbk h
  have cellv : ∀ (v : Fin c.numR) (a n : ℕ), a < n → v.val * n + a < c.numR * n := fun v a n ha =>
    by have := Nat.mul_le_mul_right n v.isLt; rw [Nat.succ_mul] at this; omega
  have h' : ∀ a, BASE ≤ a → a < c.QREAD → μ' a = μ a := fun a h1 h2 => h a h2 (Or.inr (by omega))
  refine ⟨fun a ha => ?_, fun j => ?_, fun v a => ?_, fun v a => ?_,
    fun v a => ?_, fun v j => ?_, fun i hi => ?_, fun p hp => ?_, fun x hx => ?_, fun x hx => ?_,
    fun t ht => ?_, fun y hy => ?_, fun y hy => ?_, fun t ht => ?_⟩
  · have := hroom.below a ha
    rw [h a (by omega) (hbk a (Or.inl ha))]; exact hm.hcsr a ha
  · rw [h _ (by have := j.isLt; omega) (hbk _ (Or.inr ⟨by omega, by have := j.isLt; omega⟩))]
    exact hm.hpool j
  · rw [h' _ (by omega) (by have := cellv v a.val _ a.isLt; omega)]; exact hm.hpb v a
  · rw [h' _ (by omega) (by have := cellv v a.val _ a.isLt; omega)]; exact hm.hpp v a
  · rw [h' _ (by omega) (by have := cellv v a.val _ a.isLt; omega)]; exact hm.hrow v a
  · rw [h' _ (by omega) (by have := cellv v j.val _ j.isLt; omega)]; exact hm.hmid v j
  · rw [h' _ (by omega) (by have := hc.hphiLen; omega)]; exact hm.hphi i hi
  · rw [h' _ (by omega) (by omega)]; exact hm.hrbm p hp
  · rw [h' _ (by omega) (by omega), h' _ (by omega) (by omega)]; exact hm.hqra x hx
  · have := sortPos_lt kq hx
    rw [h' _ (by omega) (by omega)]; exact hm.hsq x hx
  · rw [h' _ (by omega) (by omega)]; exact hm.hcntq t ht
  · rw [h' _ (by omega) (by omega), h' _ (by omega) (by omega)]; exact hm.hdv y hy
  · have := sortPos_lt kd hy
    rw [h' _ (by omega) (by omega)]; exact hm.hsd y hy
  · rw [h' _ (by omega) (by omega)]; exact hm.hcntd t ht

/-- The loop invariant before bin `o` (input memory `μi`). -/
structure Sr2lbInv {numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv)
    {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w)) (c : Sr2lbCtx)
    (kq kd rb : ℕ → ℕ) (μi : ℕ → ℤ) (o : ℕ) (μ : ℕ → ℤ) : Prop where
  mem : Sr2lbMem csr nP (fun j => Fin.castLE hPv (π j)) F ξ c kq kd rb μ
  done : ∀ x < csr.eOff numR * nP, kq x < o →
    μ (c.BK + 3 * x) = ((x / nP : ℕ) : ℤ) ∧
    μ (c.BK + 3 * x + 1) = (sr2lbVal hPv inst csr π F ξ rb x).1 ∧
    μ (c.BK + 3 * x + 2) = (sr2lbVal hPv inst csr π F ξ rb x).2
  keep : ∀ a < c.QREAD, (a < c.BK ∨ c.BK + 3 * (csr.eOff numR * nP) ≤ a) → μ a = μi a

/-- Time of the loop. -/
noncomputable def sr2lbLoopTime {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (F : Sr2lcFrame numR numJ nPv) (nEP : ℕ) (kq kd : ℕ → ℕ) (tIP : ℕ) : ℕ :=
  ∑ o ∈ Finset.range F.nOut, (sr2lbStepTime F w numI (sr2lbND kq nEP o)
    (sr2lbND kd (numR * numJ) o)
    (((sr2lbDonors (numR := numR) (numJ := numJ) kd o).map
      fun bj => (inst.L bj.1 bj.2).card).sum) tIP + 70) + 10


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
# Shared-rows 2.8532298, outer-bin loop: the real-pool frame (`ModSr2LayCoreRamBinsRestr`)

The bin loop runs on the frame restricted to the real pools `Fin nP` (`sr2lbRestrF`), so its
point tables have `numR · nP` entries (the box width `nPv` is not bounded by the work). The
restriction is sound (`sr2lbRestrF_ok`) and has the same foreign records at real pools
(`sr2lbRestrF_for`). Also: the cells of a frame stored by `Sr2lcFrameLoc` (`sr2lbFL_get`).
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-- The frame restricted to the real pools. -/
def sr2lbRestrF {numR numJ nP nPv : ℕ} (hPv : nP ≤ nPv) (F : Sr2lcFrame numR numJ nPv) :
    Sr2lcFrame numR numJ nP :=
  { F with
    bin := fun P => F.bin (P.1, Fin.castLE hPv P.2)
    row := fun P => F.row (P.1, Fin.castLE hPv P.2)
    cls := fun P => F.cls (P.1, Fin.castLE hPv P.2) }

section
variable {numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv) (F : Sr2lcFrame numR numJ nPv)

@[simp] lemma sr2lbRestrF_dims : (sr2lbRestrF hPv F).dims = F.dims := rfl


/-- The restriction is sound. -/
lemma sr2lbRestrF_ok {menu : List (List IncFactor × ℕ)} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} (hF : Sr2lcFrameOK menu inst (fun j => Fin.castLE hPv (π j)) F) :
    Sr2lcFrameOK menu inst (fun j => Fin.castLE (le_refl nP) (π j)) (sr2lbRestrF hPv F) where
  ent := hF.ent
  pos := hF.pos
  nI := hF.nI
  nBin := hF.nBin
  nMid := hF.nMid
  nRow := hF.nRow
  split := hF.split
  lenΦ := hF.lenΦ
  binΦ := hF.binΦ
  func := fun v₁ v₂ j₁ j₂ h1 h2 hb hm => hF.func v₁ v₂ j₁ j₂ h1 h2 hb hm
  phi_on := fun v j h => hF.phi_on v j h
  phi_fun := fun v j h r hr hq => hF.phi_fun v j h r hr hq
  cls_ne := fun v' j v a h hne hb hr => by
    refine hF.cls_ne v' j v (Fin.castLE hPv a) h ?_ hb hr
    intro he
    apply hne
    simp only [Prod.mk.injEq] at he ⊢
    exact ⟨he.1, Fin.ext (by have := congrArg Fin.val he.2; simpa using this)⟩

/-- The foreign records of the restriction at a real pool. -/
lemma sr2lbRestrF_for (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (ξ : ℕ → ZMod (2 ^ w)) (v : Fin numR) (i : Fin numI) (e : ZMod (2 ^ w)) (a : Fin nP) :
    sr2lcFor inst (fun j => Fin.castLE (le_refl nP) (π j)) (sr2lbRestrF hPv F) ξ v i e
        (Fin.castLE (le_refl nP) a) =
      sr2lcFor inst (fun j => Fin.castLE hPv (π j)) F ξ v i e (Fin.castLE hPv a) := by
  unfold sr2lcFor sr2lcEdges
  refine Finset.filter_congr fun q _ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sr2lbRestrF, ne_eq, Prod.mk.injEq]
  have h1 : ∀ x y : Fin nP, (Fin.castLE (le_refl nP) x = Fin.castLE (le_refl nP) y) ↔
      (Fin.castLE hPv x = Fin.castLE hPv y) := fun x y => by
    constructor <;> intro h <;> exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
  rw [h1]
  rfl

end

/-! ## The cells of a stored frame -/

/-- The tables of a frame at given addresses. -/
def Sr2lbFTabs {numR numJ nP : ℕ} (μ : ℕ → ℤ) (F : Sr2lcFrame numR numJ nP)
    (BIN ROW MID PHI PCL : ℕ) : Prop :=
  (∀ (v : Fin numR) (a : Fin nP), μ (PCL + v.val * nP + a.val) = ((F.cls (v, a)).val : ℤ)) ∧
  (∀ (v : Fin numR) (a : Fin nP), μ (BIN + v.val * nP + a.val) = ((F.bin (v, a)).val : ℤ)) ∧
  (∀ (v : Fin numR) (a : Fin nP), μ (ROW + v.val * nP + a.val) = ((F.row (v, a)).val : ℤ)) ∧
  (∀ (v : Fin numR) (j : Fin numJ), μ (MID + v.val * numJ + j.val) = ((F.mid v j).val : ℤ)) ∧
  Seg μ PHI F.Φ

/-- **The stored frame.** The header lies in `[OUT, OUT + 12) ⊆ [OUT, FEND)`, the tables lie in
`[OUT, FEND)`, and every memory that agrees with `μ` there holds the tables at the same
addresses. -/
lemma sr2lbFL_get {μ : ℕ → ℤ} {OUT FEND : ℕ} {menu : List (List IncFactor × ℕ)}
    {numR numJ nP : ℕ} {F : Sr2lcFrame numR numJ nP} (hL : Sr2lcFrameLoc μ OUT FEND menu F) :
    ∃ ie BIN ROW MID PHI PCL : ℕ, menu[ie]? = some F.ent ∧
      μ OUT = (ie : ℤ) ∧ μ (OUT + 1) = (F.t : ℤ) ∧ μ (OUT + 2) = (F.nBin : ℤ) ∧
      μ (OUT + 3) = (F.nRow : ℤ) ∧ μ (OUT + 4) = (F.nMid : ℤ) ∧ μ (OUT + 5) = (BIN : ℤ) ∧
      μ (OUT + 6) = (ROW : ℤ) ∧ μ (OUT + 7) = (MID : ℤ) ∧ μ (OUT + 8) = (PHI : ℤ) ∧
      μ (OUT + 9) = (F.nCls : ℤ) ∧ μ (OUT + 10) = (PCL : ℤ) ∧ μ (OUT + 11) = (F.nOut : ℤ) ∧
      OUT + 12 ≤ FEND ∧
      (∀ μ'' : ℕ → ℤ, (∀ a, OUT ≤ a → a < FEND → μ'' a = μ a) →
        Sr2lbFTabs μ'' F BIN ROW MID PHI PCL) ∧
      (∀ (v : Fin numR) (a : Fin nP), OUT ≤ BIN + v.val * nP + a.val ∧
        BIN + v.val * nP + a.val < FEND ∧ OUT ≤ ROW + v.val * nP + a.val ∧
        ROW + v.val * nP + a.val < FEND ∧ OUT ≤ PCL + v.val * nP + a.val ∧
        PCL + v.val * nP + a.val < FEND) ∧
      (∀ (v : Fin numR) (j : Fin numJ), OUT ≤ MID + v.val * numJ + j.val ∧
        MID + v.val * numJ + j.val < FEND) ∧
      (∀ i < F.Φ.length, OUT ≤ PHI + i ∧ PHI + i < FEND) := by
  obtain ⟨ie, BIN, ROW, MID, PHI, PCL, hie, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    tc, tb, tr, tm, tp⟩ := hL μ (fun _ _ _ => rfl)
  -- the last header cell is stored
  have hhdr : OUT + 12 ≤ FEND := by
    by_contra hlt
    have h := hL (Function.update μ (OUT + 11) (μ (OUT + 11) + 1)) (fun a ha1 ha2 => by
      rw [Function.update_of_ne (by omega)])
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e11, -⟩ := h
    rw [Function.update_self] at e11; omega
  have hsame : ∀ μ'' : ℕ → ℤ, (∀ a, OUT ≤ a → a < FEND → μ'' a = μ a) →
      Sr2lbFTabs μ'' F BIN ROW MID PHI PCL := by
    intro μ'' hag
    obtain ⟨ie', BIN', ROW', MID', PHI', PCL', -, -, -, -, -, -, e5, e6, e7, e8, -, e10, -,
      sc, sb, sr, sm, sp⟩ := hL μ'' hag
    rw [hag _ (by omega) (by omega), h5] at e5
    rw [hag _ (by omega) (by omega), h6] at e6
    rw [hag _ (by omega) (by omega), h7] at e7
    rw [hag _ (by omega) (by omega), h8] at e8
    rw [hag _ (by omega) (by omega), h10] at e10
    have q5 : BIN' = BIN := by exact_mod_cast e5.symm
    have q6 : ROW' = ROW := by exact_mod_cast e6.symm
    have q7 : MID' = MID := by exact_mod_cast e7.symm
    have q8 : PHI' = PHI := by exact_mod_cast e8.symm
    have q10 : PCL' = PCL := by exact_mod_cast e10.symm
    subst q5 q6 q7 q8 q10
    exact ⟨sc, sb, sr, sm, sp⟩
  -- a cell whose value is forced lies in `[OUT, FEND)`
  have hin : ∀ c, (∀ μ'' : ℕ → ℤ, (∀ a, OUT ≤ a → a < FEND → μ'' a = μ a) → μ'' c = μ c) →
      OUT ≤ c ∧ c < FEND := by
    intro c hc
    by_contra hn
    have := hc (Function.update μ c (μ c + 1)) (fun a ha1 ha2 => by
      rw [Function.update_of_ne (by omega)])
    rw [Function.update_self] at this; omega
  refine ⟨ie, BIN, ROW, MID, PHI, PCL, hie, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hhdr,
    hsame, fun v a => ?_, fun v j => ?_, fun i hi => ?_⟩
  · have b := hin _ fun μ'' hag => by rw [(hsame μ'' hag).2.1 v a, tb v a]
    have r := hin _ fun μ'' hag => by rw [(hsame μ'' hag).2.2.1 v a, tr v a]
    have cl := hin _ fun μ'' hag => by rw [(hsame μ'' hag).1 v a, tc v a]
    exact ⟨b.1, b.2, r.1, r.2, cl.1, cl.2⟩
  · exact hin _ fun μ'' hag => by rw [(hsame μ'' hag).2.2.2.1 v j, tm v j]
  · refine hin _ fun μ'' hag => ?_
    have s1 := (hsame μ'' hag).2.2.2.2 i hi
    have s2 := tp i hi
    rw [s1, s2]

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
# Shared-rows 2.8532298: the pair mean of the dense local factor (`ModSr2LayVisKindDensePeMean`)

Prefix `sr2lvkdq`. For a dense section geometry `G : Sr2lvkdGeo nb` and powers `u_j ≥ 0`, the
dyadic local factor `T(x, y) = Π_j Π_c 2^{−⌊u_j σ_{j,c}(x, y)⌋}` (`sr2lvkdTq`) has pair mean
`4^{−Bt} Σ_{x, y < 2^Bt} T ≤ 2^{nb (nc+1)} Π_j (fixed cells) (omitted cells)`, where each section's
cells contribute their pair sums `sr2lvcmCS` (ModSr2LayVisKindCellMean): the per-(block, section,
cell) bit fields of a tag word are independent (`sr2lvcm_digits2`).
* `sr2lvkdq_T_le`: `T ≤ 2^{nb (nc+1)} Π_j Π_c b_j^{|F-cell diff|} b_j^{|O-cell diff|}`;
* `sr2lvkdq_sum_eq`: the pair sum of the right side factors over sections and cells;
* `sr2lvkdq_pm_geo`: the pair mean against per-section bounds.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Real

/-! ## 1. Cells read only their own bits -/

theorem sr2lvkdq_cell_mod (m f c Y : ℕ) (hc : 0 < c) (i : Fin c) :
    sr2lvkdCell m f c Y i = sr2lvkdCell m f c (Y % 2 ^ (m + f)) i := by
  unfold sr2lvkdCell
  congr 1
  have h := sr2lvcm_field_field Y 0 (m + f) (sr2lvkdOff (sr2lvkdCw m f c) i)
    (sr2lvkdCw m f c i) (by
      have := sr2lvkd_off_add_le (sr2lvkdCw m f c) i
      rwa [sr2lvkd_cw_sum m f c hc] at this)
  simp only [pow_zero, Nat.div_one] at h
  exact h.symm

/-- A cell of a section at offset `o` inside a word of `W ≥ o + m + f` bits. -/
theorem sr2lvkdq_cell_low (m f c x o W : ℕ) (hc : 0 < c) (h : o + (m + f) ≤ W) (i : Fin c) :
    sr2lvkdCell m f c (x / 2 ^ o) i = sr2lvkdCell m f c (x % 2 ^ W / 2 ^ o) i := by
  rw [sr2lvkdq_cell_mod m f c (x / 2 ^ o) hc, sr2lvkdq_cell_mod m f c (x % 2 ^ W / 2 ^ o) hc]
  have h' := sr2lvcm_field_field x 0 W o (m + f) h
  simp only [pow_zero, Nat.div_one] at h'
  rw [h']

/-! ## 2. Pair sums of sections and blocks -/

/-- **One section**: its pair sum is the product of its cells' pair sums. -/
theorem sr2lvkdq_sec_sum (m f c : ℕ) (hc : 0 < c) (b : ℝ) :
    ∑ y₁ ∈ range (2 ^ (m + f)), ∑ y₂ ∈ range (2 ^ (m + f)),
      ∏ i : Fin c, b ^ (sr2lvkdCell m f c y₁ i \ sr2lvkdCell m f c y₂ i).card =
      ∏ i : Fin c, sr2lvcmCS (sr2lvkdCw m f c i) (sr2lvkdPart f c i) b := by
  rw [← sr2lvkd_cw_sum m f c hc]
  exact sr2lvcm_digits2 (sr2lvkdCw m f c) (fun i y₁ y₂ =>
    b ^ (sr2lvkdUnrank (sr2lvkdCw m f c i) (sr2lvkdPart f c i) y₁ \
      sr2lvkdUnrank (sr2lvkdCw m f c i) (sr2lvkdPart f c i) y₂).card)

/-- **Blocks of sections**: consecutive sections of widths `mm j + ff j`. -/
theorem sr2lvkdq_blk_sum {nb : ℕ} (mm ff : Fin nb → ℕ) (c : ℕ) (hc : 0 < c) (bb : Fin nb → ℝ) :
    ∑ a₁ ∈ range (2 ^ ∑ j, (mm j + ff j)), ∑ a₂ ∈ range (2 ^ ∑ j, (mm j + ff j)),
      ∏ j, ∏ i : Fin c, bb j ^ (sr2lvkdCell (mm j) (ff j) c
          (a₁ / 2 ^ sr2lvkdOff (fun j => mm j + ff j) j) i \
        sr2lvkdCell (mm j) (ff j) c (a₂ / 2 ^ sr2lvkdOff (fun j => mm j + ff j) j) i).card =
      ∏ j, ∏ i : Fin c, sr2lvcmCS (sr2lvkdCw (mm j) (ff j) c i) (sr2lvkdPart (ff j) c i) (bb j) := by
  have e : ∀ a₁ a₂ : ℕ, ∏ j, ∏ i : Fin c, bb j ^ (sr2lvkdCell (mm j) (ff j) c
          (a₁ / 2 ^ sr2lvkdOff (fun j => mm j + ff j) j) i \
        sr2lvkdCell (mm j) (ff j) c (a₂ / 2 ^ sr2lvkdOff (fun j => mm j + ff j) j) i).card =
      ∏ j, (fun j y₁ y₂ => ∏ i : Fin c, bb j ^ (sr2lvkdCell (mm j) (ff j) c y₁ i \
        sr2lvkdCell (mm j) (ff j) c y₂ i).card) j
        (a₁ / 2 ^ sr2lvkdOff (fun j => mm j + ff j) j % 2 ^ (mm j + ff j))
        (a₂ / 2 ^ sr2lvkdOff (fun j => mm j + ff j) j % 2 ^ (mm j + ff j)) := by
    intro a₁ a₂
    refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
    rw [← sr2lvkdq_cell_mod _ _ _ _ hc, ← sr2lvkdq_cell_mod _ _ _ _ hc]
  refine (sum_congr rfl fun a₁ _ => sum_congr rfl fun a₂ _ => e a₁ a₂).trans
    ((sr2lvcm_digits2 (fun j => mm j + ff j) (fun j y₁ y₂ => ∏ i : Fin c, bb j ^
      (sr2lvkdCell (mm j) (ff j) c y₁ i \ sr2lvkdCell (mm j) (ff j) c y₂ i).card)).trans ?_)
  exact prod_congr rfl fun j _ => sr2lvkdq_sec_sum (mm j) (ff j) c hc (bb j)

/-! ## 3. The whole tag word -/

variable {nb : ℕ} (G : Sr2lvkdGeo nb)

/-- Fixed-cell crossings. -/
def sr2lvkdqFd (X₁ X₂ : ℕ) (j : Fin nb) (c : Fin (G.nc + 1)) : ℕ :=
  (sr2lvkdCell (G.mF j) (G.fF j) (G.nc + 1) (X₁ / 2 ^ G.offF j) c \
    sr2lvkdCell (G.mF j) (G.fF j) (G.nc + 1) (X₂ / 2 ^ G.offF j) c).card

/-- Omitted-cell crossings. -/
def sr2lvkdqOd (X₁ X₂ : ℕ) (j : Fin nb) (c : Fin (G.nc + 1)) : ℕ :=
  (sr2lvkdCell (G.mO j) (G.fO j) (G.nc + 1) (X₁ / 2 ^ (G.NF + G.offO j)) c \
    sr2lvkdCell (G.mO j) (G.fO j) (G.nc + 1) (X₂ / 2 ^ (G.NF + G.offO j)) c).card

theorem sr2lvkdq_sigC (X₁ X₂ : ℕ) (j : Fin nb) (c : Fin (G.nc + 1)) :
    G.sigC X₁ X₂ j c = sr2lvkdqFd G X₁ X₂ j c + sr2lvkdqOd G X₁ X₂ j c := rfl

/-- The fixed-section product of the cell pair sums. -/
noncomputable def sr2lvkdqPF (bb : Fin nb → ℝ) : ℝ :=
  ∏ j, ∏ i : Fin (G.nc + 1),
    sr2lvcmCS (sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) i) (sr2lvkdPart (G.fF j) (G.nc + 1) i) (bb j)

/-- The omitted-section product of the cell pair sums. -/
noncomputable def sr2lvkdqPO (bb : Fin nb → ℝ) : ℝ :=
  ∏ j, ∏ i : Fin (G.nc + 1),
    sr2lvcmCS (sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) i) (sr2lvkdPart (G.fO j) (G.nc + 1) i) (bb j)

theorem sr2lvkdq_off2 (a b : ℕ) : sr2lvkdOff ![a, b] 1 = a := by
  simp [sr2lvkdOff, sum_filter]

theorem sr2lvkdq_off2' (a b : ℕ) : sr2lvkdOff ![a, b] 0 = 0 := by
  simp [sr2lvkdOff]

/-- **The pair sum of the bound of the local factor.** -/
theorem sr2lvkdq_sum_eq (bb : Fin nb → ℝ) :
    ∑ x ∈ range (2 ^ G.Bt), ∑ y ∈ range (2 ^ G.Bt),
      ∏ j, ∏ c : Fin (G.nc + 1), (bb j ^ sr2lvkdqFd G x y j c * bb j ^ sr2lvkdqOd G x y j c) =
      sr2lvkdqPF G bb * sr2lvkdqPO G bb := by
  have hc : 0 < G.nc + 1 := Nat.succ_pos _
  set gF : ℕ → ℕ → ℝ := fun a₁ a₂ => ∏ j, ∏ i : Fin (G.nc + 1), bb j ^
    (sr2lvkdCell (G.mF j) (G.fF j) (G.nc + 1) (a₁ / 2 ^ G.offF j) i \
      sr2lvkdCell (G.mF j) (G.fF j) (G.nc + 1) (a₂ / 2 ^ G.offF j) i).card
  set gO : ℕ → ℕ → ℝ := fun a₁ a₂ => ∏ j, ∏ i : Fin (G.nc + 1), bb j ^
    (sr2lvkdCell (G.mO j) (G.fO j) (G.nc + 1) (a₁ / 2 ^ G.offO j) i \
      sr2lvkdCell (G.mO j) (G.fO j) (G.nc + 1) (a₂ / 2 ^ G.offO j) i).card
  have hF : ∀ j : Fin nb, G.offF j + (G.mF j + G.fF j) ≤ G.NF := fun j =>
    sr2lvkd_off_add_le G.wF j
  have hO : ∀ j : Fin nb, G.offO j + (G.mO j + G.fO j) ≤ G.NO := fun j =>
    sr2lvkd_off_add_le G.wO j
  have e : ∀ x y : ℕ, ∏ j, ∏ c : Fin (G.nc + 1),
      (bb j ^ sr2lvkdqFd G x y j c * bb j ^ sr2lvkdqOd G x y j c) =
      ∏ k : Fin 2, (![gF, gO] k) (x / 2 ^ sr2lvkdOff ![G.NF, G.NO] k % 2 ^ (![G.NF, G.NO] k))
        (y / 2 ^ sr2lvkdOff ![G.NF, G.NO] k % 2 ^ (![G.NF, G.NO] k)) := by
    intro x y
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sr2lvkdq_off2, sr2lvkdq_off2',
      pow_zero, Nat.div_one, gF, gO]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    unfold sr2lvkdqFd sr2lvkdqOd
    have kO : ∀ z : ℕ, sr2lvkdCell (G.mO j) (G.fO j) (G.nc + 1) (z / 2 ^ (G.NF + G.offO j)) i =
        sr2lvkdCell (G.mO j) (G.fO j) (G.nc + 1) (z / 2 ^ G.NF % 2 ^ G.NO / 2 ^ G.offO j) i := by
      intro z
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      exact sr2lvkdq_cell_low _ _ _ _ _ _ hc (hO j) i
    have kF : ∀ z : ℕ, sr2lvkdCell (G.mF j) (G.fF j) (G.nc + 1) (z / 2 ^ G.offF j) i =
        sr2lvkdCell (G.mF j) (G.fF j) (G.nc + 1) (z % 2 ^ G.NF / 2 ^ G.offF j) i := fun z =>
      sr2lvkdq_cell_low _ _ _ _ _ _ hc (hF j) i
    rw [kO x, kO y, kF x, kF y]
  simp_rw [e]
  have hBt : G.Bt = ∑ k : Fin 2, ![G.NF, G.NO] k := by simp [Sr2lvkdGeo.Bt, Fin.sum_univ_two]
  rw [hBt, sr2lvcm_digits2, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, gF, gO]
  congr 1
  · exact sr2lvkdq_blk_sum G.mF G.fF (G.nc + 1) hc bb
  · exact sr2lvkdq_blk_sum G.mO G.fO (G.nc + 1) hc bb

/-! ## 4. The dyadic factor and the pair mean -/

/-- One dyadic factor: `2^{−⌊u s⌋} ≤ 2 · (2^{−u})^{s}`. -/
theorem sr2lvkdq_dy_le (u : ℚ) (s : ℕ) :
    (((2 : ℚ) ^ (-⌊u * (s : ℚ)⌋) : ℚ) : ℝ) ≤ 2 * ((2 : ℝ) ^ (-(u : ℝ))) ^ s := by
  rw [Rat.cast_zpow, Rat.cast_ofNat, ← Real.rpow_intCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  have h1 : ((-⌊u * (s : ℚ)⌋ : ℤ) : ℝ) ≤ 1 + (-(u : ℝ) * (s : ℝ)) := by
    have h := Int.lt_floor_add_one (u * (s : ℚ))
    have h' : ((u * (s : ℚ) : ℚ) : ℝ) < ((⌊u * (s : ℚ)⌋ : ℚ) : ℝ) + 1 := by exact_mod_cast h
    push_cast at h' ⊢
    linarith
  calc (2 : ℝ) ^ (((-⌊u * (s : ℚ)⌋ : ℤ)) : ℝ) ≤ (2 : ℝ) ^ (1 + (-(u : ℝ) * (s : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = 2 * (2 : ℝ) ^ (-(u : ℝ) * (s : ℝ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]

/-- The dyadic local factor of powers `u`. -/
noncomputable def sr2lvkdqT (u : Fin nb → ℚ) (X₁ X₂ : ℕ) : ℝ :=
  ((∏ j, ∏ c : Fin (G.nc + 1), (2 : ℚ) ^ (-⌊u j * (G.sigC X₁ X₂ j c : ℚ)⌋) : ℚ) : ℝ)


/-- **The dyadic factor** is at most `2^{nb (nc+1)}` times the product of per-cell powers. -/
theorem sr2lvkdq_T_le (u : Fin nb → ℚ) (X₁ X₂ : ℕ) :
    sr2lvkdqT G u X₁ X₂ ≤ 2 ^ (nb * (G.nc + 1)) *
      ∏ j, ∏ c : Fin (G.nc + 1), (((2 : ℝ) ^ (-(u j : ℝ))) ^ sr2lvkdqFd G X₁ X₂ j c *
        ((2 : ℝ) ^ (-(u j : ℝ))) ^ sr2lvkdqOd G X₁ X₂ j c) := by
  unfold sr2lvkdqT
  simp only [Rat.cast_prod]
  calc ∏ j, ∏ c : Fin (G.nc + 1), (((2 : ℚ) ^ (-⌊u j * (G.sigC X₁ X₂ j c : ℚ)⌋) : ℚ) : ℝ)
      ≤ ∏ j, ∏ c : Fin (G.nc + 1), (2 * ((2 : ℝ) ^ (-(u j : ℝ))) ^ G.sigC X₁ X₂ j c) :=
        prod_le_prod (fun j _ => prod_nonneg fun c _ => by positivity) fun j _ =>
          prod_le_prod (fun c _ => by positivity) fun c _ => sr2lvkdq_dy_le _ _
    _ = _ := by
        have hpow : (2 : ℝ) ^ (nb * (G.nc + 1)) = ∏ _j : Fin nb, ∏ _c : Fin (G.nc + 1), (2 : ℝ) := by
          rw [prod_const, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
            ← pow_mul, mul_comm]
        rw [hpow, ← prod_mul_distrib]
        refine prod_congr rfl fun j _ => ?_
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun c _ => ?_
        rw [sr2lvkdq_sigC, pow_add]

/-- **The pair mean against per-section bounds**: if every fixed (omitted) section's cell
product is at most `4^{width} · Λ · E`, the pair mean of the dyadic factor is at most
`2^{nb (nc+1)} Π_j ΛF_j ΛO_j EF_j EO_j`. -/
theorem sr2lvkdq_pm_geo (u : Fin nb → ℚ) (ΛF ΛO EF EO : Fin nb → ℝ)
    (hΛF : ∀ j, 0 ≤ ΛF j) (hΛO : ∀ j, 0 ≤ ΛO j) (hEF : ∀ j, 0 ≤ EF j) (hEO : ∀ j, 0 ≤ EO j)
    (hF : ∀ j, ∏ i : Fin (G.nc + 1), sr2lvcmCS (sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) i)
      (sr2lvkdPart (G.fF j) (G.nc + 1) i) ((2 : ℝ) ^ (-(u j : ℝ))) ≤
        4 ^ (G.mF j + G.fF j) * ΛF j * EF j)
    (hO : ∀ j, ∏ i : Fin (G.nc + 1), sr2lvcmCS (sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) i)
      (sr2lvkdPart (G.fO j) (G.nc + 1) i) ((2 : ℝ) ^ (-(u j : ℝ))) ≤
        4 ^ (G.mO j + G.fO j) * ΛO j * EO j) :
    (∑ x ∈ range (2 ^ G.Bt), ∑ y ∈ range (2 ^ G.Bt), sr2lvkdqT G u x y) /
        (((2 ^ G.Bt : ℕ) : ℝ)) ^ 2 ≤
      2 ^ (nb * (G.nc + 1)) * ∏ j, (ΛF j * ΛO j * (EF j * EO j)) := by
  set bb : Fin nb → ℝ := fun j => (2 : ℝ) ^ (-(u j : ℝ))
  have hsum : ∑ x ∈ range (2 ^ G.Bt), ∑ y ∈ range (2 ^ G.Bt), sr2lvkdqT G u x y ≤
      2 ^ (nb * (G.nc + 1)) * (sr2lvkdqPF G bb * sr2lvkdqPO G bb) := by
    rw [← sr2lvkdq_sum_eq G bb, mul_sum]
    exact sum_le_sum fun x _ => by rw [mul_sum]; exact sum_le_sum fun y _ => sr2lvkdq_T_le G u x y
  have hPF : sr2lvkdqPF G bb ≤ ∏ j, (4 ^ (G.mF j + G.fF j) * ΛF j * EF j) :=
    prod_le_prod (fun j _ => prod_nonneg fun i _ => sr2lvcm_CS_nonneg _ _ (by simp only [bb]; positivity))
      fun j _ => hF j
  have hPO : sr2lvkdqPO G bb ≤ ∏ j, (4 ^ (G.mO j + G.fO j) * ΛO j * EO j) :=
    prod_le_prod (fun j _ => prod_nonneg fun i _ => sr2lvcm_CS_nonneg _ _ (by simp only [bb]; positivity))
      fun j _ => hO j
  have h4 : (((2 ^ G.Bt : ℕ) : ℝ)) ^ 2 =
      (∏ j, (4 : ℝ) ^ (G.mF j + G.fF j)) * ∏ j, (4 : ℝ) ^ (G.mO j + G.fO j) := by
    rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← pow_add]
    have : G.Bt = ∑ j, (G.mF j + G.fF j) + ∑ j, (G.mO j + G.fO j) := rfl
    rw [this]; push_cast; rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have hpos : (0 : ℝ) < (((2 ^ G.Bt : ℕ) : ℝ)) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  refine hsum.trans ?_
  have hPFn : 0 ≤ sr2lvkdqPF G bb :=
    prod_nonneg fun j _ => prod_nonneg fun i _ =>
      sr2lvcm_CS_nonneg _ _ (by simp only [bb]; positivity)
  calc 2 ^ (nb * (G.nc + 1)) * (sr2lvkdqPF G bb * sr2lvkdqPO G bb)
      ≤ 2 ^ (nb * (G.nc + 1)) * ((∏ j, (4 ^ (G.mF j + G.fF j) * ΛF j * EF j)) *
          ∏ j, (4 ^ (G.mO j + G.fO j) * ΛO j * EO j)) := by
        have hPOn : 0 ≤ sr2lvkdqPO G bb :=
          prod_nonneg fun j _ => prod_nonneg fun i _ =>
            sr2lvcm_CS_nonneg _ _ (by simp only [bb]; positivity)
        refine mul_le_mul_of_nonneg_left (mul_le_mul hPF hPO hPOn ?_) (by positivity)
        exact prod_nonneg fun j _ => mul_nonneg (mul_nonneg (by positivity) (hΛF j)) (hEF j)
    _ = _ := by
        rw [h4]; simp only [prod_mul_distrib]; ring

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
# Shared-rows 2.8532298: the pair mean of the dense visible family (`ModSr2LayVisKindDensePeInst`)

Prefix `sr2lvkdi`. On an instance (`xs = sr2lvkdXs N es` in the domain, `n = log₂ N`,
`G = sr2lvkdGeoOf L W N es`), for every alternative `α < L.na 0` the pair mean of the dense local
factor satisfies
`pm_α ≤ Λ · exp(−log 2 · n · Σ_j λ_j (χ(m_j, f_j, u_{jα}) + sec(R_j − m_j, o_j, u_{jα})))`
with the cell loss `Λ = 2^{nb (nc+1)} Π_j Π_cells Loss` (`sr2lvkdi_pm`), and
`Λ ≤ 2^{η n}` for `N ≥ N0(η)` (`sr2lvkdi_loss`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Real

/-! ## 1. Alternatives -/

theorem sr2lvkdi_alt_mem {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (j : Fin L.nb) {α : ℕ} (hα : α < L.na 0) : L.alt j 0 α ∈ (W j).alts := by
  have hlt := hL.na j 0 (sr2lvkdc_np hL hW) α hα
  have hp := sr2lvkdc_pop hW j
  unfold Sr2LaySpec.alt
  rw [hp] at hlt ⊢
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_mem hlt


/-! ## 2. Floors -/

theorem sr2lvkdi_floor {lam m : ℚ} (n : ℕ) (hl : 0 ≤ lam) (hm : 0 ≤ m) :
    ((⌊lam * m * (n : ℚ)⌋₊ : ℕ) : ℝ) ≤ ((lam : ℝ) * n) * (m : ℝ) ∧
      ((lam : ℝ) * n) * (m : ℝ) < ((⌊lam * m * (n : ℚ)⌋₊ : ℕ) : ℝ) + 1 := by
  have h0 : 0 ≤ lam * m * (n : ℚ) := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (lam * m * (n : ℚ))
  have e : ((lam : ℝ) * n) * (m : ℝ) = ((lam * m * (n : ℚ) : ℚ) : ℝ) := by push_cast; ring
  rw [e]
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

/-! ## 3. The pair mean on an instance -/

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}

/-- The cell loss of an instance. -/
noncomputable def sr2lvkdiLoss (G : Sr2lvkdGeo L.nb) : ℝ :=
  2 ^ (L.nb * (G.nc + 1)) * ∏ j, ((∏ i : Fin (G.nc + 1),
      sr2lvcmLoss (sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) i)) *
    ∏ i : Fin (G.nc + 1), sr2lvcmLoss (sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) i))

/-- The block score of alternative `α`: `χ(m, f, u) + sec(R − m, o, u)`. -/
noncomputable def sr2lvkdiSc (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (α : ℕ)
    (j : Fin L.nb) : ℚ :=
  srChi (W j).m (W j).f (L.alt j 0 α).u 0 +
    sr2lvcSec ((L.blk j).s.R - (W j).m) (W j).o (L.alt j 0 α).u

/-- **The pair mean of the dense local factor.** -/
theorem sr2lvkdi_pm (hL : Sr2LaySpecOK S L)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {α : ℕ} (hα : α < L.na 0) :
    sr2lvePm (sr2lvkdGeoOf L W N es).Bt id (sr2lvkdT0 L (sr2lvkdGeoOf L W N es) N) α ≤
      sr2lvkdiLoss (sr2lvkdGeoOf L W N es) *
        Real.exp (-((Nat.log2 N : ℝ) * (L.mix (sr2lvkdXs N es) (sr2lvkdiSc L W α) : ℝ) *
          log 2)) := by
  set xs := sr2lvkdXs N es
  set G := sr2lvkdGeoOf L W N es
  set n := Nat.log2 N
  have hσ := sr2LSlack_pos
  have hc : 0 < G.nc + 1 := Nat.succ_pos _
  set u : Fin L.nb → ℚ := fun j => (L.alt j 0 α).u
  set a : Fin L.nb → ℝ := fun j => ((L.lam xs j : ℚ) : ℝ) * n
  have hlam : ∀ j, 0 ≤ L.lam xs j := hL.lam_nonneg xs hdom
  have ha : ∀ j, 0 ≤ a j := fun j => by
    have := hlam j; simp only [a]; positivity
  have halt : ∀ j, 0 ≤ u j ∧ u j ≤ 1 ∧ (L.alt j 0 α).gain ≤ (W j).score (L.blk j).s (u j) ∧
      (0 < u j → 0 < sr2LChiZ (W j).m (W j).f (u j) 0 ∧
        ((W j).o ≠ 0 → 0 < sr2LChiZ ((L.blk j).s.R - (W j).m) (W j).o (u j) 0)) :=
    fun j => (hW j).alt _ (sr2lvkdi_alt_mem hL hW j hα)
  -- the fixed sections
  have hF : ∀ j, ∏ i : Fin (G.nc + 1), sr2lvcmCS (sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) i)
      (sr2lvkdPart (G.fF j) (G.nc + 1) i) ((2 : ℝ) ^ (-(u j : ℝ))) ≤
        4 ^ (G.mF j + G.fF j) *
          (∏ i : Fin (G.nc + 1), sr2lvcmLoss (sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) i)) *
          Real.exp (-(a j * (srChi (W j).m (W j).f (u j) 0 : ℝ) * log 2)) := by
    intro j
    have hm : 0 < (W j).m := lt_of_lt_of_le hσ (hW j).m_pos
    have hf : 0 < (W j).f := lt_of_lt_of_le hσ (hW j).f_pos
    obtain ⟨hM1, hM2⟩ := sr2lvkdi_floor n (hlam j) hm.le (m := (W j).m)
    obtain ⟨hF1, hF2⟩ := sr2lvkdi_floor n (hlam j) hf.le (m := (W j).f)
    exact sr2lvcm_sec_chi (G.mF j) (G.fF j) (G.nc + 1) hc (ha j) hm hf (halt j).1
      (fun h => ((halt j).2.2.2 h).1) hM1 hM2 hF1 hF2
  -- the omitted sections
  have hO : ∀ j, ∏ i : Fin (G.nc + 1), sr2lvcmCS (sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) i)
      (sr2lvkdPart (G.fO j) (G.nc + 1) i) ((2 : ℝ) ^ (-(u j : ℝ))) ≤
        4 ^ (G.mO j + G.fO j) *
          (∏ i : Fin (G.nc + 1), sr2lvcmLoss (sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) i)) *
          Real.exp (-(a j * (sr2lvcSec ((L.blk j).s.R - (W j).m) (W j).o (u j) : ℝ) *
            log 2)) := by
    intro j
    by_cases ho : (W j).o = 0
    · simp only [sr2lvcSec, ho, if_true, Rat.cast_zero, mul_zero, zero_mul, neg_zero,
        Real.exp_zero, mul_one]
      exact sr2lvcm_sec_triv _ _ _ hc (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
          have := (halt j).1; have : (0 : ℝ) ≤ (u j : ℝ) := by exact_mod_cast this
          linarith))
    · simp only [sr2lvcSec, ho, if_false]
      have hm : 0 < (L.blk j).s.R - (W j).m := lt_of_lt_of_le hσ (hW j).n_pos
      have hf : 0 < (W j).o := by
        rcases (hW j).o_pos with h | h
        · exact absurd h ho
        · exact lt_of_lt_of_le hσ h
      obtain ⟨hM1, hM2⟩ := sr2lvkdi_floor n (hlam j) hm.le (m := (L.blk j).s.R - (W j).m)
      obtain ⟨hF1, hF2⟩ := sr2lvkdi_floor n (hlam j) hf.le (m := (W j).o)
      exact sr2lvcm_sec_chi (G.mO j) (G.fO j) (G.nc + 1) hc (ha j) hm hf (halt j).1
        (fun h => ((halt j).2.2.2 h).2 ho) hM1 hM2 hF1 hF2
  have h := sr2lvkdq_pm_geo G u _ _ _ _ (fun j => prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le)
    (fun j => prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le) (fun j => (Real.exp_pos _).le)
    (fun j => (Real.exp_pos _).le) hF hO
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · rfl
  · unfold sr2lvkdiLoss
    rw [prod_mul_distrib, ← mul_assoc]
    congr 1
    simp_rw [← Real.exp_add]
    rw [← Real.exp_sum]
    congr 1
    simp only [Sr2LaySpec.mix, sr2lvkdiSc, a, u]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring

/-! ## 4. The cell loss is subpolynomial -/

theorem sr2lvkdi_part_le (a c i : ℕ) (hc : 0 < c) :
    (sr2lvkdPart a c i : ℝ) ≤ (a : ℝ) / c + 1 := by
  unfold sr2lvkdPart
  have h1 := Nat.div_add_mod ((i + 1) * a) c
  have h2 := Nat.div_add_mod (i * a) c
  have h3 := Nat.mod_lt (i * a) hc
  have hle : i * a / c ≤ (i + 1) * a / c := Nat.div_le_div_right (by nlinarith)
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  rw [Nat.cast_sub hle, ← sub_nonneg]
  have e1 : ((c * ((i + 1) * a / c) + (i + 1) * a % c : ℕ) : ℝ) = (((i + 1) * a : ℕ) : ℝ) := by
    rw [h1]
  have e2 : ((c * (i * a / c) + i * a % c : ℕ) : ℝ) = ((i * a : ℕ) : ℝ) := by rw [h2]
  push_cast at e1 e2
  have h3' : ((i * a % c : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast h3
  have h4 : (0 : ℝ) ≤ (((i + 1) * a % c : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : (c : ℝ) * (((i + 1) * a / c : ℕ) - ((i * a / c : ℕ) : ℝ)) ≤ a + c := by nlinarith
  have : (((i + 1) * a / c : ℕ) - ((i * a / c : ℕ) : ℝ)) ≤ (a + c) / c := by
    rw [le_div_iff₀ hcR]; linarith
  rw [add_div, div_self hcR.ne'] at this
  linarith

/-- The section width bound behind the loss. -/
theorem sr2lvkdi_cw_le {M F c n Lg : ℕ} (hc : c = n / (Lg + 1) + 1) {K : ℝ}
    (hMF : ((M + F : ℕ) : ℝ) ≤ K * n) (hK : 0 ≤ K) (i : Fin c) :
    (sr2lvkdCw M F c i : ℝ) ≤ K * (Lg + 1) + 2 := by
  have hc0 : 0 < c := by rw [hc]; exact Nat.succ_pos _
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
  have h1 := sr2lvkdi_part_le M c i hc0
  have h2 := sr2lvkdi_part_le F c i hc0
  have hn : (n : ℝ) ≤ ((Lg : ℝ) + 1) * c := by
    have : n < (Lg + 1) * c := by
      rw [hc]; have := Nat.lt_div_mul_add (a := n) (Nat.succ_pos Lg); nlinarith
    exact_mod_cast this.le
  have hdiv : ((M : ℝ) + F) / c ≤ K * (Lg + 1) := by
    rw [div_le_iff₀ hcR]
    push_cast at hMF
    nlinarith
  unfold sr2lvkdCw
  push_cast
  have : (M : ℝ) / c + F / c = ((M : ℝ) + F) / c := by ring
  linarith

/-- A product of losses of cells of bounded width. -/
theorem sr2lvkdi_prod_loss_le {c : ℕ} (w : Fin c → ℕ) {B : ℝ} (hB : ∀ i, (w i : ℝ) ≤ B) :
    ∏ i, sr2lvcmLoss (w i) ≤ (30 * (B + 2) ^ 5) ^ c := by
  calc ∏ i, sr2lvcmLoss (w i) ≤ ∏ _i : Fin c, 30 * (B + 2) ^ 5 :=
        prod_le_prod (fun i _ => (sr2lvcm_loss_pos _).le) fun i _ => by
          unfold sr2lvcmLoss
          have := hB i
          gcongr
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

/-- The section rates `m + f` and `R − m + o` are below `K = ⌈Σ_j (R_j + f_j + o_j)⌉`. -/
noncomputable def sr2lvkdiK (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  ⌈∑ j, ((L.blk j).s.R + (W j).f + (W j).o)⌉₊

/-- **The cell loss is `2^{o(n)}`.** -/
theorem sr2lvkdi_loss (hL : Sr2LaySpecOK S L)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n0 : ℕ, ∀ (N : ℕ) (es : List ℕ), S.dom (sr2lvkdXs N es) → n0 ≤ Nat.log2 N →
      sr2lvkdiLoss (sr2lvkdGeoOf L W N es) ≤ Real.exp (ε * Nat.log2 N) := by
  have hσ := sr2LSlack_pos
  set K : ℕ := sr2lvkdiK L W
  have hnb : 0 < L.nb := hL.nb_pos
  set κ : ℝ := 1800 * ((K : ℝ) + 4) ^ 10
  obtain ⟨n0, hn0⟩ := sr2lvcm_loss_eventually κ 10 (ε / L.nb) (by norm_num) (by positivity)
  refine ⟨n0, fun N es hdom hN => ?_⟩
  set xs := sr2lvkdXs N es
  set G := sr2lvkdGeoOf L W N es
  set n := Nat.log2 N
  set Lg := Nat.log2 n
  set c := G.nc + 1
  have hc : c = n / (Lg + 1) + 1 := rfl
  have hlam : ∀ j, 0 ≤ L.lam xs j := hL.lam_nonneg xs hdom
  have hlam1 : ∀ j, L.lam xs j ≤ 1 := fun j => by
    rw [← hL.lam_sum xs hdom]
    exact single_le_sum (f := fun j => L.lam xs j) (fun j _ => hlam j) (mem_univ j)
  -- the block rates are below K
  have hterm : ∀ j, 0 ≤ (L.blk j).s.R + (W j).f + (W j).o := fun j => by
    have := (hW j).m_pos; have := (hW j).f_pos; have := (hW j).n_pos
    have : 0 ≤ (W j).o := by rcases (hW j).o_pos with h | h <;> linarith
    linarith
  have hKj : ∀ j, (((L.blk j).s.R + (W j).f + (W j).o : ℚ) : ℝ) ≤ K := fun j => by
    have h1 : (L.blk j).s.R + (W j).f + (W j).o ≤ ∑ j, ((L.blk j).s.R + (W j).f + (W j).o) :=
      single_le_sum (f := fun j => (L.blk j).s.R + (W j).f + (W j).o) (fun j _ => hterm j)
        (mem_univ j)
    have h2 := Nat.le_ceil (∑ j, ((L.blk j).s.R + (W j).f + (W j).o))
    have : (L.blk j).s.R + (W j).f + (W j).o ≤ (K : ℚ) := h1.trans h2
    exact_mod_cast this
  have hfl : ∀ (q : ℚ), 0 ≤ q → ((⌊q⌋₊ : ℕ) : ℝ) ≤ (q : ℝ) := fun q hq => by
    exact_mod_cast Nat.floor_le hq
  have hFw : ∀ j, ((G.mF j + G.fF j : ℕ) : ℝ) ≤ (K : ℝ) * n := fun j => by
    have hm := (hW j).m_pos; have hf := (hW j).f_pos; have hR := (hW j).n_pos
    have ho : 0 ≤ (W j).o := by rcases (hW j).o_pos with h | h <;> linarith
    have hm0 : 0 ≤ (W j).m := by linarith
    have hf0 : 0 ≤ (W j).f := by linarith
    have h1 := hfl (L.lam xs j * (W j).m * (n : ℚ)) (by have := hlam j; positivity)
    have h2 := hfl (L.lam xs j * (W j).f * (n : ℚ)) (by have := hlam j; positivity)
    have hl1 : ((L.lam xs j : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hlam1 j
    have hl0 : (0 : ℝ) ≤ ((L.lam xs j : ℚ) : ℝ) := by exact_mod_cast hlam j
    have hmf : (((W j).m + (W j).f : ℚ) : ℝ) ≤ (((L.blk j).s.R + (W j).f + (W j).o : ℚ) : ℝ) := by
      exact_mod_cast (by linarith : (W j).m + (W j).f ≤ (L.blk j).s.R + (W j).f + (W j).o)
    have hmf0 : (0 : ℝ) ≤ (((W j).m + (W j).f : ℚ) : ℝ) := by
      exact_mod_cast (by linarith : (0 : ℚ) ≤ (W j).m + (W j).f)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    push_cast at h1 h2 hmf hmf0 ⊢
    have e1 : ((G.mF j : ℕ) : ℝ) = ((⌊L.lam xs j * (W j).m * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
    have e2 : ((G.fF j : ℕ) : ℝ) = ((⌊L.lam xs j * (W j).f * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
    rw [e1, e2]
    have := hKj j; push_cast at this
    have k1 : ((L.lam xs j : ℚ) : ℝ) * (((W j).m : ℝ) + (W j).f) * n ≤
        1 * (((W j).m : ℝ) + (W j).f) * n := by gcongr
    nlinarith
  have hOw : ∀ j, ((G.mO j + G.fO j : ℕ) : ℝ) ≤ (K : ℝ) * n := fun j => by
    have hm := (hW j).m_pos; have hf := (hW j).f_pos; have hR := (hW j).n_pos
    have ho : 0 ≤ (W j).o := by rcases (hW j).o_pos with h | h <;> linarith
    have h1 := hfl (L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ))
      (by have := hlam j; have : 0 ≤ (L.blk j).s.R - (W j).m := by linarith
          positivity)
    have h2 := hfl (L.lam xs j * (W j).o * (n : ℚ)) (by have := hlam j; positivity)
    have hl1 : ((L.lam xs j : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hlam1 j
    have hmf : (((L.blk j).s.R - (W j).m + (W j).o : ℚ) : ℝ) ≤
        (((L.blk j).s.R + (W j).f + (W j).o : ℚ) : ℝ) := by
      exact_mod_cast (by linarith : (L.blk j).s.R - (W j).m + (W j).o ≤
        (L.blk j).s.R + (W j).f + (W j).o)
    have hmf0 : (0 : ℝ) ≤ (((L.blk j).s.R - (W j).m + (W j).o : ℚ) : ℝ) := by
      exact_mod_cast (by linarith : (0 : ℚ) ≤ (L.blk j).s.R - (W j).m + (W j).o)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    push_cast at h1 h2 hmf hmf0 ⊢
    have e1 : ((G.mO j : ℕ) : ℝ) =
        ((⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
    have e2 : ((G.fO j : ℕ) : ℝ) = ((⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
    rw [e1, e2]
    have := hKj j; push_cast at this
    have k1 : ((L.lam xs j : ℚ) : ℝ) * (((L.blk j).s.R : ℝ) - (W j).m + (W j).o) * n ≤
        1 * (((L.blk j).s.R : ℝ) - (W j).m + (W j).o) * n := by gcongr
    nlinarith
  -- per-block loss
  set B : ℝ := (K : ℝ) * (Lg + 1) + 2
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hblk : ∀ j, (∏ i : Fin c, sr2lvcmLoss (sr2lvkdCw (G.mF j) (G.fF j) c i)) *
      ∏ i : Fin c, sr2lvcmLoss (sr2lvkdCw (G.mO j) (G.fO j) c i) ≤
        ((30 * (B + 2) ^ 5) ^ 2) ^ c := fun j => by
    rw [← pow_mul, mul_comm 2 c, pow_mul, sq]
    exact mul_le_mul (sr2lvkdi_prod_loss_le _ fun i => sr2lvkdi_cw_le hc (hFw j) hK0 i)
      (sr2lvkdi_prod_loss_le _ fun i => sr2lvkdi_cw_le hc (hOw j) hK0 i)
      (prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le) (by positivity)
  have hB2 : B + 2 ≤ ((K : ℝ) + 4) * ((Lg : ℝ) + 2) := by
    simp only [B]; have : (0 : ℝ) ≤ Lg := Nat.cast_nonneg _; nlinarith
  have htot : sr2lvkdiLoss G ≤ (κ * ((Lg : ℝ) + 2) ^ 10) ^ (L.nb * c) := by
    unfold sr2lvkdiLoss
    calc (2 : ℝ) ^ (L.nb * c) * ∏ j, ((∏ i : Fin c, sr2lvcmLoss (sr2lvkdCw (G.mF j) (G.fF j) c i)) *
          ∏ i : Fin c, sr2lvcmLoss (sr2lvkdCw (G.mO j) (G.fO j) c i))
        ≤ (2 : ℝ) ^ (L.nb * c) * ∏ _j : Fin L.nb, ((30 * (B + 2) ^ 5) ^ 2) ^ c :=
          mul_le_mul_of_nonneg_left (prod_le_prod (fun j _ => mul_nonneg
            (prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le)
            (prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le)) fun j _ => hblk j) (by positivity)
      _ = (2 * (30 * (B + 2) ^ 5) ^ 2) ^ (L.nb * c) := by
          generalize (30 * (B + 2) ^ 5) ^ 2 = X
          rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_pow, mul_comm c L.nb]
      _ ≤ (κ * ((Lg : ℝ) + 2) ^ 10) ^ (L.nb * c) := by
          have hB0 : 0 ≤ B + 2 := by simp only [B]; positivity
          refine pow_le_pow_left₀ (by positivity) ?_ _
          calc 2 * (30 * (B + 2) ^ 5) ^ 2 = 1800 * (B + 2) ^ 10 := by
                generalize B + 2 = Y; ring
            _ ≤ 1800 * (((K : ℝ) + 4) * ((Lg : ℝ) + 2)) ^ 10 := by gcongr
            _ = κ * ((Lg : ℝ) + 2) ^ 10 := by rw [mul_pow, ← mul_assoc]
  refine htot.trans ?_
  have hκ0 : 0 < κ := by simp only [κ]; positivity
  have hκ : 0 < κ * ((Lg : ℝ) + 2) ^ 10 := by positivity
  rw [← Real.exp_log hκ, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h := hn0 n hN
  change ((n / (Lg + 1) + 1 : ℕ) : ℝ) * (Real.log κ + 10 * Real.log ((Lg : ℝ) + 2)) ≤
    ε / L.nb * n at h
  have hlog : Real.log (κ * ((Lg : ℝ) + 2) ^ 10) =
      Real.log κ + 10 * Real.log ((Lg : ℝ) + 2) := by
    rw [Real.log_mul hκ0.ne' (by positivity), Real.log_pow]; push_cast; ring
  have hnbR : (0 : ℝ) < L.nb := by exact_mod_cast hnb
  rw [hlog, hc, Nat.cast_mul]
  have h' := mul_le_mul_of_nonneg_left h hnbR.le
  rw [show (L.nb : ℝ) * (ε / L.nb * n) = ε * n by field_simp] at h'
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
# Shared-rows 2.8532298: the projected visible moment against the test (`ModSr2LayVisKindProjRestPeMom`)

Prefix `sr2lvkpz`. Step 1 of the projected `pe_final`: the moment of population `0` and
alternative `α` of the tuples of a projected frame is at most `N^A` times the estimator's test
`Σ_{l₁ ≠ l₂} wt(l₁) T_α(l₁, l₂, X_{l₁}, X_{l₂})` (`sr2lvkpz_moment`), as the dense
`sr2lvkdz_moment`, with
* the full bit geometry `sr2lvkpPar` (its crossing count is the crossing sum, `sr2lvkprc_sigma`);
* the sparse frame's edges equal to those of the dense frame of `sr2lvkpPar` (`sr2lvkpp_same`);
* `N^{−Σ u σ/n} ≤ 2^{−Σ u σ} ≤ sr2lvkpTq` cell by cell (`2^{−u x} ≤ sr2lvkpCF u x`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. The dyadic cell factors dominate -/

/-- `2^{−u x} ≤ 2^{−⌊u x⌋}` for `u ≥ 0`. -/
theorem sr2lvkpz_CF_ge {u : ℚ} (hu : 0 ≤ u) (x : ℕ) :
    (2 : ℝ) ^ (-((u : ℝ) * (x : ℝ))) ≤ ((sr2lvkpCF u x : ℚ) : ℝ) := by
  unfold sr2lvkpCF
  have h0 : 0 ≤ u * (x : ℚ) := mul_nonneg hu (Nat.cast_nonneg _)
  have hfl : ((⌊u * (x : ℚ)⌋₊ : ℕ) : ℝ) ≤ (u : ℝ) * (x : ℝ) := by
    have := Nat.floor_le h0
    exact_mod_cast this
  have hc : (((1 / 2 : ℚ) ^ ⌊u * (x : ℚ)⌋₊ : ℚ) : ℝ) = (2 : ℝ) ^ (-((⌊u * (x : ℚ)⌋₊ : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    push_cast
    rw [one_div, inv_pow]
  rw [hc]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem sr2lvkpz_CF_nonneg (u : ℚ) (x : ℕ) : (0 : ℝ) ≤ ((sr2lvkpCF u x : ℚ) : ℝ) := by
  unfold sr2lvkpCF; positivity


/-- A product of cell factors dominates `2^{−u Σ x}`. -/
theorem sr2lvkpz_prod_ge {ι : Type*} (s : Finset ι) (f : ι → ℕ) {u : ℚ} (hu : 0 ≤ u) :
    (2 : ℝ) ^ (-((u : ℝ) * ((∑ i ∈ s, f i : ℕ) : ℝ))) ≤ ∏ i ∈ s, ((sr2lvkpCF u (f i) : ℚ) : ℝ) := by
  have e : -((u : ℝ) * ((∑ i ∈ s, f i : ℕ) : ℝ)) = ∑ i ∈ s, -((u : ℝ) * (f i : ℝ)) := by
    push_cast; rw [mul_sum, ← sum_neg_distrib]
  rw [e, Real.rpow_sum_of_pos (by norm_num)]
  exact prod_le_prod (fun i _ => by positivity) fun i _ => sr2lvkpz_CF_ge hu _

section Tq

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lvkpz_CFq_mem (u : ℚ) (x : ℕ) : 0 ≤ sr2lvkpCF u x ∧ sr2lvkpCF u x ≤ 1 := by
  unfold sr2lvkpCF
  exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem sr2lvkpz_prodq_mem {ι : Type*} (s : Finset ι) (u : ℚ) (f : ι → ℕ) :
    0 ≤ ∏ i ∈ s, sr2lvkpCF u (f i) ∧ ∏ i ∈ s, sr2lvkpCF u (f i) ≤ 1 :=
  ⟨prod_nonneg fun i _ => (sr2lvkpz_CFq_mem u _).1,
    prod_le_one (fun i _ => (sr2lvkpz_CFq_mem u _).1) fun i _ => (sr2lvkpz_CFq_mem u _).2⟩

theorem sr2lvkpz_TqJq_mem (u : ℚ) (l₁ l₂ X₁ X₂ : ℕ) (j : Fin L.nb) :
    0 ≤ sr2lvkpTqJ L W η N es u l₁ l₂ X₁ X₂ j ∧ sr2lvkpTqJ L W η N es u l₁ l₂ X₁ X₂ j ≤ 1 := by
  obtain ⟨a0, a1⟩ := sr2lvkpz_prodq_mem univ u
    (fun i => sr2lvkpSecFC (sr2lvkpGd L W N es) X₁ X₂ j i)
  obtain ⟨b0, b1⟩ := sr2lvkpz_prodq_mem univ u
    (fun i => sr2lvkpSecOC (sr2lvkpGd L W N es) X₁ X₂ j i)
  have hC : ∀ b : Bool, 0 ≤ (if b = true then
      ∏ s ∈ range (sr2lvkpT L W η N es), ∏ c ∈ range (sr2lvkpKk L W η N es j.val),
        sr2lvkpCF u (sr2lvkpCellC L W η N es l₁ X₁ l₂ X₂ s j.val c) else 1) ∧
      (if b = true then
      ∏ s ∈ range (sr2lvkpT L W η N es), ∏ c ∈ range (sr2lvkpKk L W η N es j.val),
        sr2lvkpCF u (sr2lvkpCellC L W η N es l₁ X₁ l₂ X₂ s j.val c) else 1) ≤ 1 := by
    intro b
    split_ifs
    · exact ⟨prod_nonneg fun s _ => (sr2lvkpz_prodq_mem _ u _).1,
        prod_le_one (fun s _ => (sr2lvkpz_prodq_mem _ u _).1)
          fun s _ => (sr2lvkpz_prodq_mem _ u _).2⟩
    · exact ⟨zero_le_one, le_rfl⟩
  obtain ⟨c0, c1⟩ := hC (sr2lvkpIsP L W j.val)
  unfold sr2lvkpTqJ
  exact ⟨mul_nonneg (mul_nonneg a0 b0) c0, mul_le_one₀ (mul_le_one₀ a1 b0 b1) c0 c1⟩

theorem sr2lvkpz_TqJ_nonneg (u : ℚ) (l₁ l₂ X₁ X₂ : ℕ) (j : Fin L.nb) :
    (0 : ℝ) ≤ ((sr2lvkpTqJ L W η N es u l₁ l₂ X₁ X₂ j : ℚ) : ℝ) := by
  exact_mod_cast (sr2lvkpz_TqJq_mem L W η N es u l₁ l₂ X₁ X₂ j).1

theorem sr2lvkpz_Tq_nonneg (α l₁ l₂ X₁ X₂ : ℕ) :
    (0 : ℝ) ≤ ((sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℚ) : ℝ) := by
  unfold sr2lvkpTq
  rw [Rat.cast_prod]
  exact prod_nonneg fun j _ => sr2lvkpz_TqJ_nonneg L W η N es _ _ _ _ _ j


/-- **One block's local factor dominates** `2^{−u σ_j}`. -/
theorem sr2lvkpz_TqJ_ge {u : ℚ} (hu : 0 ≤ u) (l₁ X₁ l₂ X₂ : ℕ) (j : Fin L.nb) :
    (2 : ℝ) ^ (-((u : ℝ) * (sr2lvkpSigJ L W η N es l₁ X₁ l₂ X₂ j : ℝ))) ≤
      ((sr2lvkpTqJ L W η N es u l₁ l₂ X₁ X₂ j : ℚ) : ℝ) := by
  set Gd := sr2lvkpGd L W N es
  have hGd : Gd.sigJ X₁ X₂ j = ∑ i, sr2lvkpSecFC Gd X₁ X₂ j i + ∑ i, sr2lvkpSecOC Gd X₁ X₂ j i := by
    rw [← Gd.sigC_sum X₁ X₂ j, ← sum_add_distrib]; rfl
  unfold sr2lvkpSigJ sr2lvkpTqJ
  rw [hGd]
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_prod, Rat.cast_prod]
  have hF := sr2lvkpz_prod_ge univ (fun i => sr2lvkpSecFC Gd X₁ X₂ j i) hu
  have hO := sr2lvkpz_prod_ge univ (fun i => sr2lvkpSecOC Gd X₁ X₂ j i) hu
  have hsplit : ∀ a b c : ℕ, (2 : ℝ) ^ (-((u : ℝ) * ((a + b + c : ℕ) : ℝ))) =
      (2 : ℝ) ^ (-((u : ℝ) * (a : ℝ))) * (2 : ℝ) ^ (-((u : ℝ) * (b : ℝ))) *
        (2 : ℝ) ^ (-((u : ℝ) * (c : ℝ))) := fun a b c => by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hF0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((u : ℝ) * ((∑ i, sr2lvkpSecFC Gd X₁ X₂ j i : ℕ) : ℝ))) := by
    positivity
  have hO0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((u : ℝ) * ((∑ i, sr2lvkpSecOC Gd X₁ X₂ j i : ℕ) : ℝ))) := by
    positivity
  have hFO := mul_le_mul hF hO hO0 (prod_nonneg fun i _ => sr2lvkpz_CF_nonneg _ _)
  split_ifs with hP
  · rw [hsplit]
    have hC := sr2lvkpz_prod_ge (range (sr2lvkpT L W η N es) ×ˢ
      range (sr2lvkpKk L W η N es j.val))
      (fun p => sr2lvkpCellC L W η N es l₁ X₁ l₂ X₂ p.1 j.val p.2) hu
    rw [sum_product, prod_product] at hC
    rw [Rat.cast_prod]
    simp_rw [Rat.cast_prod]
    exact mul_le_mul hFO hC (by positivity)
      (mul_nonneg (prod_nonneg fun i _ => sr2lvkpz_CF_nonneg _ _)
        (prod_nonneg fun i _ => sr2lvkpz_CF_nonneg _ _))
  · have e : ((∑ i, sr2lvkpSecFC Gd X₁ X₂ j i + ∑ i, sr2lvkpSecOC Gd X₁ X₂ j i + 0 : ℕ) : ℝ) =
        ((∑ i, sr2lvkpSecFC Gd X₁ X₂ j i : ℕ) : ℝ) + ((∑ i, sr2lvkpSecOC Gd X₁ X₂ j i : ℕ) : ℝ) := by
      push_cast; ring
    rw [e, Rat.cast_one, mul_one, mul_add, neg_add, Real.rpow_add (by norm_num)]
    exact hFO

/-- **The local factor dominates the moment weight**: `N^{−Σ_j u_j σ_j / n} ≤ T`. -/
theorem sr2lvkpz_T_ge (hN : 2 ≤ N) (α l₁ X₁ l₂ X₂ : ℕ)
    (hu : ∀ j, 0 ≤ (L.alt j 0 α).u) :
    (N : ℝ) ^ (-((L.usig N 0 α (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) : ℚ) : ℝ)) ≤
      ((sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℚ) : ℝ) := by
  have h1 : 1 ≤ Nat.log2 N := (Nat.le_log2 (by omega)).2 (by simpa using hN)
  have hn : (0 : ℝ) < Nat.log2 N := by exact_mod_cast h1
  set x : ℝ := ∑ j, ((L.alt j 0 α).u : ℝ) * (sr2lvkpSigJ L W η N es l₁ X₁ l₂ X₂ j : ℝ)
  have hx0 : 0 ≤ x := sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast hu j) (Nat.cast_nonneg _)
  have hus : ((L.usig N 0 α (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) : ℚ) : ℝ) = x / Nat.log2 N := by
    unfold Sr2LaySpec.usig
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    have : (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂).getD j 0 = sr2lvkpSigJ L W η N es l₁ X₁ l₂ X₂ j := by
      unfold sr2lvkpSig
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
  have e : -x = ∑ j, -(((L.alt j 0 α).u : ℝ) * (sr2lvkpSigJ L W η N es l₁ X₁ l₂ X₂ j : ℝ)) := by
    simp only [x, sum_neg_distrib]
  rw [e, Real.rpow_sum_of_pos (by norm_num)]
  unfold sr2lvkpTq
  rw [Rat.cast_prod]
  exact prod_le_prod (fun j _ => by positivity) fun j _ =>
    sr2lvkpz_TqJ_ge L W η N es (hu j) l₁ X₁ l₂ X₂ j

/-! The target widths and the tag width of `sr2lvkpPar` in closed form. Each is a `rfl` against a
word-free right side, so the kernel never compares two tag-word functions (`g.MF = (sr2lvkpPar …
fun _ => 0).MF := rfl` made the kernel unfold both words: 118 s and +9 GB). -/

theorem sr2lvkpz_par_MF (word : ℕ → ℕ) :
    (sr2lvkpPar L W η N es word).MF = (sr2lvkpGd L W N es).NF - (sr2lvkpGd L W N es).FF := rfl

theorem sr2lvkpz_par_MO (word : ℕ → ℕ) :
    (sr2lvkpPar L W η N es word).MO =
      ((sr2lvkpGd L W N es).NO + sr2lvkpT L W η N es *
          sr2lvkpRepW L W η N es (fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1)) -
        ((sr2lvkpGd L W N es).FO + sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpFc L W)) :=
  rfl

theorem sr2lvkpz_par_nK (word : ℕ → ℕ) :
    (sr2lvkpPar L W η N es word).nK = (sr2lvkpGd L W N es).nK := rfl

end Tq

/-! ## 2. The moment against the test -/

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}

/-- **Step 1: the moment against the test.** At population `0` and alternative `α`,
`moment ≤ N^A · test_α(φ)`. -/
theorem sr2lvkpz_moment (hL : Sr2LaySpecOK S L)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {N : ℕ} (hN : 2 ≤ N)
    (es : List ℕ) (η : ℚ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (ξ : ℕ → ZMod (2 ^ w)) {α : ℕ} (hα : α < L.na 0) :
    sr2lcMoment S L N es ((sr2lvkpFamAt S L W η N es inst π rd).tups φ ξ) 0 α ≤
      (N : ℝ) ^ (((S.st (sr2lvkdXs N es)).A : ℚ) : ℝ) *
        sr2lvkpeTest (nT := 2 ^ (sr2lvkpGd L W N es).nK) (Bt := sr2lvkpBt L W η N es)
          (fun l₁ l₂ => (sr2lvkpWq S L W η N es inst π l₁ l₂ : ℝ))
          (fun α l₁ l₂ X₁ X₂ => (sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℝ)) α φ := by
  set wt : ℕ → ℕ → ℝ := fun l₁ l₂ => (sr2lvkpWq S L W η N es inst π l₁ l₂ : ℝ)
  set T : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun α l₁ l₂ X₁ X₂ => (sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℝ)
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hT0 : ∀ α l₁ l₂ X₁ X₂, 0 ≤ T α l₁ l₂ X₁ X₂ := fun α l₁ l₂ X₁ X₂ =>
    sr2lvkpz_Tq_nonneg L W η N es α l₁ l₂ X₁ X₂
  have hwt0 : ∀ l₁ l₂, 0 ≤ wt l₁ l₂ := fun _ _ => Nat.cast_nonneg _
  have htest0 := sr2lvkpe_test_nonneg (nT := 2 ^ (sr2lvkpGd L W N es).nK)
    (Bt := sr2lvkpBt L W η N es) hwt0 hT0 α φ
  by_cases h : 0 < numR ∧ 0 < numJ
  swap
  · have : (sr2lvkpFamAt S L W η N es inst π rd).tups φ ξ = [] := dif_neg h
    rw [this]
    simp only [sr2lcMoment, List.filter_nil, List.map_nil, List.sum_nil]
    exact mul_nonneg (Real.rpow_nonneg hNR.le _) htest0
  set word := sr2lvkpWord L W η N es φ
  set g := sr2lvkpPar L W η N es word
  have hOK : g.OK := sr2lvkpi_par_ok L W η N es _
  set sigOf : ℕ → ℕ → List ℕ := fun l₁ l₂ => sr2lvkpSig L W η N es l₁ (word l₁) l₂ (word l₂)
  set lab := sr2lvlLab g sigOf π ⟨0, h.1⟩ ⟨0, h.2⟩
  set F := sr2lvkpFrameOf L W η N es (numR := numR) π φ
  have hsame := sr2lvkpp_same L W η N es hW (numR := numR) π φ
  have htups : (sr2lvkpFamAt S L W η N es inst π rd).tups φ ξ = sr2lvtTups inst π F rd ξ lab :=
    dif_pos h
  obtain ⟨hl0, hr0⟩ := sr2lvl_lab_ok inst π g hOK (sr2lvkpEnt L W η N es) (sr2lvkpT L W η N es)
    sigOf ⟨0, h.1⟩ ⟨0, h.2⟩ hdec
  obtain ⟨hl, hr⟩ := sr2lvkpm_lab_xfer inst π hsame lab hl0 hr0
  have hedges : sr2lcEdges inst π F =
      sr2lcEdges inst π (sr2lvgFrame g (sr2lvkpEnt L W η N es) (sr2lvkpT L W η N es)
        (numR := numR) π) := (sr2lvkpx_edges inst π hsame).symm
  rw [htups]
  -- notation
  set xs := sr2lvkdXs N es
  set s := S.st xs
  set k := L.k xs
  set P1 : ℝ := (sr2lvkdPw N (s.R + s.B - k) : ℝ)
  set P2 : ℝ := (sr2lvkdPw N (s.B - k) : ℝ)
  set t : ℕ → ℕ → ℝ := fun l₁ l₂ => T α l₁ l₂ (word l₁) (word l₂)
  set f : ℕ → ℕ → ℝ := fun l₁ l₂ =>
    (P1 * ((2 : ℝ) ^ g.sigma l₁ l₂)⁻¹ + (g.nRowP numR l₁ l₂ : ℝ) * P2) * t l₁ l₂
  have hu : ∀ j, 0 ≤ (L.alt j 0 α).u := fun j =>
    ((hW j).alt _ (sr2lvkdi_alt_mem hL hW j hα)).1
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
    have hsig : (sr2lvtTup inst π F rd ξ lab τ).sig = sigOf l₁ l₂ := rfl
    have hpop : (sr2lvtTup inst π F rd ξ lab τ).pop = 0 := rfl
    have hcR : (sr2lvtTup inst π F rd ξ lab τ).cR = g.nRowP numR l₁ l₂ := rfl
    have hsum : (sigOf l₁ l₂).sum = g.sigma l₁ l₂ :=
      (sr2lvkprc_sigma L W η N es word l₁ l₂).symm
    obtain ⟨hR, hA, hB, -, -⟩ := sr2lvkdc_child (S := S) hW N es (sigOf l₁ l₂)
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
      (Real.rpow_nonneg hNR.le _) (sr2lvkpz_T_ge L W η N es hN α l₁ (word l₁) l₂ (word l₂) hu)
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
        (P1 + ((2 ^ (g.MF + g.MO) * (numR / 2 ^ (g.MF + g.MO) + 1) : ℕ) : ℝ) * P2) * t l₁ l₂ :=
    (sr2lvkdz_trips_sum g f).trans (sum_congr rfl fun l₁ _ => sum_congr rfl fun l₂ _ => by
      split_ifs
      · rfl
      · have hr := sr2lvkdz_rows g hOK numR l₁ l₂
        have hr' : (2 : ℝ) ^ g.sigma l₁ l₂ * (g.nRowP numR l₁ l₂ : ℝ) =
            ((2 ^ (g.MF + g.MO) * (numR / 2 ^ (g.MF + g.MO) + 1) : ℕ) : ℝ) := by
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
          ∑ x ∈ (sr2lcEdges inst π (sr2lvgFrame g (sr2lvkpEnt L W η N es) (sr2lvkpT L W η N es)
              (numR := numR) π)).filter (fun x => lab.etup x = τ),
            ((inst.L x.1 x.2.1).card : ℝ) * t (g.tag (π x.2.1).val) (g.tag x.2.2.2.val) := by
      intro τ
      rw [sr2lvkdt_lMass inst π F rd ξ lab hl hr τ, hedges]
      push_cast
      rw [sum_mul]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hxE, hxτ⟩ := mem_filter.1 hx
      have htr := sr2lvkdz_trip_etup g sigOf π ⟨0, h.1⟩ ⟨0, h.2⟩ x (hl0 x hxE).1
      change sr2lvlTrip g (lab.etup x) = _ at htr
      rw [hxτ] at htr
      rw [htr]
    simp_rw [e1]
    rw [sum_fiberwise_of_maps_to (fun x hx => mem_range.2 (hl0 x hx).1)]
    exact sr2lvkdz_donor_sum inst π g hOK _ _ t fun _ _ => hT0 _ _ _ _ _
  refine (add_le_add (le_of_eq hrows) hmass).trans (le_of_eq ?_)
  rw [← sum_add_distrib]
  unfold sr2lvkpeTest
  refine sum_congr rfl fun l₁ _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l₂ _ => ?_
  split_ifs
  · simp
  · have eF : g.MF = (sr2lvkpPar L W η N es fun _ => 0).MF :=
      (sr2lvkpz_par_MF L W η N es word).trans (sr2lvkpz_par_MF L W η N es _).symm
    have eO : g.MO = (sr2lvkpPar L W η N es fun _ => 0).MO :=
      (sr2lvkpz_par_MO L W η N es word).trans (sr2lvkpz_par_MO L W η N es _).symm
    have eK : g.nK = (sr2lvkpPar L W η N es fun _ => 0).nK :=
      (sr2lvkpz_par_nK L W η N es word).trans (sr2lvkpz_par_nK L W η N es _).symm
    simp only [wt, sr2lvkpWq, t, P1, P2, s, k, xs, word, sr2lvkpWord]
    rw [eF, eO, eK]
    push_cast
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
# Shared-rows 2.8532298: one projected cell's mean (`ModSr2LayVisKindProjRestPeCell`)

Prefix `sr2lvkpzc`. For a nonnegative power `u` of group `g` and any fixed chunk `ch₁` (the row
of the source tag), the sum of the dyadic cell factors over the target chunk `ch₂` and both
strings `s₁, s₂` is at most `2^{ac} · 2 · (2 κ sec + log₂(2 |us| κ) + 2)`, with `κ = 2^{yc + ac}`
keys and `sec = sr2lvkpteSec(LA − ac, fc, u)` (`sr2lvkpzc_cell`): the good-row property of the
constant table `sr2lvkpTabF` and `CF(u, x) ≤ 2 · 2^{−u x}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `CF(u, x) ≤ 2 · 2^{−u x}` for `u ≥ 0`. -/
theorem sr2lvkpzc_CF_le {u : ℚ} (hu : 0 ≤ u) (x : ℕ) :
    ((sr2lvkpCF u x : ℚ) : ℝ) ≤ 2 * (2 : ℝ) ^ (-(u : ℝ) * (x : ℝ)) := by
  unfold sr2lvkpCF
  have h0 : 0 ≤ u * (x : ℚ) := mul_nonneg hu (Nat.cast_nonneg _)
  have hfl : (u : ℝ) * (x : ℝ) < ((⌊u * (x : ℚ)⌋₊ : ℕ) : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (u * (x : ℚ))
    exact_mod_cast this
  have hc : (((1 / 2 : ℚ) ^ ⌊u * (x : ℚ)⌋₊ : ℚ) : ℝ) = (2 : ℝ) ^ (-((⌊u * (x : ℚ)⌋₊ : ℕ) : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    push_cast
    rw [one_div, inv_pow]
  rw [hc]
  have e : (2 : ℝ) * (2 : ℝ) ^ (-(u : ℝ) * (x : ℝ)) = (2 : ℝ) ^ (1 + -(u : ℝ) * (x : ℝ)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Mapped sets have the same difference cardinalities. -/
theorem sr2lvkpzc_card_map {n : ℕ} (A B : Finset (Fin n)) :
    (A.map Fin.valEmbedding \ B.map Fin.valEmbedding).card = (A \ B).card := by
  rw [← Finset.map_sdiff, card_map]

section Cell

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)

/-- The good-row property of the constant table, on natural keys. -/
theorem sr2lvkpzc_row (g : ℕ) {u : ℚ} (hu : u ∈ sr2lvkpUsP L g)
    (k₁ : Fin (2 ^ sr2lvkpYc L W g) × Fin (2 ^ sr2lvkpAc L W g)) :
    ∑ k₂ : Fin (2 ^ sr2lvkpYc L W g) × Fin (2 ^ sr2lvkpAc L W g),
      (2 : ℝ) ^ (-(u : ℝ) * ((sr2lvkpTabF L W g k₁ \ sr2lvkpTabF L W g k₂).card : ℝ)) ≤
      2 * ((2 ^ sr2lvkpYc L W g * 2 ^ sr2lvkpAc L W g : ℕ) : ℝ) *
          sr2lvkpteSec ((sr2lvkpLAB L W g).1 - sr2lvkpAc L W g) (sr2lvkpFc L W g) u +
        Real.logb 2 (2 * ((sr2lvkpUsP L g).card : ℝ) *
          ((2 ^ sr2lvkpYc L W g * 2 ^ sr2lvkpAc L W g : ℕ) : ℝ)) + 2 := by
  have h := (Classical.choose_spec (sr2lvkpte_good_table_row (K := Fin (2 ^ sr2lvkpYc L W g) ×
    Fin (2 ^ sr2lvkpAc L W g)) ((sr2lvkpLAB L W g).1 - sr2lvkpAc L W g) (sr2lvkpFc L W g)
    (sr2lvkpUsP L g) fun _ hu => (mem_filter.1 hu).2)).2.2 u hu k₁
  have hK : (Fintype.card (Fin (2 ^ sr2lvkpYc L W g) × Fin (2 ^ sr2lvkpAc L W g)) : ℝ) =
      ((2 ^ sr2lvkpYc L W g * 2 ^ sr2lvkpAc L W g : ℕ) : ℝ) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  unfold sr2lvkpTabF
  refine h.trans (le_of_eq ?_)
  rw [hK]

/-- **One projected cell**: the sum of the dyadic cell factors over the target chunk and both
strings, for a fixed source chunk. -/
theorem sr2lvkpzc_cell (g : ℕ) {u : ℚ} (hu : u ∈ sr2lvkpUsP L g) (ch₁ : ℕ) :
    ∑ ch₂ ∈ range (2 ^ sr2lvkpYc L W g), ∑ s₁ ∈ range (2 ^ sr2lvkpAc L W g),
      ∑ s₂ ∈ range (2 ^ sr2lvkpAc L W g),
        ((sr2lvkpCF u (sr2lvkpTab L W g ch₁ s₁ \ sr2lvkpTab L W g ch₂ s₂).card : ℚ) : ℝ) ≤
      (2 : ℝ) ^ sr2lvkpAc L W g * (2 * (2 * ((2 ^ sr2lvkpYc L W g * 2 ^ sr2lvkpAc L W g : ℕ) : ℝ) *
          sr2lvkpteSec ((sr2lvkpLAB L W g).1 - sr2lvkpAc L W g) (sr2lvkpFc L W g) u +
        Real.logb 2 (2 * ((sr2lvkpUsP L g).card : ℝ) *
          ((2 ^ sr2lvkpYc L W g * 2 ^ sr2lvkpAc L W g : ℕ) : ℝ)) + 2)) := by
  have hu0 : 0 ≤ u := (mem_filter.1 hu).2
  set Y := sr2lvkpYc L W g
  set A := sr2lvkpAc L W g
  set R : ℝ := 2 * ((2 ^ Y * 2 ^ A : ℕ) : ℝ) *
      sr2lvkpteSec ((sr2lvkpLAB L W g).1 - A) (sr2lvkpFc L W g) u +
    Real.logb 2 (2 * ((sr2lvkpUsP L g).card : ℝ) * ((2 ^ Y * 2 ^ A : ℕ) : ℝ)) + 2
  set c₁ : Fin (2 ^ Y) := ⟨ch₁ % 2 ^ Y, Nat.mod_lt _ (by positivity)⟩
  -- the summand through the Fin keys
  have hkey : ∀ (ch₂ : Fin (2 ^ Y)) (s₁ s₂ : Fin (2 ^ A)),
      ((sr2lvkpCF u (sr2lvkpTab L W g ch₁ s₁.val \ sr2lvkpTab L W g ch₂.val s₂.val).card : ℚ) : ℝ) ≤
        2 * (2 : ℝ) ^ (-(u : ℝ) *
          ((sr2lvkpTabF L W g (c₁, s₁) \ sr2lvkpTabF L W g (ch₂, s₂)).card : ℝ)) := by
    intro ch₂ s₁ s₂
    refine (sr2lvkpzc_CF_le hu0 _).trans (le_of_eq ?_)
    unfold sr2lvkpTab
    rw [sr2lvkpzc_card_map]
    have e1 : (⟨s₁.val % 2 ^ A, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ A)) = s₁ :=
      Fin.ext (Nat.mod_eq_of_lt s₁.2)
    have e2 : (⟨s₂.val % 2 ^ A, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ A)) = s₂ :=
      Fin.ext (Nat.mod_eq_of_lt s₂.2)
    have e3 : (⟨ch₂.val % 2 ^ Y, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ Y)) = ch₂ :=
      Fin.ext (Nat.mod_eq_of_lt ch₂.2)
    simp only [e1, e2, e3, c₁, Y, A]
  have hR : ∀ s₁ : Fin (2 ^ A), ∑ k₂ : Fin (2 ^ Y) × Fin (2 ^ A),
      (2 : ℝ) ^ (-(u : ℝ) * ((sr2lvkpTabF L W g (c₁, s₁) \ sr2lvkpTabF L W g k₂).card : ℝ)) ≤ R :=
    fun s₁ => sr2lvkpzc_row L W g hu (c₁, s₁)
  calc _ = ∑ ch₂ : Fin (2 ^ Y), ∑ s₁ : Fin (2 ^ A), ∑ s₂ : Fin (2 ^ A),
        ((sr2lvkpCF u (sr2lvkpTab L W g ch₁ s₁.val \ sr2lvkpTab L W g ch₂.val s₂.val).card : ℚ) : ℝ) := by
        simp only [Finset.sum_range]
    _ ≤ ∑ ch₂ : Fin (2 ^ Y), ∑ s₁ : Fin (2 ^ A), ∑ s₂ : Fin (2 ^ A),
        2 * (2 : ℝ) ^ (-(u : ℝ) *
          ((sr2lvkpTabF L W g (c₁, s₁) \ sr2lvkpTabF L W g (ch₂, s₂)).card : ℝ)) :=
        sum_le_sum fun ch₂ _ => sum_le_sum fun s₁ _ => sum_le_sum fun s₂ _ => hkey ch₂ s₁ s₂
    _ = ∑ s₁ : Fin (2 ^ A), 2 * ∑ k₂ : Fin (2 ^ Y) × Fin (2 ^ A),
        (2 : ℝ) ^ (-(u : ℝ) * ((sr2lvkpTabF L W g (c₁, s₁) \ sr2lvkpTabF L W g k₂).card : ℝ)) := by
        rw [sum_comm]
        refine sum_congr rfl fun s₁ _ => ?_
        rw [mul_sum, Fintype.sum_prod_type]
    _ ≤ ∑ _s₁ : Fin (2 ^ A), 2 * R :=
        sum_le_sum fun s₁ _ => mul_le_mul_of_nonneg_left (hR s₁) (by norm_num)
    _ = _ := by simp [R]

end Cell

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
# Shared-rows 2.8532298: factoring the projected pair mean (`ModSr2LayVisKindProjRestPeFacX`)

Prefix `sr2lvkpzx`. Step 3 of the projected `pe_final`: the local factor `sr2lvkpTq` is the
dense factor (`sr2lvkpzxD`, a function of the low `Gd.Bt` word bits) times one dyadic factor per
projected cell (`sr2lvkpzx_Tq_eq`). The bit fields of the cells are disjoint, so the pair sum
over the words factors (`sr2lvkpzx_xsum`, `sr2lvkpzf_sum2`), and so does the sum over the
target tag's chunks (`sr2lvkpzx_fac_eq`, `sr2lvkpzf_sum`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section CellsProd

variable (t H : ℕ) (P : ℕ → Bool) (kk : ℕ → ℕ)

/-- A product over the cells, by group. -/
@[to_additive]
theorem sr2lvkpzx_cells_prod {M : Type*} [CommMonoid M] (f : ℕ × ℕ × ℕ → M) :
    ∏ q ∈ sr2lvkpcCells t H P kk, f q =
      ∏ g ∈ range H, if P g then ∏ s ∈ range t, ∏ c ∈ range (kk g), f (s, g, c) else 1 := by
  unfold sr2lvkpcCells
  rw [prod_biUnion]
  · rw [prod_filter, prod_product, prod_comm]
    refine prod_congr rfl fun g _ => ?_
    by_cases hP : P g = true
    · simp only [hP, ite_true]
      refine prod_congr rfl fun s _ => ?_
      rw [prod_image]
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

end CellsProd

section Inst

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The power of group `g` at alternative `α` (`0` outside `nb`). -/
noncomputable def sr2lvkpzxU (α g : ℕ) : ℚ :=
  if h : g < L.nb then (L.alt ⟨g, h⟩ 0 α).u else 0

theorem sr2lvkpzx_U_fin (α : ℕ) (j : Fin L.nb) : sr2lvkpzxU L α j.val = (L.alt j 0 α).u :=
  by simp [sr2lvkpzxU]

/-- The dense factor of the local factor (fixed and dense omitted section cells). -/
noncomputable def sr2lvkpzxD (α X₁ X₂ : ℕ) : ℚ :=
  ∏ j : Fin L.nb,
    ((∏ i, sr2lvkpCF (L.alt j 0 α).u (sr2lvkpSecFC (sr2lvkpGd L W N es) X₁ X₂ j i)) *
      ∏ i, sr2lvkpCF (L.alt j 0 α).u (sr2lvkpSecOC (sr2lvkpGd L W N es) X₁ X₂ j i))

/-- The projected cells of an instance. -/
noncomputable def sr2lvkpzxCells : Finset (ℕ × ℕ × ℕ) :=
  sr2lvkpcCells (sr2lvkpT L W η N es) L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es)

/-- Cell offsets for per-group widths `x`. -/
noncomputable def sr2lvkpzxOff (x : ℕ → ℕ) (q : ℕ × ℕ × ℕ) : ℕ :=
  sr2lvkpcOff L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) x q.1 q.2.1 q.2.2

/-- The chunk offset of a cell in the tag. -/
noncomputable def sr2lvkpzxKo (q : ℕ × ℕ × ℕ) : ℕ :=
  sr2lvkpNKr L W η N es + sr2lvkpzxOff L W η N es (sr2lvkpYc L W) q

/-- The string offset of a cell in the tag word. -/
noncomputable def sr2lvkpzxSo (q : ℕ × ℕ × ℕ) : ℕ :=
  (sr2lvkpGd L W N es).Bt + sr2lvkpzxOff L W η N es (sr2lvkpAc L W) q

/-- The dyadic factor of a cell for chunks `ch₁, ch₂` and strings `a, b`. -/
noncomputable def sr2lvkpzxG (α : ℕ) (q : ℕ × ℕ × ℕ) (ch₁ ch₂ a b : ℕ) : ℚ :=
  sr2lvkpCF (sr2lvkpzxU L α q.2.1)
    (sr2lvkpTab L W q.2.1 ch₁ a \ sr2lvkpTab L W q.2.1 ch₂ b).card

/-- **The local factor, split**: dense factor times one factor per projected cell. -/
theorem sr2lvkpzx_Tq_eq (α l₁ l₂ X₁ X₂ : ℕ) :
    sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ = sr2lvkpzxD L W N es α X₁ X₂ *
      ∏ q ∈ sr2lvkpzxCells L W η N es, sr2lvkpzxG L W α q
        (sr2lvkpzfF l₁ (sr2lvkpzxKo L W η N es q) (sr2lvkpYc L W q.2.1))
        (sr2lvkpzfF l₂ (sr2lvkpzxKo L W η N es q) (sr2lvkpYc L W q.2.1))
        (sr2lvkpzfF X₁ (sr2lvkpzxSo L W η N es q) (sr2lvkpAc L W q.2.1))
        (sr2lvkpzfF X₂ (sr2lvkpzxSo L W η N es q) (sr2lvkpAc L W q.2.1)) := by
  unfold sr2lvkpTq sr2lvkpTqJ sr2lvkpzxD
  rw [prod_mul_distrib]
  congr 1
  unfold sr2lvkpzxCells
  rw [sr2lvkpzx_cells_prod]
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun j _ => ?_
  by_cases hP : sr2lvkpIsP L W j.val = true
  · simp only [hP, ite_true]
    refine prod_congr rfl fun s _ => prod_congr rfl fun c _ => ?_
    unfold sr2lvkpzxG
    rw [sr2lvkpzx_U_fin]
    rfl
  · simp [hP]

/-- The dense factor only reads the low `Gd.Bt` bits. -/
theorem sr2lvkpzx_D_mod (α X₁ X₂ : ℕ) :
    sr2lvkpzxD L W N es α (X₁ % 2 ^ (sr2lvkpGd L W N es).Bt)
        (X₂ % 2 ^ (sr2lvkpGd L W N es).Bt) = sr2lvkpzxD L W N es α X₁ X₂ := by
  set G := sr2lvkpGd L W N es
  have hc : 0 < G.nc + 1 := Nat.succ_pos _
  have hBt : G.Bt = G.NF + G.NO := rfl
  have hF : ∀ j : Fin L.nb, G.offF j + (G.mF j + G.fF j) ≤ G.Bt := fun j => by
    have := sr2lvkd_off_add_le G.wF j
    change G.offF j + (G.mF j + G.fF j) ≤ G.NF at this
    omega
  have hO : ∀ j : Fin L.nb, G.NF + G.offO j + (G.mO j + G.fO j) ≤ G.Bt := fun j => by
    have := sr2lvkd_off_add_le G.wO j
    change G.offO j + (G.mO j + G.fO j) ≤ G.NO at this
    omega
  unfold sr2lvkpzxD
  refine prod_congr rfl fun j _ => ?_
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    unfold sr2lvkpSecFC
    rw [← sr2lvkdq_cell_low _ _ _ _ _ _ hc (hF j), ← sr2lvkdq_cell_low _ _ _ _ _ _ hc (hF j)]
  · refine prod_congr rfl fun i _ => ?_
    unfold sr2lvkpSecOC
    rw [← sr2lvkdq_cell_low _ _ _ _ _ _ hc (hO j), ← sr2lvkdq_cell_low _ _ _ _ _ _ hc (hO j)]

theorem sr2lvkpzx_mem {q : ℕ × ℕ × ℕ} (hq : q ∈ sr2lvkpzxCells L W η N es) :
    Sr2lvkpcIs (sr2lvkpT L W η N es) L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) q :=
  (sr2lvkpc_mem _ _ _ _).1 hq

/-- Cells' fields of widths `x` are disjoint. -/
theorem sr2lvkpzx_disj (x : ℕ → ℕ) {q q' : ℕ × ℕ × ℕ} (hq : q ∈ sr2lvkpzxCells L W η N es)
    (hq' : q' ∈ sr2lvkpzxCells L W η N es) (hne : q ≠ q') :
    sr2lvkpzxOff L W η N es x q + x q.2.1 ≤ sr2lvkpzxOff L W η N es x q' ∨
      sr2lvkpzxOff L W η N es x q' + x q'.2.1 ≤ sr2lvkpzxOff L W η N es x q := by
  rcases sr2lvkpc_lex_total hne with hl | hl
  · exact Or.inl (sr2lvkpc_off_lt x (sr2lvkpzx_mem L W η N es hq) (sr2lvkpzx_mem L W η N es hq') hl)
  · exact Or.inr (sr2lvkpc_off_lt x (sr2lvkpzx_mem L W η N es hq') (sr2lvkpzx_mem L W η N es hq) hl)

theorem sr2lvkpzx_end (x : ℕ → ℕ) {q : ℕ × ℕ × ℕ} (hq : q ∈ sr2lvkpzxCells L W η N es) :
    sr2lvkpzxOff L W η N es x q + x q.2.1 ≤ sr2lvkpT L W η N es * sr2lvkpRepW L W η N es x :=
  sr2lvkpc_off_end x (sr2lvkpzx_mem L W η N es hq)

theorem sr2lvkpzx_total (x : ℕ → ℕ) :
    ∑ q ∈ sr2lvkpzxCells L W η N es, x q.2.1 = sr2lvkpT L W η N es * sr2lvkpRepW L W η N es x :=
  sr2lvkpc_total x

theorem sr2lvkpzx_F_zero (X w : ℕ) : sr2lvkpzfF X 0 w = X % 2 ^ w := by
  simp [sr2lvkpzfF]

/-- **The pair sum over the words factors.** -/
theorem sr2lvkpzx_xsum (α l₁ l₂ : ℕ) :
    ∑ X₁ ∈ range (2 ^ sr2lvkpBt L W η N es), ∑ X₂ ∈ range (2 ^ sr2lvkpBt L W η N es),
        ((sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℚ) : ℝ) =
      (∑ a ∈ range (2 ^ (sr2lvkpGd L W N es).Bt), ∑ b ∈ range (2 ^ (sr2lvkpGd L W N es).Bt),
          ((sr2lvkpzxD L W N es α a b : ℚ) : ℝ)) *
        ∏ q ∈ sr2lvkpzxCells L W η N es, ∑ a ∈ range (2 ^ sr2lvkpAc L W q.2.1),
          ∑ b ∈ range (2 ^ sr2lvkpAc L W q.2.1),
            ((sr2lvkpzxG L W α q
              (sr2lvkpzfF l₁ (sr2lvkpzxKo L W η N es q) (sr2lvkpYc L W q.2.1))
              (sr2lvkpzfF l₂ (sr2lvkpzxKo L W η N es q) (sr2lvkpYc L W q.2.1)) a b : ℚ) : ℝ) := by
  classical
  set C := sr2lvkpzxCells L W η N es
  set ch₁ : ℕ × ℕ × ℕ → ℕ := fun q =>
    sr2lvkpzfF l₁ (sr2lvkpzxKo L W η N es q) (sr2lvkpYc L W q.2.1)
  set ch₂ : ℕ × ℕ × ℕ → ℕ := fun q =>
    sr2lvkpzfF l₂ (sr2lvkpzxKo L W η N es q) (sr2lvkpYc L W q.2.1)
  set f : Option (ℕ × ℕ × ℕ) → ℕ → ℕ → ℝ := fun k => Option.elim k
    (fun a b => ((sr2lvkpzxD L W N es α a b : ℚ) : ℝ))
    (fun q a b => ((sr2lvkpzxG L W α q (ch₁ q) (ch₂ q) a b : ℚ) : ℝ))
  set w : Option (ℕ × ℕ × ℕ) → ℕ := fun k => Option.elim k (sr2lvkpGd L W N es).Bt (fun q => sr2lvkpAc L W q.2.1)
  set o : Option (ℕ × ℕ × ℕ) → ℕ := fun k => Option.elim k 0 (fun q => sr2lvkpzxSo L W η N es q)
  have hBt : sr2lvkpBt L W η N es = (sr2lvkpGd L W N es).Bt + sr2lvkpT L W η N es * sr2lvkpRepW L W η N es
      (sr2lvkpAc L W) := rfl
  have hin : ∀ k ∈ insertNone C, o k + w k ≤ sr2lvkpBt L W η N es := by
    intro k hk
    cases k with
    | none => simp only [o, w, Option.elim]; omega
    | some q =>
      have hq : q ∈ C := by simpa using hk
      have := sr2lvkpzx_end L W η N es (sr2lvkpAc L W) hq
      simp only [o, w, Option.elim, sr2lvkpzxSo]
      omega
  have hdisj : ∀ k ∈ insertNone C, ∀ k' ∈ insertNone C, k ≠ k' →
      o k + w k ≤ o k' ∨ o k' + w k' ≤ o k := by
    intro k hk k' hk' hne
    cases k with
    | none =>
      cases k' with
      | none => exact absurd rfl hne
      | some q' => left; simp only [o, w, Option.elim, sr2lvkpzxSo]; omega
    | some q =>
      cases k' with
      | none => right; simp only [o, w, Option.elim, sr2lvkpzxSo]; omega
      | some q' =>
        have hq : q ∈ C := by simpa using hk
        have hq' : q' ∈ C := by simpa using hk'
        have hne' : q ≠ q' := fun h => hne (by rw [h])
        simp only [o, w, Option.elim, sr2lvkpzxSo]
        rcases sr2lvkpzx_disj L W η N es (sr2lvkpAc L W) hq hq' hne' with h | h
        · left; omega
        · right; omega
  have hT : ∀ X₁ X₂, ((sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℚ) : ℝ) =
      ∏ k ∈ insertNone C, f k (sr2lvkpzfF X₁ (o k) (w k)) (sr2lvkpzfF X₂ (o k) (w k)) := by
    intro X₁ X₂
    rw [prod_insertNone, sr2lvkpzx_Tq_eq, Rat.cast_mul, Rat.cast_prod]
    simp only [f, o, w, Option.elim, sr2lvkpzx_F_zero, sr2lvkpzx_D_mod]
    rfl
  simp_rw [hT]
  rw [sr2lvkpzf_sum2 f w (insertNone C) o _ hin hdisj, prod_insertNone]
  have hw : ∑ k ∈ insertNone C, w k = sr2lvkpBt L W η N es := by
    rw [sum_insertNone]
    simp only [w, Option.elim]
    rw [sr2lvkpzx_total, hBt]
  rw [hw, Nat.sub_self, pow_zero, one_pow, one_mul]
  rfl

/-- The power-of-two bookkeeping of the factorization. -/
theorem sr2lvkpzx_alg (A P : ℝ) {nK CB GB aS : ℕ} (h : CB ≤ nK) :
    A * ((2 : ℝ) ^ (nK - CB) * P) / (((2 ^ (GB + aS) : ℕ) : ℝ)) ^ 2 =
      (2 : ℝ) ^ nK * (A / (((2 ^ GB : ℕ) : ℝ)) ^ 2) * (P / (2 : ℝ) ^ (2 * aS + CB)) := by
  have e1 : (2 : ℝ) ^ nK = 2 ^ (nK - CB) * 2 ^ CB := by
    rw [← pow_add]; congr 1; omega
  rw [e1]
  push_cast
  rw [pow_add, pow_add, pow_mul']
  have h1 : (2 : ℝ) ^ GB ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ aS ≠ 0 := by positivity
  have h3 : (2 : ℝ) ^ CB ≠ 0 := by positivity
  field_simp

/-- **The per-chunk factorization**: the pair means summed over the target tags. -/
theorem sr2lvkpzx_fac_eq
    (hchunk : sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK) (α l₁ : ℕ) :
    ∑ l₂ ∈ range (2 ^ (sr2lvkpGd L W N es).nK),
        sr2lvkpePm (sr2lvkpBt L W η N es)
          (fun α l₁ l₂ X₁ X₂ => ((sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℚ) : ℝ)) α l₁ l₂ =
      (2 : ℝ) ^ (sr2lvkpGd L W N es).nK *
        ((∑ a ∈ range (2 ^ (sr2lvkpGd L W N es).Bt), ∑ b ∈ range (2 ^ (sr2lvkpGd L W N es).Bt),
            ((sr2lvkpzxD L W N es α a b : ℚ) : ℝ)) /
          (((2 ^ (sr2lvkpGd L W N es).Bt : ℕ) : ℝ)) ^ 2) *
        ∏ q ∈ sr2lvkpzxCells L W η N es,
          ((∑ ch ∈ range (2 ^ sr2lvkpYc L W q.2.1), ∑ a ∈ range (2 ^ sr2lvkpAc L W q.2.1),
            ∑ b ∈ range (2 ^ sr2lvkpAc L W q.2.1),
              ((sr2lvkpzxG L W α q
                (sr2lvkpzfF l₁ (sr2lvkpzxKo L W η N es q) (sr2lvkpYc L W q.2.1)) ch a b : ℚ) : ℝ)) /
            (2 : ℝ) ^ (2 * sr2lvkpAc L W q.2.1 + sr2lvkpYc L W q.2.1)) := by
  have hBt : sr2lvkpBt L W η N es = (sr2lvkpGd L W N es).Bt +
      sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpAc L W) := rfl
  have hCB : sr2lvkpChunkBits L W η N es =
      sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpYc L W) := rfl
  have hNKr : sr2lvkpNKr L W η N es =
      (sr2lvkpGd L W N es).nK - sr2lvkpChunkBits L W η N es := rfl
  have hin : ∀ q ∈ sr2lvkpzxCells L W η N es,
      sr2lvkpzxKo L W η N es q + sr2lvkpYc L W q.2.1 ≤ (sr2lvkpGd L W N es).nK := fun q hq => by
    have := sr2lvkpzx_end L W η N es (sr2lvkpYc L W) hq
    simp only [sr2lvkpzxKo]
    omega
  have hdisj : ∀ q ∈ sr2lvkpzxCells L W η N es, ∀ q' ∈ sr2lvkpzxCells L W η N es, q ≠ q' →
      sr2lvkpzxKo L W η N es q + sr2lvkpYc L W q.2.1 ≤ sr2lvkpzxKo L W η N es q' ∨
        sr2lvkpzxKo L W η N es q' + sr2lvkpYc L W q'.2.1 ≤ sr2lvkpzxKo L W η N es q := by
    intro q hq q' hq' hne
    simp only [sr2lvkpzxKo]
    rcases sr2lvkpzx_disj L W η N es (sr2lvkpYc L W) hq hq' hne with h | h
    · left; omega
    · right; omega
  have hsum := sr2lvkpzf_sum (fun q ch => ∑ a ∈ range (2 ^ sr2lvkpAc L W q.2.1),
    ∑ b ∈ range (2 ^ sr2lvkpAc L W q.2.1), ((sr2lvkpzxG L W α q
      (sr2lvkpzfF l₁ (sr2lvkpzxKo L W η N es q) (sr2lvkpYc L W q.2.1)) ch a b : ℚ) : ℝ))
    (fun q => sr2lvkpYc L W q.2.1) (sr2lvkpzxCells L W η N es) (sr2lvkpzxKo L W η N es)
    (sr2lvkpGd L W N es).nK hin hdisj
  have hyc : ∑ q ∈ sr2lvkpzxCells L W η N es, sr2lvkpYc L W q.2.1 =
      sr2lvkpChunkBits L W η N es := by rw [sr2lvkpzx_total, hCB]
  have hac : ∑ q ∈ sr2lvkpzxCells L W η N es, sr2lvkpAc L W q.2.1 =
      sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpAc L W) :=
    sr2lvkpzx_total L W η N es _
  have h2 : ∑ q ∈ sr2lvkpzxCells L W η N es, (2 * sr2lvkpAc L W q.2.1 + sr2lvkpYc L W q.2.1) =
      2 * (sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpAc L W)) +
        sr2lvkpChunkBits L W η N es := by
    rw [sum_add_distrib, ← mul_sum, hyc, hac]
  rw [hyc] at hsum
  simp only [sr2lvkpePm]
  simp_rw [sr2lvkpzx_xsum]
  rw [← sum_div, ← mul_sum, hsum, prod_div_distrib, prod_pow_eq_pow_sum, h2, hBt]
  exact sr2lvkpzx_alg _ _ hchunk

end Inst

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
# Shared-rows 2.8532298: the dense part of the projected pair mean (`ModSr2LayVisKindProjRestPeFacD`)

Prefix `sr2lvkpzd`. The pair mean of the dense factor `sr2lvkpzxD` (fixed sections of all blocks,
omitted sections of unprojected blocks; projected blocks' dense omitted widths are zero in `Gd`)
is at most `Loss² · exp(−n · mix(score) · log 2)` (`sr2lvkpzd_pm`), with
`Loss = sr2lvkdiLoss (sr2lvkdGeoOf L W N es)` and score
`χ(m, f, u) + [unprojected] sec(R − m, o, u)` (`sr2lvkpzdSc`):
* `CF(u, a) CF(u, b) ≤ 2 · 2^{−⌊u (a + b)⌋}`, so `D ≤ 2^{nb (nc+1)} sr2lvkdqT` (`sr2lvkpzd_D_le`);
* `sr2lvkdq_pm_geo` on `Gd`, per section as in `sr2lvkdi_pm` (`sr2lvcm_sec_triv` for the
  projected blocks' omitted sections);
* `2^{nb (nc+1)} · Loss(Gd) ≤ Loss(GeoOf)²` (`sr2lvkpzd_loss_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Real

/-- Two dyadic factors against one: `CF(u, a) CF(u, b) ≤ 2 · 2^{−⌊u (a + b)⌋}`. -/
theorem sr2lvkpzd_cf2 {u : ℚ} (_hu : 0 ≤ u) (a b : ℕ) :
    sr2lvkpCF u a * sr2lvkpCF u b ≤ 2 * (2 : ℚ) ^ (-⌊u * ((a + b : ℕ) : ℚ)⌋) := by
  unfold sr2lvkpCF
  have h1 := Nat.lt_floor_add_one (u * (a : ℚ))
  have h2 := Nat.lt_floor_add_one (u * (b : ℚ))
  have hfl : ⌊u * ((a + b : ℕ) : ℚ)⌋ ≤ (⌊u * (a : ℚ)⌋₊ : ℤ) + ⌊u * (b : ℚ)⌋₊ + 1 := by
    rw [Int.floor_le_iff]
    push_cast
    linarith
  have p : ∀ n : ℕ, (1 / 2 : ℚ) ^ n = (2 : ℚ) ^ (-(n : ℤ)) := fun n => by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [p, p, ← zpow_add₀ (by norm_num)]
  have e : (2 : ℚ) * 2 ^ (-⌊u * ((a + b : ℕ) : ℚ)⌋) = 2 ^ (1 + -⌊u * ((a + b : ℕ) : ℚ)⌋) := by
    rw [zpow_add₀ (by norm_num), zpow_one]
  rw [e]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

section Inst

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ)

/-- **The dense factor against the dense dyadic factor.** -/
theorem sr2lvkpzd_D_le (α X₁ X₂ : ℕ) (hu : ∀ j, 0 ≤ (L.alt j 0 α).u) :
    ((sr2lvkpzxD L W N es α X₁ X₂ : ℚ) : ℝ) ≤
      2 ^ (L.nb * ((sr2lvkpGd L W N es).nc + 1)) *
        sr2lvkdqT (sr2lvkpGd L W N es) (fun j => (L.alt j 0 α).u) X₁ X₂ := by
  set G := sr2lvkpGd L W N es
  have hq : sr2lvkpzxD L W N es α X₁ X₂ ≤ ∏ j : Fin L.nb, ∏ c : Fin (G.nc + 1),
      (2 * (2 : ℚ) ^ (-⌊(L.alt j 0 α).u * (G.sigC X₁ X₂ j c : ℚ)⌋)) := by
    unfold sr2lvkpzxD
    refine prod_le_prod (fun j _ => mul_nonneg (prod_nonneg fun i _ => (sr2lvkpz_CFq_mem _ _).1)
      (prod_nonneg fun i _ => (sr2lvkpz_CFq_mem _ _).1)) fun j _ => ?_
    rw [← prod_mul_distrib]
    exact prod_le_prod (fun i _ => mul_nonneg (sr2lvkpz_CFq_mem _ _).1 (sr2lvkpz_CFq_mem _ _).1)
      fun i _ => sr2lvkpzd_cf2 (hu j) _ _
  have e : ∏ j : Fin L.nb, ∏ c : Fin (G.nc + 1),
      (2 * (2 : ℚ) ^ (-⌊(L.alt j 0 α).u * (G.sigC X₁ X₂ j c : ℚ)⌋)) =
      2 ^ (L.nb * (G.nc + 1)) * ∏ j : Fin L.nb, ∏ c : Fin (G.nc + 1),
        (2 : ℚ) ^ (-⌊(L.alt j 0 α).u * (G.sigC X₁ X₂ j c : ℚ)⌋) := by
    simp_rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul,
      mul_comm (G.nc + 1) L.nb]
  rw [e] at hq
  unfold sr2lvkdqT
  exact_mod_cast hq

theorem sr2lvkpzd_loss_mono {w w' : ℕ} (h : w ≤ w') : sr2lvcmLoss w ≤ sr2lvcmLoss w' := by
  unfold sr2lvcmLoss
  have : (w : ℝ) ≤ w' := by exact_mod_cast h
  gcongr

theorem sr2lvkpzd_loss_nonneg (G : Sr2lvkdGeo L.nb) : 0 ≤ sr2lvkdiLoss G := by
  unfold sr2lvkdiLoss
  exact mul_nonneg (by positivity) (prod_nonneg fun j _ => mul_nonneg
    (prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le) (prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le))

/-- **The dense loss of `Gd`, with the extra `2^{nb (nc+1)}`, against the dense loss squared.** -/
theorem sr2lvkpzd_loss_le :
    2 ^ (L.nb * ((sr2lvkpGd L W N es).nc + 1)) * sr2lvkdiLoss (sr2lvkpGd L W N es) ≤
      sr2lvkdiLoss (sr2lvkdGeoOf L W N es) ^ 2 := by
  set G := sr2lvkpGd L W N es
  set G0 := sr2lvkdGeoOf L W N es
  have hOne : ∀ j : Fin L.nb, (1 : ℝ) ≤ (∏ i : Fin (G0.nc + 1),
      sr2lvcmLoss (sr2lvkdCw (G0.mF j) (G0.fF j) (G0.nc + 1) i)) *
      ∏ i : Fin (G0.nc + 1), sr2lvcmLoss (sr2lvkdCw (G0.mO j) (G0.fO j) (G0.nc + 1) i) :=
    fun j => one_le_mul_of_one_le_of_one_le (sr2lvcm_prod_loss_one _) (sr2lvcm_prod_loss_one _)
  have hB : (2 : ℝ) ^ (L.nb * (G.nc + 1)) ≤ sr2lvkdiLoss G0 := by
    unfold sr2lvkdiLoss
    have : (1 : ℝ) ≤ ∏ j, ((∏ i : Fin (G0.nc + 1),
        sr2lvcmLoss (sr2lvkdCw (G0.mF j) (G0.fF j) (G0.nc + 1) i)) *
        ∏ i : Fin (G0.nc + 1), sr2lvcmLoss (sr2lvkdCw (G0.mO j) (G0.fO j) (G0.nc + 1) i)) := by
      calc (1 : ℝ) = ∏ _j : Fin L.nb, (1 : ℝ) := by simp
        _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) fun j _ => hOne j
    exact le_mul_of_one_le_right (by positivity) this
  have hA : sr2lvkdiLoss G ≤ sr2lvkdiLoss G0 := by
    unfold sr2lvkdiLoss
    refine mul_le_mul_of_nonneg_left (prod_le_prod (fun j _ => mul_nonneg
      (prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le)
      (prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le)) fun j _ => ?_) (by positivity)
    refine mul_le_mul (le_of_eq rfl) ?_ (prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le)
      (prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le)
    by_cases hP : sr2lvkpIsP L W j.val = true
    · have e1 : G.mO j = 0 := by show (if sr2lvkpIsP L W j.val then 0 else _) = 0; rw [if_pos hP]
      have e2 : G.fO j = 0 := by show (if sr2lvkpIsP L W j.val then 0 else _) = 0; rw [if_pos hP]
      rw [e1, e2]
      refine prod_le_prod (fun i _ => (sr2lvcm_loss_pos _).le) fun i _ => ?_
      exact sr2lvkpzd_loss_mono (by simp [sr2lvkdCw, sr2lvkdPart])
    · have e1 : G.mO j = G0.mO j := by
        show (if sr2lvkpIsP L W j.val then 0 else _) = _; rw [if_neg hP]
      have e2 : G.fO j = G0.fO j := by
        show (if sr2lvkpIsP L W j.val then 0 else _) = _; rw [if_neg hP]
      rw [e1, e2]
      exact le_rfl
  rw [sq]
  exact mul_le_mul hB hA (sr2lvkpzd_loss_nonneg L _) (sr2lvkpzd_loss_nonneg L _)

end Inst

/-- The dense block score of alternative `α` (as `sr2lvkpzqSc`). -/
noncomputable def sr2lvkpzdSc (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (α : ℕ)
    (j : Fin L.nb) : ℚ :=
  srChi (W j).m (W j).f (L.alt j 0 α).u 0 +
    if sr2lvkpIsP L W j.val then 0
    else sr2lvcSec ((L.blk j).s.R - (W j).m) (W j).o (L.alt j 0 α).u

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}

/-- **The pair mean of the dense factor.** -/
theorem sr2lvkpzd_pm (hL : Sr2LaySpecOK S L)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {α : ℕ} (hα : α < L.na 0) :
    (∑ a ∈ range (2 ^ (sr2lvkpGd L W N es).Bt), ∑ b ∈ range (2 ^ (sr2lvkpGd L W N es).Bt),
        ((sr2lvkpzxD L W N es α a b : ℚ) : ℝ)) / (((2 ^ (sr2lvkpGd L W N es).Bt : ℕ) : ℝ)) ^ 2 ≤
      sr2lvkdiLoss (sr2lvkdGeoOf L W N es) ^ 2 *
        Real.exp (-((Nat.log2 N : ℝ) * (L.mix (sr2lvkdXs N es) (sr2lvkpzdSc L W α) : ℝ) *
          log 2)) := by
  set xs := sr2lvkdXs N es
  set G := sr2lvkpGd L W N es
  set n := Nat.log2 N
  have hσ := sr2LSlack_pos
  have hc : 0 < G.nc + 1 := Nat.succ_pos _
  set u : Fin L.nb → ℚ := fun j => (L.alt j 0 α).u
  set a : Fin L.nb → ℝ := fun j => ((L.lam xs j : ℚ) : ℝ) * n
  have hlam : ∀ j, 0 ≤ L.lam xs j := hL.lam_nonneg xs hdom
  have ha : ∀ j, 0 ≤ a j := fun j => by
    have := hlam j; simp only [a]; positivity
  have halt : ∀ j, 0 ≤ u j ∧ u j ≤ 1 ∧ (L.alt j 0 α).gain ≤ (W j).score (L.blk j).s (u j) ∧
      (0 < u j → 0 < sr2LChiZ (W j).m (W j).f (u j) 0 ∧
        ((W j).o ≠ 0 → 0 < sr2LChiZ ((L.blk j).s.R - (W j).m) (W j).o (u j) 0)) :=
    fun j => (hW j).alt _ (sr2lvkdi_alt_mem hL hW j hα)
  set sO : Fin L.nb → ℚ := fun j => if sr2lvkpIsP L W j.val then 0
    else sr2lvcSec ((L.blk j).s.R - (W j).m) (W j).o (u j)
  -- the fixed sections
  have hF : ∀ j, ∏ i : Fin (G.nc + 1), sr2lvcmCS (sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) i)
      (sr2lvkdPart (G.fF j) (G.nc + 1) i) ((2 : ℝ) ^ (-(u j : ℝ))) ≤
        4 ^ (G.mF j + G.fF j) *
          (∏ i : Fin (G.nc + 1), sr2lvcmLoss (sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) i)) *
          Real.exp (-(a j * (srChi (W j).m (W j).f (u j) 0 : ℝ) * log 2)) := by
    intro j
    have hm : 0 < (W j).m := lt_of_lt_of_le hσ (hW j).m_pos
    have hf : 0 < (W j).f := lt_of_lt_of_le hσ (hW j).f_pos
    obtain ⟨hM1, hM2⟩ := sr2lvkdi_floor n (hlam j) hm.le (m := (W j).m)
    obtain ⟨hF1, hF2⟩ := sr2lvkdi_floor n (hlam j) hf.le (m := (W j).f)
    exact sr2lvcm_sec_chi (G.mF j) (G.fF j) (G.nc + 1) hc (ha j) hm hf (halt j).1
      (fun h => ((halt j).2.2.2 h).1) hM1 hM2 hF1 hF2
  -- the omitted sections
  have hO : ∀ j, ∏ i : Fin (G.nc + 1), sr2lvcmCS (sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) i)
      (sr2lvkdPart (G.fO j) (G.nc + 1) i) ((2 : ℝ) ^ (-(u j : ℝ))) ≤
        4 ^ (G.mO j + G.fO j) *
          (∏ i : Fin (G.nc + 1), sr2lvcmLoss (sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) i)) *
          Real.exp (-(a j * (sO j : ℝ) * log 2)) := by
    intro j
    have hb1 : (2 : ℝ) ^ (-(u j : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        have := (halt j).1; have : (0 : ℝ) ≤ (u j : ℝ) := by exact_mod_cast this
        linarith)
    by_cases hP : sr2lvkpIsP L W j.val = true
    · simp only [sO, hP, if_true, Rat.cast_zero, mul_zero, zero_mul, neg_zero,
        Real.exp_zero, mul_one]
      exact sr2lvcm_sec_triv _ _ _ hc (by positivity) hb1
    have e1 : G.mO j = ⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ := by
      show (if sr2lvkpIsP L W j.val then 0 else _) = _; rw [if_neg hP]; rfl
    have e2 : G.fO j = ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊ := by
      show (if sr2lvkpIsP L W j.val then 0 else _) = _; rw [if_neg hP]; rfl
    simp only [sO, hP, Bool.false_eq_true, if_false]
    rw [e1, e2]
    by_cases ho : (W j).o = 0
    · simp only [sr2lvcSec, ho, if_true, Rat.cast_zero, mul_zero, zero_mul, neg_zero,
        Real.exp_zero, mul_one]
      exact sr2lvcm_sec_triv _ _ _ hc (by positivity) hb1
    · simp only [sr2lvcSec, ho, if_false]
      have hm : 0 < (L.blk j).s.R - (W j).m := lt_of_lt_of_le hσ (hW j).n_pos
      have hf : 0 < (W j).o := by
        rcases (hW j).o_pos with h | h
        · exact absurd h ho
        · exact lt_of_lt_of_le hσ h
      obtain ⟨hM1, hM2⟩ := sr2lvkdi_floor n (hlam j) hm.le (m := (L.blk j).s.R - (W j).m)
      obtain ⟨hF1, hF2⟩ := sr2lvkdi_floor n (hlam j) hf.le (m := (W j).o)
      exact sr2lvcm_sec_chi _ _ (G.nc + 1) hc (ha j) hm hf (halt j).1
        (fun h => ((halt j).2.2.2 h).2 ho) hM1 hM2 hF1 hF2
  have h2 := sr2lvkdq_pm_geo G u _ _ _ _ (fun j => prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le)
    (fun j => prod_nonneg fun i _ => (sr2lvcm_loss_pos _).le) (fun j => (Real.exp_pos _).le)
    (fun j => (Real.exp_pos _).le) hF hO
  have h3 : (2 : ℝ) ^ (L.nb * (G.nc + 1)) * ∏ j, ((∏ i : Fin (G.nc + 1),
        sr2lvcmLoss (sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) i)) *
        (∏ i : Fin (G.nc + 1), sr2lvcmLoss (sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) i)) *
        (Real.exp (-(a j * (srChi (W j).m (W j).f (u j) 0 : ℝ) * log 2)) *
          Real.exp (-(a j * (sO j : ℝ) * log 2)))) =
      sr2lvkdiLoss G * Real.exp (-((n : ℝ) * (L.mix xs (sr2lvkpzdSc L W α) : ℝ) * log 2)) := by
    unfold sr2lvkdiLoss
    rw [prod_mul_distrib, ← mul_assoc]
    congr 1
    simp_rw [← Real.exp_add]
    rw [← Real.exp_sum]
    congr 1
    simp only [Sr2LaySpec.mix, sr2lvkpzdSc, a, u, sO]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [h3] at h2
  have h1 : ∑ a ∈ range (2 ^ G.Bt), ∑ b ∈ range (2 ^ G.Bt), ((sr2lvkpzxD L W N es α a b : ℚ) : ℝ) ≤
      2 ^ (L.nb * (G.nc + 1)) * ∑ x ∈ range (2 ^ G.Bt), ∑ y ∈ range (2 ^ G.Bt),
        sr2lvkdqT G u x y := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => by
      rw [mul_sum]; exact sum_le_sum fun y _ => sr2lvkpzd_D_le L W N es α x y fun j => (halt j).1
  have hZ : (0 : ℝ) < (((2 ^ G.Bt : ℕ) : ℝ)) ^ 2 := by positivity
  have h4 := sr2lvkpzd_loss_le L W N es
  calc _ ≤ (2 ^ (L.nb * (G.nc + 1)) * ∑ x ∈ range (2 ^ G.Bt), ∑ y ∈ range (2 ^ G.Bt),
        sr2lvkdqT G u x y) / (((2 ^ G.Bt : ℕ) : ℝ)) ^ 2 := div_le_div_of_nonneg_right h1 hZ.le
    _ = 2 ^ (L.nb * (G.nc + 1)) * ((∑ x ∈ range (2 ^ G.Bt), ∑ y ∈ range (2 ^ G.Bt),
        sr2lvkdqT G u x y) / (((2 ^ G.Bt : ℕ) : ℝ)) ^ 2) := mul_div_assoc _ _ _
    _ ≤ 2 ^ (L.nb * (G.nc + 1)) * (sr2lvkdiLoss G *
        Real.exp (-((n : ℝ) * (L.mix xs (sr2lvkpzdSc L W α) : ℝ) * log 2))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le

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
# Shared-rows 2.8532298: lemmas for the projected section mean (`ModSr2LayVisKindProjRestPeSecLem`)

Prefix `sr2lvkpzs`. Helpers for `sr2lvkpzs_sec_le` (`ModSr2LayVisKindProjRestPeSec`):
* `sr2lvkpzs_pair_fin`: `sr2lvcm_pair_le` over `Fin`-subsets (`sr2lvmSubs`);
* `sr2lvkpzs_sec_exp`: `sec(M, F, u) ≤ (M+F+1) exp(M log(1+bt) + F log((1+t)/t) − H(M, F))`
  for any tilt `t > 0` (`b = 2^{−u}`);
* `sr2lvkpzs_root`, `sr2lvkpzs_opt`: the exact tilt `t` of `(m, f)` (root of
  `f (1 + b t) = m b t (1 + t)`) minimizes `m log(1+bz) + f log((1+z)/z)` over `z > 0`;
* `sr2lvkpzs_gap`: at the exact tilt of `(A, B)`, the tilted entropy of the shifted
  `(Mo, Fo) ≈ (A + d, B − d)` loses at most `(d+2) log(2/b) + 3 log(4/b)` nats (Gibbs + ratio bounds).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lvkpzs_univ_map (n : ℕ) : (univ : Finset (Fin n)).map Fin.valEmbedding = range n := by
  ext x; simp only [mem_map, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

theorem sr2lvkpzs_subs_map (M F : ℕ) :
    (sr2lvmSubs M F).map (mapEmbedding Fin.valEmbedding).toEmbedding = sr2lvcmP (M + F) F := by
  rw [sr2lvmSubs, sr2lvcmP, ← powersetCard_map, sr2lvkpzs_univ_map]

/-- `sr2lvcm_pair_le` over `Fin`-subsets. -/
theorem sr2lvkpzs_pair_fin (M F : ℕ) {b z : ℝ} (hb : 0 ≤ b) (hz : 0 < z) :
    z ^ F * ∑ S₁ ∈ sr2lvmSubs M F, ∑ S₂ ∈ sr2lvmSubs M F, b ^ (S₁ \ S₂).card ≤
      ((M + F).choose F : ℝ) * ((1 + b * z) ^ M * (1 + z) ^ F) := by
  have h := sr2lvcm_pair_le M F hb hz
  rw [← sr2lvkpzs_subs_map, sum_map] at h
  simp_rw [sum_map] at h
  simpa [← Finset.map_sdiff, card_map] using h

open Real

theorem sr2lvkpzs_rpow_eq (u : ℚ) (k : ℕ) :
    (2 : ℝ) ^ (-(u : ℝ) * (k : ℝ)) = ((2 : ℝ) ^ (-(u : ℝ))) ^ k := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]

theorem sr2lvkpzs_exp_H_le (M F : ℕ) :
    Real.exp (sr2lvcmH M F) ≤ ((M + F + 1 : ℕ) : ℝ) * ((M + F).choose F : ℝ) := by
  have h := modA_binom_entropy_done M F
  rw [sr2lvcm_entE_eq, Real.rpow_def_of_pos (by norm_num)] at h
  have e : Real.log 2 * (sr2lvcmH M F / Real.log 2) = sr2lvcmH M F := by
    field_simp
  rw [e] at h
  simpa using h

/-- **The section mean by a tilt** `t > 0`. -/
theorem sr2lvkpzs_sec_exp (M F : ℕ) (u : ℚ) {t : ℝ} (ht : 0 < t) :
    sr2lvkpteSec M F u ≤ ((M + F + 1 : ℕ) : ℝ) *
      Real.exp (M * log (1 + (2 : ℝ) ^ (-(u : ℝ)) * t) + F * (log (1 + t) - log t) -
        sr2lvcmH M F) := by
  set b := (2 : ℝ) ^ (-(u : ℝ))
  have hb : 0 ≤ b := by positivity
  have hpair := sr2lvkpzs_pair_fin M F hb ht
  have hcard : ((sr2lvmSubs M F).card : ℝ) = ((M + F).choose F : ℝ) := by
    simp [sr2lvmSubs]
  have hC : (0 : ℝ) < ((M + F).choose F : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  set C := ((M + F).choose F : ℝ)
  set SS := ∑ S₁ ∈ sr2lvmSubs M F, ∑ S₂ ∈ sr2lvmSubs M F, b ^ (S₁ \ S₂).card
  have hsec : sr2lvkpteSec M F u = SS / C ^ 2 := by
    unfold sr2lvkpteSec sr2lvkpteF
    rw [hcard]
    simp_rw [sr2lvkpzs_rpow_eq]
    rfl
  have hE := sr2lvkpzs_exp_H_le M F
  have hN : (0 : ℝ) < ((M + F + 1 : ℕ) : ℝ) := by positivity
  have htF : 0 < t ^ F := by positivity
  have hb1 : 0 < 1 + b * t := by positivity
  have hexp : Real.exp (M * log (1 + b * t) + F * (log (1 + t) - log t) - sr2lvcmH M F) =
      (1 + b * t) ^ M * ((1 + t) / t) ^ F / Real.exp (sr2lvcmH M F) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hb1,
      ← Real.log_div (by linarith) ht.ne', Real.exp_log (by positivity)]
  rw [hexp, hsec]
  have hEp := Real.exp_pos (sr2lvcmH M F)
  set X := (1 + b * t) ^ M * ((1 + t) / t) ^ F
  have hX : 0 ≤ X := by positivity
  have h1 : SS ≤ C * X := by
    have e : C * X = C * ((1 + b * t) ^ M * (1 + t) ^ F) / t ^ F := by
      simp only [X]; rw [div_pow]; field_simp
    rw [e, le_div_iff₀ htF]; linarith
  calc SS / C ^ 2 ≤ C * X / C ^ 2 := by gcongr
    _ = X / C := by field_simp
    _ ≤ ((M + F + 1 : ℕ) : ℝ) * (X / Real.exp (sr2lvcmH M F)) := by
        rw [div_le_iff₀ hC, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hEp]
        nlinarith

/-- The exact tilt: a positive root of `f (1 + b t) = m b t (1 + t)`. -/
theorem sr2lvkpzs_root {m f b : ℝ} (hm : 0 < m) (hf : 0 < f) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ f * (1 + b * t) = m * b * t * (1 + t) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = b * (m - f) := ⟨_, rfl⟩
  have hD : 0 ≤ r ^ 2 + 4 * (m * b) * f := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (r ^ 2 + 4 * (m * b) * f) := ⟨_, rfl⟩
  have hs2 : s ^ 2 = r ^ 2 + 4 * (m * b) * f := by rw [hs]; exact Real.sq_sqrt hD
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hmb : 0 < m * b := by positivity
  have hsr : r < s := by
    by_contra h
    have h' : s ≤ r := not_lt.1 h
    have : s ^ 2 ≤ r ^ 2 := by nlinarith
    have : 0 < 4 * (m * b) * f := by positivity
    linarith
  obtain ⟨t, htd⟩ : ∃ t : ℝ, t = (s - r) / (2 * (m * b)) := ⟨_, rfl⟩
  have htm : t * (2 * (m * b)) = s - r := by rw [htd]; field_simp
  refine ⟨t, by rw [htd]; exact div_pos (by linarith) (by positivity), ?_⟩
  have hq : (m * b) * t ^ 2 + r * t - f = 0 := by
    have : (2 * (m * b)) * ((m * b) * t ^ 2 + r * t - f) = 0 := by
      have e : (2 * (m * b)) * ((m * b) * t ^ 2 + r * t - f) =
          ((t * (2 * (m * b))) ^ 2 + 2 * r * (t * (2 * (m * b))) - 4 * (m * b) * f) / 2 := by ring
      rw [e, htm]
      linear_combination hs2 / 2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  rw [hr] at hq
  linear_combination -hq

/-- **The exact tilt is optimal**: `m log(1 + b t) + f log((1 + t)/t)` is minimal at the root. -/
theorem sr2lvkpzs_opt {m f b t z : ℝ} (hm : 0 < m) (hf : 0 < f) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (ht : 0 < t) (hz : 0 < z) (hroot : f * (1 + b * t) = m * b * t * (1 + t)) :
    m * log (1 + b * t) + f * (log (1 + t) - log t) ≤
      m * log (1 + b * z) + f * (log (1 + z) - log z) := by
  have hbt : 0 < 1 + b * t := by positivity
  have hbz : 0 < 1 + b * z := by positivity
  have h1 : log (1 + b * t) - log (1 + b * z) ≤ (1 + b * t) / (1 + b * z) - 1 := by
    rw [← Real.log_div hbt.ne' hbz.ne']; exact Real.log_le_sub_one_of_pos (by positivity)
  have h2 : (log (1 + t) - log t) - (log (1 + z) - log z) ≤
      z * (1 + t) / (t * (1 + z)) - 1 := by
    have e : (log (1 + t) - log t) - (log (1 + z) - log z) = log (z * (1 + t) / (t * (1 + z))) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul hz.ne' (by positivity),
        Real.log_mul ht.ne' (by positivity)]
      ring
    rw [e]; exact Real.log_le_sub_one_of_pos (by positivity)
  have e1 : (1 + b * t) / (1 + b * z) - 1 = b * (t - z) / (1 + b * z) := by field_simp; ring
  have e2 : z * (1 + t) / (t * (1 + z)) - 1 = (z - t) / (t * (1 + z)) := by field_simp; ring
  rw [e1] at h1; rw [e2] at h2
  have key : m * (b * (t - z) / (1 + b * z)) + f * ((z - t) / (t * (1 + z))) ≤ 0 := by
    have e3 : m * (b * (t - z) / (1 + b * z)) + f * ((z - t) / (t * (1 + z))) =
        (m * b * (t - z) * (t * (1 + z)) + f * (z - t) * (1 + b * z)) /
          ((1 + b * z) * (t * (1 + z))) := by
      field_simp
    rw [e3]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have k : (m * b * (t - z) * (t * (1 + z)) + f * (z - t) * (1 + b * z)) * (1 + b * t) =
        -(m * b * t * (1 - b) * (t - z) ^ 2) := by
      linear_combination ((z - t) * (1 + b * z)) * hroot
    have : 0 ≤ m * b * t * (1 - b) * (t - z) ^ 2 := by
      have : 0 ≤ 1 - b := by linarith
      positivity
    by_contra hc
    have := mul_pos (not_le.1 hc) hbt
    linarith
  have k1 := mul_le_mul_of_nonneg_left h1 hm.le
  have k2 := mul_le_mul_of_nonneg_left h2 hf.le
  linarith


/-- **The rounding gap**: at the exact tilt `t` of `(A, B)` and a shift `d` of `(Mo, Fo)`,
`g(Mo, Fo) ≥ g(A, B) − (d + 2) log(2/b) − 3 log(4/b)` for `g = H − M log(1+bt) − F log((1+t)/t)`. -/
theorem sr2lvkpzs_gap {A B b t : ℝ} {Mo Fo d : ℕ} (hb0 : 0 < b) (hb1 : b ≤ 1) (ht : 0 < t)
    (hroot : B * (1 + b * t) = A * b * t * (1 + t))
    (hM1 : A + d - 1 ≤ Mo) (hM2 : (Mo : ℝ) ≤ A + d + 1) (hF1 : B - d - 2 ≤ Fo)
    (hF2 : (Fo : ℝ) ≤ B - d) (hdA : 16 * (d : ℝ) + 64 ≤ A) (hdB : 16 * (d : ℝ) + 64 ≤ B) :
    sr2lvcmH A B - A * log (1 + b * t) - B * (log (1 + t) - log t) -
        ((d + 2) * (log 2 - log b) + 3 * (2 * log 2 - log b)) ≤
      sr2lvcmH Mo Fo - Mo * log (1 + b * t) - Fo * (log (1 + t) - log t) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  have hMo : (0 : ℝ) < Mo := by linarith
  have hFo : (0 : ℝ) < Fo := by linarith
  obtain ⟨n, hnd⟩ : ∃ n : ℝ, n = (Mo : ℝ) + Fo := ⟨_, rfl⟩
  have hn : 0 < n := by rw [hnd]; positivity
  have hbt : 0 < 1 + b * t := by positivity
  have hbt' : 1 + b * t ≤ 1 + t := by nlinarith
  -- polynomial facts
  have P1 : B ≤ A * t := by
    have : 0 ≤ (A * t - B) * (1 + b * t) := by
      have e : (A * t - B) * (1 + b * t) = A * t * (1 - b) := by linear_combination -hroot
      rw [e]; have : 0 ≤ 1 - b := by linarith
      positivity
    by_contra h; have := mul_neg_of_neg_of_pos (by linarith : A * t - B < 0) hbt; linarith
  have P2 : A * b * t ≤ B := by
    have : 0 ≤ (B - A * b * t) * (1 + b * t) := by
      have e : (B - A * b * t) * (1 + b * t) = A * b * t * t * (1 - b) := by
        linear_combination hroot
      rw [e]; have : 0 ≤ 1 - b := by linarith
      positivity
    by_contra h; have := mul_neg_of_neg_of_pos (by linarith : B - A * b * t < 0) hbt; linarith
  have hM17 : 16 * (Mo : ℝ) ≤ 17 * A := by linarith
  have hF15 : 15 * B ≤ 16 * (Fo : ℝ) := by linarith
  have hA2 : A ≤ 2 * Mo := by linarith
  have hbt0 : 0 ≤ b * t := by positivity
  have hbtA : b * t * A ≤ b * t * (2 * Mo) := mul_le_mul_of_nonneg_left hA2 hbt0
  have Q1 : b * n ≤ 4 * (Mo * (1 + b * t)) := by
    have h1 : b * Fo ≤ b * B := mul_le_mul_of_nonneg_left (by linarith) hb0.le
    have h2 : b * B ≤ b * (A * t) := mul_le_mul_of_nonneg_left P1 hb0.le
    have h3 : b * Mo ≤ Mo := mul_le_of_le_one_left hMo.le hb1
    have h4 : 0 ≤ Mo * (b * t) := by positivity
    rw [hnd]; linarith
  have Q2 : Mo * (1 + b * t) ≤ 4 * n := by
    have h1 : b * t * (16 * Mo) ≤ b * t * (17 * A) := mul_le_mul_of_nonneg_left hM17 hbt0
    rw [hnd]; linarith
  have Q3 : b * Mo * t * (1 + b * t) ≤ 2 * Fo * (1 + t) := by
    have hX : 0 ≤ A * b * t := by positivity
    have hq : (1 + b * t) * (1 + b * t) ≤ (1 + t) * (1 + t) :=
      mul_le_mul hbt' hbt' hbt.le (by linarith)
    have hp : 0 ≤ (1 + t) * (1 + t) := by positivity
    have k : 17 * (A * b * t) * (1 + b * t) * (1 + b * t) ≤ 30 * B * (1 + t) * (1 + b * t) := by
      have e : 30 * B * (1 + t) * (1 + b * t) = 30 * ((A * b * t) * ((1 + t) * (1 + t))) := by
        linear_combination (30 * (1 + t)) * hroot
      rw [e]
      have h1 := mul_le_mul_of_nonneg_left hq hX
      have h2 : 0 ≤ (A * b * t) * ((1 + t) * (1 + t)) := mul_nonneg hX hp
      have e2 : 17 * (A * b * t) * (1 + b * t) * (1 + b * t) =
          17 * ((A * b * t) * ((1 + b * t) * (1 + b * t))) := by ring
      rw [e2]; linarith
    have k1 : 17 * (A * b * t) * (1 + b * t) ≤ 30 * B * (1 + t) := le_of_mul_le_mul_right k hbt
    have hw : 0 ≤ b * t * (1 + b * t) := by positivity
    have h16 := mul_le_mul_of_nonneg_left hM17 hw
    have hF2' : 30 * B * (1 + t) ≤ 32 * Fo * (1 + t) := by
      have := mul_le_mul_of_nonneg_left hF15 (by linarith : (0 : ℝ) ≤ 2 * (1 + t))
      linarith
    have e3 : b * t * (1 + b * t) * (16 * Mo) = 16 * (b * Mo * t * (1 + b * t)) := by ring
    have e4 : b * t * (1 + b * t) * (17 * A) = 17 * (A * b * t) * (1 + b * t) := by ring
    rw [e3, e4] at h16
    linarith
  -- logs
  have hl2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hl4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlb : log b ≤ 0 := Real.log_nonpos hb0.le hb1
  have L1 : log b + log n ≤ 2 * log 2 + (log Mo + log (1 + b * t)) := by
    rw [← Real.log_mul hb0.ne' hn.ne', ← hl4, ← Real.log_mul hMo.ne' hbt.ne',
      ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) Q1
  have L2 : log Mo + log (1 + b * t) ≤ 2 * log 2 + log n := by
    rw [← Real.log_mul hMo.ne' hbt.ne', ← hl4, ← Real.log_mul (by norm_num) hn.ne']
    exact Real.log_le_log (by positivity) Q2
  have L3 : log b + log Mo + log t + log (1 + b * t) ≤ log 2 + log Fo + log (1 + t) := by
    rw [← Real.log_mul hb0.ne' hMo.ne', ← Real.log_mul (by positivity) ht.ne',
      ← Real.log_mul (by positivity) hbt.ne', ← Real.log_mul (by norm_num) hFo.ne',
      ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) Q3
  -- entropies
  have hHy := sr2lvcm_H_eq hMo hFo
  have hG := sr2lvcm_gibbs hA.le hB.le hMo hFo
  rw [← hnd, Real.log_div hn.ne' hMo.ne', Real.log_div hn.ne' hFo.ne'] at hHy hG
  obtain ⟨lP, hlP⟩ : ∃ x : ℝ, x = log n - log Mo - log (1 + b * t) := ⟨_, rfl⟩
  obtain ⟨lQ, hlQ⟩ : ∃ x : ℝ, x = log n - log Fo - log (1 + t) + log t := ⟨_, rfl⟩
  have eY : sr2lvcmH Mo Fo - Mo * log (1 + b * t) - Fo * (log (1 + t) - log t) =
      Mo * lP + Fo * lQ := by rw [hHy, hlP, hlQ]; ring
  have eX : sr2lvcmH A B - A * log (1 + b * t) - B * (log (1 + t) - log t) ≤
      A * lP + B * lQ := by
    have e : A * lP + B * lQ = A * (log n - log Mo) + B * (log n - log Fo) -
        A * log (1 + b * t) - B * (log (1 + t) - log t) := by rw [hlP, hlQ]; ring
    rw [e]; linarith
  rw [eY]
  have hQP : lQ - lP ≤ log 2 - log b := by rw [hlP, hlQ]; linarith
  have hP1 : lP ≤ 2 * log 2 - log b := by rw [hlP]; linarith
  have hP2 : -(2 * log 2) ≤ lP := by rw [hlP]; linarith
  -- δ₁ lP − δ₂ lQ = δ₂ (lP − lQ) + (δ₁ − δ₂) lP
  obtain ⟨δ₂, hδ₂⟩ : ∃ x : ℝ, x = B - Fo := ⟨_, rfl⟩
  have hδ₂0 : (d : ℝ) ≤ δ₂ := by rw [hδ₂]; linarith
  have hδ₂1 : δ₂ ≤ d + 2 := by rw [hδ₂]; linarith
  have hL : 0 ≤ log 2 - log b := by linarith
  have k1 : δ₂ * (lQ - lP) ≤ δ₂ * (log 2 - log b) :=
    mul_le_mul_of_nonneg_left hQP (by linarith)
  have k2 : δ₂ * (log 2 - log b) ≤ (d + 2) * (log 2 - log b) :=
    mul_le_mul_of_nonneg_right hδ₂1 hL
  have k3 : -(3 * (2 * log 2 - log b)) ≤ ((Mo : ℝ) - A - δ₂) * lP := by
    have h1 : -3 ≤ (Mo : ℝ) - A - δ₂ := by rw [hδ₂]; linarith
    have h2 : (Mo : ℝ) - A - δ₂ ≤ 1 := by rw [hδ₂]; linarith
    rcases le_or_gt 0 lP with h | h
    · have := mul_le_mul_of_nonneg_right h1 h
      linarith
    · have := mul_le_mul_of_nonpos_right h2 h.le
      linarith
  have e : Mo * lP + Fo * lQ - (A * lP + B * lQ) =
      -(δ₂ * (lQ - lP)) + ((Mo : ℝ) - A - δ₂) * lP := by
    rw [hδ₂]; ring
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
# Shared-rows 2.8532298: the projected section mean against χ (`ModSr2LayVisKindProjRestPeSec`)

Prefix `sr2lvkpzs`. **The analytic step of the projected `pe`.** A projected copy at scale
`a = M/c` has section mean `sec(Mo, Fo, u)` (`sr2lvkpteSec`: two uniform `Fo`-subsets of
`Mo + Fo` slots), where
* `Mo = LA − ac = ⌊a(M̄ + e)⌋ − ⌊a e⌋ + δ` (so `a M̄ + δ − 1 ≤ Mo ≤ a M̄ + δ + 1`);
* `Fo = LB + ac = ⌊a(o − e)⌋ + ⌊a e⌋ − δ` (so `a o − δ − 2 ≤ Fo ≤ a o − δ`);
* `M̄ = R − m`, `δ = sr2lvkpDelta` (`sr2lvkprk_ac`: `ac + δ = ⌊a e⌋`, `sr2lvkpl_lab`).
Here `d = δ`, and `16 d + 64 ≤ a σ ≤ a M̄, a o` (`sr2lvkp_big_four`, `Sr2VisCoreOK.n_pos`/`menu`).

`sr2lvkpzs_sec_le`: `sec ≤ 2^{−a χ(M̄, o, u) + (1 + u) d + log₂(Mo + Fo + 1) + 16}`.

Proof sketch:
* `sr2lvcm_pair_le` at `z = srChiZ M̄ o u` and `b = 2^{−u}`, with `|subs| = C(Mo+Fo, Fo)`.
  Together with `C(n, F) ≥ 2^{n h(F/n)}/(n+1)`, this gives `log₂ sec ≤ −g(Mo, Fo) + log₂(n+1)`,
  where `g(M, F) = H(M, F) − M log₂(1+bz) − F log₂((1+z)/z)`.
* `g` is concave and 1-homogeneous in `(M, F)`, so `g(y) ≥ a g(M̄, o) + ∇g(y)·(y − a(M̄, o))`.
* `srChi_sound` / `sr2lvcm_chi_nat`: `χ ≤ g(M̄, o)`.
* The `±δ` shift costs `δ log₂(Mo z (1+bz) / (Fo (1+z)))`. That is `≤ (u + 0.2) δ`, because
  `z` (rounded down from the root of `F(1+b'z) = M b' z (1+z)`, `b' = srFactor u ≥ b`) gives a
  ratio `≤ 2^u · 17/15`.
* The `O(1)` floor errors cost `≤ 3 (u + 1)` bits.
* For `u = 0`: `χ = 0` and `sec ≤ 1`.

As proved (`ModSr2LayVisKindProjRestPeSecLem`): the tilt is the *exact* optimum `t` for
`(M̄, o)` at `b = 2^{−u}` (not `srChiZ`, which only enters through `χ ≤ g(M̄, o; srChiZ) ≤
g(M̄, o; t)`), and the constants are `(d + 2) log₂(2/b) + 3 log₂(4/b) ≤ (1 + u) d + 13`.
-/

namespace APSPResearch.Modular.SharedRows

/-- **The projected section mean against `χ`.** -/
theorem sr2lvkpzs_sec_le {Mo Fo d : ℕ} {Mb o u : ℚ} {a : ℝ} (hMb : 0 < Mb) (ho : 0 < o)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hpre : 0 < u → 0 < srChiZ Mb o u 0) (ha : 0 < a)
    (hM1 : a * Mb + d - 1 ≤ Mo) (hM2 : (Mo : ℝ) ≤ a * Mb + d + 1)
    (hF1 : a * o - d - 2 ≤ Fo) (hF2 : (Fo : ℝ) ≤ a * o - d)
    (hdM : 16 * (d : ℝ) + 64 ≤ a * Mb) (hdo : 16 * (d : ℝ) + 64 ≤ a * o) :
    sr2lvkpteSec Mo Fo u ≤
      (2 : ℝ) ^ (-(a * (srChi Mb o u 0 : ℝ)) + (1 + (u : ℝ)) * d +
        Real.logb 2 ((Mo : ℝ) + Fo + 1) + 16) := by
  have hMbR : (0 : ℝ) < Mb := by exact_mod_cast hMb
  have hoR : (0 : ℝ) < o := by exact_mod_cast ho
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hl2ne := hl2.ne'
  have hn1 : (0 : ℝ) < (Mo : ℝ) + Fo + 1 := by positivity
  have hlog1 : 0 ≤ Real.logb 2 ((Mo : ℝ) + Fo + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith [(Mo.cast_nonneg : (0 : ℝ) ≤ Mo),
      (Fo.cast_nonneg : (0 : ℝ) ≤ Fo)])
  rcases hu0.lt_or_eq with hu | hu
  · -- the tilted bound
    have huR : (0 : ℝ) < u := by exact_mod_cast hu
    have hu1R : (u : ℝ) ≤ 1 := by exact_mod_cast hu1
    set b := (2 : ℝ) ^ (-(u : ℝ)) with hbdef
    have hb0 : 0 < b := by positivity
    have hb1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hlogb : Real.log b = -(u : ℝ) * Real.log 2 := Real.log_rpow (by norm_num) _
    obtain ⟨t, ht, hroot⟩ := sr2lvkpzs_root hMbR hoR hb0
    have hz := hpre hu
    have hzR : (0 : ℝ) < (srChiZ Mb o u 0 : ℝ) := by exact_mod_cast hz
    have hchi := sr2lvcm_chi_nat hu hMb ho hz
    rw [Real.log_div (by positivity) hzR.ne', ← hbdef] at hchi
    have hopt := sr2lvkpzs_opt hMbR hoR hb0 hb1 ht hzR hroot
    have hgx : (srChi Mb o u 0 : ℝ) * Real.log 2 ≤ sr2lvcmH Mb o - Mb * Real.log (1 + b * t) -
        o * (Real.log (1 + t) - Real.log t) := by linarith
    have hgxa := mul_le_mul_of_nonneg_left hgx ha.le
    have hscale : a * (sr2lvcmH Mb o - Mb * Real.log (1 + b * t) -
        o * (Real.log (1 + t) - Real.log t)) = sr2lvcmH (a * Mb) (a * o) -
        a * Mb * Real.log (1 + b * t) - a * o * (Real.log (1 + t) - Real.log t) := by
      rw [sr2lvcm_H_smul ha.le]; ring
    have hroot' : a * o * (1 + b * t) = a * Mb * b * t * (1 + t) := by
      linear_combination a * hroot
    have hgap := sr2lvkpzs_gap hb0 hb1 ht hroot' hM1 hM2 hF1 hF2 hdM hdo
    have hsec := sr2lvkpzs_sec_exp Mo Fo u ht
    rw [← hbdef] at hsec
    have hexp : Mo * Real.log (1 + b * t) + Fo * (Real.log (1 + t) - Real.log t) -
        sr2lvcmH Mo Fo ≤ (-(a * (srChi Mb o u 0 : ℝ)) + (1 + (u : ℝ)) * d + 16) * Real.log 2 := by
      rw [hlogb] at hgap
      have k : ((d : ℝ) + 2) * (Real.log 2 - -(u : ℝ) * Real.log 2) +
          3 * (2 * Real.log 2 - -(u : ℝ) * Real.log 2) ≤
          ((1 + (u : ℝ)) * d + 16) * Real.log 2 := by nlinarith
      nlinarith
    have htarget : (2 : ℝ) ^ (-(a * (srChi Mb o u 0 : ℝ)) + (1 + (u : ℝ)) * d +
        Real.logb 2 ((Mo : ℝ) + Fo + 1) + 16) = ((Mo : ℝ) + Fo + 1) *
          Real.exp ((-(a * (srChi Mb o u 0 : ℝ)) + (1 + (u : ℝ)) * d + 16) * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have e : Real.log 2 * (-(a * (srChi Mb o u 0 : ℝ)) + (1 + (u : ℝ)) * d +
          Real.logb 2 ((Mo : ℝ) + Fo + 1) + 16) = Real.log ((Mo : ℝ) + Fo + 1) +
            (-(a * (srChi Mb o u 0 : ℝ)) + (1 + (u : ℝ)) * d + 16) * Real.log 2 := by
        unfold Real.logb; field_simp; ring
      rw [e, Real.exp_add, Real.exp_log hn1]
    rw [htarget]
    refine hsec.trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hn1.le
  · -- `u = 0`: the mean is `1`
    subst hu
    have h0 : srChi Mb o 0 0 = 0 := by simp [srChi]
    rw [h0]
    have hs : sr2lvkpteSec Mo Fo 0 ≤ 1 := by
      have hc : (0 : ℝ) < ((sr2lvmSubs Mo Fo).card : ℝ) ^ 2 := by
        have := sr2lvmSubs_card_pos Mo Fo; positivity
      unfold sr2lvkpteSec sr2lvkpteF
      rw [div_le_one hc]
      simp [sq]
    refine hs.trans (Real.one_le_rpow (by norm_num) ?_)
    push_cast
    nlinarith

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
# Shared-rows 2.8532298: one projected cell against χ (`ModSr2LayVisKindProjRestPeFacC`)

Prefix `sr2lvkpzk`. Step 4 of the projected `pe_final`: for a projected block `g` and an
alternative `α`, the mean of the dyadic cell factors of one cell (summed over the target chunk
and both strings, divided by `2^{2 ac + yc}`) is at most `2^{−a χ(R − m, o, u) + 3 δ + 20}`,
`a = MB / c` (`sr2lvkpzk_cell`). It combines
* the cell mean `sr2lvkpzc_cell`: `≤ 4 sec + 2 (log₂(2 |us| 2^{yc+ac}) + 2) 2^{−(yc+ac)}`;
* `sr2lvkpzs_sec_le` (`sec ≤ 2^{−a χ + (1+u) δ + log₂(LA + LB + 1) + 16}`, `LA + LB + 1 ≤ 2^{δ+1}`);
* the menu margin `y + extra − χ ≥ σ` with `yc + ac ≥ a (y + extra) − δ − 2` and
  `32 δ + 2 log₂(na + 1) + 192 ≤ a σ` (`sr2lvkpBig`), for the second term.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Cell

variable {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}

/-- The kE bounds: `LA + LB + 1 ≤ 2^{δ+1}` and `yc + ac ≤ 2^{δ+1}`. -/
theorem sr2lvkpzk_kE (g : ℕ) :
    (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1 + 1 ≤ 2 ^ (sr2lvkpDelta L W g + 1) ∧
      sr2lvkpYc L W g + sr2lvkpAc L W g ≤ 2 ^ (sr2lvkpDelta L W g + 1) := by
  have h2 := sr2lvkpl_two_kE_lt (sr2lvkpKE L W g)
  have hδ : sr2lvkpDelta L W g = Nat.log 2 (sr2lvkpKE L W g) + 2 := rfl
  have hk : sr2lvkpKE L W g =
      ((sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1 + (sr2lvkpLAB L W g).2.2) / 4 + 16 := rfl
  have hY : sr2lvkpYc L W g ≤ (sr2lvkpLAB L W g).2.2 := by
    unfold sr2lvkpYc; exact (min_le_right _ _).trans (by omega)
  have hA : sr2lvkpAc L W g ≤ (sr2lvkpLAB L W g).1 := by unfold sr2lvkpAc; exact min_le_left _ _
  rw [← hδ] at h2
  rw [pow_succ]
  constructor <;> omega

variable (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {g : ℕ} (h : g < L.nb)
  (hP : sr2lvkpIsP L W g = true)
include hW hBig hP

/-- The cell numbers of a projected block against `a = MB / c` (rational). -/
theorem sr2lvkpzk_bits {b : Sr2Projection} (hb : (W ⟨g, h⟩).proj = some b) :
    (sr2lvkpMB L W : ℚ) * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m) / sr2lvkpCq L g) +
        (sr2lvkpDelta L W g : ℚ) - 1 ≤ (((sr2lvkpLAB L W g).1 - sr2lvkpAc L W g : ℕ) : ℚ) ∧
      (((sr2lvkpLAB L W g).1 - sr2lvkpAc L W g : ℕ) : ℚ) ≤
        (sr2lvkpMB L W : ℚ) * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m) / sr2lvkpCq L g) +
          (sr2lvkpDelta L W g : ℚ) + 1 ∧
      (sr2lvkpMB L W : ℚ) * ((W ⟨g, h⟩).o / sr2lvkpCq L g) - (sr2lvkpDelta L W g : ℚ) - 2 ≤
        ((sr2lvkpFc L W g : ℕ) : ℚ) ∧
      ((sr2lvkpFc L W g : ℕ) : ℚ) ≤
        (sr2lvkpMB L W : ℚ) * ((W ⟨g, h⟩).o / sr2lvkpCq L g) - (sr2lvkpDelta L W g : ℚ) ∧
      (sr2lvkpMB L W : ℚ) * ((b.y + b.extra) / sr2lvkpCq L g) - (sr2lvkpDelta L W g : ℚ) - 2 ≤
        ((sr2lvkpYc L W g + sr2lvkpAc L W g : ℕ) : ℚ) := by
  obtain ⟨b', hb', hd⟩ := sr2lvkpl_isP L W h hP
  have hbb : b' = b := Option.some.inj (hb'.symm.trans hb)
  subst hbb
  have hc := sr2lvkpl_cq_pos L W hBig h hP
  have hLAB : sr2lvkpLAB L W g = _ := sr2lvkpl_lab L W h hb' hd (sr2lvkpMB L W)
  have hac := sr2lvkprk_ac hW hBig h hP hb' hd
  have hyc := sr2lvkprd_yc_eq hW hBig h hP
  rw [sr2lvkpBits, sr2lvkpl_ya L W h hb', sr2lvkpl_bits L h] at hyc
  obtain ⟨-, hy, he, hoe, -, -⟩ := (hW ⟨g, h⟩).menu b' hb'
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hRm : sr2LSlack ≤ (L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m := (hW ⟨g, h⟩).n_pos
  set M : ℚ := (sr2lvkpMB L W : ℚ)
  set cq := sr2lvkpCq L g
  set Mb := (L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m
  set o := (W ⟨g, h⟩).o
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have nn : ∀ x : ℚ, 0 ≤ x → 0 ≤ M * (x / cq) := fun x hx => mul_nonneg hM (div_nonneg hx hc.le)
  have fl1 : ∀ x : ℚ, 0 ≤ x → ((⌊x⌋₊ : ℕ) : ℚ) ≤ x := fun x hx => Nat.floor_le hx
  have fl2 : ∀ x : ℚ, x < ((⌊x⌋₊ : ℕ) : ℚ) + 1 := fun x => Nat.lt_floor_add_one x
  have hA : sr2lvkpAc L W g ≤ (sr2lvkpLAB L W g).1 := by unfold sr2lvkpAc; exact min_le_left _ _
  have hLA : ((sr2lvkpLAB L W g).1 : ℚ) = (⌊M * ((Mb + b'.extra) / cq)⌋₊ : ℚ) := by rw [hLAB]
  have hLB : ((sr2lvkpLAB L W g).2.1 : ℚ) = (⌊M * ((o - b'.extra) / cq)⌋₊ : ℚ) := by rw [hLAB]
  have hac' : (sr2lvkpAc L W g : ℚ) + (sr2lvkpDelta L W g : ℚ) =
      (⌊M * (b'.extra / cq)⌋₊ : ℚ) := by exact_mod_cast hac
  have hyc' : (sr2lvkpYc L W g : ℚ) = (⌊M * (b'.y / cq)⌋₊ : ℚ) := by exact_mod_cast hyc
  have hfc : sr2lvkpFc L W g = (sr2lvkpLAB L W g).2.1 + sr2lvkpAc L W g := rfl
  have e1 : M * ((Mb + b'.extra) / cq) = M * (Mb / cq) + M * (b'.extra / cq) := by ring
  have e2 : M * ((o - b'.extra) / cq) = M * (o / cq) - M * (b'.extra / cq) := by ring
  have e3 : M * ((b'.y + b'.extra) / cq) = M * (b'.y / cq) + M * (b'.extra / cq) := by ring
  have a1 := fl1 _ (nn (Mb + b'.extra) (by linarith))
  have a2 := fl2 (M * ((Mb + b'.extra) / cq))
  have b1 := fl1 _ (nn (o - b'.extra) (by linarith))
  have b2 := fl2 (M * ((o - b'.extra) / cq))
  have c1 := fl1 _ (nn b'.extra (by linarith))
  have c2 := fl2 (M * (b'.extra / cq))
  have d2 := fl2 (M * (b'.y / cq))
  rw [e1] at a1 a2 hLA
  rw [e2] at b1 b2 hLB
  rw [Nat.cast_sub hA, hfc, Nat.cast_add, Nat.cast_add, e3]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- **One projected cell against χ.** -/
theorem sr2lvkpzk_cell {S : Sr2NodeSpec} (hL : Sr2LaySpecOK S L) {α : ℕ} (hα : α < L.na 0)
    (ch₁ : ℕ) :
    (∑ ch₂ ∈ range (2 ^ sr2lvkpYc L W g), ∑ s₁ ∈ range (2 ^ sr2lvkpAc L W g),
        ∑ s₂ ∈ range (2 ^ sr2lvkpAc L W g),
          ((sr2lvkpCF (L.alt ⟨g, h⟩ 0 α).u
            (sr2lvkpTab L W g ch₁ s₁ \ sr2lvkpTab L W g ch₂ s₂).card : ℚ) : ℝ)) /
        (2 : ℝ) ^ (2 * sr2lvkpAc L W g + sr2lvkpYc L W g) ≤
      (2 : ℝ) ^ (-((sr2lvkpMB L W : ℝ) / (sr2lvkpCq L g : ℝ) *
          (srChi ((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m) (W ⟨g, h⟩).o (L.alt ⟨g, h⟩ 0 α).u 0 : ℝ)) +
        3 * (sr2lvkpDelta L W g : ℝ) + 20) := by
  obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W h hP
  set u := (L.alt ⟨g, h⟩ 0 α).u with hu_def
  have halt := (hW ⟨g, h⟩).alt _ (sr2lvkdi_alt_mem hL hW ⟨g, h⟩ hα)
  obtain ⟨hu0, hu1, -, hpre⟩ := halt
  obtain ⟨-, hy, he, hoe, -, hmenu⟩ := (hW ⟨g, h⟩).menu b hb
  have hχ := hmenu _ (sr2lvkdi_alt_mem hL hW ⟨g, h⟩ hα)
  have hus : u ∈ sr2lvkpUsP L g := by
    unfold sr2lvkpUsP sr2lvkpUs
    rw [mem_filter, dif_pos h]
    exact ⟨mem_image.2 ⟨α, mem_range.2 hα, rfl⟩, hu0⟩
  have hc := sr2lvkpl_cq_pos L W hBig h hP
  obtain ⟨hM1, hM2, hF1, hF2, hX⟩ := sr2lvkpzk_bits hW hBig h hP hb
  obtain ⟨hk1, hk2⟩ := sr2lvkpzk_kE (L := L) (W := W) g
  have hB0 := (hBig g h hP).2
  have eδ : (sr2lvkpDeltaAt L W (sr2lvkpMB L W) g : ℚ) = (sr2lvkpDelta L W g : ℚ) := rfl
  rw [eδ] at hB0
  have hB : (16 * (sr2lvkpDelta L W g : ℚ) + 2 * Nat.log 2 (L.na 0 + 1) + 64 : ℚ) ≤
      (sr2lvkpMB L W : ℚ) * (sr2LSlack / sr2lvkpCq L g) := by
    have : (0 : ℚ) ≤ (sr2lvkpDelta L W g : ℚ) := Nat.cast_nonneg _
    linarith
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hRm : sr2LSlack ≤ (L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m := (hW ⟨g, h⟩).n_pos
  -- names
  set M : ℚ := (sr2lvkpMB L W : ℚ)
  set cq := sr2lvkpCq L g
  set Mb := (L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m
  set o := (W ⟨g, h⟩).o
  set χ := srChi Mb o u 0
  set δ := sr2lvkpDelta L W g
  set A := sr2lvkpAc L W g
  set Y := sr2lvkpYc L W g
  set LA := (sr2lvkpLAB L W g).1
  set ℓ := Nat.log 2 (L.na 0 + 1)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hMσ : M * (sr2LSlack / cq) ≤ M * (Mb / cq) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hRm hc.le) hM
  have hMσo : M * (sr2LSlack / cq) ≤ M * (o / cq) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hc.le) hM
  -- real versions
  set a : ℝ := (sr2lvkpMB L W : ℝ) / (cq : ℝ)
  have hδ0 : (0 : ℚ) ≤ (δ : ℚ) := Nat.cast_nonneg _
  have hℓ0q : (0 : ℚ) ≤ (ℓ : ℚ) := Nat.cast_nonneg _
  have hxpos : (0 : ℚ) < M * (sr2LSlack / cq) := by linarith
  have hM0 : (0 : ℚ) < M := by
    rcases hM.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at hxpos; exact absurd hxpos (lt_irrefl 0)
  have ha0 : 0 < a := by
    have h1' : (0 : ℚ) < (sr2lvkpMB L W : ℚ) := hM0
    have h1 : (0 : ℝ) < (sr2lvkpMB L W : ℝ) := by exact_mod_cast h1'
    have h2 : (0 : ℝ) < (cq : ℝ) := by exact_mod_cast hc
    exact div_pos h1 h2
  have hcast : ∀ x : ℚ, ((M * (x / cq) : ℚ) : ℝ) = a * (x : ℝ) := fun x => by
    simp only [a, M]; push_cast; ring
  have tr : ∀ {p q : ℚ}, p ≤ q → (p : ℝ) ≤ (q : ℝ) := fun h => Rat.cast_le.2 h
  have r1 : a * (Mb : ℝ) + (δ : ℝ) - 1 ≤ ((LA - A : ℕ) : ℝ) := by
    have := tr hM1
    rw [Rat.cast_sub, Rat.cast_add, hcast, Rat.cast_natCast, Rat.cast_one, Rat.cast_natCast] at this
    exact this
  have r2 : ((LA - A : ℕ) : ℝ) ≤ a * (Mb : ℝ) + (δ : ℝ) + 1 := by
    have := tr hM2
    rw [Rat.cast_add, Rat.cast_add, hcast, Rat.cast_natCast, Rat.cast_one, Rat.cast_natCast] at this
    exact this
  have r3 : a * (o : ℝ) - (δ : ℝ) - 2 ≤ (sr2lvkpFc L W g : ℝ) := by
    have := tr hF1
    rw [Rat.cast_sub, Rat.cast_sub, hcast, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_natCast] at this
    exact this
  have r4 : (sr2lvkpFc L W g : ℝ) ≤ a * (o : ℝ) - (δ : ℝ) := by
    have := tr hF2
    rw [Rat.cast_sub, hcast, Rat.cast_natCast, Rat.cast_natCast] at this
    exact this
  have r5 : 16 * (δ : ℝ) + 64 ≤ a * (Mb : ℝ) := by
    have := tr (show (16 * (δ : ℚ) + 64) ≤ M * (Mb / cq) by linarith)
    rw [hcast] at this
    push_cast at this
    exact this
  have r6 : 16 * (δ : ℝ) + 64 ≤ a * (o : ℝ) := by
    have := tr (show (16 * (δ : ℚ) + 64) ≤ M * (o / cq) by linarith)
    rw [hcast] at this
    push_cast at this
    exact this
  have hMb0 : 0 < Mb := by linarith
  have ho0 : 0 < o := by linarith
  have hpre' : 0 < u → 0 < srChiZ Mb o u 0 := fun h' => (hpre h').2 (ne_of_gt ho0)
  -- the section mean
  have hsec := sr2lvkpzs_sec_le (Mo := LA - A) (Fo := sr2lvkpFc L W g) (d := δ)
    hMb0 ho0 hu0 hu1 hpre' ha0 r1 r2 r3 r4 r5 r6
  -- the section mean against `2^{−aχ + 3δ + 17}`
  set D : ℝ := (δ : ℝ)
  set c : ℝ := a * (χ : ℝ)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hA_le : A ≤ LA := by unfold A sr2lvkpAc; exact min_le_left _ _
  have hfc : sr2lvkpFc L W g = (sr2lvkpLAB L W g).2.1 + A := rfl
  have hMF : (((LA - A : ℕ) : ℝ) + (sr2lvkpFc L W g : ℝ) + 1) ≤ (2 : ℝ) ^ (D + 1) := by
    have h' : (LA - A) + sr2lvkpFc L W g + 1 ≤ 2 ^ (δ + 1) := by rw [hfc]; omega
    have : (((LA - A) + sr2lvkpFc L W g + 1 : ℕ) : ℝ) ≤ ((2 ^ (δ + 1) : ℕ) : ℝ) := by
      exact_mod_cast h'
    rw [show D + 1 = ((δ + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    push_cast at this ⊢
    linarith
  have hlog : Real.logb 2 (((LA - A : ℕ) : ℝ) + (sr2lvkpFc L W g : ℝ) + 1) ≤ D + 1 :=
    (Real.logb_le_iff_le_rpow (by norm_num) (by
      have : (0 : ℝ) ≤ ((LA - A : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (sr2lvkpFc L W g : ℝ) := Nat.cast_nonneg _
      linarith)).2 hMF
  have hu1R : (u : ℝ) ≤ 1 := by exact_mod_cast hu1
  have hu0R : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu0
  have hsec' : sr2lvkpteSec (LA - A) (sr2lvkpFc L W g) u ≤ (2 : ℝ) ^ (-c + 3 * D + 17) := by
    refine hsec.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have : (1 + (u : ℝ)) * D ≤ 2 * D := mul_le_mul_of_nonneg_right (by linarith) hD0
    linarith
  -- the cell mean
  have hcell := sr2lvkpzc_cell L W g hus ch₁
  set us := sr2lvkpUsP L g
  set Kr : ℝ := ((2 ^ Y * 2 ^ A : ℕ) : ℝ)
  set Xr : ℝ := ((Y + A : ℕ) : ℝ)
  have hK : Kr = (2 : ℝ) ^ Xr := by
    simp only [Kr, Xr]; rw [Real.rpow_natCast]; push_cast; rw [pow_add]
  have hKpos : 0 < Kr := by rw [hK]; exact Real.rpow_pos_of_pos two_pos _
  set sec := sr2lvkpteSec ((sr2lvkpLAB L W g).1 - A) (sr2lvkpFc L W g) u
  set Lg := Real.logb 2 (2 * (us.card : ℝ) * Kr)
  have hsec0 : 0 ≤ sec := sr2lvkpte_sec_nonneg _ _ _
  -- `log₂(2 |us| K) ≤ ℓ + 2 + X`
  have hus1 : 1 ≤ us.card := card_pos.2 ⟨u, hus⟩
  have husle : us.card ≤ L.na 0 := by
    unfold us sr2lvkpUsP sr2lvkpUs
    rw [dif_pos h]
    exact (card_filter_le _ _).trans (card_image_le.trans (by simp))
  have husℓ : (us.card : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) + 1) := by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (L.na 0 + 1)
    have : us.card ≤ 2 ^ (ℓ + 1) := by simp only [ℓ]; omega
    rw [show (ℓ : ℝ) + 1 = ((ℓ + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact_mod_cast this
  have hLg : Lg ≤ (ℓ : ℝ) + 2 + Xr := by
    have hc0 : (us.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hcp : (0 : ℝ) < (us.card : ℝ) := Nat.cast_pos.2 (by omega)
    simp only [Lg]
    rw [Real.logb_mul (mul_ne_zero two_ne_zero hc0) hKpos.ne', Real.logb_mul (by norm_num) hc0,
      Real.logb_self_eq_one (by norm_num), hK, Real.logb_rpow (by norm_num) (by norm_num)]
    have := (Real.logb_le_iff_le_rpow (by norm_num) hcp).2 husℓ
    linarith
  -- `yc + ac ≥ aχ + aσ − δ − 2`
  set x : ℝ := ((M * (sr2LSlack / cq) : ℚ) : ℝ)
  have hXr : c + x - D - 2 ≤ Xr := by
    have hq : M * (χ / cq) + M * (sr2LSlack / cq) - (δ : ℚ) - 2 ≤ ((Y + A : ℕ) : ℚ) := by
      have : M * (χ / cq) + M * (sr2LSlack / cq) ≤ M * ((b.y + b.extra) / cq) := by
        rw [← mul_add, ← add_div]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hc.le) hM
      linarith
    have hq' : ((M * (χ / cq) + M * (sr2LSlack / cq) - (δ : ℚ) - 2 : ℚ) : ℝ) ≤
        (((Y + A : ℕ) : ℚ) : ℝ) := by exact_mod_cast hq
    push_cast at hq'
    have e1 := hcast χ
    push_cast at e1
    simp only [c, x, Xr, D]
    push_cast
    linarith
  have hBr : 16 * D + 2 * (ℓ : ℝ) + 64 ≤ x := by
    have h' := tr hB
    simp only [x, D]
    convert h' using 1
    push_cast; ring
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hXup : Xr ≤ (2 : ℝ) ^ (D + 1) := by
    rw [show D + 1 = ((δ + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    show ((Y + A : ℕ) : ℝ) ≤ _
    exact_mod_cast hk2
  have hpx : (2 : ℝ) ^ (-x) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hℓx : (ℓ : ℝ) * (2 : ℝ) ^ (-x) ≤ 1 := by
    have h1 : (ℓ : ℝ) ≤ (2 : ℝ) ^ (ℓ : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (2 : ℝ) ^ (ℓ : ℝ) ≤ (2 : ℝ) ^ x :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ x * (2 : ℝ) ^ (-x) = 1 := by
      rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ (-x) := (Real.rpow_pos_of_pos two_pos _).le
    calc (ℓ : ℝ) * (2 : ℝ) ^ (-x) ≤ (2 : ℝ) ^ x * (2 : ℝ) ^ (-x) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) h4
      _ = 1 := h3
  have h5 : 5 + (2 : ℝ) ^ (D + 1) ≤ (2 : ℝ) ^ (D + 3) := by
    have e : (2 : ℝ) ^ (D + 3) = 4 * (2 : ℝ) ^ (D + 1) := by
      rw [show D + 3 = (D + 1) + 2 by ring, Real.rpow_add (by norm_num)]
      norm_num; ring
    have : (2 : ℝ) ≤ (2 : ℝ) ^ (D + 1) := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show (1 : ℝ) ≤ D + 1 by linarith)
      rwa [Real.rpow_one] at this
    rw [e]; linarith
  -- the second term
  set E : ℝ := -c + 3 * D + 19
  have hT2 : 2 * (Lg + 2) / Kr ≤ (2 : ℝ) ^ E := by
    have hden : (2 : ℝ) ^ (c + x - D - 2) ≤ Kr := by
      rw [hK]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hXr
    have hnum : 0 ≤ 2 * ((ℓ : ℝ) + 4 + Xr) := by
      have : (0 : ℝ) ≤ Xr := Nat.cast_nonneg _
      linarith
    calc 2 * (Lg + 2) / Kr ≤ 2 * ((ℓ : ℝ) + 4 + Xr) / Kr :=
          div_le_div_of_nonneg_right (by linarith) hKpos.le
      _ ≤ 2 * ((ℓ : ℝ) + 4 + Xr) / (2 : ℝ) ^ (c + x - D - 2) :=
          div_le_div_of_nonneg_left hnum (Real.rpow_pos_of_pos two_pos _) hden
      _ = 2 * ((ℓ : ℝ) + 4 + Xr) * (2 : ℝ) ^ (-x) * (2 : ℝ) ^ (-(2 * D) - 17) * (2 : ℝ) ^ E := by
          have eexp : -(c + x - D - 2) = -x + ((-(2 * D) - 17) + E) := by simp only [E]; ring
          rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num), eexp, Real.rpow_add two_pos,
            Real.rpow_add two_pos]
          ring
      _ ≤ 1 * (2 : ℝ) ^ E := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos two_pos _).le
          have hq1 : ((ℓ : ℝ) + 4 + Xr) * (2 : ℝ) ^ (-x) ≤ (2 : ℝ) ^ (D + 3) := by
            have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-x) := (Real.rpow_pos_of_pos two_pos _).le
            have hX0 : (0 : ℝ) ≤ Xr := Nat.cast_nonneg _
            have e : ((ℓ : ℝ) + 4 + Xr) * (2 : ℝ) ^ (-x) =
                (ℓ : ℝ) * (2 : ℝ) ^ (-x) + 4 * (2 : ℝ) ^ (-x) + Xr * (2 : ℝ) ^ (-x) := by ring
            have hXp : Xr * (2 : ℝ) ^ (-x) ≤ Xr := mul_le_of_le_one_right hX0 hpx
            rw [e]
            linarith
          have hq2 : (2 : ℝ) * (2 : ℝ) ^ (D + 3) * (2 : ℝ) ^ (-(2 * D) - 17) ≤ 1 := by
            rw [show (2 : ℝ) * (2 : ℝ) ^ (D + 3) = (2 : ℝ) ^ (D + 4) by
              rw [show D + 4 = (D + 3) + 1 by ring, Real.rpow_add two_pos (D + 3) 1, Real.rpow_one]
              ring, ← Real.rpow_add (by norm_num)]
            exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
          have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * D) - 17) := (Real.rpow_pos_of_pos two_pos _).le
          calc 2 * ((ℓ : ℝ) + 4 + Xr) * (2 : ℝ) ^ (-x) * (2 : ℝ) ^ (-(2 * D) - 17)
              = 2 * (((ℓ : ℝ) + 4 + Xr) * (2 : ℝ) ^ (-x)) * (2 : ℝ) ^ (-(2 * D) - 17) := by ring
            _ ≤ 2 * (2 : ℝ) ^ (D + 3) * (2 : ℝ) ^ (-(2 * D) - 17) := by gcongr
            _ ≤ 1 := hq2
      _ = (2 : ℝ) ^ E := one_mul _
  -- assemble
  have hpow : (2 : ℝ) ^ (2 * A + Y) = (2 : ℝ) ^ A * Kr := by
    simp only [Kr]; push_cast; rw [← pow_add, ← pow_add]; congr 1; ring
  have hA0 : (0 : ℝ) < (2 : ℝ) ^ A := pow_pos two_pos _
  have h4sec : 4 * sec ≤ (2 : ℝ) ^ E := by
    have : (2 : ℝ) ^ E = 4 * (2 : ℝ) ^ (-c + 3 * D + 17) := by
      rw [show E = (-c + 3 * D + 17) + 2 by simp only [E]; ring, Real.rpow_add (by norm_num)]
      norm_num; ring
    rw [this]; linarith
  have hfin : (2 : ℝ) ^ (-c + 3 * D + 20) = 2 * (2 : ℝ) ^ E := by
    rw [show -c + 3 * D + 20 = E + 1 by simp only [E]; ring, Real.rpow_add (by norm_num),
      Real.rpow_one]; ring
  calc _ ≤ (2 : ℝ) ^ A * (2 * (2 * Kr * sec + Lg + 2)) / (2 : ℝ) ^ (2 * A + Y) :=
        div_le_div_of_nonneg_right hcell (pow_pos two_pos _).le
    _ = 4 * sec + 2 * (Lg + 2) / Kr := by
        rw [hpow]; field_simp; ring
    _ ≤ (2 : ℝ) ^ E + (2 : ℝ) ^ E := add_le_add h4sec hT2
    _ = _ := by rw [show -(a * (χ : ℝ)) + 3 * D + 20 = -c + 3 * D + 20 from rfl, hfin]; ring

end Cell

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
# Shared-rows 2.8532298: the projected pair mean, factored (`ModSr2LayVisKindProjRestPeFac`)

Prefix `sr2lvkpzq`.
For a fixed source tag `l₁`, the pair means `Pm(l₁, l₂)` of the
projected local factor `sr2lvkpTq`, summed over all target tags `l₂ < 2^{nK}`, are at most
`2^{nK}` times
* the **dense mean**: `Loss² · 2^{−n mix(score)}` with the dense block score
  `χ(m, f, u) + [unprojected] sec(R − m, o, u)` (`sr2lvkpzqSc`) and the dense cell loss
  `Loss = sr2lvkdiLoss (sr2lvkdGeoOf L W N es)` (`≤ 2^{ε n}` by `sr2lvkdi_loss`);
* times, per projected cell `(s, j, c)` (`t · Kk j` cells of block `j`), the factor
  `2^{−a_j χ(R − m, o, u) + 3 δ_j + 20}` with `a_j = MB / c_j` (`sr2lvkpzq_fac`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The dense block score of alternative `α`: `χ(m, f, u) + sec(R − m, o, u)` for unprojected
blocks and `χ(m, f, u)` for projected ones (their omitted part is in the cell factors). -/
noncomputable def sr2lvkpzqSc (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (α : ℕ)
    (j : Fin L.nb) : ℚ :=
  srChi (W j).m (W j).f (L.alt j 0 α).u 0 +
    if sr2lvkpIsP L W j.val then 0
    else sr2lvcSec ((L.blk j).s.R - (W j).m) (W j).o (L.alt j 0 α).u

/-- The exponent of the projected cell factors: per projected block `j`, `t · Kk j` cells of
`−a_j χ(R − m, o, u) + 3 δ_j + 20` bits each, `a_j = MB / c_j`. -/
noncomputable def sr2lvkpzqCellExp (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (α : ℕ) : ℝ :=
  ∑ j : Fin L.nb, if sr2lvkpIsP L W j.val then
    ((sr2lvkpT L W η N es * sr2lvkpKk L W η N es j.val : ℕ) : ℝ) *
      (-((sr2lvkpMB L W : ℝ) / (sr2lvkpCq L j.val : ℝ) *
          (srChi ((L.blk j).s.R - (W j).m) (W j).o (L.alt j 0 α).u 0 : ℝ)) +
        3 * (sr2lvkpDelta L W j.val : ℝ) + 20)
  else 0

/-- The per-cell exponent of group `g` (`0` outside `nb`). -/
noncomputable def sr2lvkpzqE (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (α g : ℕ) : ℝ :=
  if h : g < L.nb then
    -((sr2lvkpMB L W : ℝ) / (sr2lvkpCq L g : ℝ) *
        (srChi ((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m) (W ⟨g, h⟩).o (L.alt ⟨g, h⟩ 0 α).u 0 : ℝ)) +
      3 * (sr2lvkpDelta L W g : ℝ) + 20
  else 0

theorem sr2lvkpzq_E_fin (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (α : ℕ) (j : Fin L.nb) :
    sr2lvkpzqE L W α j.val =
      -((sr2lvkpMB L W : ℝ) / (sr2lvkpCq L j.val : ℝ) *
          (srChi ((L.blk j).s.R - (W j).m) (W j).o (L.alt j 0 α).u 0 : ℝ)) +
        3 * (sr2lvkpDelta L W j.val : ℝ) + 20 :=
  dif_pos j.2

/-- The cell exponent as a sum over the cells. -/
theorem sr2lvkpzq_cellExp (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (α : ℕ) :
    ∑ q ∈ sr2lvkpzxCells L W η N es, sr2lvkpzqE L W α q.2.1 = sr2lvkpzqCellExp L W η N es α := by
  unfold sr2lvkpzxCells sr2lvkpzqCellExp
  rw [sr2lvkpzx_cells_sum]
  have e : ∀ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
      ((sr2lvkpT L W η N es * sr2lvkpKk L W η N es j.val : ℕ) : ℝ) *
        (-((sr2lvkpMB L W : ℝ) / (sr2lvkpCq L j.val : ℝ) *
            (srChi ((L.blk j).s.R - (W j).m) (W j).o (L.alt j 0 α).u 0 : ℝ)) +
          3 * (sr2lvkpDelta L W j.val : ℝ) + 20) else 0) =
      (fun g => if sr2lvkpIsP L W g then
        ∑ _s ∈ range (sr2lvkpT L W η N es), ∑ _c ∈ range (sr2lvkpKk L W η N es g),
          sr2lvkpzqE L W α g else 0) j.val := by
    intro j
    simp only [sum_const, card_range, nsmul_eq_mul, sr2lvkpzq_E_fin]
    push_cast
    split_ifs <;> ring
  rw [Fintype.sum_congr _ _ e]
  exact (Fin.sum_univ_eq_sum_range _ L.nb).symm

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}

/-- **Steps 3–4: the per-chunk factorization.** For every source tag `l₁`,
`Σ_{l₂ < 2^{nK}} Pm(l₁, l₂) ≤ 2^{nK} · Loss² · 2^{−n mix(score)} · 2^{cell exponent}`. -/
theorem sr2lvkpzq_fac (hL : Sr2LaySpecOK S L)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {N : ℕ} {es : List ℕ} (η : ℚ)
    (hdom : S.dom (sr2lvkdXs N es))
    (hchunk : sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK)
    {α : ℕ} (hα : α < L.na 0) (l₁ : ℕ) :
    ∑ l₂ ∈ range (2 ^ (sr2lvkpGd L W N es).nK),
        sr2lvkpePm (sr2lvkpBt L W η N es)
          (fun α l₁ l₂ X₁ X₂ => ((sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℚ) : ℝ)) α l₁ l₂ ≤
      (2 : ℝ) ^ (sr2lvkpGd L W N es).nK *
        (sr2lvkdiLoss (sr2lvkdGeoOf L W N es) ^ 2 *
          Real.exp (-((Nat.log2 N : ℝ) * (L.mix (sr2lvkdXs N es) (sr2lvkpzqSc L W α) : ℝ) *
            Real.log 2))) *
        (2 : ℝ) ^ sr2lvkpzqCellExp L W η N es α := by
  set C := sr2lvkpzxCells L W η N es
  rw [sr2lvkpzx_fac_eq L W η N es hchunk α l₁]
  have hD := sr2lvkpzd_pm hL hW hdom hα
  have hcell : ∀ q ∈ C, (∑ ch ∈ range (2 ^ sr2lvkpYc L W q.2.1),
      ∑ a ∈ range (2 ^ sr2lvkpAc L W q.2.1), ∑ b ∈ range (2 ^ sr2lvkpAc L W q.2.1),
        ((sr2lvkpzxG L W α q (sr2lvkpzfF l₁ (sr2lvkpzxKo L W η N es q) (sr2lvkpYc L W q.2.1))
          ch a b : ℚ) : ℝ)) / (2 : ℝ) ^ (2 * sr2lvkpAc L W q.2.1 + sr2lvkpYc L W q.2.1) ≤
      (2 : ℝ) ^ sr2lvkpzqE L W α q.2.1 := by
    intro q hq
    obtain ⟨-, hg, hP, -⟩ := sr2lvkpzx_mem L W η N es hq
    have hU : sr2lvkpzxU L α q.2.1 = (L.alt ⟨q.2.1, hg⟩ 0 α).u := dif_pos hg
    unfold sr2lvkpzxG
    rw [hU]
    unfold sr2lvkpzqE
    rw [dif_pos hg]
    exact sr2lvkpzk_cell hW hBig hg hP hL hα _
  have hC0 : ∀ q ∈ C, 0 ≤ (∑ ch ∈ range (2 ^ sr2lvkpYc L W q.2.1),
      ∑ a ∈ range (2 ^ sr2lvkpAc L W q.2.1), ∑ b ∈ range (2 ^ sr2lvkpAc L W q.2.1),
        ((sr2lvkpzxG L W α q (sr2lvkpzfF l₁ (sr2lvkpzxKo L W η N es q) (sr2lvkpYc L W q.2.1))
          ch a b : ℚ) : ℝ)) / (2 : ℝ) ^ (2 * sr2lvkpAc L W q.2.1 + sr2lvkpYc L W q.2.1) :=
    fun q _ => div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sr2lvkpz_CF_nonneg _ _) (by positivity)
  have hP := prod_le_prod hC0 hcell
  rw [← Real.rpow_sum_of_pos (by norm_num), sr2lvkpzq_cellExp] at hP
  have hD0 : 0 ≤ (∑ a ∈ range (2 ^ (sr2lvkpGd L W N es).Bt),
      ∑ b ∈ range (2 ^ (sr2lvkpGd L W N es).Bt), ((sr2lvkpzxD L W N es α a b : ℚ) : ℝ)) /
        (((2 ^ (sr2lvkpGd L W N es).Bt : ℕ) : ℝ)) ^ 2 := by
    refine div_nonneg (sum_nonneg fun a _ => sum_nonneg fun b _ => ?_) (by positivity)
    unfold sr2lvkpzxD
    rw [Rat.cast_prod]
    exact prod_nonneg fun j _ => by
      push_cast
      exact mul_nonneg (prod_nonneg fun i _ => sr2lvkpz_CF_nonneg _ _)
        (prod_nonneg fun i _ => sr2lvkpz_CF_nonneg _ _)
  refine mul_le_mul (mul_le_mul_of_nonneg_left hD (by positivity)) hP (prod_nonneg hC0)
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.exp_pos _).le))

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
# Shared-rows 2.8532298: the exponent of the projected moment (`ModSr2LayVisKindProjRestPeExp`)

Prefix `sr2lvkpy`. Step 6 of the projected `pe_final`: the cell exponent of
`sr2lvkpzq_fac` (`sr2lvkpzqCellExp`, `t Kk_j` cells of `−a_j χ_j + 3 δ_j + 20` bits) plus the
excess `E` of the target widths `MF + MO` over `n R` (`sr2lvkpyE`, the weights of
ModSr2LayVisKindProjRestPeWt) is at most
`−n Σ_P λ_j χ_j + Lr σ κ + (Lr − n) Σ_P λ_j (R − m)_j + C`, `κ = 12463/52800 < 1/4`.

Per cell (`sr2lvkpy_cell`, from `sr2lvkpBig` at `64 δ + 384`): target slots plus loss
`(LA − ac) + 3δ + 20 ≤ a (R − m + σ/16)`, `a = M/c`. Summed with the grouping bound
`sr2lvkprf_group`: the cells of block `j` cover `λ_j Lr (R − m + σ/16)`, and the padding cells
cost `Λ Lr/K · Σ_P (R − m + σ/16)/c ≤ Λ Lr σ ρ/4` with `ρ = 833/1320` from the projected
ledger guards (`Sr2lvkpyPad`: `c ≤ 11/10`, `(R − m) ≤ (20/33) c · price`, `χ ≥ 0`) and
`σ/(16c) ≤ price/40` (`sr2lvkprx_price_ge`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. One cell -/

section Cell

variable {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
  (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {g : ℕ} (h : g < L.nb) (hP : sr2lvkpIsP L W g = true)
include hW hBig hP

/-- **One projected cell**: target slots plus the cell loss,
`(LA − ac) + 3δ + 20 ≤ M (R − m + σ/16)/c`. -/
theorem sr2lvkpy_cell :
    (((sr2lvkpLAB L W g).1 - sr2lvkpAc L W g + (3 * sr2lvkpDelta L W g + 20) : ℕ) : ℚ) ≤
      (sr2lvkpMB L W : ℚ) * ((((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m) + sr2LSlack / 16) /
        sr2lvkpCq L g) := by
  obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W h hP
  have hc := sr2lvkpl_cq_pos L W hBig h hP
  have hLAB : sr2lvkpLAB L W g = _ := sr2lvkpl_lab L W h hb hd (sr2lvkpMB L W)
  have hac := sr2lvkprk_ac hW hBig h hP hb hd
  have hle : sr2lvkpAc L W g ≤ (sr2lvkpLAB L W g).1 := by
    unfold sr2lvkpAc; exact min_le_left _ _
  obtain ⟨-, -, he, -, -, -⟩ := (hW ⟨g, h⟩).menu b hb
  have hRm : sr2LSlack ≤ (L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m := (hW ⟨g, h⟩).n_pos
  have hσ := sr2LSlack_pos
  set M : ℚ := (sr2lvkpMB L W : ℚ)
  set cq := sr2lvkpCq L g
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hLA : ((sr2lvkpLAB L W g).1 : ℚ) ≤
      M * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m + b.extra) / cq) := by
    rw [hLAB]; exact Nat.floor_le (mul_nonneg hM (div_nonneg (by linarith) hc.le))
  have hE := Nat.lt_floor_add_one (M * (b.extra / cq))
  have hac' : (sr2lvkpAc L W g : ℚ) + (sr2lvkpDelta L W g : ℚ) =
      (⌊M * (b.extra / cq)⌋₊ : ℚ) := by exact_mod_cast hac
  have hB := (hBig g h hP).2
  change (64 * (sr2lvkpDelta L W g : ℚ) + 2 * Nat.log 2 (L.na 0 + 1) + 384 : ℚ) ≤
    M * (sr2LSlack / cq) at hB
  have hl0 : (0 : ℚ) ≤ Nat.log 2 (L.na 0 + 1) := Nat.cast_nonneg _
  have e1 : M * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m + b.extra) / cq) =
      M * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m) / cq) + M * (b.extra / cq) := by ring
  have e2 : M * ((((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m) + sr2LSlack / 16) / cq) =
      M * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m) / cq) + M * (sr2LSlack / cq) / 16 := by ring
  rw [e2]
  rw [e1] at hLA
  push_cast [Nat.cast_sub hle]
  linarith

end Cell

/-! ## 2. The ledger guards of projected words -/

/-- The projected ledger guards, as used by the exponent: `c ≤ 11/10`,
`(R − m) ≤ (20/33) c · price`, and `χ(R − m, o, u) ≥ 0` at every alternative. -/
def Sr2lvkpyPad (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : Prop :=
  ∀ j : Fin L.nb, sr2lvkpIsP L W j.val = true →
    sr2lvkpCq L j.val ≤ 11 / 10 ∧
    ((((L.blk j).s.R - (W j).m : ℚ)) : ℝ) ≤
      20 / 33 * ((sr2lvkpCq L j.val : ℚ) : ℝ) * (sr2lvkdTy L W j).price ∧
    ∀ α < L.na 0, 0 ≤ srChi ((L.blk j).s.R - (W j).m) (W j).o (L.alt j 0 α).u 0

/-- The padding ratio `ρ = 20/33 + 1/40`. -/
def sr2lvkpyRho : ℚ := 833 / 1320

/-- Per projected block: `(R − m + σ/16)/c ≤ ρ · price`. -/
theorem sr2lvkpy_rho {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) (hpad : Sr2lvkpyPad L W)
    (j : Fin L.nb) (hP : sr2lvkpIsP L W j.val = true) :
    (((((L.blk j).s.R - (W j).m) + sr2LSlack / 16) / sr2lvkpCq L j.val : ℚ) : ℝ) ≤
      ((sr2lvkpyRho : ℚ) : ℝ) * (sr2lvkdTy L W j).price := by
  obtain ⟨-, h2, -⟩ := hpad j hP
  have hpr := sr2lvkprx_price_ge hW j hP
  have hσ := sr2LSlack_pos
  have hcq : (0 : ℚ) < sr2lvkpCq L j.val := by
    rw [sr2lvkpl_cq L j.2]; exact hσ.trans_le (sr2lvkprf_c_ge hW j)
  obtain ⟨b, hb, -⟩ := sr2lvkpl_isP L W j.2 hP
  simp only [Fin.eta] at hb
  obtain ⟨-, -, he, hoe, -, -⟩ := (hW j).menu b hb
  have ho : 2 * sr2LSlack ≤ (W j).o := by linarith
  set c : ℝ := ((sr2lvkpCq L j.val : ℚ) : ℝ)
  have hc : 0 < c := by simp only [c]; exact_mod_cast hcq
  set p := (sr2lvkdTy L W j).price
  have hσR : (0 : ℝ) < ((sr2LSlack : ℚ) : ℝ) := by exact_mod_cast hσ
  have hoR : 2 * ((sr2LSlack : ℚ) : ℝ) ≤ (((W j).o : ℚ) : ℝ) := by exact_mod_cast ho
  have hpr' : 2 * ((((W j).o : ℚ) : ℝ) + ((sr2LSlack : ℚ) : ℝ) / 4) ≤ p * c := by
    have : (((2 * (((W j).o + sr2LSlack / 4) / sr2lvkpCq L j.val)) : ℚ) : ℝ) =
        2 * ((((W j).o : ℚ) : ℝ) + ((sr2LSlack : ℚ) : ℝ) / 4) / c := by
      simp only [c]; push_cast; ring
    rw [this, div_le_iff₀ hc] at hpr
    exact hpr
  have e : (((((L.blk j).s.R - (W j).m) + sr2LSlack / 16) / sr2lvkpCq L j.val : ℚ) : ℝ) =
      (((((L.blk j).s.R - (W j).m : ℚ)) : ℝ) + ((sr2LSlack : ℚ) : ℝ) / 16) / c := by
    simp only [c]; push_cast; ring
  rw [e, div_le_iff₀ hc]
  have hρ : ((sr2lvkpyRho : ℚ) : ℝ) = 20 / 33 + 1 / 40 := by
    unfold sr2lvkpyRho; push_cast; norm_num
  rw [hρ]
  nlinarith

/-! ## 3. The width excess and the bits -/

/-- **The target-width excess** `E = Σ_P t Ks_j (LA − ac)_j − n Σ_P λ_j (R − m)_j`. -/
noncomputable def sr2lvkpyE (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℝ :=
  ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
      ((sr2lvkpT L W η N es * sr2lvkpKs L W η N es j : ℕ) : ℝ) *
        (((sr2lvkpLAB L W j.val).1 - sr2lvkpAc L W j.val : ℕ) : ℝ) else 0) -
    (Nat.log2 N : ℝ) * ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
      ((L.lam (sr2lvkdXs N es) j * ((L.blk j).s.R - (W j).m) : ℚ) : ℝ) else 0)

section Bits

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
  (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ))
  (hBig : sr2lvkpBig L W (sr2lvkpMB L W))
include hL hW hη hdom hN hBig

/-- The excess is nonnegative: the cells cover the targets. -/
theorem sr2lvkpy_E_nonneg : 0 ≤ sr2lvkpyE L W η N es := by
  unfold sr2lvkpyE
  rw [sub_nonneg, mul_sum]
  refine sum_le_sum fun j _ => ?_
  split
  · rename_i hP
    have hl : (0 : ℝ) ≤ ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) := by
      exact_mod_cast hL.lam_nonneg _ hdom j
    have hc := sr2lvkpl_cq_pos L W hBig j.2 hP
    have htg := sr2lvkprk_tgt_ge hW hBig j.2 hP
    simp only [Fin.eta] at htg
    have htgR : ((sr2lvkpMB L W : ℚ) : ℝ) * (((((L.blk j).s.R - (W j).m) : ℚ) : ℝ) /
        ((sr2lvkpCq L j.val : ℚ) : ℝ)) ≤
          (((sr2lvkpLAB L W j.val).1 - sr2lvkpAc L W j.val : ℕ) : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr htg
      push_cast at this ⊢; exact this
    have hcell := sr2lvkprp_cell (n := (Nat.log2 N : ℝ)) (by exact_mod_cast hc) hl
      (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (sr2lvkprf_Lr_ge L hη N)
      (sr2lvkprp_cov hL hW hη hdom hN hBig j hP) (by push_cast at htgR ⊢; exact htgR)
    push_cast at hcell ⊢
    linarith
  · simp

/-- **The target widths**: `MF + MO ≤ n R + E` for the full geometry. -/
theorem sr2lvkpy_width :
    (((sr2lvkpPar L W η N es fun _ => 0).MF + (sr2lvkpPar L W η N es fun _ => 0).MO : ℕ) : ℝ) ≤
      (Nat.log2 N : ℝ) * (((S.st (sr2lvkdXs N es)).R : ℚ) : ℝ) + sr2lvkpyE L W η N es := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set Gd := sr2lvkpGd L W N es
  set t := sr2lvkpT L W η N es
  have hMF : (sr2lvkpPar L W η N es fun _ => 0).MF = ∑ j, Gd.mF j := by
    change Gd.NF - Gd.FF = _
    simp only [Sr2lvkdGeo.NF, Sr2lvkdGeo.FF, Sr2lvkdGeo.wF, Finset.sum_add_distrib]; omega
  have hFO : Gd.FO ≤ Gd.NO := by
    unfold Sr2lvkdGeo.FO Sr2lvkdGeo.NO Sr2lvkdGeo.wO
    exact sum_le_sum fun j _ => Nat.le_add_left _ _
  have hRep : sr2lvkpRepW L W η N es (sr2lvkpFc L W) ≤
      sr2lvkpRepW L W η N es (fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1) := by
    unfold sr2lvkpRepW
    refine sum_le_sum fun g _ => ?_
    split
    · refine Nat.mul_le_mul_left _ ?_
      have : sr2lvkpAc L W g ≤ (sr2lvkpLAB L W g).1 := by
        unfold sr2lvkpAc; exact min_le_left _ _
      show sr2lvkpFc L W g ≤ (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1
      unfold sr2lvkpFc; omega
    · exact le_rfl
  have hle : Gd.FO + t * sr2lvkpRepW L W η N es (sr2lvkpFc L W) ≤
      Gd.NO + t * sr2lvkpRepW L W η N es
        (fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1) :=
    Nat.add_le_add hFO (Nat.mul_le_mul_left _ hRep)
  have hMO : (sr2lvkpPar L W η N es fun _ => 0).MO = (Gd.NO + t * sr2lvkpRepW L W η N es
        (fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1)) -
      (Gd.FO + t * sr2lvkpRepW L W η N es (sr2lvkpFc L W)) := rfl
  have hGd : ((Gd.NO : ℕ) : ℝ) - ((Gd.FO : ℕ) : ℝ) =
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
  have hMOR : (((sr2lvkpPar L W η N es fun _ => 0).MO : ℕ) : ℝ) =
      ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then (0 : ℝ) else
        ((⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ : ℕ) : ℝ)) +
      ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((t * sr2lvkpKs L W η N es j : ℕ) : ℝ) *
          (((sr2lvkpLAB L W j.val).1 - sr2lvkpAc L W j.val : ℕ) : ℝ) else 0) := by
    rw [hMO, Nat.cast_sub hle, Nat.cast_add, Nat.cast_add, sr2lvkprp_repW, sr2lvkprp_repW, ← hGd]
    have : ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((t : ℝ) * (sr2lvkpKs L W η N es j : ℝ)) *
          (((sr2lvkpLAB L W j.val).1 + (sr2lvkpLAB L W j.val).2.1 : ℕ) : ℝ) else 0) -
        ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((t : ℝ) * (sr2lvkpKs L W η N es j : ℝ)) *
          ((sr2lvkpFc L W j.val : ℕ) : ℝ) else 0) =
        ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
          ((t * sr2lvkpKs L W η N es j : ℕ) : ℝ) *
          (((sr2lvkpLAB L W j.val).1 - sr2lvkpAc L W j.val : ℕ) : ℝ) else 0) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      split
      · have hle' : sr2lvkpAc L W j.val ≤ (sr2lvkpLAB L W j.val).1 := by
          unfold sr2lvkpAc; exact min_le_left _ _
        rw [Nat.cast_sub hle']
        unfold sr2lvkpFc
        push_cast; ring
      · simp
    push_cast at this ⊢
    linarith
  -- the dense parts
  have hm : ∀ j, 0 ≤ (W j).m := fun j => by linarith [(hW j).m_pos, sr2LSlack_pos]
  have h1 := sr2lvkdd_floor_sum_le hL hdom n _ hm
  have e1 : ((∑ j, Gd.mF j : ℕ) : ℝ) = ((∑ j, ⌊L.lam xs j * (W j).m * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
  have h2 : ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then (0 : ℝ) else
        ((⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ : ℕ) : ℝ)) ≤
      (n : ℝ) * ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then (0 : ℝ) else
        ((L.lam xs j * ((L.blk j).s.R - (W j).m) : ℚ) : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    split
    · simp
    · have hRm : 0 ≤ (L.blk j).s.R - (W j).m := by linarith [(hW j).n_pos, sr2LSlack_pos]
      have h0 : 0 ≤ L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ) :=
        mul_nonneg (mul_nonneg (hL.lam_nonneg xs hdom j) hRm) (Nat.cast_nonneg _)
      have := Nat.floor_le h0
      have : ((⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ : ℕ) : ℝ) ≤
          ((L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ) : ℚ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢; linarith
  -- R = mix m + mix (R − m)
  have hR : (S.st xs).R = L.mix xs (fun j => (L.blk j).s.R) := by rw [hL.st _ hdom]; rfl
  have hRsplit : (((S.st xs).R : ℚ) : ℝ) = ((L.mix xs fun j => (W j).m : ℚ) : ℝ) +
      ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then (0 : ℝ) else
        ((L.lam xs j * ((L.blk j).s.R - (W j).m) : ℚ) : ℝ)) +
      ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((L.lam xs j * ((L.blk j).s.R - (W j).m) : ℚ) : ℝ) else 0) := by
    rw [hR, add_assoc, ← sum_add_distrib]
    unfold Sr2LaySpec.mix
    push_cast
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split <;> ring
  unfold sr2lvkpyE
  rw [Nat.cast_add, hMF, hMOR, e1, hRsplit]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

/-- `Λ = Σ lam ≤ 11/10` under the guards. -/
theorem sr2lvkpy_Lam_le (hpad : Sr2lvkpyPad L W) :
    ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) ≤ 11 / 10 := by
  have hlam1 := hL.lam_sum (sr2lvkdXs N es) hdom
  have h : ∑ j, sr2lvkpLam L W N es j ≤ ∑ j, L.lam (sr2lvkdXs N es) j * (11 / 10) := by
    refine sum_le_sum fun j _ => ?_
    unfold sr2lvkpLam
    refine mul_le_mul_of_nonneg_left ?_ (hL.lam_nonneg _ hdom j)
    split
    · rename_i hP
      have := (hpad j hP).1
      rw [sr2lvkpl_cq L j.2] at this
      exact this
    · norm_num
  rw [← sum_mul, hlam1, one_mul] at h
  have : ((∑ j, sr2lvkpLam L W N es j : ℚ) : ℝ) ≤ ((11 / 10 : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at this
  exact this

/-- **The bits of the cells and the excess.** -/
theorem sr2lvkpy_bits (hpad : Sr2lvkpyPad L W) {α : ℕ} (hα : α < L.na 0) :
    sr2lvkpzqCellExp L W η N es α + sr2lvkpyE L W η N es ≤
      -(Nat.log2 N : ℝ) * ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
          ((L.lam (sr2lvkdXs N es) j *
            srChi ((L.blk j).s.R - (W j).m) (W j).o (L.alt j 0 α).u 0 : ℚ) : ℝ) else 0) +
        (sr2lvkdLr L η N - Nat.log2 N) * ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
          ((L.lam (sr2lvkdXs N es) j * ((L.blk j).s.R - (W j).m) : ℚ) : ℝ) else 0) +
        sr2lvkdLr L η N * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) +
        (sr2lvkpMB L W : ℝ) * (1 + L.nb) * (((sr2lvkpyRho : ℚ) : ℝ) *
          ∑ j, (sr2lvkdTy L W j).price) := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set t := sr2lvkpT L W η N es
  set M := sr2lvkpMB L W
  set Lr := sr2lvkdLr L η N
  set Q := ∑ j, (sr2lvkdTy L W j).price
  have hσ := sr2LSlack_pos
  have hσR : (0 : ℝ) < ((sr2LSlack : ℚ) : ℝ) := by exact_mod_cast hσ
  have hMpos : (0 : ℝ) < M := by exact_mod_cast sr2lvkprx_MB_pos L W
  have hLr0 : 0 ≤ Lr := sr2lvkprx_Lr_nonneg L hη N
  have hLrn : (n : ℝ) ≤ Lr := sr2lvkprf_Lr_ge L hη N
  have hcq : ∀ j : Fin L.nb, sr2lvkpIsP L W j.val = true → (0 : ℚ) < sr2lvkpCq L j.val :=
    fun j hP => sr2lvkpl_cq_pos L W hBig j.2 hP
  -- the per-block unit `Y/c`
  set c' : Fin L.nb → ℝ := fun j => if sr2lvkpIsP L W j.val then
    (((((L.blk j).s.R - (W j).m) + sr2LSlack / 16) / sr2lvkpCq L j.val : ℚ) : ℝ) else 0
  have hc' : ∀ j, 0 ≤ c' j := fun j => by
    simp only [c']
    split
    · rename_i hP
      have hRm : 0 ≤ (L.blk j).s.R - (W j).m := by linarith [(hW j).n_pos]
      have : (0 : ℚ) ≤ (((L.blk j).s.R - (W j).m) + sr2LSlack / 16) / sr2lvkpCq L j.val :=
        div_nonneg (by linarith) (hcq j hP).le
      exact_mod_cast this
    · exact le_rfl
  obtain ⟨-, -, hcov, hcost⟩ := sr2lvkprf_group hL hW hη hdom hN c' hc'
  have hKk : ∀ j : Fin L.nb, sr2lvkpKk L W η N es j.val = sr2lvkpKs L W η N es j := fun j => by
    simp [sr2lvkpKk, j.2]
  -- Step A: rewrite the left side
  set F : Fin L.nb → ℝ := fun j =>
    (((sr2lvkpLAB L W j.val).1 - sr2lvkpAc L W j.val + (3 * sr2lvkpDelta L W j.val + 20) : ℕ) : ℝ)
  set χ : Fin L.nb → ℝ := fun j =>
    ((srChi ((L.blk j).s.R - (W j).m) (W j).o (L.alt j 0 α).u 0 : ℚ) : ℝ)
  have hA : sr2lvkpzqCellExp L W η N es α + sr2lvkpyE L W η N es =
      ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((t * sr2lvkpKs L W η N es j : ℕ) : ℝ) * (F j - (M : ℝ) / ((sr2lvkpCq L j.val : ℚ) : ℝ) *
          χ j) else 0) -
      (n : ℝ) * ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((L.lam xs j * ((L.blk j).s.R - (W j).m) : ℚ) : ℝ) else 0) := by
    unfold sr2lvkpzqCellExp sr2lvkpyE
    rw [← add_sub_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    split
    · rename_i hP
      have hle : sr2lvkpAc L W j.val ≤ (sr2lvkpLAB L W j.val).1 := by
        unfold sr2lvkpAc; exact min_le_left _ _
      rw [hKk j]
      simp only [F, χ]
      push_cast [Nat.cast_sub hle]
      ring
    · simp
  rw [hA]
  -- Step B: the cells against the unit
  have hB : ∀ j : Fin L.nb, sr2lvkpIsP L W j.val = true → F j ≤ (M : ℝ) * c' j := by
    intro j hP
    have h := sr2lvkpy_cell hW hBig j.2 hP
    simp only [Fin.eta] at h
    simp only [F, c', hP, ite_true]
    have : ((((sr2lvkpLAB L W j.val).1 - sr2lvkpAc L W j.val +
        (3 * sr2lvkpDelta L W j.val + 20) : ℕ) : ℚ) : ℝ) ≤
        (((sr2lvkpMB L W : ℚ) * ((((L.blk j).s.R - (W j).m) + sr2LSlack / 16) /
          sr2lvkpCq L j.val) : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at this ⊢
    exact this
  -- Step D: the decay
  have hD : ∀ j : Fin L.nb, sr2lvkpIsP L W j.val = true →
      (n : ℝ) * ((L.lam xs j * srChi ((L.blk j).s.R - (W j).m) (W j).o (L.alt j 0 α).u 0 : ℚ) : ℝ)
        ≤ ((t * sr2lvkpKs L W η N es j : ℕ) : ℝ) * ((M : ℝ) / ((sr2lvkpCq L j.val : ℚ) : ℝ) * χ j) := by
    intro j hP
    have hχ : 0 ≤ χ j := by
      simp only [χ]; exact_mod_cast (hpad j hP).2.2 α hα
    have hl : (0 : ℝ) ≤ ((L.lam xs j : ℚ) : ℝ) := by exact_mod_cast hL.lam_nonneg _ hdom j
    have hc : (0 : ℝ) < ((sr2lvkpCq L j.val : ℚ) : ℝ) := by exact_mod_cast hcq j hP
    have hcv := hcov j
    have hlam : sr2lvkpLam L W N es j = L.lam xs j * sr2lvkpCq L j.val := by
      simp [sr2lvkpLam, sr2lvkpCq, hP, j.2, xs]
    rw [hlam] at hcv
    push_cast at hcv
    -- λ Lr ≤ tKs M / c
    have h1 : ((L.lam xs j : ℚ) : ℝ) * Lr ≤
        ((t * sr2lvkpKs L W η N es j : ℕ) : ℝ) * ((M : ℝ) / ((sr2lvkpCq L j.val : ℚ) : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hc]
      push_cast
      nlinarith
    have h2 : ((L.lam xs j : ℚ) : ℝ) * (n : ℝ) ≤ ((L.lam xs j : ℚ) : ℝ) * Lr :=
      mul_le_mul_of_nonneg_left hLrn hl
    have h3 := mul_le_mul_of_nonneg_right (h2.trans h1) hχ
    simp only [χ] at h3 ⊢
    push_cast at h3 ⊢
    linarith
  -- Step C: the grouping bound and the padding
  have hsumB : ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((t * sr2lvkpKs L W η N es j : ℕ) : ℝ) * F j else 0) ≤
      (M : ℝ) * ((t : ℝ) * ∑ j, (sr2lvkpKs L W η N es j : ℝ) * c' j) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    split
    · rename_i hP
      have := mul_le_mul_of_nonneg_left (hB j hP)
        (Nat.cast_nonneg (t * sr2lvkpKs L W η N es j))
      push_cast at this ⊢
      nlinarith
    · rename_i hP; simp [c', hP]
  have hlamc : ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) * c' j =
      ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((L.lam xs j * ((L.blk j).s.R - (W j).m) : ℚ) : ℝ) else 0) +
      ((sr2LSlack : ℚ) : ℝ) / 16 * ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((L.lam xs j : ℚ) : ℝ) else 0) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [c']
    split
    · rename_i hP
      have hlam : sr2lvkpLam L W N es j = L.lam xs j * sr2lvkpCq L j.val := by
        simp [sr2lvkpLam, sr2lvkpCq, hP, j.2, xs]
      have hc0 : ((sr2lvkpCq L j.val : ℚ) : ℝ) ≠ 0 := by exact_mod_cast (hcq j hP).ne'
      rw [hlam]
      push_cast
      field_simp
    · simp
  have hsumc : ∑ j, c' j ≤ ((sr2lvkpyRho : ℚ) : ℝ) * Q := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    simp only [c']
    split
    · rename_i hP; exact sr2lvkpy_rho hW hpad j hP
    · have := sr2lvkprx_price_nonneg hW j
      have hρ : (0 : ℝ) ≤ ((sr2lvkpyRho : ℚ) : ℝ) := by unfold sr2lvkpyRho; norm_num
      positivity
  have hQ := sr2lvkprx_sum_price L W
  have hK : (1 : ℝ) ≤ sr2lvkdK L W := by exact_mod_cast sr2lvkdm_K_pos L W
  have hΛ := sr2lvkpy_Lam_le hL hW hη hdom hN hBig hpad (N := N) (es := es)
  have hΛ0 : 0 ≤ ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) :=
    sum_nonneg fun j _ => by exact_mod_cast sr2lvkprf_lam_nonneg hL hW hdom j
  have hc'0 : 0 ≤ ∑ j, c' j := sum_nonneg fun j _ => hc' j
  have hρ0 : (0 : ℝ) ≤ ((sr2lvkpyRho : ℚ) : ℝ) := by unfold sr2lvkpyRho; norm_num
  have hρv : ((sr2lvkpyRho : ℚ) : ℝ) = 833 / 1320 := by unfold sr2lvkpyRho; push_cast; norm_num
  have hQ0 : 0 ≤ Q := sum_nonneg fun j _ => sr2lvkprx_price_nonneg hW j
  have hpadB : (∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ)) * Lr / sr2lvkdK L W * ∑ j, c' j ≤
      11 / 10 * Lr * (((sr2lvkpyRho : ℚ) : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4) := by
    have hK0 : (0 : ℝ) < sr2lvkdK L W := by linarith
    have h1 : ∑ j, c' j / sr2lvkdK L W ≤ ((sr2lvkpyRho : ℚ) : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4 := by
      rw [← sum_div, div_le_iff₀ hK0]
      calc ∑ j, c' j ≤ ((sr2lvkpyRho : ℚ) : ℝ) * Q := hsumc
        _ ≤ ((sr2lvkpyRho : ℚ) : ℝ) * ((sr2lvkdK L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hQ hρ0
        _ = _ := by ring
    have e : (∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ)) * Lr / sr2lvkdK L W * ∑ j, c' j =
        (∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ)) * Lr * (∑ j, c' j / sr2lvkdK L W) := by
      rw [← sum_div]; ring
    rw [e]
    have h2 : 0 ≤ ∑ j, c' j / sr2lvkdK L W := by rw [← sum_div]; exact div_nonneg hc'0 hK0.le
    calc (∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ)) * Lr * (∑ j, c' j / sr2lvkdK L W)
        ≤ 11 / 10 * Lr * (∑ j, c' j / sr2lvkdK L W) := by gcongr
      _ ≤ _ := by gcongr
  have hconst : (M : ℝ) * (1 + L.nb / sr2lvkdK L W) * ∑ j, c' j ≤
      (M : ℝ) * (1 + L.nb) * (((sr2lvkpyRho : ℚ) : ℝ) * Q) := by
    have : (L.nb : ℝ) / sr2lvkdK L W ≤ L.nb := div_le_self (Nat.cast_nonneg _) hK
    have h0 : (0 : ℝ) ≤ (L.nb : ℝ) / sr2lvkdK L W := by positivity
    gcongr
  -- Σ_P λ ≤ 1
  have hlam1 : ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then ((L.lam xs j : ℚ) : ℝ) else 0) ≤ 1 := by
    have hs := hL.lam_sum xs hdom
    have : ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then ((L.lam xs j : ℚ) : ℝ) else 0) ≤
        ∑ j : Fin L.nb, ((L.lam xs j : ℚ) : ℝ) := sum_le_sum fun j _ => by
      split
      · exact le_rfl
      · exact_mod_cast hL.lam_nonneg _ hdom j
    have h1 : ∑ j : Fin L.nb, ((L.lam xs j : ℚ) : ℝ) = 1 := by
      rw [← Rat.cast_sum, hs]; simp
    linarith
  have hlam0 : 0 ≤ ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then ((L.lam xs j : ℚ) : ℝ) else 0) :=
    sum_nonneg fun j _ => by
      split
      · exact_mod_cast hL.lam_nonneg _ hdom j
      · exact le_rfl
  -- assemble
  have hsplit : ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((t * sr2lvkpKs L W η N es j : ℕ) : ℝ) * (F j - (M : ℝ) / ((sr2lvkpCq L j.val : ℚ) : ℝ) *
          χ j) else 0) =
      ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((t * sr2lvkpKs L W η N es j : ℕ) : ℝ) * F j else 0) -
      ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((t * sr2lvkpKs L W η N es j : ℕ) : ℝ) * ((M : ℝ) / ((sr2lvkpCq L j.val : ℚ) : ℝ) *
          χ j) else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split <;> ring
  have hdec : (n : ℝ) * ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
          ((L.lam xs j *
            srChi ((L.blk j).s.R - (W j).m) (W j).o (L.alt j 0 α).u 0 : ℚ) : ℝ) else 0) ≤
      ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((t * sr2lvkpKs L W η N es j : ℕ) : ℝ) * ((M : ℝ) / ((sr2lvkpCq L j.val : ℚ) : ℝ) *
          χ j) else 0) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    split
    · rename_i hP; exact hD j hP
    · simp
  rw [hsplit]
  rw [hlamc] at hcost
  have hpart : Lr * (((sr2LSlack : ℚ) : ℝ) / 16 * ∑ j : Fin L.nb,
      (if sr2lvkpIsP L W j.val then ((L.lam xs j : ℚ) : ℝ) else 0)) ≤
      Lr * (((sr2LSlack : ℚ) : ℝ) / 16) := by
    have := mul_le_mul_of_nonneg_left hlam1 (by positivity : (0 : ℝ) ≤ ((sr2LSlack : ℚ) : ℝ) / 16)
    exact mul_le_mul_of_nonneg_left (by linarith) hLr0
  have hkap : Lr * (((sr2LSlack : ℚ) : ℝ) / 16) +
      11 / 10 * Lr * (((sr2lvkpyRho : ℚ) : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4) =
      Lr * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) := by
    rw [hρv]; ring
  nlinarith

end Bits

/-! ## 4. The exponent in powers of `N` -/

/-- The constant bits `4 (2 nb + 4)/σ + M (1 + nb) ρ Σ price`. -/
noncomputable def sr2lvkpyC1 (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℝ :=
  4 * (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) +
    (sr2lvkpMB L W : ℝ) * (1 + L.nb) * (((sr2lvkpyRho : ℚ) : ℝ) * ∑ j, (sr2lvkdTy L W j).price)

/-- The loss rate `σ κ + η (3/σ + κ)`, `κ = 12463/52800`. -/
noncomputable def sr2lvkpyZ (η : ℚ) : ℝ :=
  ((sr2LSlack : ℚ) : ℝ) * (12463 / 52800) + (η : ℝ) * (3 / ((sr2LSlack : ℚ) : ℝ) + 12463 / 52800)

section Final

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  (hF : Sr2StepFBound S)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
  (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ))
  (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) (hpad : Sr2lvkpyPad L W)

include hW in
/-- The dense score plus the projected cell scores is the full block score. -/
theorem sr2lvkpy_mix_sc {α : ℕ} :
    ((L.mix (sr2lvkdXs N es) (sr2lvkpzqSc L W α) : ℚ) : ℝ) +
      ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
          ((L.lam (sr2lvkdXs N es) j *
            srChi ((L.blk j).s.R - (W j).m) (W j).o (L.alt j 0 α).u 0 : ℚ) : ℝ) else 0) =
      ((L.mix (sr2lvkdXs N es) (sr2lvkdiSc L W α) : ℚ) : ℝ) := by
  unfold Sr2LaySpec.mix
  push_cast
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold sr2lvkpzqSc sr2lvkdiSc
  split
  · rename_i hP
    obtain ⟨b, hb, -⟩ := sr2lvkpl_isP L W j.2 hP
    simp only [Fin.eta] at hb
    obtain ⟨-, -, he, hoe, -, -⟩ := (hW j).menu b hb
    have ho : (W j).o ≠ 0 := by intro h0; rw [h0] at hoe; linarith [sr2LSlack_pos]
    simp only [sr2lvcSec, ho, if_false, hP, if_true]
    push_cast; ring
  · push_cast; ring

include hL hset hF hW hη hdom hN hBig hpad in
/-- **The exponent**: `−n mix(score′) + CellExp + E ≤ −n mix(score) + n Z(η) + C1`. -/
theorem sr2lvkpy_exp {α : ℕ} (hα : α < L.na 0) :
    -((Nat.log2 N : ℝ) * ((L.mix (sr2lvkdXs N es) (sr2lvkpzqSc L W α) : ℚ) : ℝ)) +
        (sr2lvkpzqCellExp L W η N es α + sr2lvkpyE L W η N es) ≤
      -((Nat.log2 N : ℝ) * ((L.mix (sr2lvkdXs N es) (sr2lvkdiSc L W α) : ℚ) : ℝ)) +
        (Nat.log2 N : ℝ) * sr2lvkpyZ η + sr2lvkpyC1 L W := by
  have hb := sr2lvkpy_bits hL hW hη hdom hN hBig hpad hα
  have hm := sr2lvkpy_mix_sc hW (α := α) (N := N) (es := es)
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set SP := ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
          ((L.lam xs j * ((L.blk j).s.R - (W j).m) : ℚ) : ℝ) else 0)
  have hσ := sr2LSlack_pos
  have hσR : (0 : ℝ) < ((sr2LSlack : ℚ) : ℝ) := by exact_mod_cast hσ
  have hηR : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- SP ≤ 3
  have hSP0 : 0 ≤ SP := sum_nonneg fun j _ => by
    split
    · have hRm : 0 ≤ (L.blk j).s.R - (W j).m := by linarith [(hW j).n_pos]
      exact_mod_cast mul_nonneg (hL.lam_nonneg xs hdom j) hRm
    · exact le_rfl
  have hSP : SP ≤ 3 := by
    obtain ⟨_, _, _, hinv⟩ := hset xs hdom
    have hF3 := hF xs hdom
    unfold sr2fsF at hF3
    have := hinv.A_gt; have := hinv.B_gt
    have hR : (S.st xs).R = L.mix xs (fun j => (L.blk j).s.R) := by rw [hL.st _ hdom]; rfl
    have h1 : SP ≤ (((S.st xs).R : ℚ) : ℝ) := by
      rw [hR]; unfold Sr2LaySpec.mix; push_cast
      refine sum_le_sum fun j _ => ?_
      have hl : (0 : ℝ) ≤ ((L.lam xs j : ℚ) : ℝ) := by exact_mod_cast hL.lam_nonneg xs hdom j
      have hm : (0 : ℝ) ≤ (((W j).m : ℚ) : ℝ) := by
        have := (hW j).m_pos; exact_mod_cast (by linarith : (0 : ℚ) ≤ (W j).m)
      have hRm : (0 : ℝ) ≤ ((((L.blk j).s.R - (W j).m) : ℚ) : ℝ) := by
        have := (hW j).n_pos; exact_mod_cast (by linarith : (0 : ℚ) ≤ (L.blk j).s.R - (W j).m)
      push_cast at hRm
      split
      · push_cast; nlinarith
      · nlinarith
    have h2 : (((S.st xs).R : ℚ) : ℝ) ≤ 3 := by
      have : (S.st xs).R ≤ 3 := by linarith
      exact_mod_cast this
    linarith
  -- Lr − n
  have hLr : sr2lvkdLr L η N = (n : ℝ) + (n : ℝ) * ((η : ℝ) / ((sr2LSlack : ℚ) : ℝ)) +
      (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by
    unfold sr2lvkdLr; push_cast; ring
  have hc0 : (0 : ℝ) ≤ (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ (2 * L.nb + 4) / sr2LSlack := by positivity
    exact_mod_cast this
  have hσ1 : ((sr2LSlack : ℚ) : ℝ) * (12463 / 52800) ≤ 1 := by
    sr2_slack
  have hlm : (sr2lvkdLr L η N - n) * SP ≤
      3 * ((n : ℝ) * ((η : ℝ) / ((sr2LSlack : ℚ) : ℝ)) + (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ)) := by
    rw [hLr]
    have h0 : 0 ≤ (n : ℝ) * ((η : ℝ) / ((sr2LSlack : ℚ) : ℝ)) +
        (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by positivity
    have e : (n : ℝ) + (n : ℝ) * ((η : ℝ) / ((sr2LSlack : ℚ) : ℝ)) +
        (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) - n = (n : ℝ) * ((η : ℝ) / ((sr2LSlack : ℚ) : ℝ)) +
        (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by ring
    rw [e]
    nlinarith
  have hlk : sr2lvkdLr L η N * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) ≤
      (n : ℝ) * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) + (n : ℝ) * ((η : ℝ) * (12463 / 52800)) +
        (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by
    rw [hLr]
    have e : ((n : ℝ) + (n : ℝ) * ((η : ℝ) / ((sr2LSlack : ℚ) : ℝ)) +
        (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ)) * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) =
        (n : ℝ) * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) + (n : ℝ) * ((η : ℝ) * (12463 / 52800)) +
        (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) := by
      field_simp
    rw [e]
    nlinarith
  have hZ : (n : ℝ) * sr2lvkpyZ η = (n : ℝ) * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) +
      (n : ℝ) * ((η : ℝ) * (12463 / 52800)) +
      3 * ((n : ℝ) * ((η : ℝ) / ((sr2LSlack : ℚ) : ℝ))) := by
    unfold sr2lvkpyZ; ring
  unfold sr2lvkpyC1
  rw [hZ]
  nlinarith

end Final

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the projected moment against the normalizer (`ModSr2LayVisKindProjRestPeFin`)

Prefix `sr2lvkpef`. Step 2 of the projected `pe_final`: at a good frame (`pe(φ) ≤ peB`), the
moment of population `0` and alternative `α` is at most `N^A (na0 + 1) Z_α`, where
`Z_α = Σ_{l₁ ≠ l₂} wt(l₁, l₂) Pm_α(l₁, l₂)` is the exact mean of the test (`sr2lvkpeZ`):
`sr2lvkpz_moment` (step 1), then `sr2lvkpe_final (D := 1)` through `sr2lvkpo_good`.
`sr2lvkpef_Z_le`: `Z ≤ Σ_{l₁} wt(l₁) Σ_{l₂} Pm(l₁, l₂)` (the weight does not depend on `l₂`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}

/-- **Step 2: the moment against the normalizer.** -/
theorem sr2lvkpef_moment (hL : Sr2LaySpecOK S L)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {N : ℕ} (hN : 2 ≤ N)
    (es : List ℕ) (η : ℚ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (hφ : (sr2lvkpFamAt S L W η N es inst π rd).pe (sr2lcDigits φ) ≤
      (sr2lvkpFamAt S L W η N es inst π rd).peB)
    {α : ℕ} (hα : α < L.na 0) :
    sr2lcMoment S L N es ((sr2lvkpFamAt S L W η N es inst π rd).tups φ sr2lcξ0) 0 α ≤
      (N : ℝ) ^ (((S.st (sr2lvkdXs N es)).A : ℚ) : ℝ) *
        (((L.na 0 : ℝ) + 1) *
          sr2lvkpeZ (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpBt L W η N es)
            (fun l₁ l₂ => (sr2lvkpWq S L W η N es inst π l₁ l₂ : ℝ))
            (fun α l₁ l₂ X₁ X₂ => (sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℝ)) α) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 := sr2lvkpz_moment hL hW hN es η inst π rd hdec φ sr2lcξ0 hα
  have hwt : ∀ l₁ l₂, (0 : ℝ) ≤ (sr2lvkpWq S L W η N es inst π l₁ l₂ : ℝ) :=
    fun _ _ => Nat.cast_nonneg _
  have hT : ∀ α l₁ l₂ X₁ X₂, (0 : ℝ) ≤ (sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℝ) :=
    fun α l₁ l₂ X₁ X₂ => sr2lvkpz_Tq_nonneg L W η N es α l₁ l₂ X₁ X₂
  have h2 := sr2lvkpe_final (D := 1) one_pos (range (L.na 0)) hwt hT φ
    (sr2lvkpo_good S L W η N es inst π rd hφ) (mem_range.2 hα)
  simp only [card_range, Nat.cast_one, div_one] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hNR.le _))

/-- `Z_α ≤ Σ_{l₁} wt(l₁) · Σ_{l₂} Pm_α(l₁, l₂)` when the weight does not depend on `l₂`. -/
theorem sr2lvkpef_Z_le {ι : Type*} (nT Bt : ℕ) (wt : ℕ → ℕ → ℝ) (w1 : ℕ → ℝ)
    (hw : ∀ l₁ l₂, wt l₁ l₂ = w1 l₁) (hw0 : ∀ l₁, 0 ≤ w1 l₁)
    (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) (hT : ∀ α l₁ l₂ x y, 0 ≤ T α l₁ l₂ x y) (α : ι) :
    sr2lvkpeZ nT Bt wt T α ≤
      ∑ l₁ ∈ range nT, w1 l₁ * ∑ l₂ ∈ range nT, sr2lvkpePm Bt T α l₁ l₂ := by
  unfold sr2lvkpeZ
  refine sum_le_sum fun l₁ _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun l₂ _ => ?_
  have hpm : 0 ≤ sr2lvkpePm Bt T α l₁ l₂ := by
    unfold sr2lvkpePm
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hT _ _ _ _ _) (by positivity)
  split_ifs
  · exact mul_nonneg (hw0 _) hpm
  · rw [hw]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the moment field of the dense visible family (`ModSr2LayVisKindDensePeStubs`)

The analytic half of the dense visible kind, carved from `sr2lvkd_data`: the `pe_final` field of
`Sr2lcFamOK` for `sr2lvkdFam S L W η` at the FamOK slack `sr2lvkdKeta L W · η`, with the constants
`N0, C0, K0` depending on the spec, the words and `η` only.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedVariables false in
def sr2lvkd_pe_final.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hdense : ∀ j, (W j).proj = none) (_ :
    ∀ η : ℚ, 0 < η → η ≤ 1 → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 0 ≤ C0 ∧
      ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
        N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
        ∀ φ, (sr2lvkdFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
            (sr2lvkdFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).peB →
          ∀ p < L.np, ∀ α < L.na p,
            sr2lcMoment S L N es
                ((sr2lvkdFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0) p α ≤
              sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) -
                L.gain p α (es.map (srExchRate N)) + sr2lvkdKeta L W * η)) :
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
# Shared-rows 2.8532298: `pe_final` of the dense visible family (`ModSr2LayVisKindDensePeFinal`)

Prefix `sr2lvkdf`.
1. the moment is at most `N^A` times the test (`sr2lvkdz_moment`);
2. at good digits the test is at most `(|A| + 1)` times its mean (`sr2lve_final`);
3. the pair mean is `≤ Λ 2^{−n mix(χ + sec)}` (`sr2lvkdi_pm`), `Λ ≤ 2^{η n}` (`sr2lvkdi_loss`);
4. the weights sum to `≤ 49 N^{R + B + k + 2η}` (`sr2lvkdf_wsum`);
5. per block `gain ≤ χ + sec − k` (`Sr2VisCoreOK.alt`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Scalars -/

/-- `Pw N r ≤ 16 N^r` for `0 ≤ r ≤ 3`. -/
theorem sr2lvkdf_pw_le {N : ℕ} (hN : 1 ≤ N) {r : ℚ} (hr : 0 ≤ r) (hr3 : r ≤ 3) :
    (sr2lvkdPw N r : ℝ) ≤ 16 * (N : ℝ) ^ (r : ℝ) := by
  unfold sr2lvkdPw
  have hx : 0 ≤ r * ((Nat.log2 N : ℚ) + 1) := by positivity
  have hc := Nat.ceil_lt_add_one hx
  have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr3R : (r : ℝ) ≤ 3 := by exact_mod_cast hr3
  have hc' : ((⌈r * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℕ) : ℝ) ≤
      (Nat.log2 N : ℝ) * (r : ℝ) + ((r : ℝ) + 1) := by
    have : ((⌈r * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℕ) : ℝ) <
        ((r * ((Nat.log2 N : ℚ) + 1) + 1 : ℚ) : ℝ) := by exact_mod_cast hc
    push_cast at this; linarith
  push_cast
  rw [← Real.rpow_natCast]
  calc (2 : ℝ) ^ ((⌈r * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ ((Nat.log2 N : ℝ) * (r : ℝ) + ((r : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hc'
    _ = (2 : ℝ) ^ ((Nat.log2 N : ℝ) * (r : ℝ)) * (2 : ℝ) ^ ((r : ℝ) + 1) :=
        Real.rpow_add (by norm_num) _ _
    _ ≤ (N : ℝ) ^ (r : ℝ) * 16 := by
        refine mul_le_mul (sr2lvkdp_two_rpow_le hN hrR) ?_ (by positivity) (by positivity)
        calc (2 : ℝ) ^ ((r : ℝ) + 1) ≤ (2 : ℝ) ^ ((4 : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
          _ = 16 := by rw [Real.rpow_natCast]; norm_num
    _ = _ := mul_comm _ _

/-- `exp(−n x log 2) = 2^{−n x} ≤ 2^{|x|} N^{−x}`. -/
theorem sr2lvkdf_exp_le {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    Real.exp (-((Nat.log2 N : ℝ) * x * Real.log 2)) ≤ (2 : ℝ) ^ |x| * (N : ℝ) ^ (-x) := by
  have hN1 : 1 ≤ N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set n := Nat.log2 N
  have he : Real.exp (-((n : ℝ) * x * Real.log 2)) = (2 : ℝ) ^ (-((n : ℝ) * x)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  rw [he]
  rcases le_or_gt 0 x with hx | hx
  · -- N^x ≤ 2^{(n+1) x}
    have hlt : N < 2 ^ (n + 1) := Nat.lt_log2_self
    have hNle : (N : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) + 1) := by
      have h : (N : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hlt.le
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact h
    have h1 : (N : ℝ) ^ x ≤ (2 : ℝ) ^ (((n : ℝ) + 1) * x) := by
      rw [Real.rpow_mul (by norm_num)]
      exact Real.rpow_le_rpow hNR.le hNle hx
    rw [abs_of_nonneg hx, Real.rpow_neg hNR.le]
    have hNx : 0 < (N : ℝ) ^ x := Real.rpow_pos_of_pos hNR x
    rw [← div_eq_mul_inv, le_div_iff₀ hNx]
    calc (2 : ℝ) ^ (-((n : ℝ) * x)) * (N : ℝ) ^ x
        ≤ (2 : ℝ) ^ (-((n : ℝ) * x)) * (2 : ℝ) ^ (((n : ℝ) + 1) * x) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 : ℝ) ^ x := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  · have h1 : (2 : ℝ) ^ (-((n : ℝ) * x)) ≤ (N : ℝ) ^ (-x) := by
      have := sr2lvkdp_two_rpow_le hN1 (r := -x) (by linarith)
      rw [show (n : ℝ) * -x = -((n : ℝ) * x) by ring] at this
      exact this
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ |x| := Real.one_le_rpow (by norm_num) (abs_nonneg _)
    calc (2 : ℝ) ^ (-((n : ℝ) * x)) ≤ (N : ℝ) ^ (-x) := h1
      _ ≤ (2 : ℝ) ^ |x| * (N : ℝ) ^ (-x) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hNR.le _) h2

/-! ## 2. The weights -/

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}

/-- The donor masses of all tags sum to at most `numR · capB`. -/
theorem sr2lvkdf_mass_sum {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (nK : ℕ) :
    ∑ l ∈ range (2 ^ nK), sr2lvkdMass inst π nK l ≤ numR * inst.capB := by
  unfold sr2lvkdMass
  rw [sum_comm]
  calc ∑ v : Fin numR, ∑ l ∈ range (2 ^ nK), ∑ j : Fin numJ,
        (if (π j).val % 2 ^ nK = l then (inst.L v j).card else 0)
      = ∑ v : Fin numR, ∑ j : Fin numJ, (inst.L v j).card := by
        refine sum_congr rfl fun v _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_ite_eq, if_pos (mem_range.2 (Nat.mod_lt _ (by positivity)))]
    _ ≤ ∑ _v : Fin numR, inst.capB := sum_le_sum fun v _ => inst.hcapB v
    _ = numR * inst.capB := by simp

/-- **Step 4: the weights.** -/
theorem sr2lvkdf_wsum (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {N : ℕ} (hN : 2 ≤ N)
    {η : ℚ} (hη : 0 ≤ η) {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (hsize : Sr2SizeEta N (S.st (sr2lvkdXs N es)) η inst) :
    (∑ l₁ ∈ range (sr2lvkdGeoOf L W N es).nT, ∑ l₂ ∈ range (sr2lvkdGeoOf L W N es).nT,
      if l₁ = l₂ then 0 else sr2lvkdWt S L (sr2lvkdGeoOf L W N es) N es inst π l₁ l₂) ≤
      49 * (N : ℝ) ^ (((S.st (sr2lvkdXs N es)).R + (S.st (sr2lvkdXs N es)).B +
        L.k (sr2lvkdXs N es) + 2 * η : ℚ) : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set xs := sr2lvkdXs N es
  set s := S.st xs
  set k := L.k xs
  set n := Nat.log2 N
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hσ := sr2LSlack_pos
  have hF3 : s.R + s.A + s.B ≤ 3 := hF xs hdom
  have := hinv.k_pos; have := hinv.w_lt; have := hinv.B_gt; have := hinv.A_gt
  have := hinv.dk; have := hinv.d_pos; have := hinv.RXG; have := hinv.X_le; have := hinv.G_lt
  have := hinv.X_nonneg; have := hinv.G_nonneg
  have hk0 : 0 ≤ k := by linarith
  have hR0 : 0 ≤ s.R := by linarith
  have hBk : 0 ≤ s.B - k := by linarith
  have hB0 : 0 ≤ s.B := by linarith
  set G := sr2lvkdGeoOf L W N es
  set M := G.NF - G.FF + (G.NO - G.FO)
  set P1 : ℝ := (sr2lvkdPw N (s.R + s.B - k) : ℝ)
  set P2 : ℝ := (sr2lvkdPw N (s.B - k) : ℝ)
  set pad : ℝ := ((2 ^ M * (numR / 2 ^ M + 1) : ℕ) : ℝ)
  -- the sum is at most the full sum
  have hfull : (∑ l₁ ∈ range G.nT, ∑ l₂ ∈ range G.nT,
      if l₁ = l₂ then 0 else sr2lvkdWt S L G N es inst π l₁ l₂) ≤
      (G.nT : ℝ) * G.nT * (P1 + pad * P2) + (G.nT : ℝ) * (numR * inst.capB : ℕ) := by
    calc (∑ l₁ ∈ range G.nT, ∑ l₂ ∈ range G.nT,
          if l₁ = l₂ then 0 else sr2lvkdWt S L G N es inst π l₁ l₂)
        ≤ ∑ l₁ ∈ range G.nT, ∑ _l₂ ∈ range G.nT,
            (P1 + pad * P2 + (sr2lvkdMass inst π G.nK l₁ : ℝ)) :=
          sum_le_sum fun l₁ _ => sum_le_sum fun l₂ _ => by
            split_ifs
            · positivity
            · simp only [sr2lvkdWt, sr2lvkdWq, P1, P2, pad, M, s, k, xs]
              push_cast
              exact le_rfl
      _ = (G.nT : ℝ) * G.nT * (P1 + pad * P2) +
            (G.nT : ℝ) * ((∑ l ∈ range (2 ^ G.nK), sr2lvkdMass inst π G.nK l : ℕ) : ℝ) := by
          have e : G.nT = 2 ^ G.nK := rfl
          rw [e]
          simp only [sum_const, card_range, nsmul_eq_mul]
          rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := by
          gcongr
          exact_mod_cast sr2lvkdf_mass_sum inst π G.nK
  refine hfull.trans ?_
  -- sizes
  have hnT : (G.nT : ℝ) ≤ (N : ℝ) ^ (k : ℝ) := by
    have := sr2lvkdw_two_nK hset hN1 hdom (W := W)
    have e : (G.nT : ℝ) = (2 : ℝ) ^ G.nK := by
      change ((2 ^ G.nK : ℕ) : ℝ) = _; push_cast; rfl
    rw [e]; exact this
  obtain ⟨hnumR, -, -, -, hcapB⟩ := hsize
  have hnumR' : (numR : ℝ) ≤ (N : ℝ) ^ ((s.R + η : ℚ) : ℝ) :=
    (Nat.cast_le.2 hnumR).trans (sr2lvkdw_size hN1 (by linarith)).2
  have hcapB' : (inst.capB : ℝ) ≤ (N : ℝ) ^ ((s.B + η : ℚ) : ℝ) :=
    (Nat.cast_le.2 hcapB).trans (sr2lvkdw_size hN1 (by linarith)).2
  have hP1 : P1 ≤ 16 * (N : ℝ) ^ ((s.R + s.B - k : ℚ) : ℝ) :=
    sr2lvkdf_pw_le hN1 (by linarith) (by linarith)
  have hP2 : P2 ≤ 16 * (N : ℝ) ^ ((s.B - k : ℚ) : ℝ) :=
    sr2lvkdf_pw_le hN1 hBk (by linarith)
  -- 2^M ≤ N^R
  have hM : ((2 ^ M : ℕ) : ℝ) ≤ (N : ℝ) ^ ((s.R : ℚ) : ℝ) := by
    have hNF : G.NF - G.FF = ∑ j, G.mF j := by
      simp only [Sr2lvkdGeo.NF, Sr2lvkdGeo.FF, Sr2lvkdGeo.wF, Finset.sum_add_distrib]; omega
    have hNO : G.NO - G.FO = ∑ j, G.mO j := by
      simp only [Sr2lvkdGeo.NO, Sr2lvkdGeo.FO, Sr2lvkdGeo.wO, Finset.sum_add_distrib]; omega
    have hm : ∀ j, 0 ≤ (W j).m := fun j => by linarith [(hW j).m_pos]
    have hr : ∀ j, 0 ≤ (L.blk j).s.R - (W j).m := fun j => by linarith [(hW j).n_pos]
    have h1 := sr2lvkdd_floor_sum_le hL hdom n _ hm
    have h2 := sr2lvkdd_floor_sum_le hL hdom n _ hr
    have e1 : ((∑ j, G.mF j : ℕ) : ℝ) = ((∑ j, ⌊L.lam xs j * (W j).m * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
    have e2 : ((∑ j, G.mO j : ℕ) : ℝ) =
        ((∑ j, ⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
    have hRmix : L.mix xs (fun j => (W j).m) + L.mix xs (fun j => (L.blk j).s.R - (W j).m) = s.R := by
      have hR : s.R = L.mix xs (fun j => (L.blk j).s.R) := by
        simp only [s]; rw [hL.st _ hdom]; rfl
      rw [hR]; unfold Sr2LaySpec.mix; rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have hRmixR : ((L.mix xs (fun j => (W j).m) : ℚ) : ℝ) +
        ((L.mix xs (fun j => (L.blk j).s.R - (W j).m) : ℚ) : ℝ) = ((s.R : ℚ) : ℝ) := by
      exact_mod_cast hRmix
    have hMle : (M : ℝ) ≤ (n : ℝ) * ((s.R : ℚ) : ℝ) := by
      have : M = ∑ j, G.mF j + ∑ j, G.mO j := by simp only [M]; rw [hNF, hNO]
      have h1' : ((∑ j, G.mF j : ℕ) : ℝ) ≤ (n : ℝ) * ((L.mix xs fun j => (W j).m : ℚ) : ℝ) := h1
      have h2' : ((∑ j, G.mO j : ℕ) : ℝ) ≤
          (n : ℝ) * ((L.mix xs fun j => (L.blk j).s.R - (W j).m : ℚ) : ℝ) := h2
      rw [this, Nat.cast_add, ← hRmixR, mul_add]
      linarith
    push_cast
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hMle).trans
      (sr2lvkdp_two_rpow_le hN1 (by exact_mod_cast hR0))
  have hpad : pad ≤ 2 * (N : ℝ) ^ ((s.R + η : ℚ) : ℝ) := by
    have h1 : 2 ^ M * (numR / 2 ^ M + 1) ≤ numR + 2 ^ M := by
      have := Nat.mul_div_le numR (2 ^ M); rw [mul_add, mul_one]; omega
    have h1' : pad ≤ (numR : ℝ) + ((2 ^ M : ℕ) : ℝ) := by
      simp only [pad]; exact_mod_cast h1
    have h2 : (N : ℝ) ^ ((s.R : ℚ) : ℝ) ≤ (N : ℝ) ^ ((s.R + η : ℚ) : ℝ) :=
      sr2lvkdw_rpow_le hN1 (by push_cast; linarith [(by exact_mod_cast hη : (0 : ℝ) ≤ η)])
    linarith
  -- combine
  set a : ℝ := ((s.R : ℚ) : ℝ)
  set b : ℝ := ((s.B : ℚ) : ℝ)
  set κ : ℝ := ((k : ℚ) : ℝ)
  set e : ℝ := ((η : ℚ) : ℝ)
  have he : 0 ≤ e := by simp only [e]; exact_mod_cast hη
  have hpw : ∀ x y : ℝ, (N : ℝ) ^ x * (N : ℝ) ^ y = (N : ℝ) ^ (x + y) :=
    fun x y => (Real.rpow_add hNR x y).symm
  have hmono : ∀ x y : ℝ, x ≤ y → (N : ℝ) ^ x ≤ (N : ℝ) ^ y := fun x y h => sr2lvkdw_rpow_le hN1 h
  have c1 : ((s.R + s.B - k : ℚ) : ℝ) = a + b - κ := by push_cast; ring
  have c2 : ((s.B - k : ℚ) : ℝ) = b - κ := by push_cast; ring
  have c3 : ((s.R + η : ℚ) : ℝ) = a + e := by push_cast; ring
  have c4 : ((s.B + η : ℚ) : ℝ) = b + e := by push_cast; ring
  have c5 : ((s.R + s.B + k + 2 * η : ℚ) : ℝ) = a + b + κ + 2 * e := by push_cast; ring
  rw [c1] at hP1; rw [c2] at hP2; rw [c3] at hnumR' hpad; rw [c4] at hcapB'; rw [c5]
  have hnT0 : (0 : ℝ) ≤ G.nT := Nat.cast_nonneg _
  have hP10 : 0 ≤ P1 := Nat.cast_nonneg _
  have hP20 : 0 ≤ P2 := Nat.cast_nonneg _
  have hpad0 : 0 ≤ pad := Nat.cast_nonneg _
  have hX : ∀ x : ℝ, 0 ≤ (N : ℝ) ^ x := fun x => Real.rpow_nonneg hNR.le x
  have t1 : (G.nT : ℝ) * G.nT * (P1 + pad * P2) ≤
      (N : ℝ) ^ κ * (N : ℝ) ^ κ * (16 * (N : ℝ) ^ (a + b - κ) +
        2 * (N : ℝ) ^ (a + e) * (16 * (N : ℝ) ^ (b - κ))) := by
    gcongr
  have t2 : (G.nT : ℝ) * ((numR * inst.capB : ℕ) : ℝ) ≤
      (N : ℝ) ^ κ * ((N : ℝ) ^ (a + e) * (N : ℝ) ^ (b + e)) := by
    push_cast
    gcongr
  have q1 : (N : ℝ) ^ κ * (N : ℝ) ^ κ * (16 * (N : ℝ) ^ (a + b - κ) +
        2 * (N : ℝ) ^ (a + e) * (16 * (N : ℝ) ^ (b - κ))) =
      16 * (N : ℝ) ^ (a + b + κ) + 32 * (N : ℝ) ^ (a + b + κ + e) := by
    have u1 : (N : ℝ) ^ κ * (N : ℝ) ^ κ * (N : ℝ) ^ (a + b - κ) = (N : ℝ) ^ (a + b + κ) := by
      rw [hpw, hpw]; congr 1; ring
    have u2 : (N : ℝ) ^ κ * (N : ℝ) ^ κ * ((N : ℝ) ^ (a + e) * (N : ℝ) ^ (b - κ)) =
        (N : ℝ) ^ (a + b + κ + e) := by
      rw [hpw, hpw, hpw]; congr 1; ring
    linear_combination 16 * u1 + 32 * u2
  have q2 : (N : ℝ) ^ κ * ((N : ℝ) ^ (a + e) * (N : ℝ) ^ (b + e)) =
      (N : ℝ) ^ (a + b + κ + 2 * e) := by
    rw [hpw, hpw]; congr 1; ring
  have m1 : (N : ℝ) ^ (a + b + κ) ≤ (N : ℝ) ^ (a + b + κ + 2 * e) := hmono _ _ (by linarith)
  have m2 : (N : ℝ) ^ (a + b + κ + e) ≤ (N : ℝ) ^ (a + b + κ + 2 * e) := hmono _ _ (by linarith)
  linarith

/-! ## 3. Gain and constants -/

/-- `2^{η n} ≤ N^η`. -/
theorem sr2lvkdf_exp_eta {N : ℕ} (hN : 1 ≤ N) {e : ℝ} (he : 0 ≤ e) :
    Real.exp (e * Real.log 2 * Nat.log2 N) ≤ (N : ℝ) ^ e := by
  have h : Real.exp (e * Real.log 2 * Nat.log2 N) = (2 : ℝ) ^ ((Nat.log2 N : ℝ) * e) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  rw [h]
  exact sr2lvkdp_two_rpow_le hN he

/-- The chain of the five steps, as real inequalities. -/
theorem sr2lvkdf_chain {mo te Ws pm Ls ex NA c1 P Ne Q : ℝ} (h1 : mo ≤ NA * te)
    (h2 : te ≤ c1 * (Ws * pm)) (h3 : pm ≤ Ls * ex) (h4 : Ls ≤ Ne) (h5 : ex ≤ Q) (h6 : Ws ≤ P)
    (hNA : 0 ≤ NA) (hc1 : 0 ≤ c1) (hpm : 0 ≤ pm) (hex : 0 ≤ ex) (hNe : 0 ≤ Ne) (hP : 0 ≤ P) :
    mo ≤ NA * (c1 * (P * (Ne * Q))) := by
  have a1 : pm ≤ Ne * Q := h3.trans (mul_le_mul h4 h5 hex hNe)
  have a2 : Ws * pm ≤ P * (Ne * Q) := mul_le_mul h6 a1 hpm hP
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left a2 hc1)) hNA)

/-- The bound on the block scores. -/
noncomputable def sr2lvkdfX0 (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℝ :=
  ∑ α ∈ range (L.na 0), ∑ j, |((sr2lvkdiSc L W α j : ℚ) : ℝ)|

theorem sr2lvkdf_mix_abs (hL : Sr2LaySpecOK S L) {xs : List ℚ} (hdom : S.dom xs) {α : ℕ}
    (hα : α < L.na 0) : |((L.mix xs (sr2lvkdiSc L W α) : ℚ) : ℝ)| ≤ sr2lvkdfX0 L W := by
  have h1 : |((L.mix xs (sr2lvkdiSc L W α) : ℚ) : ℝ)| ≤ ∑ j, |((sr2lvkdiSc L W α j : ℚ) : ℝ)| := by
    unfold Sr2LaySpec.mix
    push_cast
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    have h0 : (0 : ℝ) ≤ ((L.lam xs j : ℚ) : ℝ) := by exact_mod_cast hL.lam_nonneg xs hdom j
    have h1' : ((L.lam xs j : ℚ) : ℝ) ≤ 1 := by
      have := single_le_sum (f := fun j => L.lam xs j) (fun j _ => hL.lam_nonneg xs hdom j)
        (mem_univ j)
      rw [hL.lam_sum xs hdom] at this
      exact_mod_cast this
    rw [abs_of_nonneg h0]
    exact mul_le_of_le_one_left (abs_nonneg _) h1'
  exact h1.trans (single_le_sum (f := fun α => ∑ j, |((sr2lvkdiSc L W α j : ℚ) : ℝ)|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_range.2 hα))

/-- **Step 5: the gain.** `gain ≤ mix(χ + sec) − k`. -/
theorem sr2lvkdf_gain (hL : Sr2LaySpecOK S L)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {xs : List ℚ}
    (hdom : S.dom xs) {α : ℕ} (hα : α < L.na 0) :
    L.gain 0 α xs ≤ L.mix xs (sr2lvkdiSc L W α) - L.k xs := by
  rw [sr2lvkdd_k hW xs, sr2lvkdd_mix_sub]
  unfold Sr2LaySpec.gain
  exact sr2lvkdc_mix_le hL hdom fun j => ((hW j).alt _ (sr2lvkdi_alt_mem hL hW j hα)).2.2.1

/-! ## 4. Assembly -/

open Light in
/-- **`pe_final` of the dense visible family.** -/
theorem sr2lvkd_pe_final_done : stub_pi% @sr2lvkd_pe_final.stmt := by
  intro S L hL hset hF W hW hcap hdense η hη hη1
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  obtain ⟨n0, hn0⟩ := sr2lvkdi_loss hL hW (ε := (η : ℝ) * Real.log 2) (by positivity)
  have hX00 : 0 ≤ sr2lvkdfX0 L W :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨max 2 (2 ^ n0), ((L.na 0 : ℝ) + 1) * 49 * (2 : ℝ) ^ sr2lvkdfX0 L W, 0,
    le_trans (by norm_num) (le_max_left _ _), by positivity, ?_⟩
  intro lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre φ hφ p hp α hα
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn : n0 ≤ Nat.log2 N := (Nat.le_log2 (by omega)).2 (le_trans (le_max_right _ _) hN)
  have hnp : L.np = 1 := by
    have h := hL.np ⟨0, hL.nb_pos⟩
    rw [(hW _).pops] at h
    simpa using h.symm
  have hp0 : p = 0 := by omega
  subst hp0
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  obtain ⟨-, hdec, -⟩ := hpre.pool
  -- Step 1: the moment against the test
  have h1 := sr2lvkdz_moment hL hW hN2 es η inst π (Sr2lcRd.ofCsr csr) hdec φ sr2lcξ0 hα
  -- Step 2: the good frame
  have hwt : ∀ l₁ l₂, 0 ≤ sr2lvkdWt S L (sr2lvkdGeoOf L W N es) N es inst π l₁ l₂ :=
    fun _ _ => Nat.cast_nonneg _
  have hT : ∀ α X₁ X₂, 0 ≤ sr2lvkdT0 L (sr2lvkdGeoOf L W N es) N α X₁ X₂ := fun α X₁ X₂ => by
    simp only [sr2lvkdT0, sr2lvkdTq]; push_cast; positivity
  have hφ' : sr2lvePeC (sr2lvkdGeoOf L W N es).nT (sr2lvkdGeoOf L W N es).Bt 1 (range (L.na 0)) id
      (sr2lvkdWt S L (sr2lvkdGeoOf L W N es) N es inst π) (sr2lvkdT0 L (sr2lvkdGeoOf L W N es) N)
      (sr2lcDigits φ) ≤
      sr2lvePeC (sr2lvkdGeoOf L W N es).nT (sr2lvkdGeoOf L W N es).Bt 1 (range (L.na 0)) id
      (sr2lvkdWt S L (sr2lvkdGeoOf L W N es) N es inst π) (sr2lvkdT0 L (sr2lvkdGeoOf L W N es) N)
      [] := hφ
  have h2 := sr2lve_final (D := 1) one_pos (range (L.na 0)) id hwt hT φ
    (sr2lve_peC_good _ _ _ _ hφ') (mem_range.2 hα)
  simp only [card_range, Nat.cast_one, div_one] at h2
  unfold sr2lveZ at h2
  -- Step 3: the pair mean
  have h3 := sr2lvkdi_pm hL hW hdom hα
  have hloss := hn0 N es hdom hn
  have hloss' := hloss.trans (sr2lvkdf_exp_eta hN1 hηR.le)
  set x : ℝ := ((L.mix (sr2lvkdXs N es) (sr2lvkdiSc L W α) : ℚ) : ℝ) with hx
  have h5 := sr2lvkdf_exp_le hN2 x
  -- Step 4: the weights
  have h4 := sr2lvkdf_wsum hL hset hF hW hN2 hη.le hdom inst π hpre.size
  -- chain
  have hpm0 : 0 ≤ sr2lvePm (sr2lvkdGeoOf L W N es).Bt id
      (sr2lvkdT0 L (sr2lvkdGeoOf L W N es) N) α := by
    unfold sr2lvePm
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hT _ _ _) (by positivity)
  have hc := sr2lvkdf_chain h1 h2 h3 hloss' h5 h4 (Real.rpow_nonneg hNR.le _) (by positivity)
    hpm0 (Real.exp_pos _).le (Real.rpow_nonneg hNR.le _) (by positivity)
  refine hc.trans ?_
  -- the exponent
  set xs := sr2lvkdXs N es
  set s := S.st xs
  have hX := sr2lvkdf_mix_abs hL hdom hα (W := W)
  have hg := sr2lvkdf_gain hL hW hdom hα
  have hKeta : (16 : ℚ) ≤ sr2lvkdKeta L W := by
    have : 16 ≤ sr2lvkdKeta L W := by unfold sr2lvkdKeta; omega
    exact_mod_cast this
  have hpw : ∀ a b : ℝ, (N : ℝ) ^ a * (N : ℝ) ^ b = (N : ℝ) ^ (a + b) :=
    fun a b => (Real.rpow_add hNR a b).symm
  set a : ℝ := ((s.A : ℚ) : ℝ)
  set e1 : ℝ := ((s.R + s.B + L.k xs + 2 * η : ℚ) : ℝ)
  set e : ℝ := ((η : ℚ) : ℝ)
  have hprod : (N : ℝ) ^ a * (((L.na 0 : ℝ) + 1) * (49 * (N : ℝ) ^ e1 *
      ((N : ℝ) ^ e * ((2 : ℝ) ^ |x| * (N : ℝ) ^ (-x))))) =
      (((L.na 0 : ℝ) + 1) * 49 * (2 : ℝ) ^ |x|) * (N : ℝ) ^ (a + e1 + e + -x) := by
    rw [← hpw, ← hpw, ← hpw]; ring
  rw [hprod]
  unfold sr2lcPow
  rw [pow_zero, mul_one]
  have hexp : a + e1 + e + -x ≤
      ((sr2fsF (S.st (es.map (srExchRate N))) - L.gain 0 α (es.map (srExchRate N)) +
        sr2lvkdKeta L W * η : ℚ) : ℝ) := by
    have hq : s.A + (s.R + s.B + L.k xs + 2 * η) + η - L.mix xs (sr2lvkdiSc L W α) ≤
        sr2fsF s - L.gain 0 α xs + sr2lvkdKeta L W * η := by
      have hk := mul_le_mul_of_nonneg_right hKeta hη.le
      unfold sr2fsF
      linarith
    have hq' : (((s.A + (s.R + s.B + L.k xs + 2 * η) + η - L.mix xs (sr2lvkdiSc L W α) : ℚ)) : ℝ) ≤
        ((sr2fsF s - L.gain 0 α xs + sr2lvkdKeta L W * η : ℚ) : ℝ) := by exact_mod_cast hq
    have e' : a + e1 + e + -x =
        (((s.A + (s.R + s.B + L.k xs + 2 * η) + η - L.mix xs (sr2lvkdiSc L W α) : ℚ)) : ℝ) := by
      simp only [a, e1, e, hx]; push_cast; ring
    rw [e']
    exact hq'
  have h2x : (2 : ℝ) ^ |x| ≤ (2 : ℝ) ^ sr2lvkdfX0 L W :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hX
  exact mul_le_mul (by gcongr) (sr2lvkdw_rpow_le hN1 hexp) (Real.rpow_nonneg hNR.le _)
    (by positivity)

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
# Shared-rows 2.8532298: the projected pair weights (`ModSr2LayVisKindProjRestPeWt`)

Prefix `sr2lvkpw`. Step 5 of the projected `pe_final`, as the dense `sr2lvkdf_wsum`: the pair
weight `sr2lvkpWq` does not depend on the target tag, and
`2^{nK} Σ_{l₁ < 2^{nK}} wt(l₁) ≤ 49 · 2^E · N^{R + B + k + 2η}` (`sr2lvkpw_wsum`), where the
target widths `MF + MO` of the full geometry `sr2lvkpPar` exceed `n R` by at most `E ≥ 0` bits
(the projected target slots: `δ + 1` per cell and the padding cells, ModSr2LayVisKindProjRestPeExp).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}


/-- **Step 5: the weights.** -/
theorem sr2lvkpw_wsum (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {N : ℕ} (hN : 2 ≤ N)
    {η : ℚ} (hη : 0 ≤ η) {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (hsize : Sr2SizeEta N (S.st (sr2lvkdXs N es)) η inst) {E : ℝ} (hE : 0 ≤ E)
    (hME : (((sr2lvkpPar L W η N es fun _ => 0).MF + (sr2lvkpPar L W η N es fun _ => 0).MO : ℕ)
      : ℝ) ≤ (Nat.log2 N : ℝ) * (((S.st (sr2lvkdXs N es)).R : ℚ) : ℝ) + E) :
    (2 : ℝ) ^ (sr2lvkpGd L W N es).nK *
        ∑ l₁ ∈ range (2 ^ (sr2lvkpGd L W N es).nK),
          (sr2lvkpWq S L W η N es inst π l₁ 0 : ℝ) ≤
      49 * (2 : ℝ) ^ E * (N : ℝ) ^ (((S.st (sr2lvkdXs N es)).R + (S.st (sr2lvkdXs N es)).B +
        L.k (sr2lvkdXs N es) + 2 * η : ℚ) : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set xs := sr2lvkdXs N es
  set s := S.st xs
  set k := L.k xs
  set n := Nat.log2 N
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hσ := sr2LSlack_pos
  have hF3 : s.R + s.A + s.B ≤ 3 := hF xs hdom
  have := hinv.k_pos; have := hinv.w_lt; have := hinv.B_gt; have := hinv.A_gt
  have := hinv.dk; have := hinv.d_pos; have := hinv.RXG; have := hinv.X_le; have := hinv.G_lt
  have := hinv.X_nonneg; have := hinv.G_nonneg
  have hk0 : 0 ≤ k := by linarith
  have hR0 : 0 ≤ s.R := by linarith
  have hBk : 0 ≤ s.B - k := by linarith
  have hB0 : 0 ≤ s.B := by linarith
  set g := sr2lvkpPar L W η N es fun _ => 0
  have hgK : g.nK = (sr2lvkpGd L W N es).nK := rfl
  set nK := (sr2lvkpGd L W N es).nK
  set M := g.MF + g.MO
  set P1 : ℝ := (sr2lvkdPw N (s.R + s.B - k) : ℝ)
  set P2 : ℝ := (sr2lvkdPw N (s.B - k) : ℝ)
  set pad : ℝ := ((2 ^ M * (numR / 2 ^ M + 1) : ℕ) : ℝ)
  have hT : ((2 ^ nK : ℕ) : ℝ) = (2 : ℝ) ^ nK := by push_cast; rfl
  -- the sum
  have hsum : ∑ l₁ ∈ range (2 ^ nK), (sr2lvkpWq S L W η N es inst π l₁ 0 : ℝ) ≤
      (2 : ℝ) ^ nK * (P1 + pad * P2) + ((numR * inst.capB : ℕ) : ℝ) := by
    have e : ∀ l₁, (sr2lvkpWq S L W η N es inst π l₁ 0 : ℝ) =
        P1 + pad * P2 + (sr2lvkdMass inst π nK l₁ : ℝ) := fun l₁ => by
      simp only [sr2lvkpWq, P1, P2, pad, M, s, k, xs, g, hgK]
      push_cast; ring
    simp_rw [e]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hT]
    gcongr
    have := sr2lvkdf_mass_sum inst π nK
    exact_mod_cast this
  -- sizes
  have hnT : (2 : ℝ) ^ nK ≤ (N : ℝ) ^ (k : ℝ) := sr2lvkdw_two_nK hset hN1 hdom (W := W)
  obtain ⟨hnumR, -, -, -, hcapB⟩ := hsize
  have hnumR' : (numR : ℝ) ≤ (N : ℝ) ^ ((s.R + η : ℚ) : ℝ) :=
    (Nat.cast_le.2 hnumR).trans (sr2lvkdw_size hN1 (by linarith)).2
  have hcapB' : (inst.capB : ℝ) ≤ (N : ℝ) ^ ((s.B + η : ℚ) : ℝ) :=
    (Nat.cast_le.2 hcapB).trans (sr2lvkdw_size hN1 (by linarith)).2
  have hP1 : P1 ≤ 16 * (N : ℝ) ^ ((s.R + s.B - k : ℚ) : ℝ) :=
    sr2lvkdf_pw_le hN1 (by linarith) (by linarith)
  have hP2 : P2 ≤ 16 * (N : ℝ) ^ ((s.B - k : ℚ) : ℝ) :=
    sr2lvkdf_pw_le hN1 hBk (by linarith)
  -- 2^M ≤ 2^E N^R
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ E := Real.one_le_rpow (by norm_num) hE
  have hM : ((2 ^ M : ℕ) : ℝ) ≤ (2 : ℝ) ^ E * (N : ℝ) ^ ((s.R : ℚ) : ℝ) := by
    have h1 : ((2 ^ M : ℕ) : ℝ) = (2 : ℝ) ^ ((M : ℕ) : ℝ) := by
      push_cast; rw [Real.rpow_natCast]
    rw [h1]
    calc (2 : ℝ) ^ ((M : ℕ) : ℝ) ≤ (2 : ℝ) ^ (E + (n : ℝ) * ((s.R : ℚ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ E * (2 : ℝ) ^ ((n : ℝ) * ((s.R : ℚ) : ℝ)) := Real.rpow_add (by norm_num) _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (sr2lvkdp_two_rpow_le hN1 (by exact_mod_cast hR0)) (by positivity)
  have hpad : pad ≤ 2 * (2 : ℝ) ^ E * (N : ℝ) ^ ((s.R + η : ℚ) : ℝ) := by
    have h1 : 2 ^ M * (numR / 2 ^ M + 1) ≤ numR + 2 ^ M := by
      have := Nat.mul_div_le numR (2 ^ M); rw [mul_add, mul_one]; omega
    have h1' : pad ≤ (numR : ℝ) + ((2 ^ M : ℕ) : ℝ) := by
      simp only [pad]; exact_mod_cast h1
    have h2 : (N : ℝ) ^ ((s.R : ℚ) : ℝ) ≤ (N : ℝ) ^ ((s.R + η : ℚ) : ℝ) :=
      sr2lvkdw_rpow_le hN1 (by push_cast; linarith [(by exact_mod_cast hη : (0 : ℝ) ≤ η)])
    have h3 : (2 : ℝ) ^ E * (N : ℝ) ^ ((s.R : ℚ) : ℝ) ≤
        (2 : ℝ) ^ E * (N : ℝ) ^ ((s.R + η : ℚ) : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (numR : ℝ) ≤ (2 : ℝ) ^ E * (N : ℝ) ^ ((s.R + η : ℚ) : ℝ) :=
      hnumR'.trans (le_mul_of_one_le_left (Real.rpow_nonneg hNR.le _) hE1)
    linarith
  -- combine
  set a : ℝ := ((s.R : ℚ) : ℝ)
  set b : ℝ := ((s.B : ℚ) : ℝ)
  set κ : ℝ := ((k : ℚ) : ℝ)
  set e : ℝ := ((η : ℚ) : ℝ)
  set X : ℝ := (2 : ℝ) ^ E
  have he : 0 ≤ e := by simp only [e]; exact_mod_cast hη
  have hpw : ∀ x y : ℝ, (N : ℝ) ^ x * (N : ℝ) ^ y = (N : ℝ) ^ (x + y) :=
    fun x y => (Real.rpow_add hNR x y).symm
  have hmono : ∀ x y : ℝ, x ≤ y → (N : ℝ) ^ x ≤ (N : ℝ) ^ y := fun x y h => sr2lvkdw_rpow_le hN1 h
  have c1 : ((s.R + s.B - k : ℚ) : ℝ) = a + b - κ := by push_cast; ring
  have c2 : ((s.B - k : ℚ) : ℝ) = b - κ := by push_cast; ring
  have c3 : ((s.R + η : ℚ) : ℝ) = a + e := by push_cast; ring
  have c4 : ((s.B + η : ℚ) : ℝ) = b + e := by push_cast; ring
  have c5 : ((s.R + s.B + k + 2 * η : ℚ) : ℝ) = a + b + κ + 2 * e := by push_cast; ring
  rw [c1] at hP1; rw [c2] at hP2; rw [c3] at hnumR' hpad; rw [c4] at hcapB'; rw [c5]
  have hnT0 : (0 : ℝ) ≤ (2 : ℝ) ^ nK := by positivity
  have hP10 : 0 ≤ P1 := Nat.cast_nonneg _
  have hP20 : 0 ≤ P2 := Nat.cast_nonneg _
  have hpad0 : 0 ≤ pad := Nat.cast_nonneg _
  have hX0 : 0 ≤ X := by positivity
  have hsum' := mul_le_mul_of_nonneg_left hsum hnT0
  have t1 : (2 : ℝ) ^ nK * ((2 : ℝ) ^ nK * (P1 + pad * P2)) ≤
      (N : ℝ) ^ κ * ((N : ℝ) ^ κ * (16 * (N : ℝ) ^ (a + b - κ) +
        2 * X * (N : ℝ) ^ (a + e) * (16 * (N : ℝ) ^ (b - κ)))) := by
    gcongr
  have t2 : (2 : ℝ) ^ nK * ((numR * inst.capB : ℕ) : ℝ) ≤
      (N : ℝ) ^ κ * ((N : ℝ) ^ (a + e) * (N : ℝ) ^ (b + e)) := by
    push_cast
    gcongr
  have q1 : (N : ℝ) ^ κ * ((N : ℝ) ^ κ * (16 * (N : ℝ) ^ (a + b - κ) +
        2 * X * (N : ℝ) ^ (a + e) * (16 * (N : ℝ) ^ (b - κ)))) =
      16 * (N : ℝ) ^ (a + b + κ) + 32 * X * (N : ℝ) ^ (a + b + κ + e) := by
    have u1 : (N : ℝ) ^ κ * (N : ℝ) ^ κ * (N : ℝ) ^ (a + b - κ) = (N : ℝ) ^ (a + b + κ) := by
      rw [hpw, hpw]; congr 1; ring
    have u2 : (N : ℝ) ^ κ * (N : ℝ) ^ κ * ((N : ℝ) ^ (a + e) * (N : ℝ) ^ (b - κ)) =
        (N : ℝ) ^ (a + b + κ + e) := by
      rw [hpw, hpw, hpw]; congr 1; ring
    linear_combination 16 * u1 + 32 * X * u2
  have q2 : (N : ℝ) ^ κ * ((N : ℝ) ^ (a + e) * (N : ℝ) ^ (b + e)) =
      (N : ℝ) ^ (a + b + κ + 2 * e) := by
    rw [hpw, hpw]; congr 1; ring
  have m1 : (N : ℝ) ^ (a + b + κ) ≤ (N : ℝ) ^ (a + b + κ + 2 * e) := hmono _ _ (by linarith)
  have m2 : (N : ℝ) ^ (a + b + κ + e) ≤ (N : ℝ) ^ (a + b + κ + 2 * e) := hmono _ _ (by linarith)
  have hN0 : 0 ≤ (N : ℝ) ^ (a + b + κ + 2 * e) := Real.rpow_nonneg hNR.le _
  have m3 : X * (N : ℝ) ^ (a + b + κ + e) ≤ X * (N : ℝ) ^ (a + b + κ + 2 * e) :=
    mul_le_mul_of_nonneg_left m2 hX0
  have m4 : (N : ℝ) ^ (a + b + κ + 2 * e) ≤ X * (N : ℝ) ^ (a + b + κ + 2 * e) :=
    le_mul_of_one_le_left hN0 hE1
  rw [mul_add] at hsum'
  nlinarith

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
# Shared-rows 2.8532298: the projected `pe_final` (`ModSr2LayVisKindProjRestPeDone`)

Prefix `sr2lvkpv`.
1. –2. `sr2lvkpef_moment`: moment `≤ N^A (na0 + 1) Z`, `sr2lvkpef_Z_le`;
3. –4. `sr2lvkpzq_fac`: `Σ_{l₂} Pm(l₁, l₂) ≤ 2^{nK} Loss² 2^{−n mix(score′)} 2^{cell exponent}`;
5. `sr2lvkpw_wsum`: `2^{nK} Σ_{l₁} wt(l₁) ≤ 49 · 2^E · N^{R + B + k + 2η}`;
6. `sr2lvkpy_exp`: the exponent, with the padding guards `sr2lvkpv_pad` from the ledger
   (`Sr2VisCoreOK.pad`).
Constants: `N0 = max N_frame 2^{⌈K MB/σ⌉ + n0 + 1}`, `C0 = (na0 + 1) · 49 · 2^{C1} · 2^{X0}`,
`K0 = 0`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}

/-- **The padding guards** of the projected words, from the ledger (`Sr2VisCoreOK.pad`). -/
theorem sr2lvkpv_pad (hL : Sr2LaySpecOK S L)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) : Sr2lvkpyPad L W := by
  intro j hP
  obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W j.2 hP
  simp only [Fin.eta] at hb hd
  obtain ⟨h1, h2, h3⟩ := (hW j).pad b hb
  have hσ := sr2LSlack_pos
  have hcq : sr2lvkpCq L j.val = (L.blk j).s.A - (L.blk j).s.X := by
    simpa using sr2lvkpl_cq L j.2
  refine ⟨by rw [hcq]; linarith, ?_, fun α hα => ?_⟩
  · have hT : sr2lvkdTy L W j = .sparse ((sr2lvkdProd L W j).axes
        ⟨(L.blk j).s.R - (W j).m + (W j).o, (W j).o + b.y, (W j).o - b.extra, b.fan⟩) 1 :=
      sr2lvkpd_factor (W j) (L.blk j).s (L.blk j).w (L.blk j).d 1 hb hd
    have hc : (0 : ℚ) < (sr2lvkdProd L W j).c := hσ.trans_le (sr2lvkdd_c hW j)
    have hc' : (sr2lvkdProd L W j).c = (L.blk j).s.A - (L.blk j).s.X := rfl
    rw [hT]
    simp only [IncFactor.price, Nat.cast_one, one_mul, Sr2ProductRec.axes]
    have key : (L.blk j).s.R - (W j).m ≤
        20 / 33 * sr2lvkpCq L j.val * ((sr2lvkdProd L W j).alloc / (sr2lvkdProd L W j).c) := by
      rw [hcq, ← hc', mul_assoc, mul_div_cancel₀ _ hc.ne']
      have e : (W j).prod (L.blk j).s (L.blk j).w (L.blk j).d = sr2lvkdProd L W j := rfl
      rw [e] at h2
      linarith
    have := (Rat.cast_le (K := ℝ)).mpr key
    push_cast at this ⊢
    exact this
  · exact le_trans hσ.le (h3 _ (sr2lvkdi_alt_mem hL hW j hα))

/-- `kη ≥ 8/σ + 16`. -/
theorem sr2lvkpv_keta (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    (8000000016 : ℚ) ≤ sr2lvkpKη L W := by
  have h0 : (0 : ℝ) ≤ ∑ j, |(sr2lvkdTy L W j).price| := sum_nonneg fun _ _ => abs_nonneg _
  have hσv : ((sr2LSlack : ℚ) : ℝ) = 1 / 1000000000 := by rw [sr2LSlack_eq]; norm_num
  have h1 : (8000000000 : ℝ) ≤ (∑ j, |(sr2lvkdTy L W j).price| + 8) / (sr2LSlack : ℝ) := by
    rw [hσv, le_div_iff₀ (by norm_num)]; linarith
  have h2 := h1.trans (Nat.le_ceil _)
  have h3 : (8000000000 : ℕ) ≤ ⌈(∑ j, |(sr2lvkdTy L W j).price| + 8) / (sr2LSlack : ℝ)⌉₊ := by
    exact_mod_cast h2
  have : 8000000016 ≤ sr2lvkpKη L W := by unfold sr2lvkpKη; omega
  exact_mod_cast this

/-- The chain of the steps, as real inequalities. -/
theorem sr2lvkpv_chain {mo NA c Z Ws tn Lq ex tc P tE Ne G : ℝ} (h1 : mo ≤ NA * (c * Z))
    (h2 : Z ≤ Ws * (tn * (Lq * ex) * tc)) (h3 : tn * Ws ≤ 49 * tE * P) (h4 : Lq ≤ Ne)
    (h5 : tE * (ex * tc) ≤ G) (hL2 : 0 ≤ Lq)
    (hNA : 0 ≤ NA) (hc : 0 ≤ c) (hWs : 0 ≤ Ws) (htn : 0 ≤ tn) (hex : 0 ≤ ex) (htc : 0 ≤ tc)
    (hNe : 0 ≤ Ne) (hP : 0 ≤ P) (htE : 0 ≤ tE) :
    mo ≤ NA * (c * (49 * P * Ne * G)) := by
  have e : Ws * (tn * (Lq * ex) * tc) = (tn * Ws) * Lq * (ex * tc) := by ring
  rw [e] at h2
  have hT : 0 ≤ tn * Ws := mul_nonneg htn hWs
  have he : 0 ≤ ex * tc := mul_nonneg hex htc
  have a1 : (tn * Ws) * Lq * (ex * tc) ≤ (49 * tE * P) * Ne * (ex * tc) :=
    mul_le_mul_of_nonneg_right (mul_le_mul h3 h4 hL2 (by positivity)) he
  have a2 : (49 * tE * P) * Ne * (ex * tc) = 49 * P * Ne * (tE * (ex * tc)) := by ring
  have hPN : 0 ≤ 49 * P * Ne := by positivity
  have a3 : 49 * P * Ne * (tE * (ex * tc)) ≤ 49 * P * Ne * G := mul_le_mul_of_nonneg_left h5 hPN
  have : Z ≤ 49 * P * Ne * G := h2.trans (a1.trans (a2 ▸ a3))
  exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hc) hNA)

open Light in
/-- **`pe_final` of the projected family.** -/
theorem sr2lvkpr_pe_done : stub_pi% @sr2lvkpr_pe.stmt := by
  intro S L hL hset m har hF W hW hcap hproj η hη hηmax
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  obtain ⟨n0, hn0⟩ := sr2lvkdi_loss hL hW (ε := (η : ℝ) * Real.log 2) (by positivity)
  obtain ⟨N1, hN1, hfr⟩ := sr2lvkpr_frame_done S L hL hset har hF W hW hcap hproj η hη hηmax
  set T1 : ℚ := (sr2lvkdK L W * sr2lvkpMB L W : ℕ) / sr2LSlack
  set m0 := ⌈T1⌉₊ + n0 + 1
  have hX00 : 0 ≤ sr2lvkdfX0 L W :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨max N1 (2 ^ m0), ((L.na 0 : ℝ) + 1) * 49 * (2 : ℝ) ^ sr2lvkpyC1 L W *
    (2 : ℝ) ^ sr2lvkdfX0 L W, 0, le_trans hN1 (le_max_left _ _), by positivity, ?_⟩
  intro lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre
  refine ⟨fun φ hφ p hp α hα => ?_⟩
  have hNm : 2 ^ m0 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := m0); omega
  have hlog : m0 ≤ Nat.log2 N := (Nat.le_log2 hN0).2 hNm
  have hN2 : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ m0 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN1' : 1 ≤ N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : T1 ≤ (Nat.log2 N : ℚ) :=
    (Nat.le_ceil T1).trans (by exact_mod_cast (by omega : ⌈T1⌉₊ ≤ Nat.log2 N))
  have hn : n0 ≤ Nat.log2 N := by omega
  have hNK : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ) := by
    have : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℚ) ≤ sr2LSlack * (Nat.log2 N : ℕ) := by
      have := (div_le_iff₀ hσ).1 hn1
      linarith
    exact_mod_cast this
  have hnp : L.np = 1 := by
    have h := hL.np ⟨0, hL.nb_pos⟩
    rw [(hW _).pops] at h
    simpa using h.symm
  have hp0 : p = 0 := by omega
  subst hp0
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  obtain ⟨-, hdec, -⟩ := hpre.pool
  have hBig := sr2lvkpb_big L W hW
  have hpad := sr2lvkpv_pad hL hW
  have hchunk := (hfr lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE
    (le_trans (le_max_left _ _) hN) hpre).hchunk
  -- steps 1–2
  have h1 := sr2lvkpef_moment hL hW hN2 es η inst π (Sr2lcRd.ofCsr csr) hdec φ hφ hα
  have hZ := sr2lvkpef_Z_le (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpBt L W η N es)
    (fun l₁ l₂ => (sr2lvkpWq S L W η N es inst π l₁ l₂ : ℝ))
    (fun l₁ => (sr2lvkpWq S L W η N es inst π l₁ 0 : ℝ)) (fun _ _ => rfl)
    (fun _ => Nat.cast_nonneg _) (fun α l₁ l₂ X₁ X₂ => (sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℝ))
    (fun α l₁ l₂ X₁ X₂ => sr2lvkpz_Tq_nonneg L W η N es α l₁ l₂ X₁ X₂) α
  -- steps 3–4
  set nK := (sr2lvkpGd L W N es).nK
  set Ls := sr2lvkdiLoss (sr2lvkdGeoOf L W N es)
  set ex := Real.exp (-((Nat.log2 N : ℝ) * (L.mix (sr2lvkdXs N es) (sr2lvkpzqSc L W α) : ℝ) *
    Real.log 2))
  set CE := sr2lvkpzqCellExp L W η N es α
  have hZ2 : sr2lvkpeZ (2 ^ nK) (sr2lvkpBt L W η N es)
      (fun l₁ l₂ => (sr2lvkpWq S L W η N es inst π l₁ l₂ : ℝ))
      (fun α l₁ l₂ X₁ X₂ => (sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℝ)) α ≤
      (∑ l₁ ∈ range (2 ^ nK), (sr2lvkpWq S L W η N es inst π l₁ 0 : ℝ)) *
        ((2 : ℝ) ^ nK * (Ls ^ 2 * ex) * (2 : ℝ) ^ CE) := by
    refine hZ.trans ?_
    rw [sum_mul]
    exact sum_le_sum fun l₁ _ => mul_le_mul_of_nonneg_left
      (sr2lvkpzq_fac hL hW hBig η hdom hchunk hα l₁) (Nat.cast_nonneg _)
  -- step 5
  have hE0 := sr2lvkpy_E_nonneg hL hW hη.le hdom hNK hBig
  have hwt := sr2lvkpw_wsum hset hF hN2 hη.le hdom inst π hpre.size hE0
    (sr2lvkpy_width hL hW hη.le hdom hNK hBig)
  -- the loss
  have hLs0 : 0 ≤ Ls := by
    simp only [Ls]; unfold sr2lvkdiLoss sr2lvcmLoss; positivity
  have hloss := (hn0 N es hdom hn).trans (sr2lvkdf_exp_eta hN1' hηR.le)
  have hLs2 : Ls ^ 2 ≤ (N : ℝ) ^ (2 * (η : ℝ)) := by
    calc Ls ^ 2 ≤ ((N : ℝ) ^ (η : ℝ)) ^ 2 := pow_le_pow_left₀ hLs0 hloss 2
      _ = (N : ℝ) ^ (2 * (η : ℝ)) := by
        rw [← Real.rpow_mul_natCast hNR.le]; congr 1; push_cast; ring
  -- step 6: the exponent
  set n := Nat.log2 N
  set x : ℝ := ((L.mix (sr2lvkdXs N es) (sr2lvkdiSc L W α) : ℚ) : ℝ) with hx
  have h6 := sr2lvkpy_exp hL hset hF hW hη.le hdom hNK hBig hpad hα
  have hZη : 0 ≤ sr2lvkpyZ η := by
    unfold sr2lvkpyZ
    have : (0 : ℝ) < ((sr2LSlack : ℚ) : ℝ) := by exact_mod_cast hσ
    positivity
  have hG : (2 : ℝ) ^ sr2lvkpyE L W η N es * (ex * (2 : ℝ) ^ CE) ≤
      (2 : ℝ) ^ sr2lvkpyC1 L W * ((2 : ℝ) ^ |x| * (N : ℝ) ^ (-x) * (N : ℝ) ^ sr2lvkpyZ η) := by
    have e1 : ex = (2 : ℝ) ^ (-((n : ℝ) * ((L.mix (sr2lvkdXs N es) (sr2lvkpzqSc L W α) : ℚ) : ℝ))) := by
      simp only [ex]
      rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
    have e2 : (2 : ℝ) ^ sr2lvkpyE L W η N es * (ex * (2 : ℝ) ^ CE) =
        (2 : ℝ) ^ (-((n : ℝ) * ((L.mix (sr2lvkdXs N es) (sr2lvkpzqSc L W α) : ℚ) : ℝ)) +
          (CE + sr2lvkpyE L W η N es)) := by
      rw [e1, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]; ring
    rw [e2]
    have h7 : (2 : ℝ) ^ (-((n : ℝ) * ((L.mix (sr2lvkdXs N es) (sr2lvkpzqSc L W α) : ℚ) : ℝ)) +
          (CE + sr2lvkpyE L W η N es)) ≤
        (2 : ℝ) ^ (-((n : ℝ) * x) + (n : ℝ) * sr2lvkpyZ η + sr2lvkpyC1 L W) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h6
    refine h7.trans ?_
    rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    have h8 : (2 : ℝ) ^ (-((n : ℝ) * x)) ≤ (2 : ℝ) ^ |x| * (N : ℝ) ^ (-x) := by
      have := sr2lvkdf_exp_le hN2 x
      have e3 : Real.exp (-((n : ℝ) * x * Real.log 2)) = (2 : ℝ) ^ (-((n : ℝ) * x)) := by
        rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
      rw [e3] at this; exact this
    have h9 : (2 : ℝ) ^ ((n : ℝ) * sr2lvkpyZ η) ≤ (N : ℝ) ^ sr2lvkpyZ η :=
      sr2lvkdp_two_rpow_le hN1' hZη
    have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ sr2lvkpyC1 L W := by positivity
    calc (2 : ℝ) ^ (-((n : ℝ) * x)) * (2 : ℝ) ^ ((n : ℝ) * sr2lvkpyZ η) *
          (2 : ℝ) ^ sr2lvkpyC1 L W
        ≤ ((2 : ℝ) ^ |x| * (N : ℝ) ^ (-x)) * (N : ℝ) ^ sr2lvkpyZ η * (2 : ℝ) ^ sr2lvkpyC1 L W := by
          gcongr
      _ = _ := by ring
  -- chain
  have hc := sr2lvkpv_chain h1 hZ2 hwt hLs2 hG (sq_nonneg _) (Real.rpow_nonneg hNR.le _) (by positivity)
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity) (Real.exp_pos _).le
    (by positivity) (Real.rpow_nonneg hNR.le _) (Real.rpow_nonneg hNR.le _) (by positivity)
  refine hc.trans ?_
  -- the final exponent
  set xs := sr2lvkdXs N es
  set s := S.st xs
  have hX := sr2lvkdf_mix_abs hL hdom hα (W := W)
  have hg := sr2lvkdf_gain hL hW hdom hα
  have hK := sr2lvkpv_keta L W
  have hpw : ∀ a b : ℝ, (N : ℝ) ^ a * (N : ℝ) ^ b = (N : ℝ) ^ (a + b) :=
    fun a b => (Real.rpow_add hNR a b).symm
  set a : ℝ := ((s.A : ℚ) : ℝ)
  set e1 : ℝ := ((s.R + s.B + L.k xs + 2 * η : ℚ) : ℝ)
  set Zη := sr2lvkpyZ η
  have hprod : (N : ℝ) ^ a * (((L.na 0 : ℝ) + 1) * (49 * (N : ℝ) ^ e1 *
      (N : ℝ) ^ (2 * (η : ℝ)) * ((2 : ℝ) ^ sr2lvkpyC1 L W *
        ((2 : ℝ) ^ |x| * (N : ℝ) ^ (-x) * (N : ℝ) ^ Zη)))) =
      (((L.na 0 : ℝ) + 1) * 49 * (2 : ℝ) ^ sr2lvkpyC1 L W * (2 : ℝ) ^ |x|) *
        (N : ℝ) ^ (a + e1 + 2 * (η : ℝ) + -x + Zη) := by
    rw [← hpw, ← hpw, ← hpw, ← hpw]; ring
  rw [hprod]
  unfold sr2lcPow
  rw [pow_zero, mul_one]
  have hexp : a + e1 + 2 * (η : ℝ) + -x + Zη ≤
      ((sr2fsF (S.st (es.map (srExchRate N))) - L.gain 0 α (es.map (srExchRate N)) +
        sr2LSlack / 4 + sr2lvkpKη L W * η : ℚ) : ℝ) := by
    have hq : s.A + (s.R + s.B + L.k xs + 2 * η) + 2 * η - L.mix xs (sr2lvkdiSc L W α) +
        (sr2LSlack * (12463 / 52800) + η * (3 / sr2LSlack + 12463 / 52800)) ≤
        sr2fsF s - L.gain 0 α xs + sr2LSlack / 4 + sr2lvkpKη L W * η := by
      have hk := mul_le_mul_of_nonneg_right hK hη.le
      have hσv : sr2LSlack = 1 / 1000000000 := by rw [sr2LSlack_eq]; norm_num
      rw [hσv]
      unfold sr2fsF
      norm_num at hk ⊢
      linarith
    have hq' := (Rat.cast_le (K := ℝ)).mpr hq
    have e' : a + e1 + 2 * (η : ℝ) + -x + Zη =
        (((s.A + (s.R + s.B + L.k xs + 2 * η) + 2 * η - L.mix xs (sr2lvkdiSc L W α) +
        (sr2LSlack * (12463 / 52800) + η * (3 / sr2LSlack + 12463 / 52800)) : ℚ)) : ℝ) := by
      simp only [a, e1, Zη, hx, sr2lvkpyZ]; push_cast; ring
    rw [e']
    exact hq'
  have h2x : (2 : ℝ) ^ |x| ≤ (2 : ℝ) ^ sr2lvkdfX0 L W :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hX
  exact mul_le_mul (by gcongr) (sr2lvkdw_rpow_le hN1' hexp) (Real.rpow_nonneg hNR.le _)
    (by positivity)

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
# Shared-rows 2.8532298: upper bound on the target widths (`ModSr2LayVisKindProjRestPeWidth`)

**Final statement** (`sr2lvkpy_width_le`; hypotheses as `sr2lvkprp_nOut` without `hn`/`hP`/`hR`/`word`):
`(g.MF + g.MO : ℝ) ≤ n (R + ε) + C0` with `g = sr2lvkpPar L W η N es fun _ => 0`,
`n = Nat.log2 N`, `R = (S.st (sr2lvkdXs N es)).R`, `ε = sr2lvkpyZ η = σ κ + η (3/σ + κ)`
(`κ = 12463/52800`; `sr2lvkpy_Z_le`: `ε ≤ σ/2` for `η ≤ σ²/16`, `σ = 10^-9`), and
`C0 = sr2lvkpyC1 L W`. Equivalently `sr2lvkpyE ≤ n ε + C0` (`sr2lvkpy_E_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Width

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  (hF : Sr2StepFBound S)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
  (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ))
  (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) (hpad : Sr2lvkpyPad L W)
include hL hset hF hW hη hdom hN hBig hpad

set_option maxHeartbeats 1000000 in
/-- **The width excess is at most `n Z(η) + C1`.** -/
theorem sr2lvkpy_E_le :
    sr2lvkpyE L W η N es ≤ (Nat.log2 N : ℝ) * sr2lvkpyZ η + sr2lvkpyC1 L W := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set t := sr2lvkpT L W η N es
  set M := sr2lvkpMB L W
  set Lr := sr2lvkdLr L η N
  set Q := ∑ j, (sr2lvkdTy L W j).price
  have hσ := sr2LSlack_pos
  have hσR : (0 : ℝ) < ((sr2LSlack : ℚ) : ℝ) := by exact_mod_cast hσ
  have hMpos : (0 : ℝ) < M := by exact_mod_cast sr2lvkprx_MB_pos L W
  have hLr0 : 0 ≤ Lr := sr2lvkprx_Lr_nonneg L hη N
  have hLrn : (n : ℝ) ≤ Lr := sr2lvkprf_Lr_ge L hη N
  have hcq : ∀ j : Fin L.nb, sr2lvkpIsP L W j.val = true → (0 : ℚ) < sr2lvkpCq L j.val :=
    fun j hP => sr2lvkpl_cq_pos L W hBig j.2 hP
  -- the per-block unit `Y/c`
  set c' : Fin L.nb → ℝ := fun j => if sr2lvkpIsP L W j.val then
    (((((L.blk j).s.R - (W j).m) + sr2LSlack / 16) / sr2lvkpCq L j.val : ℚ) : ℝ) else 0
  have hc' : ∀ j, 0 ≤ c' j := fun j => by
    simp only [c']
    split
    · rename_i hP
      have hRm : 0 ≤ (L.blk j).s.R - (W j).m := by linarith [(hW j).n_pos]
      have : (0 : ℚ) ≤ (((L.blk j).s.R - (W j).m) + sr2LSlack / 16) / sr2lvkpCq L j.val :=
        div_nonneg (by linarith) (hcq j hP).le
      exact_mod_cast this
    · exact le_rfl
  obtain ⟨-, -, hcov, hcost⟩ := sr2lvkprf_group hL hW hη hdom hN c' hc'
  have hKk : ∀ j : Fin L.nb, sr2lvkpKk L W η N es j.val = sr2lvkpKs L W η N es j := fun j => by
    simp [sr2lvkpKk, j.2]
  -- Step A: the cell value
  set F : Fin L.nb → ℝ := fun j =>
    (((sr2lvkpLAB L W j.val).1 - sr2lvkpAc L W j.val + (3 * sr2lvkpDelta L W j.val + 20) : ℕ) : ℝ)
  have hle : ∀ j : Fin L.nb, sr2lvkpAc L W j.val ≤ (sr2lvkpLAB L W j.val).1 := fun j => by
    unfold sr2lvkpAc; exact min_le_left _ _
  -- Step B: the cells against the unit
  have hB : ∀ j : Fin L.nb, sr2lvkpIsP L W j.val = true → F j ≤ (M : ℝ) * c' j := by
    intro j hP
    have h := sr2lvkpy_cell hW hBig j.2 hP
    simp only [Fin.eta] at h
    simp only [F, c', hP, ite_true]
    have : ((((sr2lvkpLAB L W j.val).1 - sr2lvkpAc L W j.val +
        (3 * sr2lvkpDelta L W j.val + 20) : ℕ) : ℚ) : ℝ) ≤
        (((sr2lvkpMB L W : ℚ) * ((((L.blk j).s.R - (W j).m) + sr2LSlack / 16) /
          sr2lvkpCq L j.val) : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at this ⊢
    exact this
  have hsumB : ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((t * sr2lvkpKs L W η N es j : ℕ) : ℝ) *
          (((sr2lvkpLAB L W j.val).1 - sr2lvkpAc L W j.val : ℕ) : ℝ) else 0) ≤
      (M : ℝ) * ((t : ℝ) * ∑ j, (sr2lvkpKs L W η N es j : ℝ) * c' j) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    split
    · rename_i hP
      have hF1 := hB j hP
      have hF2 : (((sr2lvkpLAB L W j.val).1 - sr2lvkpAc L W j.val : ℕ) : ℝ) ≤ F j := by
        simp only [F]; push_cast [Nat.cast_sub (hle j)]
        have : (0 : ℝ) ≤ 3 * (sr2lvkpDelta L W j.val : ℝ) + 20 := by positivity
        push_cast at *; linarith
      have := mul_le_mul_of_nonneg_left (hF2.trans hF1)
        (Nat.cast_nonneg (t * sr2lvkpKs L W η N es j))
      push_cast at this ⊢
      nlinarith
    · rename_i hP; simp [c', hP]
  have hlamc : ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) * c' j =
      ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((L.lam xs j * ((L.blk j).s.R - (W j).m) : ℚ) : ℝ) else 0) +
      ((sr2LSlack : ℚ) : ℝ) / 16 * ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        ((L.lam xs j : ℚ) : ℝ) else 0) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [c']
    split
    · rename_i hP
      have hlam : sr2lvkpLam L W N es j = L.lam xs j * sr2lvkpCq L j.val := by
        simp [sr2lvkpLam, sr2lvkpCq, hP, j.2, xs]
      have hc0 : ((sr2lvkpCq L j.val : ℚ) : ℝ) ≠ 0 := by exact_mod_cast (hcq j hP).ne'
      rw [hlam]
      push_cast
      field_simp
    · simp
  have hsumc : ∑ j, c' j ≤ ((sr2lvkpyRho : ℚ) : ℝ) * Q := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    simp only [c']
    split
    · rename_i hP; exact sr2lvkpy_rho hW hpad j hP
    · have := sr2lvkprx_price_nonneg hW j
      have hρ : (0 : ℝ) ≤ ((sr2lvkpyRho : ℚ) : ℝ) := by unfold sr2lvkpyRho; norm_num
      positivity
  have hQ := sr2lvkprx_sum_price L W
  have hK : (1 : ℝ) ≤ sr2lvkdK L W := by exact_mod_cast sr2lvkdm_K_pos L W
  have hΛ := sr2lvkpy_Lam_le hL hW hη hdom hN hBig hpad (N := N) (es := es)
  have hΛ0 : 0 ≤ ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) :=
    sum_nonneg fun j _ => by exact_mod_cast sr2lvkprf_lam_nonneg hL hW hdom j
  have hc'0 : 0 ≤ ∑ j, c' j := sum_nonneg fun j _ => hc' j
  have hρ0 : (0 : ℝ) ≤ ((sr2lvkpyRho : ℚ) : ℝ) := by unfold sr2lvkpyRho; norm_num
  have hρv : ((sr2lvkpyRho : ℚ) : ℝ) = 833 / 1320 := by unfold sr2lvkpyRho; push_cast; norm_num
  have hQ0 : 0 ≤ Q := sum_nonneg fun j _ => sr2lvkprx_price_nonneg hW j
  have hpadB : (∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ)) * Lr / sr2lvkdK L W * ∑ j, c' j ≤
      11 / 10 * Lr * (((sr2lvkpyRho : ℚ) : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4) := by
    have hK0 : (0 : ℝ) < sr2lvkdK L W := by linarith
    have h1 : ∑ j, c' j / sr2lvkdK L W ≤ ((sr2lvkpyRho : ℚ) : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4 := by
      rw [← sum_div, div_le_iff₀ hK0]
      calc ∑ j, c' j ≤ ((sr2lvkpyRho : ℚ) : ℝ) * Q := hsumc
        _ ≤ ((sr2lvkpyRho : ℚ) : ℝ) * ((sr2lvkdK L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4) :=
            mul_le_mul_of_nonneg_left hQ hρ0
        _ = _ := by ring
    have e : (∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ)) * Lr / sr2lvkdK L W * ∑ j, c' j =
        (∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ)) * Lr * (∑ j, c' j / sr2lvkdK L W) := by
      rw [← sum_div]; ring
    rw [e]
    have h2 : 0 ≤ ∑ j, c' j / sr2lvkdK L W := by rw [← sum_div]; exact div_nonneg hc'0 hK0.le
    calc (∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ)) * Lr * (∑ j, c' j / sr2lvkdK L W)
        ≤ 11 / 10 * Lr * (∑ j, c' j / sr2lvkdK L W) := by gcongr
      _ ≤ _ := by gcongr
  have hconst : (M : ℝ) * (1 + L.nb / sr2lvkdK L W) * ∑ j, c' j ≤
      (M : ℝ) * (1 + L.nb) * (((sr2lvkpyRho : ℚ) : ℝ) * Q) := by
    have : (L.nb : ℝ) / sr2lvkdK L W ≤ L.nb := div_le_self (Nat.cast_nonneg _) hK
    have h0 : (0 : ℝ) ≤ (L.nb : ℝ) / sr2lvkdK L W := by positivity
    gcongr
  -- Σ_P λ ≤ 1
  have hlam1 : ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then ((L.lam xs j : ℚ) : ℝ) else 0) ≤ 1 := by
    have hs := hL.lam_sum xs hdom
    have : ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then ((L.lam xs j : ℚ) : ℝ) else 0) ≤
        ∑ j : Fin L.nb, ((L.lam xs j : ℚ) : ℝ) := sum_le_sum fun j _ => by
      split
      · exact le_rfl
      · exact_mod_cast hL.lam_nonneg _ hdom j
    have h1 : ∑ j : Fin L.nb, ((L.lam xs j : ℚ) : ℝ) = 1 := by
      rw [← Rat.cast_sum, hs]; simp
    linarith
  have hlam0 : 0 ≤ ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then ((L.lam xs j : ℚ) : ℝ) else 0) :=
    sum_nonneg fun j _ => by
      split
      · exact_mod_cast hL.lam_nonneg _ hdom j
      · exact le_rfl
  have hlam' : (sr2lvkpyE L W η N es) ≤
      (M : ℝ) * ((t : ℝ) * ∑ j, (sr2lvkpKs L W η N es j : ℝ) * c' j) -
        (n : ℝ) * ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
          ((L.lam xs j * ((L.blk j).s.R - (W j).m) : ℚ) : ℝ) else 0) := by
    unfold sr2lvkpyE
    have : ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
      ((sr2lvkpT L W η N es * sr2lvkpKs L W η N es j : ℕ) : ℝ) *
        (((sr2lvkpLAB L W j.val).1 - sr2lvkpAc L W j.val : ℕ) : ℝ) else 0) ≤
        (M : ℝ) * ((t : ℝ) * ∑ j, (sr2lvkpKs L W η N es j : ℝ) * c' j) := hsumB
    linarith
  rw [hlamc] at hcost
  have hpart : Lr * (((sr2LSlack : ℚ) : ℝ) / 16 * ∑ j : Fin L.nb,
      (if sr2lvkpIsP L W j.val then ((L.lam xs j : ℚ) : ℝ) else 0)) ≤
      Lr * (((sr2LSlack : ℚ) : ℝ) / 16) := by
    have := mul_le_mul_of_nonneg_left hlam1 (by positivity : (0 : ℝ) ≤ ((sr2LSlack : ℚ) : ℝ) / 16)
    exact mul_le_mul_of_nonneg_left (by linarith) hLr0
  have hkap : Lr * (((sr2LSlack : ℚ) : ℝ) / 16) +
      11 / 10 * Lr * (((sr2lvkpyRho : ℚ) : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4) =
      Lr * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) := by
    rw [hρv]; ring
  have hb : sr2lvkpyE L W η N es ≤
      (sr2lvkdLr L η N - Nat.log2 N) * ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
          ((L.lam (sr2lvkdXs N es) j * ((L.blk j).s.R - (W j).m) : ℚ) : ℝ) else 0) +
        sr2lvkdLr L η N * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) +
        (sr2lvkpMB L W : ℝ) * (1 + L.nb) * (((sr2lvkpyRho : ℚ) : ℝ) *
          ∑ j, (sr2lvkdTy L W j).price) := by
    nlinarith
  clear hlam' hcost hpart hkap hsumB hlamc
  set SP := ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
          ((L.lam xs j * ((L.blk j).s.R - (W j).m) : ℚ) : ℝ) else 0)
  have hηR : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- SP ≤ 3
  have hSP0 : 0 ≤ SP := sum_nonneg fun j _ => by
    split
    · have hRm : 0 ≤ (L.blk j).s.R - (W j).m := by linarith [(hW j).n_pos]
      exact_mod_cast mul_nonneg (hL.lam_nonneg xs hdom j) hRm
    · exact le_rfl
  have hSP : SP ≤ 3 := by
    obtain ⟨_, _, _, hinv⟩ := hset xs hdom
    have hF3 := hF xs hdom
    unfold sr2fsF at hF3
    have := hinv.A_gt; have := hinv.B_gt
    have hR : (S.st xs).R = L.mix xs (fun j => (L.blk j).s.R) := by rw [hL.st _ hdom]; rfl
    have h1 : SP ≤ (((S.st xs).R : ℚ) : ℝ) := by
      rw [hR]; unfold Sr2LaySpec.mix; push_cast
      refine sum_le_sum fun j _ => ?_
      have hl : (0 : ℝ) ≤ ((L.lam xs j : ℚ) : ℝ) := by exact_mod_cast hL.lam_nonneg xs hdom j
      have hm : (0 : ℝ) ≤ (((W j).m : ℚ) : ℝ) := by
        have := (hW j).m_pos; exact_mod_cast (by linarith : (0 : ℚ) ≤ (W j).m)
      have hRm : (0 : ℝ) ≤ ((((L.blk j).s.R - (W j).m) : ℚ) : ℝ) := by
        have := (hW j).n_pos; exact_mod_cast (by linarith : (0 : ℚ) ≤ (L.blk j).s.R - (W j).m)
      push_cast at hRm
      split
      · push_cast; nlinarith
      · nlinarith
    have h2 : (((S.st xs).R : ℚ) : ℝ) ≤ 3 := by
      have : (S.st xs).R ≤ 3 := by linarith
      exact_mod_cast this
    linarith
  -- Lr − n
  have hLr : sr2lvkdLr L η N = (n : ℝ) + (n : ℝ) * ((η : ℝ) / ((sr2LSlack : ℚ) : ℝ)) +
      (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by
    unfold sr2lvkdLr; push_cast; ring
  have hc0 : (0 : ℝ) ≤ (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ (2 * L.nb + 4) / sr2LSlack := by positivity
    exact_mod_cast this
  have hσ1 : ((sr2LSlack : ℚ) : ℝ) * (12463 / 52800) ≤ 1 := by
    sr2_slack
  have hlm : (sr2lvkdLr L η N - n) * SP ≤
      3 * ((n : ℝ) * ((η : ℝ) / ((sr2LSlack : ℚ) : ℝ)) + (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ)) := by
    rw [hLr]
    have h0 : 0 ≤ (n : ℝ) * ((η : ℝ) / ((sr2LSlack : ℚ) : ℝ)) +
        (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by positivity
    have e : (n : ℝ) + (n : ℝ) * ((η : ℝ) / ((sr2LSlack : ℚ) : ℝ)) +
        (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) - n = (n : ℝ) * ((η : ℝ) / ((sr2LSlack : ℚ) : ℝ)) +
        (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by ring
    rw [e]
    nlinarith
  have hlk : sr2lvkdLr L η N * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) ≤
      (n : ℝ) * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) + (n : ℝ) * ((η : ℝ) * (12463 / 52800)) +
        (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by
    rw [hLr]
    have e : ((n : ℝ) + (n : ℝ) * ((η : ℝ) / ((sr2LSlack : ℚ) : ℝ)) +
        (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ)) * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) =
        (n : ℝ) * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) + (n : ℝ) * ((η : ℝ) * (12463 / 52800)) +
        (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left hσ1 hc0
    linarith
  have hZ : (n : ℝ) * sr2lvkpyZ η = (n : ℝ) * (((sr2LSlack : ℚ) : ℝ) * (12463 / 52800)) +
      (n : ℝ) * ((η : ℝ) * (12463 / 52800)) +
      3 * ((n : ℝ) * ((η : ℝ) / ((sr2LSlack : ℚ) : ℝ))) := by
    unfold sr2lvkpyZ; ring
  unfold sr2lvkpyC1
  rw [hZ]
  linarith

end Width

/-- `Z(η) ≤ σ/2` for `0 ≤ η ≤ σ²/16`. -/
theorem sr2lvkpy_Z_le {η : ℚ} (hη : 0 ≤ η) (hηm : η ≤ sr2LSlack ^ 2 / 16) :
    sr2lvkpyZ η ≤ ((sr2LSlack : ℚ) : ℝ) / 2 := by
  have hσv : ((sr2LSlack : ℚ) : ℝ) = 1 / 1000000000 := by rw [sr2LSlack_eq]; norm_num
  have h : (η : ℝ) ≤ ((sr2LSlack : ℚ) : ℝ) ^ 2 / 16 := by exact_mod_cast hηm
  have h0 : (0 : ℝ) ≤ η := by exact_mod_cast hη
  unfold sr2lvkpyZ
  rw [hσv] at h ⊢
  have e : (η : ℝ) * (3 / (1 / 1000000000 : ℝ) + 12463 / 52800) =
      (η : ℝ) * (3000000000 + 12463 / 52800) := by norm_num
  rw [e]
  nlinarith

section Final

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  (hF : Sr2StepFBound S)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) (hηm : η ≤ sr2LSlack ^ 2 / 16) {N : ℕ} {es : List ℕ}
  (hdom : S.dom (sr2lvkdXs N es))
  (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ))
  (hBig : sr2lvkpBig L W (sr2lvkpMB L W))
include hL hset hF hW hη hηm hdom hN hBig

/-- **Upper bound on the target widths**:
`MF + MO ≤ n (R + σ/2) + C0`, `C0 = sr2lvkpyC1 L W` (`ε = σ/2`, `σ = 10^-9`). -/
theorem sr2lvkpy_width_le :
    (((sr2lvkpPar L W η N es fun _ => 0).MF + (sr2lvkpPar L W η N es fun _ => 0).MO : ℕ) : ℝ) ≤
      (Nat.log2 N : ℝ) * ((((S.st (sr2lvkdXs N es)).R : ℚ) : ℝ) + ((sr2LSlack : ℚ) : ℝ) / 2) +
        sr2lvkpyC1 L W := by
  have h1 := sr2lvkpy_width hL hW hη hdom hN hBig (es := es)
  have h2 := sr2lvkpy_E_le hL hset hF hW hη hdom hN hBig (sr2lvkpv_pad hL hW)
  have h3 := sr2lvkpy_Z_le hη hηm
  have h4 : (0 : ℝ) ≤ (Nat.log2 N : ℝ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h3 h4
  linarith

end Final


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
# Projected wTups: the padding bound for the budget (`ModSr2LayVisKindProjRamTuAd2`)

Prefix `sr2lvkptad`. **`sr2lvkptad_pad`**: `hpad` of `sr2lkrtaN_budget` with `ε = σ/2`: for all
`N ≥ 1` (not only large `N`) `MF + MO ≤ log₂ N · (R + σ/2) + C0`. For `log₂ N ≥ T0` this is
`sr2lvkpy_width_le`; below, `MF + MO ≤ NF + NO ≤ 2 a (log₂ N + 1)` is bounded by a constant.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 4000000 in
/-- **The padding bound.** -/
theorem sr2lvkptad_pad {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} (hη : 0 ≤ η)
    (hηm : η ≤ sr2LSlack ^ 2 / 16) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (N : ℕ) (es : List ℕ), S.dom (es.map (srExchRate N)) → 1 ≤ N →
      (((sr2lvkpefG0 L W η N es).MF + (sr2lvkpefG0 L W η N es).MO : ℕ) : ℝ) ≤
        (Nat.log2 N : ℝ) * ((((S.st (es.map (srExchRate N))).R + sr2LSlack / 2 : ℚ)) : ℝ) + C0 := by
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hσr : (0 : ℝ) < ((sr2LSlack : ℚ) : ℝ) := by exact_mod_cast hσ
  have hη1 : η ≤ 1 := by
    have : sr2LSlack ^ 2 / 16 ≤ 1 := by sr2_slack
    linarith
  have hBig := sr2lvkpb_big L W hW
  obtain ⟨T0, hT0⟩ : ∃ T : ℕ, T = ⌈((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) /
      ((sr2LSlack : ℚ) : ℝ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ x, x = sr2lvkpefA L W η := ⟨_, rfl⟩
  refine ⟨max (max (sr2lvkpyC1 L W) 0) ((2 * A * T0 : ℕ) : ℝ), le_trans (le_max_right _ _)
    (le_max_left _ _), fun N es hdom hN1 => ?_⟩
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  obtain ⟨parent, t, -, inv⟩ := hset _ hdom'
  have hR0 : (0 : ℝ) ≤ (((S.st (es.map (srExchRate N))).R + sr2LSlack / 2 : ℚ) : ℝ) := by
    have h1 := inv.RXG; have h2 := inv.X_le; have h3 := inv.G_lt; have h4 := inv.w_lt
    have : (0 : ℚ) ≤ (S.st (sr2lvkdXs N es)).R + sr2LSlack / 2 := by linarith
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ (Nat.log2 N : ℝ) := Nat.cast_nonneg _
  have hC1 : sr2lvkpyC1 L W ≤ max (max (sr2lvkpyC1 L W) 0) ((2 * A * T0 : ℕ) : ℝ) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : ((2 * A * T0 : ℕ) : ℝ) ≤ max (max (sr2lvkpyC1 L W) 0) ((2 * A * T0 : ℕ) : ℝ) :=
    le_max_right _ _
  by_cases hlog : T0 ≤ Nat.log2 N
  · have hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ) := by
      have h1 : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) / ((sr2LSlack : ℚ) : ℝ) ≤ (Nat.log2 N : ℝ) :=
        (Nat.le_ceil _).trans (by rw [← hT0]; exact_mod_cast hlog)
      have := (div_le_iff₀ hσr).1 h1
      exact this.trans_eq (mul_comm _ _)
    have hw := sr2lvkpy_width_le hL hset hF hW hη hηm hdom' hN hBig
    have e : ((((S.st (es.map (srExchRate N))).R + sr2LSlack / 2 : ℚ)) : ℝ) =
        ((((S.st (sr2lvkdXs N es)).R : ℚ) : ℝ) + ((sr2LSlack : ℚ) : ℝ) / 2) := by
      change ((((S.st (sr2lvkdXs N es)).R + sr2LSlack / 2 : ℚ)) : ℝ) = _
      push_cast; ring
    rw [e]
    exact hw.trans (by linarith)
  · push_neg at hlog
    obtain ⟨hK, hNF, hNO, -⟩ := sr2lvkpef_lin2 hL W hη hdom'
    have hNO' : (sr2lvkpefG0 L W η N es).NO = sr2lvkpgiNO L W η N es :=
      (congrArg Sr2lvgPar.NO (sr2lvkpgi_par L W η N es (fun _ => 0))).symm
    have hMF : (sr2lvkpefG0 L W η N es).MF + (sr2lvkpefG0 L W η N es).MO ≤
        (sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es := by
      have e1 : (sr2lvkpefG0 L W η N es).MF = (sr2lvkpGd L W N es).NF - (sr2lvkpefG0 L W η N es).FF := rfl
      have e2 : (sr2lvkpefG0 L W η N es).MO = (sr2lvkpefG0 L W η N es).NO - (sr2lvkpefG0 L W η N es).FO := rfl
      omega
    have hb : (sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es ≤ 2 * A * T0 := by
      rw [← hA] at hNF hNO
      have : (Nat.log2 N + 1) ≤ T0 := hlog
      have h1 : A * (Nat.log2 N + 1) ≤ A * T0 := Nat.mul_le_mul_left _ this
      have e2 : 2 * A * T0 = 2 * (A * T0) := by ring
      rw [e2]
      omega
    have : (((sr2lvkpefG0 L W η N es).MF + (sr2lvkpefG0 L W η N es).MO : ℕ) : ℝ) ≤
        ((2 * A * T0 : ℕ) : ℝ) := by exact_mod_cast hMF.trans hb
    have := mul_nonneg hn0 hR0
    linarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: visible kind data, all words unprojected (`ModSr2LayVisKindDenseStubs`)

The dense route of `sr2lvk_data` (visible, fixed and terminal kinds): every block's word has
`proj = none`, so every block factor is dense.

  `sr2lvkdGeoOf` sets `nc := n / (log₂ n + 1)` (cells `O(log log N)` bits; per-cell losses
  `N^{o(1)}`, per-cell enumeration polylog). FamGeo: `sr2lvkd_cells_mem`,
  `sr2lvkd_cells_sdiff_card`, `Sr2lvkdGeo.secF/secO_sdiff_card` (σ_j = Σ_cells).
  Totals NF/FF/NO/FO, `par_ok`, `sigma_eq` unchanged.
* **RAM cost** checked: `N^{3k}` polylog with `3k < 1 − 3d < F − d − 1/2` (Sr2StateInv).
* **kη is spec-dependent** (main-approved): `sr2lvkdKeta L W = ⌈(Σ_j |price_j| + 4)/σ⌉₊ + 16`
  (ModSr2LayVisKindRamStubs; `sr2lvkd_ram` restated). Reason: `sr2lvkdLr = n(1 + η/σ) + O(1)`
  inflates the price by `n η mix(price)/σ`.
* `ModSr2LayVisKindFamMenu` (item 1): `sr2lvkdm_menu_ok` (hmenu), `sr2lvkdm_group` (t ≥ 1,
  ks ≤ B, coverage, cost inequality), `sr2lvkdm_ent_mem`, `sr2lvkdm_ent_dense`.
* `ModSr2LayVisKindFamDims` (item 2, dims): `sr2lvkdd_ent_dims` (entry dims = `2^{Σ k_j ⌊M ax_j⌋}`),
  `sr2lvkdd_floor_eq` (M·ax integer), `sr2lvkdd_core`/`sr2lvkdd_axis`
  (`n(mix ax + η) + 2nb + 4 ≤ t Σ k_j ⌊M ax_j⌋`), and the three frame bounds `sr2lvkdd_hI`,
  `sr2lvkdd_hM` (needs hset), `sr2lvkdd_hR` — plug into `sr2lvkdo_frame`. Hypothesis
  `hLr : K·M ≤ Lr` holds once `K·M ≤ log₂ N` (η ≥ 0); lemma not yet written.
* `ModSr2LayVisKindFamPrice`: **price field done** (`sr2lvkdp_price`, constant `sr2lvkdpC L W`,
  hypotheses: hL hset hW hdense, `0 ≤ η`, `1 ≤ N`, hdom, hLr, pool `nP ≤ N^{B−w+η}`,
  Sr2TightOrd) plus reusable `sr2lvkdp_block/mix/bits/nOut/Keta_ge/two_rpow_le`.
Remaining, in order:
2'. isize / work / tlog / tsz / sz / keycls (price done; template below). Plan as for price: `incMixPrice` of the entry =
   `Σ ks_j matrixCurve(l_j,u_j,c_j)` (`sr2itFactors_price`); grouping cost (`sr2lvkdm_group` with
   `c_j = matrixCurve ≥ 0`) ≤ `Lr (mix mc + σ/4) + O(1)`; `nOut = 2^{NF}(nP/2^{nK+FF+FO} + 1)
   ≤ 2^{n(b + η) + O(nb)}` with `b_j = B − w − k + m − o` (both cases use `room`:
   `B − w − k − f − o ≥ σ`); `2^w ≤ 32·2^{n w}` (Sr2TightOrd); ledger per block
   `Sr2ProductOK.budget_dense_real`: `b + w + mc + σ ≤ F_j − d_j`, mixed via `hL.st/hL.d`
   (copy `sr2lnkmp_mix`). isize: same with `Sr2ProductOK.arrays` (max of pair sums). work: needs
   `#tuples ≤ N^{2k + mix(f+o)}` and edges; `2k + f + o ≤ B − w + k < F − d`.
For pe_final
   the per-cell structure now gives: pair mean = Π_cells (per-cell mean), per-cell
   `E[θ^{|S₁∖S₂|}] ≤ 4·poly(w_cell)·2^{−(cell entropy exponent)}`; total loss `N^{O(nb log b/b)}`,
   `b = log₂ log₂ N` → absorbed for `N ≥ N0(η)`.

Interface: `hcap` (per-word crossing cap ≤ `sr2stCrossCap`) was added to sr2lvk/sr2lvkd/sr2lvkp
_data and sr2lvc_core(Menu), discharged in the Visible/Fixed/Terminal adapters (assembly green).
* `ModSr2LayVisKindEst` — generic rational-ready estimator (`sr2lvePe/PeC`, binary digits,
  per-pair factor `T` and weight `wt` parameters, Z = exact pair mean; `sr2lve_step`,
  `sr2lve_final`: good φ ⇒ `test_α ≤ (|A| + 1/D)·Z_α`; `sr2lve_peC_*`).
* `ModSr2LayVisKindFam` — DEFINITIONS: subsets in rank order `sr2lvkdSubs/Unrank`, per-block
  geometry `Sr2lvkdGeo` (`secF/secO/sigJ/sig/par`), menu `sr2lvkdMenu` (W14 grouping of
  `sr2lvcFactor … 1`, `sr2itMenu`), instance `sr2lvkdGeoOf/Ent/T/Ks/Ns/Lr`, rational
  `sr2lvkdTheta/Tq/T0`, integer `sr2lvkdPw/Wq/Wt`, mass, tiles `sr2lvkdTiles/Si/Tile/Hist`,
  `sr2lvkdFamAt`, `sr2lvkdFam`. Degenerate `numR = 0 ∨ numJ = 0`: empty tuple system built in.
* `ModSr2LayVisKindFamGeo` — `sr2lvkd_mem_subs/_nodup/_length`, `sr2lvkd_unrank_mem`, block
  offsets `sr2lvkdOff/U` lemmas, `Sr2lvkdGeo.par_ok`, `Sr2lvkdGeo.sigma_eq`.
* `ModSr2LayVisKindFamTup` — `sr2lvkdt_lMass` (lMass = donor mass of the tuple's edges),
  `sr2lvkdt_cand` (≤ capA·lMass), `sr2lvkdt_omega` (capA·lMass ≤ sr2lcPow·Ω given
  capA ≤ N^{A+η}, C0 ≥ 1), bundle `sr2lvkdt_ok` (shape/exact_cnt/exact_sum/etup_lt/inc/pre_ne/
  epre_lt/cand), all generic in frame and labelling.
* `ModSr2LayVisKindFamOK` — for `sr2lvkdFamAt`: `sr2lvkdo_tup` (the FamOK fields shape,
  exact_cnt, exact_sum, etup_lt, inc, pre_ne, epre_lt, cand≤capA·lMass, and pop = 0,
  sig = G.sig), `sr2lvkdo_frame` (frame field modulo dims `hI hM hR`), `sr2lvkdo_pe_step`,
  `_pe_init`, `_pe_le` (pe ≤ na 0 + 1 ⇒ pe_word), `_rad`, `_pv`, `_box`.
Remaining for `M`, in order:
1. Menu restriction: `sr2lvkdEnt ∈ sr2lvkdMenu` (sr2itMenu membership) and `hmenu`
   (`sr2itScale k (sr2lvcFactor … 1)` is a `Sr2lvcMenuFactor`, uses `hdense`), dense factors.
2. Grouping arithmetic (`sr2lnk_group` with `bp = sr2lvkdM`, `Lr = sr2lvkdLr`): dims
   `numI ≤ BC^t`, `SL·2^{FO+nK} ≤ AB^t`, `2^NO(⌊numR/2^{MF+MO}⌋+1) ≤ AC^t` (from Sr2lcPre.size,
   .pool), then price/isize/tlog/tsz/work/sz via `Sr2ProductOK.budget_dense_real` per block
   (cf. `sr2lnkmp_block_le`) and keycls (`sr2lvl_keycls`, `2^nK ≤ N^{k}`).
3. Child fields: `sig_len` (`Sr2lvkdGeo.sig_length`), `sig_le` (σ_j ≤ wF+wO ≤ K0(n+1)),
   `pop_lt` (needs `0 < L.np`), `child_R` (σ_j ≤ λ_j(R)n), `child_G` (`hcap` + `hL.cross`),
   `sizes` (cJ = SL·nNmP ≤ N^{B−G−σ/n+η}, capA from `Sr2lcPre.size`); cand via
   `sr2lvkdt_omega` with `sizes.capA`.
4. `hist` + `tiles_pos` + `tile_at` (tile = rounded `(R+η, A−X+η, B−G+η)`; matrixCurve bound —
   source of `matrixCurve(tile) + w ≤ F − d` still to locate, possibly `Sr2StateInv`/product).
5. `pe_final` (analytic): moment_α ≤ C·test_α (Σ_z ω_c N^{−uσ} ≤ N^A·wt·T: `N^r ≤ sr2lvkdPw`,
   `N^{−uσ/n'} ≤ 2^{−uσ} ≤ θ^σ`), then Z_α = Σwt·pm_α with pm_α ≤ poly·Π 2^{−n λ(χ+sec)}
   (`sr2lvm_sec_pair_le`, `vandermonde_chernoff_le`, `srChi_sound`; the per-section rank-mod
   non-uniformity is ≤ 2 per section, θ^σ ≤ 2^{−uσ}(1+2^u/n²)^σ = O(1)), against
   `sr2lcPow C0 K0 N (F − gain + η)`.
6. Assemble `sr2lvkd_data_done` in a new ModSr2LayVisKindDenseDone; wire in ModSr2LayVisKindDone.
Open geometry question (with main): sections are one subset rank of ≈ λ·rate·n bits, so the
exact conditional mean of a partially fixed section may need `2^{wF}` completions per `pe` call
(RAM cost).
If main picks it, change `Sr2lvkdGeo` (secF/secO per cell); FamTup/FamOK stay valid
(generic in the geometry via `par_ok`/`sigma_eq`), and the projected family follows.
Pitfall: any new η-carrying Sr2lcFamOK field must also go into `sr2lcm_famOK_mono`.

* `ModSr2LayVisKindTup` — generic rectangle tuple builder `sr2lvtTups inst π F rd ξ lab` from a
  labelling `Sr2lvtLab` (`etup/erow/ename`, decoders `vOf/jOf`, receiving pool `rp`, per-tuple
  `pop/sig/cR/cJ`) with `Sr2lvtLabOK` and `Sr2lvtRpOK`; on the receiver-label Sr2Tup (label 0,
  `nLab = 1`, `rpool D 0 = rp τ D`): `sr2lvt_fCnt`/`sr2lvt_fSum` (exact_cnt/exact_sum),
  `sr2lvt_redI` (inc, equality), `sr2lvt_pre_ne`, `sr2lvt_epre_lt`, `sr2lvt_len` (etup_lt),
  `sr2lvt_shape` (all shape fields but lMass).
* `ModSr2LayVisKindFrame` — `sr2lvf_ok`: all-dense entry, `Φ = [1]`, `nOut = nBin`, point classes
  ⇒ `Sr2lcFrameOK` from `numI ≤ BC^t`, `nMid ≤ AB^t`, `nRow ≤ AC^t` and `func`.
* `ModSr2LayVisKindGeo` — bit geometry `Sr2lvgPar` (tag bits `nK` = low pool bits; fixed slots
  `NF` with `FF` sources, omitted slots `NO` with `FO` sources; per-tag forbidden sets `SF λ, SO λ`
  as `Finset ℕ`; ranks/unranks/packs), numbers `binN/rowN/midN`, `sr2lvgFrame`,
  `sr2lvg_frame_ok` (from `OK` + pool decode `(π j, j/nP) ⇒ j`, = `Sr2lcPre.pool.2.1`),
  `point_eq` (bin+row+tag ⇒ point; every edge joins distinct tags).
* `ModSr2LayVisKindLab` — the labelling `sr2lvlLab g sigOf π v₀ j₀` (tuples = exactly the valid
  triples `(λ₁ ≠ λ₂, z < 2^σ)` via `List.idxOf` on `g.trips`; rows `rowOf`, names
  `slot + SL·nmOf`; decoders `vNum_eq`, `aNum_eq`, `recvPool_eq`; `jOf` by `List.find?`),
  `sr2lvl_lab_ok` (LabOK ∧ RpOK), `sr2lvl_keycls` (key class ≤ `2^nK`).
  Note: `numR = 0` or `numJ = 0` needs a separate trivial family (no `v₀, j₀`).

Remaining, in order (design checked on paper):
1. **Blocks.** Slots carry a block: per block `j` cut `NF, FF, NO, FO, nK` into per-block widths
   `≈ λ_j·n·(m_j+f_j, f_j, R_j−m_j+o_j, o_j, k_j)` (`n = log₂N`, round down; leftover target bits
   go to the unused targets in the row, leftover pool bits to unused sources in the bin); require
   `|SF λ ∩ block j| = Ff_j` (same for SO). Crossing of block `j`:
   `σ_j(λ₁,λ₂) = |SF λ₁ \ SF λ₂ ∩ blk j| + |SO λ₁ \ SO λ₂ ∩ blk j|`.
2.
   The tuple list must be **exactly** the valid
   triples (`λ₁ ≠ λ₂ < 2^nK`, `z < 2^{σ(λ₁,λ₂)}`): dead tuples still cost `ω ≥ N^{R'+A'+B'}` in
   the moment. Index with `List.idxOf` on an explicit `trip : List (ℕ×ℕ×ℕ)`.
   Child row `ρ` = receiver target bits at common slots (∉ S₁∪S₂) + unused targets, packed;
   `vOf τ ρ` rebuilds `v` from ρ and z (junk if `≥ numR`; dispatch `numR = 0` separately).
   Child name = slot + donor sources at `S₁∩S₂` (both words) + unused sources, packed;
   `jOf` rebuilds the donor pool from τ + name and finds `j` by `Fin.find` on
   `π j = a ∧ j / nP = slot` (no choice). `pop = 0`, `sig = [σ_j]`.
   Child state `(R−σ, A, B−k, X, G+σ)`: `cJ ≈ N^{B−k−G−σ}` ✓, `cR ≈ N^{R−σ}`.
3. **cand** needs no piece split: within one tuple each donor has ≤ 1 receiver, so
   `cand ≤ capA · lMass` (preimage mass; still to prove in the builder:
   `Σ_{edges x, etup x = τ} |L x| ≤ lMass`, fiberwise over `(erow, ename)` then over shifted keys,
   using `sr2lvt_lpre_card`) and `ω ≥ lMass · N^{A'}`, `capA ≤ N^{A+η}`.
4. **child_G**: `Σσ_j/n ≤ Σλ_j cap_j` with `cap_j = min(m,f) + min(R−m,o)` per block, then
   `Sr2LaySpecOK.cross`; `G ≤ B` from `room` and `G < w`. **child_R**: `σ_j ≤ λ_j(R_j)n` by
   construction.
5. **Moments / estimator**: per tag pair the test `T_α(λ₁,λ₂) = (1 + mass(λ₁)/M̄)·2^{−u_α σ}`
   (mass(λ) = Σ_{points of tag λ} |L|); summing over `z` gives `N^σ` tuples each with
   `ω ≈ N^{R−σ+A+B−k}` plus the mass term, so `Σ_c ω_c N^{−uσ_c} ≲ N^{F+k}·E[2^{−uσ}]`.
   Digits = per (tag, block) subset choices (`rad` = product of binomials ≤ N^{O(1)}); `pe` = the
   integer-scaled conditional mean (`sr2lceInt`, ModSr2LayCondMean) of `Σ_α Σ_{λ₁≠λ₂} T_α / bound_α`;
   pair means from `sr2lvm_sec_pair_le` per block (product over blocks). No label translation is
   needed (every tag has its own independent choice).
6. Menu (W14 type grouping of `sr2lvcFactor` per block + dense padding), `t`, price/isize/tlog/
   tsz/hist/tiles/work/sz from `Sr2VisCoreOK.product` (`Sr2ProductOK.budget_le`).
7. Define `fam`, then carve the RAM procedures (dims, pe, wFrame, wEdges, wTups + cost) into
   `ModSr2LayVisKindRamStubs` and message main.
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
def sr2lvkd_data.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hdense : ∀ j, (W j).proj = none) (_ :
    ∃ K : Sr2lcKindData S L, ∀ s ∈ K.menu, ∀ f ∈ s.1, Sr2lvcMenuFactor L W f) :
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
# Shared-rows 2.8532298: the dense visible kind data (`ModSr2LayVisKindDenseDone`)

Prefix `sr2lvkda`. `sr2lvkd_data_done : type_of% @sr2lvkd_data`, assembled as
`sr2lvkp_data_of_parts har (sr2lvkdm_menu_ok L W) M R` with the RAM half `R` from `sr2lvkd_ram`
and the math half `M : Sr2lvkpMath` (kη = `sr2lvkdKeta L W`, tiles `sr2lvkphTl`):
* `sr2lvkda_famOK`: `Sr2lcFamOK` of `sr2lvkdFamAt` on one instance from the field lemmas
  (FamPrice, FamSize, FamChild, FamWork, FamOK, ProjHist) and the `pe_final` field;
* `sr2lvkda_math`: the constants `N0, C0, K0` per `η` (pe_final from `sr2lvkd_pe_final`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2lvkda_keta_ge (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : 16 ≤ sr2lvkdKeta L W := by
  unfold sr2lvkdKeta; omega

theorem sr2lvkda_pow_mono_r {C : ℝ} (hC : 0 ≤ C) (K : ℕ) {N : ℕ} (hN : 1 ≤ N) {r r' : ℚ}
    (h : r ≤ r') : sr2lcPow C K N r ≤ sr2lcPow C K N r' := by
  unfold sr2lcPow
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have : (N : ℝ) ^ ((r : ℚ) : ℝ) ≤ (N : ℝ) ^ ((r' : ℚ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast h)
  have : 0 ≤ C * (Real.log (N : ℝ) + 1) ^ K := by positivity
  gcongr

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  (hF : Sr2StepFBound S) {W : Fin L.nb → Sr2VisWord}
  (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
  (hdense : ∀ j, (W j).proj = none)

include hL hset hF hW hcap hdense in
/-- **`Sr2lcFamOK` of the dense visible family on one instance.** -/
theorem sr2lvkda_famOK {η : ℚ} (hη : 0 < η) {N : ℕ} (hN2 : 2 ≤ N)
    (hKM : 2 ^ (sr2lvkdK L W * sr2lvkdM L W) ≤ N) (hηn : (3 : ℚ) ≤ Nat.log2 N * η)
    {lim : Limits} {es : List ℕ} {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE) {C0 : ℝ} {K0 : ℕ}
    (hC0 : 9 * sr2lvkdpC L W + 391 + 32 ≤ C0) (hK1 : 1 ≤ K0)
    (hKt : (1 + (η : ℝ) / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack + sr2lvkdM L W * L.nb ≤ K0)
    (hKt2 : (L.nb * sr2lvkdB L W : ℝ) * (3 + 2 * η) ≤ K0)
    (hKs : sr2lvkdsCw L W + 2 * L.nb + 6 + 2 * (η : ℝ) ≤ K0)
    (hKc : ((∑ j, |(W j).f| : ℚ) : ℝ) + ((∑ j, |(W j).o| : ℚ) : ℝ) ≤ K0)
    (hKw : L.na 0 + 1 ≤ K0)
    (hpe : ∀ φ, (sr2lvkdFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
        (sr2lvkdFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).peB →
      ∀ p < L.np, ∀ α < L.na p,
        sr2lcMoment S L N es
            ((sr2lvkdFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0) p α ≤
          sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) -
            L.gain p α (es.map (srExchRate N)) + sr2lvkdKeta L W * η)) :
    Sr2lcFamOK S L (sr2lvkdMenu L W) N es ((sr2lvkdKeta L W : ℚ) * η) C0 K0 inst π
      (Sr2lcRd.ofCsr csr) (sr2lvkdFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)) := by
  set rd := Sr2lcRd.ofCsr csr
  set xs := es.map (srExchRate N)
  set kη := sr2lvkdKeta L W
  have hN1 : 1 ≤ N := by omega
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  have hsz : Sr2SizeEta N (S.st (sr2lvkdXs N es)) η inst := hpre.size
  have hord : Sr2TightOrd N (S.w (sr2lvkdXs N es)) w := hpre.ord
  obtain ⟨-, hdec, hJ, hP0, -, hP, hS0, hS⟩ := hpre.pool
  have hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1) := csr.heOff_mono
  have hLr := sr2lvkds_hLr L W hη.le (N := N) (sr2lvkds_hLr_of hKM)
  have hk16 := sr2lvkda_keta_ge L W
  have hkη : (16 : ℚ) ≤ (kη : ℚ) := by exact_mod_cast hk16
  have hηη : 3 * η ≤ (kη : ℚ) * η := by nlinarith
  have hηle : η ≤ (kη : ℚ) * η := by nlinarith
  have hpC : 0 ≤ sr2lvkdpC L W := by unfold sr2lvkdpC; positivity
  have hC1 : (1 : ℝ) ≤ C0 := by linarith
  have hC32 : (32 : ℝ) ≤ C0 := by linarith
  obtain ⟨_, _, ht0, hinv⟩ := hset xs hdom
  have hσ := sr2LSlack_pos
  have := hinv.k_pos; have := hinv.w_lt; have := hinv.B_gt; have := hinv.A_gt
  have := hinv.G_nonneg; have := hinv.G_lt; have := hinv.dk; have := hinv.d_pos; have := hinv.RG
  have hcost := (hinv.setup_costs hσ ht0).2.1
  have ht := fun φ => sr2lvkdo_tup S L W η N es inst π rd hdec hmono φ
  have hfr : ∀ φ, Sr2lcFrameOK (sr2lvkdMenu L W) inst
      ((sr2lvkdFamAt S L W η N es inst π rd).pv π)
      ((sr2lvkdFamAt S L W η N es inst π rd).frame φ) := fun φ =>
    sr2lvkdo_frame S L W η N es inst π rd hdec (sr2lvkdm_ent_mem hL W hdom hLr)
      (sr2lvkdm_ent_dense L W hdense η N es)
      (sr2lvkdd_hI (hL := hL) (hW := hW) (hdense := hdense) (hη := hη.le) (hdom := hdom)
        (hLr := hLr) hsz)
      (sr2lvkdd_hM (hL := hL) (hset := hset) (hW := hW) (hdense := hdense) (hη := hη.le)
        (hdom := hdom) (hLr := hLr) hJ hS0 hS)
      (sr2lvkdd_hR (hL := hL) (hW := hW) (hdense := hdense) (hη := hη.le) (hdom := hdom)
        (hLr := hLr) hsz.1) φ
  have hchild := fun φ ξ => sr2lvkdc_fields hL hset hW hcap hη.le hηη hN2 hηn hpre.dom csr π
    hsz hJ hS hP hKc φ ξ
  have hpowC : ∀ {C : ℝ} {K : ℕ} (r : ℚ), 0 ≤ C → C ≤ C0 → K ≤ K0 →
      sr2lcPow C K N r ≤ sr2lcPow C0 K0 N r := fun r h0 hC hK =>
    sr2lvkph_pow_mono hN1 hC h0 hK r
  have hisize := fun φ => sr2lvkds_isize hL hset hW hdense hη.le hN1 hdom hLr inst π rd hP hord
    K0 φ
  have hszs := sr2lvkds_sz hL hset hF hW hη.le hN2 hdom inst π rd hsz hP hKs
  exact {
    rad_pos := sr2lvkdo_rad S L W η N es inst π rd
    frame := fun φ _ => hfr φ
    price := fun φ _ => (sr2lvkdp_price hL hset hW hdense hη.le hN1 hdom hLr inst π rd hP hord
      K0 φ).trans (hpowC _ hpC (by linarith) le_rfl)
    tlog := fun φ _ => sr2lvkds_tlog hL W hη.le hdom hKt
    tsz := fun φ _ => sr2lvkds_tsz hL hset hF W hη.le hdom hLr hsz hKt hKt2
    hist := sr2lvkph_hist hset hF hη hN1 hpre.dom hpre.size hpre.ord (by omega) hC32 K0
    isize := fun φ _ => (hisize φ).trans (hpowC _ (by positivity) (by linarith) le_rfl)
    keycls := fun φ _ D => ((sr2lvkds_keycls S hset W hη.le hN1 hdom inst π rd hC1 K0 φ D).trans
      (sr2lvkda_pow_mono_r (by linarith) K0 hN1 (by linarith))).trans
      (sr2lcPow_keycls_le (by linarith) K0 hN1 _ _)
    shape := fun φ _ => (ht φ).1
    exact_cnt := fun φ _ => (ht φ).2.1
    exact_sum := fun φ _ => (ht φ).2.2.1
    etup_lt := fun φ _ => (ht φ).2.2.2.1
    inc := fun φ _ => (ht φ).2.2.2.2.1
    cand := fun φ _ τ hτ => by
      have hc := List.getElem_mem hτ
      obtain ⟨-, -, -, -, -, -, -, hA⟩ := hchild φ sr2lcξ0 _ hc
      have hcs := sr2lvkdc_child (S := S) hW N es
        ((sr2lvkdFamAt S L W η N es inst π rd).tups φ sr2lcξ0)[τ].sig
      have hpop := ((ht φ).2.2.2.2.2.2.2.2 sr2lcξ0 _ hc).1
      have hA0 : 0 ≤ (sr2stChild S L N es
          ((sr2lvkdFamAt S L W η N es inst π rd).tups φ sr2lcξ0)[τ].sig
          ((sr2lvkdFamAt S L W η N es inst π rd).tups φ sr2lcξ0)[τ].pop false).A := by
        rw [hpop, hcs.2.1]; change (0 : ℚ) ≤ (S.st xs).A; linarith
      refine le_trans ?_ (sr2lvkdt_omega hN1 _ _
        (add_nonneg (by sr2_slack) (by positivity)) hA0
        (by simpa only [add_assoc] using hA.trans (sr2lcSize_slack_le _ _ _)) hC1 K0)
      exact_mod_cast (ht φ).2.2.2.2.2.2.2.1 τ hτ
    work := fun φ _ => by
      set F := (sr2lvkdFamAt S L W η N es inst π rd).frame φ
      have hpos := (hfr φ).pos
      have hinc : 1 ≤ incSize F.dims F.t (2 * 2 ^ w) :=
        sr2lvkdw_incSize_pos _ _ _ (by have := Nat.one_le_two_pow (n := w); omega)
          hpos.1 hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.2
      have hOut : (F.nOut : ℝ) ≤ sr2lcPow (9 * sr2lvkdpC L W) K0 N
          (sr2fsF (S.st xs) - S.d xs + (kη : ℚ) * η) := by
        refine le_trans ?_ (hisize φ)
        have : (1 : ℝ) ≤ (incSize F.dims F.t (2 * 2 ^ w) : ℝ) := by exact_mod_cast hinc
        have h0 : (0 : ℝ) ≤ F.nOut := Nat.cast_nonneg _
        nlinarith
      have hkey : ∀ D, (univ.filter fun P => F.bin P = F.bin D ∧ F.row P = F.row D).card ≤
          2 ^ (sr2lvkdGeoOf L W N es).nK := fun D =>
        sr2lvl_keycls π ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))
          ((sr2lvkdGeoOf L W N es).par_ok _) (sr2lvkdEnt L W η N es) (sr2lvkdT L W η N es) D
      have hw := sr2lvkdw_work inst csr π F _ hN1 hsz.1 hsz.2.2.1 hsz.2.2.2.1 hsz.2.2.2.2 hP
        hord.2 hkey (sr2lvkdw_two_nK hset hN1 hdom)
        (sr2lvkdw_nT hL hset hW hN1 hdom inst π rd φ sr2lcξ0) hOut (by positivity) hη.le
        (show (0 : ℚ) ≤ (S.st xs).G by linarith) (show (S.st xs).G ≤ (S.st xs).B by linarith)
        (show (0 : ℚ) ≤ L.k xs by linarith) (show (0 : ℚ) ≤ S.w xs by linarith)
        (show S.w xs ≤ 1 / 2 by linarith) (show S.w xs ≤ (S.st xs).B by linarith)
        (show (0 : ℚ) ≤ (S.st xs).R by linarith) (show (0 : ℚ) ≤ (S.st xs).A by linarith)
        (show S.d xs ≤ S.w xs by linarith)
        (show (S.st xs).R + (S.st xs).B + L.k xs + S.w xs ≤
          (S.st xs).R + (S.st xs).A + (S.st xs).B - S.d xs by linarith)
        (r := sr2fsF (S.st xs) - S.d xs + (kη : ℚ) * η)
        (show (S.st xs).R + (S.st xs).A + (S.st xs).B - S.d xs + 3 * η ≤
          sr2fsF (S.st xs) - S.d xs + (kη : ℚ) * η by unfold sr2fsF; linarith)
      refine hw.trans (hpowC _ (by positivity) (by linarith) (by omega))
    pop_lt := fun φ _ ξ c hc => (hchild φ ξ c hc).1
    sig_len := fun φ _ ξ c hc => (hchild φ ξ c hc).2.1
    sig_le := fun φ _ ξ c hc => (hchild φ ξ c hc).2.2.1
    child_R := fun φ _ ξ c hc => (hchild φ ξ c hc).2.2.2.1
    child_G := fun φ _ ξ c hc => (hchild φ ξ c hc).2.2.2.2.1
    pre_ne := fun φ _ => (ht φ).2.2.2.2.2.1
    sizes := fun φ _ ξ c hc => sr2lcSizes_slack (hchild φ ξ c hc).2.2.2.2.2
    epre_lt := fun φ _ => (ht φ).2.2.2.2.2.2.1
    pe_step := sr2lvkdo_pe_step S L W η N es inst π rd
    pe_init := sr2lvkdo_pe_init S L W η N es inst π rd
    pe_word := fun pre => (sr2lvkdo_pe_le S L W η N es inst π rd pre).trans
      (hKw.trans ((Nat.lt_pow_self (by omega : 1 < 2)).le.trans
        (Nat.pow_le_pow_left hN2 K0)))
    sz := ⟨hszs.1, hszs.2.1, fun φ _ => hszs.2.2.1 φ, hszs.2.2.2⟩
    pe_final := fun φ hφ p hp α hα => (hpe φ hφ p hp α hα).trans
      (sr2lcPow_keycls_le (by linarith) K0 hN1 _ _) }

end Inst


noncomputable def sr2lvkdaK0 (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (Kp : ℕ) : ℕ :=
  ⌈(1 + (η : ℝ) / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack + sr2lvkdM L W * L.nb⌉₊ +
    ⌈(L.nb * sr2lvkdB L W : ℝ) * (3 + 2 * η)⌉₊ + ⌈sr2lvkdsCw L W + 2 * L.nb + 6 + 2 * (η : ℝ)⌉₊ +
    ⌈((∑ j, |(W j).f| : ℚ) : ℝ) + ((∑ j, |(W j).o| : ℚ) : ℝ)⌉₊ + L.na 0 + 1 + Kp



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
# Shared-rows 2.8532298: folded histograms, the time bound (`ModSr2LayCoreRamHistTime`)

`sr2lchT_bound`: the driver time `sr2lchDrvSteps` is at most
`C (log N + 1) (N^{mc+ε} (2^w+1)^{1+ε} + numR numJ (w+1) 2^w)`, given the product time
`T_IP ≤ C1 2^{M n (mc+ε)} (2^w+1)^{1+ε}` (the `IncProdRate` form, `κ = 0`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The constant of the time bound. -/
noncomputable def sr2lchTC (len M : ℕ) (mc ε C1 : ℝ) : ℝ :=
  (5 * len + 3000 : ℝ) + (48 + C1) * ((2 ^ M : ℕ) : ℝ) ^ (mc + ε)

theorem sr2lchT_n_le {M N : ℕ} (hM : 1 ≤ M) (hN : 2 ≤ N) :
    ((Nat.log (2 ^ M) N + 1 : ℕ) : ℝ) ≤ 2 * (Real.log N + 1) := by
  have h1 : Nat.log (2 ^ M) N ≤ Nat.log 2 N :=
    Nat.log_anti_left (by norm_num) (le_trans (by norm_num : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) hM))
  have h2 : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hNpos : (0 : ℝ) < N := by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                 linarith
  have h3 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    have := Real.log_le_log (by positivity) h2
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at this
  have hl2 := Real.log_two_gt_d9
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                                     linarith)
  have h4 : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
    have h0 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
    nlinarith
  have h5 : (Nat.log (2 ^ M) N : ℝ) ≤ Nat.log 2 N := by exact_mod_cast h1
  push_cast
  linarith

set_option maxHeartbeats 4000000 in
theorem sr2lchT_bound {rExp iExp jExp : ℚ} (hr : 0 < rExp) (hi : 0 < iExp) (hj : 0 < jExp)
    {ε C1 : ℝ} (hε : 0 < ε) (hC1 : 0 ≤ C1) (len N numR numI numJ w E TIP : ℕ) (hN : 2 ≤ N)
    (hR : numR ≤ srExpSizeExact N rExp) (hI : numI ≤ srExpSizeExact N iExp)
    (hJ : numJ ≤ srExpSizeExact N jExp) (hE : E ≤ numR * (numI * 2 ^ w))
    (hTIP : (TIP : ℝ) ≤ C1 * (2 : ℝ) ^ (((srRectBlockM rExp iExp jExp *
        (Nat.log (2 ^ srRectBlockM rExp iExp jExp) N + 1) : ℕ) : ℝ) *
        (matrixCurve (rExp : ℝ) (iExp : ℝ) (jExp : ℝ) + ε)) * (((2 ^ w : ℕ) : ℝ) + 1) ^ (1 + ε)) :
    let M := srRectBlockM rExp iExp jExp
    let n := Nat.log (2 ^ M) N + 1
    let d := incMixDims [IncFactor.dense rExp iExp jExp 1] M
    ((sr2lchDrvSteps len n w numR numI numJ (d.AC ^ n) (d.AB ^ n) (d.BC ^ n) E TIP : ℕ) : ℝ) ≤
      sr2lchTC len M (matrixCurve (rExp : ℝ) (iExp : ℝ) (jExp : ℝ)) ε C1 * (Real.log N + 1) *
        ((N : ℝ) ^ (matrixCurve (rExp : ℝ) (iExp : ℝ) (jExp : ℝ) + ε) *
          (((2 ^ w : ℕ) : ℝ) + 1) ^ (1 + ε) + ((numR * numJ * (w + 1) * 2 ^ w : ℕ) : ℝ)) := by
  intro M n d
  have hM : 1 ≤ M := srRectBlockM_pos rExp iExp jExp
  obtain ⟨fR, fI, fJ⟩ := sr2lchB_floor3 hr hi hj
  set mc := matrixCurve (rExp : ℝ) (iExp : ℝ) (jExp : ℝ) with hmc
  have hrR : (0 : ℝ) < rExp := by exact_mod_cast hr
  have hiR : (0 : ℝ) < iExp := by exact_mod_cast hi
  have hjR : (0 : ℝ) < jExp := by exact_mod_cast hj
  obtain ⟨pRI, pIJ, pRJ⟩ := pair_le_matrixCurve (rExp : ℝ) (iExp : ℝ) (jExp : ℝ) hrR hiR hjR
  have hmc0 : 0 ≤ mc := by linarith
  have hN1 : 1 ≤ N := by omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  -- the block side
  set B : ℝ := (((2 ^ M) ^ n : ℕ) : ℝ) with hB
  have hB1 : 1 ≤ B := by rw [hB]; exact_mod_cast Nat.one_le_pow _ _ (Nat.one_le_two_pow)
  set PM : ℝ := ((2 ^ M : ℕ) : ℝ) with hPM
  have hPM1 : 1 ≤ PM := by rw [hPM]; exact_mod_cast Nat.one_le_two_pow
  have hBle : B ≤ PM * N := by rw [hB, hPM]; exact_mod_cast sr2lchB_side hM hN1
  set G : ℝ := PM ^ (mc + ε) with hG
  have hG1 : 1 ≤ G := Real.one_le_rpow hPM1 (by linarith)
  set Nm : ℝ := (N : ℝ) ^ (mc + ε) with hNm
  have hNm1 : 1 ≤ Nm := Real.one_le_rpow hNR (by linarith)
  set Q : ℝ := ((2 ^ w : ℕ) : ℝ) with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact_mod_cast Nat.one_le_two_pow
  set W : ℝ := (Q + 1) ^ (1 + ε) with hW
  have hQW : Q + 1 ≤ W := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Q + 1)
      (by linarith : (1 : ℝ) ≤ 1 + ε)
    rwa [Real.rpow_one] at this
  set X : ℝ := Nm * W with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hNm1 (by linarith)
  -- powers of N
  have hpN : ∀ a : ℝ, 0 ≤ a → a ≤ mc → (N : ℝ) ^ a ≤ Nm := fun a ha0 ha =>
    Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  have hpB : ∀ a : ℝ, 0 ≤ a → a ≤ mc → B ^ a ≤ G * Nm := fun a ha0 ha => by
    calc B ^ a ≤ B ^ (mc + ε) := Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
      _ ≤ (PM * N) ^ (mc + ε) := Real.rpow_le_rpow (by linarith) hBle (by linarith)
      _ = G * Nm := by rw [Real.mul_rpow (by linarith) (by linarith)]
  have sR : (numR : ℝ) ≤ (N : ℝ) ^ (rExp : ℝ) :=
    le_trans (by exact_mod_cast hR) (srExpSizeExact_le_rpow hN1 hr.le)
  have sI : (numI : ℝ) ≤ (N : ℝ) ^ (iExp : ℝ) :=
    le_trans (by exact_mod_cast hI) (srExpSizeExact_le_rpow hN1 hi.le)
  have sJ : (numJ : ℝ) ≤ (N : ℝ) ^ (jExp : ℝ) :=
    le_trans (by exact_mod_cast hJ) (srExpSizeExact_le_rpow hN1 hj.le)
  have pos : ∀ q : ℝ, 0 ≤ (N : ℝ) ^ q := fun q => by positivity
  have two : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ mc → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      x ≤ (N : ℝ) ^ a → y ≤ (N : ℝ) ^ b → x * y ≤ Nm := fun a b ha hb hab x y hx hy h1 h2 => by
    calc x * y ≤ (N : ℝ) ^ a * (N : ℝ) ^ b := mul_le_mul h1 h2 hy (pos a)
      _ = (N : ℝ) ^ (a + b) := by rw [Real.rpow_add (by linarith)]
      _ ≤ Nm := hpN _ (by linarith) hab
  have nR0 : (0 : ℝ) ≤ numR := Nat.cast_nonneg _
  have nI0 : (0 : ℝ) ≤ numI := Nat.cast_nonneg _
  have nJ0 : (0 : ℝ) ≤ numJ := Nat.cast_nonneg _
  have tIJ : (numI : ℝ) * numJ ≤ Nm := two _ _ hiR.le hjR.le (by linarith) _ _ nI0 nJ0 sI sJ
  have tRI : (numR : ℝ) * numI ≤ Nm := two _ _ hrR.le hiR.le (by linarith) _ _ nR0 nI0 sR sI
  have tRJ : (numR : ℝ) * numJ ≤ Nm := two _ _ hrR.le hjR.le (by linarith) _ _ nR0 nJ0 sR sJ
  have tR : (numR : ℝ) ≤ Nm := le_trans sR (hpN _ hrR.le (by linarith))
  have tI : (numI : ℝ) ≤ Nm := le_trans sI (hpN _ hiR.le (by linarith))
  -- the block powers
  have dAC : ((d.AC ^ n : ℕ) : ℝ) = B ^ (rExp : ℝ) := by
    simp only [d, sr2lchB_dims]; exact sr2lchB_rpow fR
  have dAB : ((d.AB ^ n : ℕ) : ℝ) = B ^ (iExp : ℝ) := by
    simp only [d, sr2lchB_dims]; exact sr2lchB_rpow fI
  have dBC : ((d.BC ^ n : ℕ) : ℝ) = B ^ (jExp : ℝ) := by
    simp only [d, sr2lchB_dims]; exact sr2lchB_rpow fJ
  have bpair : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ mc → B ^ a * B ^ b ≤ G * Nm :=
    fun a b ha hb hab => by rw [← Real.rpow_add (by linarith)]; exact hpB _ (by linarith) hab
  have tABAC : ((d.AB ^ n : ℕ) : ℝ) * ((d.AC ^ n : ℕ) : ℝ) ≤ G * Nm := by
    rw [dAB, dAC]; exact bpair _ _ hiR.le hrR.le (by linarith)
  have tBCAB : ((d.BC ^ n : ℕ) : ℝ) * ((d.AB ^ n : ℕ) : ℝ) ≤ G * Nm := by
    rw [dBC, dAB]; exact bpair _ _ hjR.le hiR.le (by linarith)
  -- the product
  have tIP : (TIP : ℝ) ≤ C1 * (G * Nm * W) := by
    refine le_trans hTIP ?_
    have : (2 : ℝ) ^ (((M * n : ℕ) : ℝ) * (mc + ε)) = B ^ (mc + ε) := by
      have hB2 : B = (2 : ℝ) ^ (((M * n : ℕ) : ℝ)) := by
        rw [hB, Real.rpow_natCast]; push_cast; ring
      rw [Real.rpow_mul (by norm_num), ← hB2]
    rw [this]
    have h1 : B ^ (mc + ε) ≤ G * Nm :=
      le_trans (le_of_eq rfl) (by
        calc B ^ (mc + ε) ≤ (PM * N) ^ (mc + ε) := Real.rpow_le_rpow (by linarith) hBle (by linarith)
          _ = G * Nm := by rw [Real.mul_rpow (by linarith) (by linarith)])
    have hW0 : 0 ≤ W := by positivity
    calc C1 * B ^ (mc + ε) * W ≤ C1 * (G * Nm) * W := by gcongr
      _ = C1 * (G * Nm * W) := by ring
  -- the tensor power and w
  have tn : (n : ℝ) ≤ 2 * (Real.log N + 1) := sr2lchT_n_le hM hN
  have tw : ((w + 1 : ℕ) : ℝ) ≤ Q := by rw [hQ]; exact_mod_cast Nat.lt_two_pow_self
  set Lg : ℝ := Real.log N + 1 with hLg
  have hLg1 : 1 ≤ Lg := by
    have : 0 ≤ Real.log N := Real.log_nonneg hNR
    linarith
  set Y : ℝ := ((numR * numJ * (w + 1) * 2 ^ w : ℕ) : ℝ) with hY
  have hY0 : 0 ≤ Y := Nat.cast_nonneg _
  have hE' : (E : ℝ) ≤ (numR : ℝ) * numI * Q := by
    rw [hQ]; have : ((E : ℕ) : ℝ) ≤ ((numR * (numI * 2 ^ w) : ℕ) : ℝ) := by exact_mod_cast hE
    push_cast at this ⊢; linarith
  have hfold : ((sr2lchFoldAllSteps (numR * numJ) w (2 ^ w) : ℕ) : ℝ) ≤ 140 * Y + 20 := by
    have h : sr2lchFoldAllSteps (numR * numJ) w (2 ^ w) ≤
        140 * (numR * numJ * (w + 1) * 2 ^ w) + 20 := by
      unfold sr2lchFoldAllSteps
      have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      have h2 : (w + 1) * (60 * 2 ^ w + 60) + 20 ≤ 140 * ((w + 1) * 2 ^ w) := by nlinarith
      calc numR * numJ * ((w + 1) * (60 * 2 ^ w + 60) + 20) + 20
          ≤ numR * numJ * (140 * ((w + 1) * 2 ^ w)) + 20 := by gcongr
        _ = 140 * (numR * numJ * (w + 1) * 2 ^ w) + 20 := by ring
    rw [hY]; exact_mod_cast h
  -- the sum
  have hsum : ((sr2lchDrvSteps len n w numR numI numJ (d.AC ^ n) (d.AB ^ n) (d.BC ^ n) E TIP : ℕ) : ℝ)
      = (5 * len + 10) + (30 * n + 30) + 40 + (20 * ((w + 1 : ℕ) : ℝ) + 20) + 100 +
        (20 * ((numI : ℝ) * numJ) + 10) + (24 + ((24 * (((d.AB ^ n : ℕ) : ℝ) * ((d.AC ^ n : ℕ) : ℝ) * Q)
          + 45 * numR + 85 * E + 80) + (24 * (((d.BC ^ n : ℕ) : ℝ) * ((d.AB ^ n : ℕ) : ℝ) * Q) +
          95 * ((numI : ℝ) * numJ) + 30 * numI + 80) + 20) + TIP +
          (75 * ((numR : ℝ) * numJ * Q) + 45 * ((numR : ℝ) * numJ) + 30 * numR + 60) + 80) +
        (10 + ((sr2lchFoldAllSteps (numR * numJ) w (2 ^ w) : ℕ) : ℝ)) + 2 := by
    simp only [sr2lchDrvSteps, sr2lchCoreSteps, srPackRectDemHistSteps, srPackRectDemHistXSteps,
      srPackRectDemHistYSteps, srExtractRectFoldSteps, hQ]
    push_cast; ring
  rw [hsum]
  clear_value B PM G Nm Q W X Lg Y
  have hGX : X ≤ G * X := le_mul_of_one_le_left (by linarith) hG1
  have a1 : ((d.AB ^ n : ℕ) : ℝ) * ((d.AC ^ n : ℕ) : ℝ) * Q ≤ G * X := by
    have : ((d.AB ^ n : ℕ) : ℝ) * ((d.AC ^ n : ℕ) : ℝ) * Q ≤ G * Nm * W :=
      mul_le_mul tABAC (by linarith) (by linarith) (by positivity)
    rw [hX]; linarith
  have a2 : ((d.BC ^ n : ℕ) : ℝ) * ((d.AB ^ n : ℕ) : ℝ) * Q ≤ G * X := by
    have : ((d.BC ^ n : ℕ) : ℝ) * ((d.AB ^ n : ℕ) : ℝ) * Q ≤ G * Nm * W :=
      mul_le_mul tBCAB (by linarith) (by linarith) (by positivity)
    rw [hX]; linarith
  have a3 : (numR : ℝ) * numI * Q ≤ X := by rw [hX]; exact mul_le_mul tRI (by linarith) (by linarith) (by positivity)
  have a4 : (numR : ℝ) * numJ * Q ≤ X := by rw [hX]; exact mul_le_mul tRJ (by linarith) (by linarith) (by positivity)
  have a5 : Nm ≤ X := by rw [hX]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have a6 : Q ≤ X := by rw [hX]; exact le_trans (by linarith) (le_mul_of_one_le_left (by linarith) hNm1)
  have a7 : C1 * (G * Nm * W) = C1 * (G * X) := by rw [hX]; ring
  have hlen : (0 : ℝ) ≤ len := Nat.cast_nonneg _
  have b1 : X ≤ Lg * X := le_mul_of_one_le_left (by linarith) hLg1
  have b2 : G * X ≤ Lg * (G * X) := le_mul_of_one_le_left (by positivity) hLg1
  have b3 : C1 * (G * X) ≤ Lg * (C1 * (G * X)) := by
    exact le_mul_of_one_le_left (by positivity) hLg1
  have b4 : Y ≤ Lg * Y := le_mul_of_one_le_left hY0 hLg1
  have b5 : (len : ℝ) * X ≤ Lg * (len * X) := by
    exact le_mul_of_one_le_left (by positivity) hLg1
  have b6 : 0 ≤ Lg * ((48 + C1) * (G * Y)) := by positivity
  have hR : sr2lchTC len M mc ε C1 * Lg * (X + Y) =
      5 * (Lg * (len * X)) + 3000 * (Lg * X) + 48 * (Lg * (G * X)) + Lg * (C1 * (G * X)) +
        5 * (Lg * (len * Y)) + 3000 * (Lg * Y) + Lg * ((48 + C1) * (G * Y)) := by
    simp only [sr2lchTC, hG, hPM]; ring
  have b7 : 0 ≤ Lg * (len * Y) := by positivity
  rw [hR]
  have hlX : (len : ℝ) ≤ len * X := le_mul_of_one_le_right hlen hX1
  rw [a7] at tIP
  have c1 : Lg ≤ Lg * X := le_mul_of_one_le_right (by linarith) hX1
  have tw' : (((w + 1 : ℕ) : ℝ)) ≤ X := le_trans tw a6
  have hTIP0 : (0 : ℝ) ≤ TIP := Nat.cast_nonneg _
  have hfold0 : (0 : ℝ) ≤ ((sr2lchFoldAllSteps (numR * numJ) w (2 ^ w) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hRJ : (numR : ℝ) * numJ ≤ X := le_trans tRJ a5
  have hIJ : (numI : ℝ) * numJ ≤ X := le_trans tIJ a5
  have hR1 : (numR : ℝ) ≤ X := le_trans tR a5
  have hI1 : (numI : ℝ) ≤ X := le_trans tI a5
  have hE1 : (E : ℝ) ≤ X := le_trans hE' a3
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
# Shared-rows 2.8532298: folded histograms (`ModSr2LayCoreRamHist`)

`sr2lcmH_hist_done : type_of% @sr2lcmH_hist`. Program
`P_IP ++ [core, foldAll, fold1, pack, extract, driver]`: the product native `P_IP` comes from
`IncProdRate` on the menu `tiles.map ([dense r i j 1], srRectBlockM r i j)`; the driver
(`sr2lchDrvBody`, `ModSr2LayCoreRamHistRun`) picks the tile row of its table, computes the tensor
power `n = log_{2^M} N + 1`, runs the dense demand product once (`sr2lchCore_ends`) and folds
(`sr2lchFoldAll_ends`). Time: `sr2lchT_bound`; need: `sr2lchNeed` (`sr2lchNeed_poly`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The tile table of the driver. -/
def sr2lchTabOf (tiles : List (ℚ × ℚ × ℚ)) : List (ℕ × ℕ × ℕ × ℕ) :=
  tiles.map fun s => (2 ^ sr2lchMt s, (sr2lchDt s).AC, (sr2lchDt s).AB, (sr2lchDt s).BC)

/-- The procedures after the product native. -/
def sr2lchBodies (tiles : List (ℚ × ℚ × ℚ)) (L iIP : ℕ) : List Stmt :=
  [sr2lchCoreBody (L + 3) iIP (L + 4), sr2lchFoldAllBody (L + 2), sr2lchFold1Body,
    srPackRectDemHistBody, srExtractRectFoldBody, sr2lchDrvBody (sr2lchTabOf tiles) L (L + 1)]

theorem sr2lch_get {P0 B R : Program} {k : ℕ} {b : Stmt} (h : B[k]? = some b) :
    (P0 ++ B ++ R)[P0.length + k]? = some b := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem?_append_left hk]; exact h

theorem sr2lch_sum_mem {α : Type} {l : List α} {a : α} (f : α → ℕ) (h : a ∈ l) :
    f a ≤ (l.map f).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

theorem sr2lch_le8 (a b c d e f g h : ℕ) :
    a ≤ a + b + c + d + e + f + g + h ∧ b ≤ a + b + c + d + e + f + g + h ∧
    c ≤ a + b + c + d + e + f + g + h ∧ d ≤ a + b + c + d + e + f + g + h ∧
    e ≤ a + b + c + d + e + f + g + h ∧ f ≤ a + b + c + d + e + f + g + h ∧
    g ≤ a + b + c + d + e + f + g + h ∧ h ≤ a + b + c + d + e + f + g + h := by
  omega

set_option maxHeartbeats 4000000 in
theorem sr2lcmH_hist_done : stub_pi% @sr2lcmH_hist.stmt := by
  intro tiles hpos ε hε
  set S : List (List IncFactor × ℕ) :=
    tiles.map fun s => ([IncFactor.dense s.1 s.2.1 s.2.2 1], sr2lchMt s) with hS
  have hRate : IncProdRate S := modIncProd_rate_of_parts (ipPlan_exists_done zhou_realization_done)
    ipNative_exists_done ipTime_rate_done S (by
      intro s hs f hf
      simp only [hS, List.mem_map] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      simp only [List.mem_singleton] at hf; subst hf
      exact hpos t ht)
  obtain ⟨P_IP, iIP, T_IP, need_IP, hsol, hpoly, hrate⟩ := hRate ε hε
  have hC : ∀ s : ℚ × ℚ × ℚ, ∃ C : ℝ, s ∈ tiles → ∀ t L : ℕ,
      (T_IP ([(sr2lchDt s).BC, (sr2lchDt s).AB, (sr2lchDt s).AC, (sr2lchDt s).ACU,
          (sr2lchDt s).ABU, (sr2lchDt s).CU, t, L, 1, incSize (sr2lchDt s) t L] ++
          incUsPars (incMixUs [IncFactor.dense s.1 s.2.1 s.2.2 1] (sr2lchMt s))) : ℝ) ≤
        C * (2 : ℝ) ^ (((sr2lchMt s * t : ℕ) : ℝ) *
          (incMixPrice [IncFactor.dense s.1 s.2.1 s.2.2 1] + ε)) * ((L : ℝ) + 1) ^ (1 + ε) := by
    intro s
    by_cases hs : s ∈ tiles
    · obtain ⟨C, hC⟩ := hrate _ (List.mem_map_of_mem (f := fun s : ℚ × ℚ × ℚ =>
        ([IncFactor.dense s.1 s.2.1 s.2.2 1], sr2lchMt s)) hs) 0
      exact ⟨C, fun _ t L => hC t L 1 (by simp)⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose Cf hCf using hC
  set len := tiles.length with hlen
  let mcf : ℚ × ℚ × ℚ → ℝ := fun s => matrixCurve (s.1 : ℝ) (s.2.1 : ℝ) (s.2.2 : ℝ)
  let TC : ℚ × ℚ × ℚ → ℝ := fun s => sr2lchTC len (sr2lchMt s) (mcf s) ε (max (Cf s) 0)
  have hTC0 : ∀ s, 0 ≤ TC s := fun s => by
    simp only [TC, sr2lchTC]
    have : 0 ≤ max (Cf s) 0 := le_max_right _ _
    positivity
  set C : ℝ := (tiles.map TC).sum with hCdef
  have hC0 : 0 ≤ C := List.sum_nonneg (by
    intro x hx; obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx; exact hTC0 s)
  set L0 := P_IP.length with hL0
  refine ⟨P_IP ++ sr2lchBodies tiles L0 iIP, L0 + 5, sr2lchNeed tiles need_IP, C, 1, hC0,
    sr2lchNeed_poly tiles hpoly, ?_⟩
  intro R lim dp N numR numI numJ w nP inst μ csr π POOL SLOTS HB si hsi hN hR hI hJ hbase hok
  -- the tile
  set s := tiles[si] with hsdef
  have hs : s ∈ tiles := List.getElem_mem hsi
  obtain ⟨hr, hi, hj⟩ := hpos s hs
  set M := sr2lchMt s with hMdef
  have hM : 1 ≤ M := sr2lchP_Mt_pos s
  set n := Nat.log (2 ^ M) N + 1 with hn
  set d := incMixDims [IncFactor.dense s.1 s.2.1 s.2.2 1] M with hd
  have hdd : d = sr2lchDt s := rfl
  obtain ⟨fR, fI, fJ⟩ := sr2lchB_floor3 hr hi hj
  have hdims := sr2lchB_dims s.1 s.2.1 s.2.2 M
  have hN1 : 1 ≤ N := by omega
  have cR : numR ≤ d.AC ^ n := by
    rw [hd, hdims]; exact hR.trans (sr2lchB_cover hM hr.le fR hN1)
  have cI : numI ≤ d.AB ^ n := by
    rw [hd, hdims]; exact hI.trans (sr2lchB_cover hM hi.le fI hN1)
  have cJ : numJ ≤ d.BC ^ n := by
    rw [hd, hdims]; exact hJ.trans (sr2lchB_cover hM hj.le fJ hN1)
  -- the need at this instance
  have nw := hok.word
  have nc := hok.cells
  have nd := hok.depth
  have nsp := hok.space
  simp only [sr2lchNeed, List.getD_cons_zero, List.getD_cons_succ] at nw nc nd
  set Q := 2 ^ w with hQ
  have hcellsT := sr2lch_sum_mem (fun s => sr2lchCellsT s N numR numI numJ Q +
    (need_IP (sr2lchPars s N Q)).cells) hs
  have hwordT := sr2lch_sum_mem (fun s => sr2lchWordT s N + sr2lchCellsT s N numR numI numJ Q +
    (need_IP (sr2lchPars s N Q)).word) hs
  have hdepT := sr2lch_sum_mem (fun s => (need_IP (sr2lchPars s N Q)).depth) hs
  have hpars : incProdTask.pars (sr2lchX s.1 s.2.1 s.2.2 M n inst (sr2lchEYa HB numR numJ w)) =
      sr2lchPars s N Q := rfl
  have hw1 : w + 1 ≤ Q := Nat.lt_two_pow_self
  have hfr : sr2lchFr numI numJ w (d.AC ^ n) (d.AB ^ n) (d.BC ^ n) (sr2lchEYa HB numR numJ w) ≤
      HB + sr2lchCellsT s N numR numI numJ Q := by
    unfold sr2lchFr sr2lchEYa sr2lchHD sr2lchCellsT
    simp only [show 2 ^ w = Q from rfl]
    have : numR * numJ * ((w + 1) * Q) ≤ numR * numJ * (Q * Q) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hw1)
    have e1 : sr2lchNt s N = n := rfl
    rw [e1, ← hdd]
    linarith
  have hwordW : ∀ x : ℕ, x ≤ sr2lchWordT s N → (x : ℤ) ≤ lim.word := fun x hx => by
    have : x ≤ (sr2lchNeed tiles need_IP [N, numR, numI, numJ, Q]).word := by
      simp only [sr2lchNeed, List.getD_cons_zero, List.getD_cons_succ]; omega
    have := hok.word; push_cast at this ⊢; omega
  have hW : ∀ x : ℕ, x ≤ (sr2lchNeed tiles need_IP [N, numR, numI, numJ, Q]).word →
      (x : ℤ) ≤ lim.word := fun x hx => by
    have := hok.word; push_cast at this ⊢; omega
  have hWd : (sr2lchNeed tiles need_IP [N, numR, numI, numJ, Q]).word =
      N + 1 + tiles.length + Q * Q + 2 * Q + numI + Q * numI + numR * numJ + numI * numJ +
      (tiles.map fun s => sr2lchWordT s N + sr2lchCellsT s N numR numI numJ Q +
        (need_IP (sr2lchPars s N Q)).word).sum := rfl
  -- the run
  have hIP : ∀ (x : IncProdInst) (μ' : ℕ → ℤ) (fr' : ℕ),
      incProdTask.Pre x μ' fr' → (need_IP (incProdTask.pars x)).Ok lim fr' (dp + 2) →
      Meets lim (P_IP ++ sr2lchBodies tiles L0 iIP ++ R) iIP (dp + 2)
        (incProdTask.args x ++ [(fr' : ℤ)]) μ' (T_IP (incProdTask.pars x))
        (incProdTask.Post x μ' fr') := fun x μ' fr' hpre hok' => by
    rw [List.append_assoc]; exact SolvesN.meets hsol _ x hpre hok'
  have hWc : (sr2lchNeed tiles need_IP [N, numR, numI, numJ, Q]).cells =
      (tiles.map fun s => sr2lchCellsT s N numR numI numJ Q +
        (need_IP (sr2lchPars s N Q)).cells).sum := rfl
  have hWdp : (sr2lchNeed tiles need_IP [N, numR, numI, numJ, Q]).depth =
      2 + (tiles.map fun s => (need_IP (sr2lchPars s N Q)).depth).sum := rfl
  have hcl := hok.cells
  have hdl := hok.depth
  have hwl := hok.word
  rw [hWc] at hcl
  rw [hWdp] at hdl
  have hwT : sr2lchWordT s N = (2 ^ M) ^ n + d.AC ^ n + d.AB ^ n + d.BC ^ n + 2 ^ M + d.AC +
      d.AB + d.BC := rfl
  have dpos : 1 ≤ d.AC ∧ 1 ≤ d.AB ∧ 1 ≤ d.BC := by
    rw [hd, hdims]; exact ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, Nat.one_le_two_pow⟩
  have xsp : sr2lchFr numI numJ w (d.AC ^ n) (d.AB ^ n) (d.BC ^ n) (sr2lchEYa HB numR numJ w) ≤
      lim.space := by omega
  have xN : ((N + 1 : ℕ) : ℤ) ≤ lim.word := hW _ (by rw [hWd]; omega)
  have xpow : ∀ j ≤ n, (((2 ^ M) ^ j : ℕ) : ℤ) ≤ lim.word ∧ ((d.AC ^ j : ℕ) : ℤ) ≤ lim.word ∧
      ((d.AB ^ j : ℕ) : ℤ) ≤ lim.word ∧ ((d.BC ^ j : ℕ) : ℤ) ≤ lim.word := fun j hj => by
    have p1 : (2 ^ M) ^ j ≤ (2 ^ M) ^ n := Nat.pow_le_pow_right Nat.one_le_two_pow hj
    have p2 : d.AC ^ j ≤ d.AC ^ n := Nat.pow_le_pow_right dpos.1 hj
    have p3 : d.AB ^ j ≤ d.AB ^ n := Nat.pow_le_pow_right dpos.2.1 hj
    have p4 : d.BC ^ j ≤ d.BC ^ n := Nat.pow_le_pow_right dpos.2.2 hj
    have g := sr2lch_le8 ((2 ^ M) ^ n) (d.AC ^ n) (d.AB ^ n) (d.BC ^ n) (2 ^ M) d.AC d.AB d.BC
    rw [← hwT] at g
    exact ⟨hwordW _ (p1.trans g.1), hwordW _ (p2.trans g.2.1), hwordW _ (p3.trans g.2.2.1),
      hwordW _ (p4.trans g.2.2.2.1)⟩
  have xtab : ∀ e ∈ sr2lchTabOf tiles, (e.1 : ℤ) ≤ lim.word ∧ (e.2.1 : ℤ) ≤ lim.word ∧
      (e.2.2.1 : ℤ) ≤ lim.word ∧ (e.2.2.2 : ℤ) ≤ lim.word := fun e he => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    have h1 := sr2lch_sum_mem (fun s => sr2lchWordT s N + sr2lchCellsT s N numR numI numJ Q +
      (need_IP (sr2lchPars s N Q)).word) ht
    have hwT' : sr2lchWordT t N = (2 ^ sr2lchMt t) ^ sr2lchNt t N + (sr2lchDt t).AC ^ sr2lchNt t N +
        (sr2lchDt t).AB ^ sr2lchNt t N + (sr2lchDt t).BC ^ sr2lchNt t N + 2 ^ sr2lchMt t +
        (sr2lchDt t).AC + (sr2lchDt t).AB + (sr2lchDt t).BC := rfl
    simp only at h1 ⊢
    have hWt : sr2lchWordT t N ≤ (sr2lchNeed tiles need_IP [N, numR, numI, numJ, Q]).word := by
      rw [hWd]; omega
    have g := sr2lch_le8 ((2 ^ sr2lchMt t) ^ sr2lchNt t N) ((sr2lchDt t).AC ^ sr2lchNt t N)
      ((sr2lchDt t).AB ^ sr2lchNt t N) ((sr2lchDt t).BC ^ sr2lchNt t N) (2 ^ sr2lchMt t)
      (sr2lchDt t).AC (sr2lchDt t).AB (sr2lchDt t).BC
    rw [← hwT'] at g
    exact ⟨hW _ (g.2.2.2.2.1.trans hWt), hW _ (g.2.2.2.2.2.1.trans hWt),
      hW _ (g.2.2.2.2.2.2.1.trans hWt), hW _ (g.2.2.2.2.2.2.2.trans hWt)⟩
  have xlen : ((sr2lchTabOf tiles).length : ℤ) ≤ lim.word := by
    have : (sr2lchTabOf tiles).length = tiles.length := by simp [sr2lchTabOf]
    rw [this]; exact hW _ (by rw [hWd]; omega)
  have xS : (((w + 1) * 2 ^ w : ℕ) : ℤ) ≤ lim.word := hW ((w + 1) * Q) (by
    rw [hWd]
    have : (w + 1) * Q ≤ Q * Q := Nat.mul_le_mul_right _ hw1
    omega)
  have x2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word := hW (2 * Q) (by rw [hWd]; omega)
  have xnI : (numI : ℤ) ≤ lim.word := hW _ (by rw [hWd]; omega)
  have xQB : ((2 ^ w * numI : ℕ) : ℤ) ≤ lim.word := hW (Q * numI) (by rw [hWd]; omega)
  have xnG : ((numR * numJ : ℕ) : ℤ) ≤ lim.word := hW _ (by rw [hWd]; omega)
  have xIJ : ((numI * numJ : ℕ) : ℤ) ≤ lim.word := hW _ (by rw [hWd]; omega)
  have xok : (need_IP (incProdTask.pars (sr2lchX s.1 s.2.1 s.2.2 M n inst
      (sr2lchEYa HB numR numJ w)))).Ok lim
      (sr2lchFr numI numJ w (d.AC ^ n) (d.AB ^ n) (d.BC ^ n) (sr2lchEYa HB numR numJ w)) (dp + 2) := by
    rw [hpars]
    refine hok.mono ?_ ?_ ?_
    · rw [hWd]; omega
    · rw [hWc]; omega
    · rw [hWdp]; omega
  have xtab1 : (sr2lchTabOf tiles)[si]'(by simpa [sr2lchTabOf] using hsi) =
      (2 ^ M, d.AC, d.AB, d.BC) := by
    simp only [sr2lchTabOf, List.getElem_map]; rfl
  have hE := sr2lchDrv_ends (P := P_IP ++ sr2lchBodies tiles L0 iIP ++ R) (dp := dp)
    (iCore := L0) (iFA := L0 + 1) (iF := L0 + 2) (iPack := L0 + 3) (iIP := iIP) (iExt := L0 + 4)
    (T_IP := T_IP) (need_IP := need_IP) (N := N) (nP := nP) (POOL := POOL) (SLOTS := SLOTS)
    (HB := HB) (si := si) (M := M) (rExp := s.1) (iExp := s.2.1) (jExp := s.2.2)
    (sr2lchTabOf tiles) csr
    (by simpa using sr2lch_get (P0 := P_IP) (R := R) (k := 0) (by rfl))
    (by simpa using sr2lch_get (P0 := P_IP) (R := R) (k := 1) (by rfl))
    (by simpa using sr2lch_get (P0 := P_IP) (R := R) (k := 2) (by rfl))
    (by simpa using sr2lch_get (P0 := P_IP) (R := R) (k := 3) (by rfl))
    (by simpa using sr2lch_get (P0 := P_IP) (R := R) (k := 4) (by rfl))
    hIP (by simpa [sr2lchTabOf] using hsi) xtab1
    hM hN1 cR cI cJ hbase.room.below xsp nsp xN xpow xtab xlen xS x2Q xnI xQB xnG xIJ xok
  refine ⟨_, ?_, Meets.of_body (by simpa using sr2lch_get (P0 := P_IP) (R := R) (k := 5) (by rfl)) hE⟩
  -- the time
  have hTIP := hCf s hs n Q
  rw [(srRectHist_price_eq s.1 s.2.1 s.2.2).1] at hTIP
  have hTIP' : (T_IP (incProdTask.pars (sr2lchX s.1 s.2.1 s.2.2 M n inst
      (sr2lchEYa HB numR numJ w))) : ℝ) ≤ max (Cf s) 0 * (2 : ℝ) ^ (((srRectBlockM s.1 s.2.1 s.2.2 *
        (Nat.log (2 ^ srRectBlockM s.1 s.2.1 s.2.2) N + 1) : ℕ) : ℝ) *
        (matrixCurve (s.1 : ℝ) (s.2.1 : ℝ) (s.2.2 : ℝ) + ε)) * (((2 ^ w : ℕ) : ℝ) + 1) ^ (1 + ε) := by
    refine le_trans hTIP ?_
    have hmc : 0 ≤ matrixCurve (s.1 : ℝ) (s.2.1 : ℝ) (s.2.2 : ℝ) := by
      have := pair_le_matrixCurve (s.1 : ℝ) (s.2.1 : ℝ) (s.2.2 : ℝ) (by exact_mod_cast hr)
        (by exact_mod_cast hi) (by exact_mod_cast hj)
      have h1 : (0 : ℝ) < s.1 := by exact_mod_cast hr
      have h2 : (0 : ℝ) < s.2.1 := by exact_mod_cast hi
      linarith [this.1]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_) ?_
    · positivity
    · positivity
  have hT := sr2lchT_bound hr hi hj hε (le_max_right (Cf s) 0) (sr2lchTabOf tiles).length N numR numI
    numJ w (csr.eOff numR) _ hN hR hI hJ (sr2lchB_eOff_le csr numR le_rfl) hTIP'
  refine le_trans hT ?_
  rw [pow_one]
  have hTC : TC s ≤ C := List.single_le_sum (fun x hx => by
    obtain ⟨s', -, rfl⟩ := List.mem_map.mp hx; exact hTC0 s') _ (List.mem_map_of_mem hs)
  have hlenT : (sr2lchTabOf tiles).length = len := by simp [sr2lchTabOf, hlen]
  rw [hlenT]
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlog : 0 ≤ Real.log N + 1 := by have := Real.log_nonneg hNR; linarith
  have hX : 0 ≤ (N : ℝ) ^ (matrixCurve (s.1 : ℝ) (s.2.1 : ℝ) (s.2.2 : ℝ) + ε) *
      (((2 ^ w : ℕ) : ℝ) + 1) ^ (1 + ε) + ((numR * numJ * (w + 1) * 2 ^ w : ℕ) : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTC hlog) hX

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
# Shared-rows 2.8532298: phase greedy, the need (`ModSr2LayCoreRamPhaseNeed`)

The need is `c · U^e` with `U = Π (pᵢ + 1)` over `[N, numR, numI, numJ, 2^w, np, Smax]`
(`sr2lchP_U`): words up to `U^{2K0+nb+20}`, cells up to `U^{K0+nb+4}`, depth 3.
`sr2lcpN_bounds` turns `U`-bounds on the sizes into the word and space hypotheses of the
driver.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The need of the phase driver. -/
def sr2lcpNeed (K0 nb : ℕ) (ps : List ℕ) : Need where
  word := (100 + nb + 2 ^ (nb + 1)) * sr2lchP_U ps ^ (2 * K0 + nb + 20)
  cells := (20 + 2 ^ (nb + 1)) * sr2lchP_U ps ^ (K0 + nb + 4)
  depth := 3

theorem sr2lcpNeed_poly (K0 nb : ℕ) : PolyNeedN (sr2lcpNeed K0 nb) :=
  sr2lchP_needN ⟨_, _, fun _ => le_rfl⟩ ⟨_, _, fun _ => le_rfl⟩ ⟨3, 0, fun _ => by simp [sr2lcpNeed]⟩

theorem sr2lcpN_pw {U a b : ℕ} (hU : 1 ≤ U) (h : a ≤ b) : U ^ a ≤ U ^ b :=
  Nat.pow_le_pow_right hU h

theorem sr2lcpN_bounds (K0 nb N R I J w np S V nP E tot D U : ℕ) (hU : 1 ≤ U) (hNU : N ≤ U)
    (hRU : R ≤ U) (hIU : I ≤ U) (hJU : J ≤ U) (hQU : 2 ^ w ≤ U) (hwU : w + 1 ≤ U)
    (hpU : np ≤ U) (hSU : S + 1 ≤ U) (hV : V ≤ N ^ K0) (hP : nP ≤ N ^ K0)
    (hE : E ≤ R * J * R * nP) (ht : tot ≤ E * (I * 2 ^ w * 2 ^ w)) (hD : D ≤ 2 * tot + 1) :
    V + 2 ^ w + 6 * E + V + E + np * (S + 2) ^ nb + np * (S + 2) ^ nb + 3 * 2 ^ w +
        3 * (w + 1) * 2 ^ w ≤ (20 + 2 ^ (nb + 1)) * U ^ (K0 + nb + 4) ∧
      S + 2 ≤ (100 + nb + 2 ^ (nb + 1)) * U ^ (2 * K0 + nb + 20) ∧
      nb ≤ (100 + nb + 2 ^ (nb + 1)) * U ^ (2 * K0 + nb + 20) ∧
      6 ≤ (100 + nb + 2 ^ (nb + 1)) * U ^ (2 * K0 + nb + 20) ∧
      np * (S + 2) ^ (nb + 1) ≤ (100 + nb + 2 ^ (nb + 1)) * U ^ (2 * K0 + nb + 20) ∧
      3 * (w + 1) * 2 ^ (w + 1) ≤ (100 + nb + 2 ^ (nb + 1)) * U ^ (2 * K0 + nb + 20) ∧
      tot ≤ (100 + nb + 2 ^ (nb + 1)) * U ^ (2 * K0 + nb + 20) ∧
      D ≤ (100 + nb + 2 ^ (nb + 1)) * U ^ (2 * K0 + nb + 20) ∧
      2 ^ w * ((w + 1) * (D * tot)) ≤ (100 + nb + 2 ^ (nb + 1)) * U ^ (2 * K0 + nb + 20) ∧
      D * 2 ^ (w + 1) ≤ (100 + nb + 2 ^ (nb + 1)) * U ^ (2 * K0 + nb + 20) := by
  set W := (100 + nb + 2 ^ (nb + 1)) * U ^ (2 * K0 + nb + 20) with hW
  set Q := 2 ^ w with hQ
  have hM : 1 ≤ 2 ^ (nb + 1) := Nat.one_le_two_pow
  have hUW : ∀ a ≤ 2 * K0 + nb + 20, ∀ c ≤ 100 + nb + 2 ^ (nb + 1), c * U ^ a ≤ W := by
    intro a ha c hc
    exact Nat.mul_le_mul hc (sr2lcpN_pw hU ha)
  have hU0 : 1 ≤ U ^ (2 * K0 + nb + 20) := Nat.one_le_pow _ _ hU
  have hNK : N ^ K0 ≤ U ^ K0 := Nat.pow_le_pow_left hNU K0
  have hEU : E ≤ U ^ (K0 + 3) := by
    calc E ≤ R * J * R * nP := hE
      _ ≤ U * U * U * U ^ K0 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hRU hJU) hRU) (hP.trans hNK)
      _ = U ^ (K0 + 3) := by ring
  have htU : tot ≤ U ^ (K0 + 6) := by
    calc tot ≤ E * (I * Q * Q) := ht
      _ ≤ U ^ (K0 + 3) * (U * U * U) :=
        Nat.mul_le_mul hEU (Nat.mul_le_mul (Nat.mul_le_mul hIU hQU) hQU)
      _ = U ^ (K0 + 6) := by ring
  have hDU : D ≤ 3 * U ^ (K0 + 6) := by
    have := Nat.one_le_pow (K0 + 6) U hU; omega
  have hS2 : S + 2 ≤ 2 * U := by omega
  have hNKb : ∀ k, np * (S + 2) ^ k ≤ 2 ^ k * U ^ (k + 1) := fun k => by
    calc np * (S + 2) ^ k ≤ U * (2 * U) ^ k := Nat.mul_le_mul hpU (Nat.pow_le_pow_left hS2 k)
      _ = 2 ^ k * U ^ (k + 1) := by ring
  have hVU : V ≤ U ^ K0 := hV.trans hNK
  have hQ2 : 3 * (w + 1) * Q ≤ 3 * U ^ 2 := by
    have := Nat.mul_le_mul hwU hQU; rw [pow_two]; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have p1 := sr2lcpN_pw hU (show K0 ≤ K0 + nb + 4 by omega)
    have p2 := sr2lcpN_pw hU (show K0 + 3 ≤ K0 + nb + 4 by omega)
    have p3 := sr2lcpN_pw hU (show nb + 1 ≤ K0 + nb + 4 by omega)
    have p4 := sr2lcpN_pw hU (show 2 ≤ K0 + nb + 4 by omega)
    have p5 := sr2lcpN_pw hU (show 1 ≤ K0 + nb + 4 by omega)
    have h5 := hNKb nb
    have h6 : 2 ^ nb * U ^ (nb + 1) ≤ 2 ^ nb * U ^ (K0 + nb + 4) := Nat.mul_le_mul_left _ p3
    have e : (20 + 2 ^ (nb + 1)) * U ^ (K0 + nb + 4) =
        20 * U ^ (K0 + nb + 4) + 2 * (2 ^ nb * U ^ (K0 + nb + 4)) := by ring
    rw [pow_one] at p5
    omega
  · have := hUW 1 (by omega) 2 (by omega); rw [pow_one] at this
    have := hUW 0 (by omega) 2 (by omega); omega
  · have := hUW 0 (by omega) nb (by omega); simp at this; omega
  · have := hUW 0 (by omega) 6 (by omega); simp at this; omega
  · have h1 := hNKb (nb + 1)
    rw [show nb + 1 + 1 = nb + 2 by ring] at h1
    have h2 := hUW (nb + 2) (by omega) (2 ^ (nb + 1)) (by omega)
    omega
  · have h1 : 3 * (w + 1) * 2 ^ (w + 1) = 2 * (3 * (w + 1) * Q) := by rw [hQ, pow_succ]; ring
    have h2 := hUW 2 (by omega) 6 (by omega)
    omega
  · have := hUW (K0 + 6) (by omega) 1 (by omega); omega
  · have := hUW (K0 + 6) (by omega) 3 (by omega); omega
  · have h1 : Q * ((w + 1) * (D * tot)) ≤ U * (U * ((3 * U ^ (K0 + 6)) * U ^ (K0 + 6))) :=
      Nat.mul_le_mul hQU (Nat.mul_le_mul hwU (Nat.mul_le_mul hDU htU))
    have e : U * (U * ((3 * U ^ (K0 + 6)) * U ^ (K0 + 6))) = 3 * U ^ (2 * K0 + 14) := by ring
    have h2 := hUW (2 * K0 + 14) (by omega) 3 (by omega)
    omega
  · have h1 : D * 2 ^ (w + 1) ≤ (3 * U ^ (K0 + 6)) * (2 * U) := by
      rw [pow_succ]; exact Nat.mul_le_mul hDU (by rw [← hQ]; omega)
    have e : (3 * U ^ (K0 + 6)) * (2 * U) = 6 * U ^ (K0 + 7) := by ring
    have h2 := hUW (K0 + 7) (by omega) 6 (by omega)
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
# Shared-rows 2.8532298: phase greedy (`ModSr2LayCoreRamPhaseMain`)

`sr2lcmC_phase_done : type_of% @sr2lcmC_phase`. Program `sr2lcpProg nb` =
`[driver, class loop, edge cost, fill, reduction table, divmod, key, candidates, weights, records]`,
entry `0`. The driver is `sr2lcpRun_ends` (`ModSr2LayCoreRamPhaseRun`); the located inputs come
from `ModSr2LayCoreRamPhaseLoc`; the time is `sr2lcpT_le` with `sr2lcpT_G` and `sr2lcpT_L`; the
need is `sr2lcpNeed` (`ModSr2LayCoreRamPhaseNeed`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The program of the phase greedy. -/
def sr2lcpProg (nb : ℕ) : Program :=
  [sr2lcpDrvBody nb 1 3 4 7 8 9, sr2lcpGBody 2, sr2lcpPEBody, sr2lcpFillBody, sr2lcpRedBody 5,
    srDivModTabBody, sr2lcpKeyBody, sr2lcpAccBody 6, sr2lcpWtBody, sr2lcpRecBody 6]

theorem sr2lcp_work_ge {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) (F : Sr2lcFrame numR numJ nP) (nT : ℕ) :
    1 + (w + 1) * 2 ^ w * ∑ x ∈ sr2lcEdges inst π F, (inst.L x.1 x.2.1).card ≤
      sr2lcWork inst π rd F nT := by
  unfold sr2lcWork
  generalize ∑ x ∈ sr2lcEdges inst π F, (inst.L x.1 x.2.1).card = SL
  have h1 : (w + 1) * 2 ^ w * SL ≤ (w + 1) * 2 ^ w * (numR * numJ + SL) :=
    Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have h2 : 1 ≤ (rd.eOff numR + 1) * (nP + 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  omega

set_option maxHeartbeats 8000000 in
theorem sr2lcmC_phase_done : stub_pi% @sr2lcmC_phase.stmt := by
  intro K0 nb
  refine ⟨sr2lcpProg nb, 0, sr2lcpNeed K0 nb, ((2 ^ nb * (120 * nb + 25 * K0 + 2200) : ℕ) : ℝ),
    by positivity, sr2lcpNeed_poly K0 nb, ?_⟩
  intro R lim dp N numR numI numJ w nP inst μ csr π POOL SLOTS OUT FEND EDG CLS EEND HB BASE np
    Smax menu F etup cls hbase hF hFL hFE hEL hEE hHist hHB hV hP hcb hok
  obtain ⟨PCL, hO9, hO10, hOlen, hpcl⟩ := sr2lcpL_frame hFL
  obtain ⟨lst, hnd, hset, hE, hEq, hC, hCq, bE, bC⟩ := sr2lcpL_edges hEL
  set rd := Sr2lcRd.ofCsr csr with hrd
  set NK := np * (Smax + 2) ^ nb with hNKdef
  set L := sr2lcpLw inst rd np (Smax + 2) NK etup cls lst with hLdef
  set m := sr2lcpMax (sr2lcpKtf inst rd np (Smax + 2) etup cls lst) NK with hmdef
  set tot := ∑ x ∈ lst.toFinset, sr2lcpCandE inst rd x with htotdef
  have hLm : L = Nat.clog 2 m := rfl
  have hroom := hbase.room
  have hlr0 : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ) := fun p hp => by
    have := hroom.lrange p hp; push_cast; exact this
  -- sizes
  have hmt : m ≤ tot := Finset.sup_le fun kk _ => sr2lcp_kt_le_tot rd np (Smax + 2) etup cls lst hnd kk
  have htt : tot ≤ lst.length * (numI * 2 ^ w * 2 ^ w) := sr2lcp_tot_le csr lst
  have hlen : lst.length ≤ numR * numJ * numR * nP := sr2lcp_len_le lst hnd
  have hD : 2 ^ L ≤ 2 * tot + 1 := by
    rw [hLm]
    rcases Nat.lt_or_ge m 2 with h | h
    · rw [Nat.clog_of_right_le_one (by omega)]; omega
    · have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
      have hpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) h
      have : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
        rw [← pow_succ']; congr 1; omega
      simp only [Nat.pred_eq_sub_one] at hp
      omega
  -- the need
  set U := sr2lchP_U [N, numR, numI, numJ, 2 ^ w, np, Smax] with hU
  have hUg : ∀ i, [N, numR, numI, numJ, 2 ^ w, np, Smax].getD i 0 + 1 ≤ U :=
    sr2lchP_U_getD _
  have u0 := hUg 0; have u1 := hUg 1; have u2 := hUg 2; have u3 := hUg 3
  have u4 := hUg 4; have u5 := hUg 5; have u6 := hUg 6
  simp only [List.getD_cons_zero, List.getD_cons_succ] at u0 u1 u2 u3 u4 u5 u6
  have hw1 : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := sr2lcpN_bounds K0 nb N numR numI numJ w np
    Smax F.nCls nP lst.length tot (2 ^ L) U (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hV hP hlen htt hD
  have nw := hok.word
  have nc := hok.cells
  have nsp := hok.space
  have nd := hok.depth
  simp only [sr2lcpNeed] at nw nc nd
  rw [← hU] at nw nc
  have hW : ∀ x : ℕ, x ≤ (100 + nb + 2 ^ (nb + 1)) * U ^ (2 * K0 + nb + 20) →
      (x : ℤ) ≤ lim.word := fun x hx => le_trans (by exact_mod_cast hx) nw
  -- the run
  have hRun := sr2lcpRun_ends csr hF (lim := lim) (P := sr2lcpProg nb ++ R) (dp := dp) (iG := 1)
    (iPE := 2) (iF := 3) (iRed := 4) (iDM := 5) (iA := 7) (iW := 8) (iR := 9) (iK := 6) (N := N)
    (POOL := POOL) (SLOTS := SLOTS) (OUT := OUT) (EDG := EDG) (CLS := CLS) (HB := HB)
    (BASE := BASE) (np := np) (Smax := Smax) (PCL := PCL) (nb := nb) etup cls lst
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hbase hO9 hO10 (by omega)
    (fun vr a => ⟨(hpcl vr a).1, by have := (hpcl vr a).2; omega⟩) hnd hset hE hEq hC hCq
    (by omega) (by omega) hHist hHB hcb (by omega) nsp (hW 6 b4) (hW _ b2) (hW _ b3) (hW _ b5)
    (hW _ b6) (hW _ b7) (hW _ b8) (hW _ b9) (hW _ b10) (by omega)
  refine ⟨_, ?_, Meets.of_body rfl hRun⟩
  -- the time
  set SL := ∑ x ∈ sr2lcEdges inst π F, (inst.L x.1 x.2.1).card with hSL
  have hESL : lst.length ≤ SL := by
    rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.1.card_pos
  have hpos : 0 < lst.length → 2 ≤ F.nCls ∧ 1 ≤ numR ∧ 1 ≤ numJ := fun h => by
    have hx : lst[0] ∈ sr2lcEdges inst π F := by
      rw [← hset]; exact List.mem_toFinset.mpr (List.getElem_mem h)
    have hm := (Finset.mem_filter.mp hx).2
    have hne := hF.cls_ne _ _ _ _ hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
    have h1 := (F.cls (lst[0].1, π lst[0].2.1)).isLt
    have h2 := (F.cls (lst[0].2.2.1, lst[0].2.2.2)).isLt
    have h3 : (F.cls (lst[0].1, π lst[0].2.1)).val ≠ (F.cls (lst[0].2.2.1, lst[0].2.2.2)).val :=
      fun h => hne (Fin.ext h)
    exact ⟨by omega, by have := lst[0].1.isLt; omega, by have := lst[0].2.1.isLt; omega⟩
  have hLb : L ≤ (K0 + 6) * (w + Nat.log2 (N * numR * numI * numJ + 1) + 1) := by
    rw [hLm]
    exact sr2lcpT_L K0 w N numR numI numJ nP F.nCls lst.length tot m hmt htt hlen hpos hV hP
  have hLNK : 0 < L → 1 ≤ NK := fun h => by
    rcases Nat.eq_zero_or_pos NK with h0 | h0
    · exfalso
      have : m = 0 := by rw [hmdef, h0]; rfl
      rw [hLm, this] at h; simp at h
    · exact h0
  have hNKb : NK ≤ 2 ^ nb * (np * (Smax + 1) ^ nb) := by
    calc NK = np * (Smax + 2) ^ nb := rfl
      _ ≤ np * (2 * (Smax + 1)) ^ nb := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2 ^ nb * (np * (Smax + 1) ^ nb) := by rw [mul_pow]; ring
  have hWk : 1 + (w + 1) * 2 ^ w * SL ≤ sr2lcWork inst π rd F cls.length :=
    sr2lcp_work_ge inst π rd F cls.length
  have hT := sr2lcpT_le nb K0 w lst.length F.nCls NK (np * (Smax + 1) ^ nb) L
    (sr2lcpGTime (2 ^ w) F.nCls
      (sr2lcpBk (sr2lcpRecMx (fun va => (F.cls va).val) π lst) lst.length)
      (fun p => sr2lcpPETime w (sr2lcpQlo csr lst p) (sr2lcpQhi csr lst p))) SL
    (w + Nat.log2 (N * numR * numI * numJ + 1) + 1) (sr2lcWork inst π rd F cls.length) hESL
    (fun h => by omega) (sr2lcpT_G csr hlr0 F.nCls (sr2lcpRecMx (fun va => (F.cls va).val) π lst) lst hnd hset) hLb hLNK hNKb hWk
  unfold sr2lcpRunTime
  exact_mod_cast hT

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
# W16(a) affine kind RAM: the time of the param machine (`ModSr2LayAffineKindRamPt`)

Prefix `sr2lakru`. **`sr2lakru_T`**: from a zeroed block with `ns` cells in `[0, B]` and
weights `≤ wm`, the machine `sr2lakrmL` runs in `≤ 800 + 600 nb + 60 V + 15 |radTab|` steps,
`V = nb · B · wm` (the two `pow2` instructions cost `30 · T_q ≤ 30 V` each).
**`sr2lakru_T_le`**: `sr2lakrvT … ≤ sr2lakruC … · (log₂N + Σes + 2)^(KL+1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lakru_dots_T (nb : ℕ) (W : ℕ → ℕ → ℕ) :
    ∀ (Q : ℕ) (g : ℕ → ℤ), sr2lkriTL 0 (sr2lakrmDots nb W Q) g = 35 * nb * Q
  | 0, g => by simp [sr2lakrmDots, sr2lkriTL]
  | Q + 1, g => by
    simp only [sr2lakrmDots, sr2lkriTL_append, sr2lakru_dots_T nb W Q g, sr2lnkrm_dot_T]
    ring

set_option maxHeartbeats 4000000 in
/-- Time of the middle. -/
theorem sr2lakru_mid_T (M : ℕ) (g : ℕ → ℤ) :
    sr2lkriTL 0 (sr2lakrmMid M) g =
      15 + 20 * 14 + 2 * 50 + 30 * (g (M + 3)).toNat + 30 * (g (M + 5)).toNat := by
  simp only [sr2lakrmMid, sr2lkriTL, sr2lkriStep, sr2lkriG, Nat.zero_add, Sr2lkriIns.T,
    Sr2lkriIns.o, Function.update_apply, add_right_inj, Nat.reduceEqDiff, ↓reduceIte]
  omega

set_option maxHeartbeats 2000000 in
/-- Time of the tail. -/
theorem sr2lakru_tail_T (nb M : ℕ) (radTab : List ℕ) (cap : ℕ) (g : ℕ → ℤ) :
    sr2lkriTL 0 (sr2lakrmTail nb M radTab cap) g = 15 * (radTab.length + 1) + 3 * 25 + 2 * 15 +
      2 * 20 := by
  simp only [sr2lakrmTail, sr2lkriTL, Sr2lkriIns.T]

set_option maxHeartbeats 4000000 in
/-- **Time of the affine param machine** from a zeroed block. -/
theorem sr2lakru_T (nb : ℕ) (W : ℕ → ℕ → ℕ) (radTab : List ℕ) (cap : ℕ) (g0 : ℕ → ℤ)
    (hz : Sr2lakrmZ nb g0) {B wm : ℕ} (hns : ∀ j < nb, 0 ≤ g0 (4 + j) ∧ g0 (4 + j) ≤ B)
    (hw : ∀ q < 12, ∀ j < nb, W q j ≤ wm) (hw11 : ∀ j < nb, W 11 j = 1) :
    sr2lkriTL 0 (sr2lakrmL nb W radTab cap) g0 ≤
      800 + 600 * nb + 60 * (nb * B * wm) + 15 * radTab.length := by
  set V := nb * B * wm with hVd
  have hT := fun q (hq : q < 12) => sr2lakrs_tq_le nb W g0 hns (hw q hq)
  set M := sr2lakrmM nb with hM
  have hM' : M = 7 + nb := rfl
  obtain ⟨d1, d2⟩ := sr2lakrm_dots_run nb W g0 12 le_rfl fun q hq => by
    rw [add_assoc]; exact hz _ (by omega)
  unfold sr2lakrmL
  simp only [sr2lkriTL_append, sr2lkriRun_append, sr2lakru_dots_T, sr2lnkrm_dot_T,
    sr2lakru_tail_T]
  simp only [← hM]
  generalize e1 : sr2lkriRun 0 (sr2lakrmDots nb W 12) g0 = g1 at d1 d2 ⊢
  rw [sr2lakru_mid_T]
  have g13 : g1 (M + 3) = sr2lakrmTq nb W g0 2 := by
    rw [show M + 3 = M + 1 + 2 by omega]; exact d1 2 (by norm_num)
  have g15 : g1 (M + 5) = sr2lakrmTq nb W g0 4 := by
    rw [show M + 5 = M + 1 + 4 by omega]; exact d1 4 (by norm_num)
  have T2 := hT 2 (by norm_num)
  have T4 := hT 4 (by norm_num)
  have x2 : (g1 (M + 3)).toNat ≤ V := by rw [g13]; omega
  have x4 : (g1 (M + 5)).toNat ≤ V := by rw [g15]; omega
  have g1lo : ∀ x < M, g1 x = g0 x := fun x hx => d2 x (by omega) fun q _ => by omega
  generalize e2 : sr2lkriRun 0 (sr2lakrmMid M) g1 = g2
  have g2lo : ∀ x < M, g2 x = g0 x := by
    intro x hx; rw [← e2]; unfold sr2lakrmMid; sr2lakrm_ev; exact g1lo x hx
  have g213 : g2 (M + 13) = sr2lakrmTq nb W g0 11 + 1 := by
    rw [← e2]; unfold sr2lakrmMid; sr2lakrm_ev
    rw [show M + 12 = M + 1 + 11 by omega, d1 11 (by norm_num)]; norm_num
  have T11 := hT 11 (by norm_num)
  have hcd := sr2lnkrm_cd_T (O := M + 32) (A := 4) (b := M + 13) (fun j => by omega) nb
    (by omega) g2
  have hcd' : sr2lkriTL 0 (sr2lnkrmCd (M + 32) 4 (M + 13) nb) g2 ≤ nb * 105 := by
    rw [hcd]
    calc ∑ j ∈ range nb, (40 + srDivNatSteps ((g2 (4 + j)).toNat + (g2 (M + 13)).toNat - 1)
          (g2 (M + 13)).toNat) ≤ ∑ _j ∈ range nb, 105 := by
          refine sum_le_sum fun j hj => ?_
          have hj := mem_range.1 hj
          rw [g2lo _ (by omega), g213]
          have hle : g0 (4 + j) ≤ sr2lakrmTq nb W g0 11 := by
            unfold sr2lakrmTq
            rw [sum_congr rfl fun i hi => by rw [hw11 i (mem_range.1 hi)]]
            have := Finset.single_le_sum (f := fun i => g0 (4 + i) * ((1 : ℕ) : ℤ))
              (fun i hi => mul_nonneg (hns i (mem_range.1 hi)).1 (by norm_num)) (mem_range.2 hj)
            simpa using this
          have ha := (hns j hj).1
          have hq : ((g0 (4 + j)).toNat + (sr2lakrmTq nb W g0 11 + 1).toNat - 1) /
              (sr2lakrmTq nb W g0 11 + 1).toNat ≤ 1 := by
            have : ((g0 (4 + j)).toNat + (sr2lakrmTq nb W g0 11 + 1).toNat - 1) /
                (sr2lakrmTq nb W g0 11 + 1).toNat < 2 := by
              rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
            omega
          unfold srDivNatSteps
          omega
      _ = nb * 105 := by simp
  omega

/-! ## 2. The linear forms (copied from ModSr2LayNestedKindRamPt) -/

/-- `Σ |c_r|`. -/
def sr2lakruSa : List ℚ → ℚ
  | [] => 0
  | c :: t => |c| + sr2lakruSa t

theorem sr2lakruSa_nonneg : ∀ c : List ℚ, 0 ≤ sr2lakruSa c
  | [] => le_rfl
  | c :: t => by
    have := sr2lakruSa_nonneg t
    simp only [sr2lakruSa]; positivity

theorem sr2lakru_qsum_abs (lf : ℕ → ℤ × ℤ) :
    ∀ (c : List ℚ) (i : ℕ), (∀ r, |((lf r).1 : ℚ) / (lf r).2| ≤ 1) →
      |sr2lvkdrQSum lf i c| ≤ sr2lakruSa c
  | [], i, _ => by simp [sr2lvkdrQSum, sr2lakruSa]
  | c :: t, i, h => by
    simp only [sr2lvkdrQSum, sr2lakruSa]
    have ih := sr2lakru_qsum_abs lf t (i + 1) h
    have e : c * (lf i).1 / (lf i).2 = c * (((lf i).1 : ℚ) / (lf i).2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h i)

/-- The slope of the bound on a linear form. -/
noncomputable def sr2lakruA (s : Sr2lvkdrLS) : ℕ := ⌈sr2lakruSa s.c * (s.p + s.q)⌉₊ + 1

theorem sr2lakru_val_le (s : Sr2lvkdrLS) (hp : 0 ≤ s.p) (hq : 0 ≤ s.q) (lf : ℕ → ℤ × ℤ)
    (hde : ∀ r, 0 < (lf r).2) (h1 : ∀ r, |((lf r).1 : ℚ) / (lf r).2| ≤ 1) (n : ℕ) :
    s.val lf n ≤ sr2lakruA s * (n + 1) := by
  rw [s.val_eq hp hq lf (fun r _ => hde r) n]
  set Q := sr2lvkdrQSum lf 0 s.c
  have hQ : Q ≤ sr2lakruSa s.c := (le_abs_self _).trans (sr2lakru_qsum_abs lf s.c 0 h1)
  have hSa := sr2lakruSa_nonneg s.c
  have hn : (0 : ℚ) ≤ n := by positivity
  have hx : Q * (s.p * n + s.q) ≤ sr2lakruSa s.c * (s.p + s.q) * (n + 1) := by
    have h0 : 0 ≤ s.p * n + s.q := by positivity
    calc Q * (s.p * n + s.q) ≤ sr2lakruSa s.c * (s.p * n + s.q) :=
          mul_le_mul_of_nonneg_right hQ h0
      _ ≤ sr2lakruSa s.c * (s.p + s.q) * (n + 1) := by
          have : s.p * n + s.q ≤ (s.p + s.q) * (n + 1) := by nlinarith
          nlinarith
  have hA : sr2lakruSa s.c * (s.p + s.q) * (n + 1) + 1 ≤ ((sr2lakruA s * (n + 1) : ℕ) : ℚ) := by
    unfold sr2lakruA
    push_cast
    have hc := Nat.le_ceil (sr2lakruSa s.c * (s.p + s.q))
    nlinarith
  have hpos : (0 : ℚ) ≤ sr2lakruSa s.c * (s.p + s.q) * (n + 1) := by positivity
  split_ifs
  · refine Nat.ceil_le.2 ?_
    linarith
  · have : (⌊Q * (s.p * n + s.q)⌋₊ : ℚ) ≤ ((sr2lakruA s * (n + 1) : ℕ) : ℚ) := by
      rcases le_or_gt 0 (Q * (s.p * n + s.q)) with h | h
      · exact (Nat.floor_le h).trans (by linarith)
      · rw [Nat.floor_of_nonpos h.le]; positivity
    exact_mod_cast this

/-- The time constant of a list of linear forms. -/
noncomputable def sr2lakruAL (ss : List Sr2lvkdrLS) : ℕ :=
  (ss.map fun s => 40 * s.c.length + 30 * sr2lakruA s + 150).sum

theorem sr2lakru_linT_le (lf : ℕ → ℤ × ℤ) (hde : ∀ r, 0 < (lf r).2)
    (h1 : ∀ r, |((lf r).1 : ℚ) / (lf r).2| ≤ 1) (n : ℕ) :
    ∀ ss : List Sr2lvkdrLS, (∀ s ∈ ss, 0 ≤ s.p ∧ 0 ≤ s.q) →
      sr2lvkdrLinT lf n ss ≤ sr2lakruAL ss * (n + 1)
  | [], _ => by simp [sr2lvkdrLinT, sr2lakruAL]
  | s :: t, h => by
    have ih := sr2lakru_linT_le lf hde h1 n t (fun s hs => h s (by simp [hs]))
    have hs := sr2lakru_val_le s (h s (by simp)).1 (h s (by simp)).2 lf hde h1 n
    simp only [sr2lvkdrLinT, sr2lakruAL, List.map_cons, List.sum_cons] at ih ⊢
    have : (40 * s.c.length + 30 * sr2lakruA s + 150 +
        (t.map fun s => 40 * s.c.length + 30 * sr2lakruA s + 150).sum) * (n + 1) =
        (40 * s.c.length + 150) * (n + 1) + 30 * (sr2lakruA s * (n + 1)) +
          (t.map fun s => 40 * s.c.length + 30 * sr2lakruA s + 150).sum * (n + 1) := by ring
    rw [this]
    have : 40 * s.c.length + 150 ≤ (40 * s.c.length + 150) * (n + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- The canonical λ table has ratios in `[0, 1]` (under `S.dom`). -/
theorem sr2lakru_lf0 {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {N : ℕ}
    {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    (∀ r, 0 < (sr2lvkdqLf0 L N es r).2) ∧
      ∀ r, |((sr2lvkdqLf0 L N es r).1 : ℚ) / (sr2lvkdqLf0 L N es r).2| ≤ 1 := by
  refine ⟨fun r => ?_, fun r => ?_⟩
  · unfold sr2lvkdqLf0
    split_ifs
    · dsimp only; exact_mod_cast Rat.den_pos _
    · norm_num
  · unfold sr2lvkdqLf0
    split_ifs with h
    · simp only [Int.cast_natCast, Rat.num_div_den, sr2lvkdXs]
      obtain ⟨l0, l1⟩ := sr2lakrv_lam_le hL hdom ⟨r, h⟩
      rw [abs_of_nonneg l0]; exact l1
    · norm_num

/-! ## 3. The affine param procedure -/

/-- `SP ≤ V`. -/
theorem sr2lakru_sp_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) : sr2lakrvSP L n η N es ≤ sr2lakrvV L n η N := by
  have hq := sr2lakrb_tq hk hL n hη N es 3
  rw [sr2lakrb_T L n (sr2lakNs L n η N es) (·.sp) 3 (fun j => rfl)] at hq
  have := (sr2lakrs_tq_le L.nb (sr2lakrbW L n) (sr2lnkrqG0 L (sr2lakrbSs L n η) N es) (q := 3)
    (sr2lakrv_ns_cells hk hL n hη hdom) (fun j hj => sr2lakrv_wm L n (by norm_num) hj)).2
  rw [hq] at this
  unfold sr2lakrvSP
  exact_mod_cast this

/-- The time constant of the affine param procedure. -/
noncomputable def sr2lakruC (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (m CL : ℕ) : ℕ :=
  CL + 65 + sr2lakruAL (sr2lakrbSs L n η) + 3 * m + 10 * sr2lakrmNp L.nb + 600 * L.nb +
    90 * (L.nb * sr2lakrvBc L n η * sr2lakrvWm L n) + 15 * 2 ^ L.nb + 1000

set_option maxHeartbeats 2000000 in
/-- **The time of the affine param procedure** is polylogarithmic. -/
theorem sr2lakru_T_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) (m CL KL : ℕ) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lakrvT L n η m CL KL N es ≤ sr2lakruC L n η m CL * (Nat.log2 N + es.sum + 2) ^ (KL + 1) := by
  have hs := sr2lakrb_shape hk hL n hη
  obtain ⟨hde, h1⟩ := sr2lakru_lf0 hL hdom
  have hlin := sr2lakru_linT_le (sr2lvkdqLf0 L N es) hde h1 (Nat.log2 N) (sr2lakrbSs L n η)
    (fun s h => ⟨hs.p s h, hs.q s h⟩)
  have hg := sr2lakrb_g0 hk hL n hη N es
  have hmach := sr2lakru_T L.nb (sr2lakrbW L n) (sr2lakrbRadTab L n) (sr2lnkhCap η) _ hg.1
    (sr2lakrv_ns_cells hk hL n hη hdom) (fun q hq j hj => sr2lakrv_wm L n hq hj)
    (fun j _ => by simp [sr2lakrbW])
  have hl : (sr2lakrbRadTab L n).length = 2 ^ L.nb := by simp [sr2lakrbRadTab]
  rw [hl] at hmach
  have hsp := sr2lakru_sp_le hk hL n hη hdom
  have hV := sr2lakrv_V_eq L n η N
  unfold sr2lakrvV sr2lakrvB at hV
  unfold sr2lakrvV sr2lakrvB at hsp
  rw [hV] at hsp
  unfold sr2lakrvB at hmach
  rw [hV] at hmach
  unfold sr2lakrvT sr2lnkrqT sr2lakruC
  unfold sr2lakrbL
  generalize sr2lkriTL 0 (sr2lakrmL L.nb (sr2lakrbW L n) (sr2lakrbRadTab L n) (sr2lnkhCap η))
    (sr2lnkrqG0 L (sr2lakrbSs L n η) N es) = TM at hmach ⊢
  generalize sr2lvkdrLinT (sr2lvkdqLf0 L N es) (Nat.log2 N) (sr2lakrbSs L n η) = TLn at hlin ⊢
  generalize sr2lakrvSP L n η N es = SP at hsp ⊢
  generalize L.nb * sr2lakrvBc L n η * sr2lakrvWm L n = a at hsp hmach ⊢
  generalize sr2lakruAL (sr2lakrbSs L n η) = A1 at hlin ⊢
  have hlog : srLog2Steps N ≤ 65 * (Nat.log2 N + 1) := by unfold srLog2Steps; omega
  generalize srLog2Steps N = TL2 at hlog ⊢
  generalize hu : Nat.log2 N + es.sum + 2 = u
  have hnu : Nat.log2 N + 1 ≤ u := by omega
  generalize Nat.log2 N = l at hlin hsp hmach hlog hnu
  have hpow : u ≤ u ^ (KL + 1) := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ (KL + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow1 : u ^ KL ≤ u ^ (KL + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1u : 1 ≤ u ^ (KL + 1) := Nat.one_le_pow _ _ (by omega)
  have e1 : A1 * (l + 1) ≤ A1 * u ^ (KL + 1) := Nat.mul_le_mul_left _ (hnu.trans hpow)
  have e2 : a * (l + 1) ≤ a * u ^ (KL + 1) := Nat.mul_le_mul_left _ (hnu.trans hpow)
  have e4 : 65 * (l + 1) ≤ 65 * u ^ (KL + 1) := Nat.mul_le_mul_left _ (hnu.trans hpow)
  have e5 : CL * u ^ KL ≤ CL * u ^ (KL + 1) := Nat.mul_le_mul_left _ hpow1
  have e6 : ∀ c : ℕ, c ≤ c * u ^ (KL + 1) := fun c => Nat.le_mul_of_pos_right _ h1u
  have e7 := e6 (3 * m); have e8 := e6 (10 * sr2lakrmNp L.nb); have e9 := e6 (600 * L.nb)
  have e10 := e6 1000; have e11 := e6 (15 * 2 ^ L.nb)
  have hm : 60 * (a * (l + 1)) + 30 * SP ≤ 90 * (a * u ^ (KL + 1)) := by nlinarith
  nlinarith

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
# Shared-rows 2.8532298: projected visible kind RAM, the param need is polynomial
(`ModSr2LayVisKindProjRamPbNeed`)

Prefix `sr2lvkprn`. `sr2lvkprn_need_poly`: `PolyNeedN (sr2lvkprqNeed L W η KL needL
(sr2lvkproVeng L W η))` whenever the λ program's need is polynomial. The machine word is
`2^V · R₁(V) + 3 · 2^V + Q(V)` with `V = At (log₂ N + 1)` and `2^V ≤ 2^At (N+1)^At`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The factor of `2^V` in the machine bound. -/
def sr2lvkprnR (c : Sr2lvkprvC) (V : ℕ) : ℕ :=
  4 * (c.nb * V) + (c.nb * V) * ((c.nb * V) * (sr2lvkproCx c + 1))


theorem sr2lvkprn_R_le (c : Sr2lvkprvC) {V V' : ℕ} (h : V ≤ V') :
    sr2lvkprnR c V ≤ sr2lvkprnR c V' := by
  unfold sr2lvkprnR; gcongr

theorem sr2lvkprn_Q_le (c : Sr2lvkprvC) {V V' : ℕ} (h : V ≤ V') :
    sr2lvkproQ c V ≤ sr2lvkproQ c V' := by
  unfold sr2lvkproQ; gcongr

/-- The machine word bound is polynomial in `N`. -/
theorem sr2lvkprn_veng (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    ∃ A : ℕ, ∀ N, sr2lvkproVeng L W η N ≤ A * (N + 1) ^ (sr2lvkproAt L W η + 2) := by
  set At := sr2lvkproAt L W η
  set c := sr2lvkprwC L W η
  set Y := sr2lvkproCx c + 1
  set Z := (c.B + 1) ^ c.nb
  set a := c.nb * At
  set C1 := 4 * a + a * a * Y
  set C2 := 16 * a + 4 * a * Y + a * Z + 4 * (a * a * Y) + 8 * At +
    (Z + c.K + c.tab.sum + c.tab.length + (c.cap + 1) ^ 3 + 8 + sr2lvkproCx c)
  refine ⟨2 ^ At * C1 + 3 * 2 ^ At + C2, fun N => ?_⟩
  set X := N + 1
  have hX : 1 ≤ X := by omega
  have hXX : X ≤ X * X := Nat.le_mul_of_pos_left X hX
  have hXX1 : 1 ≤ X * X := le_trans hX hXX
  set V := sr2lvkproV L W η N
  have hV : V ≤ At * X := by
    show At * (Nat.log2 N + 1) ≤ At * X
    exact Nat.mul_le_mul_left _ (by have := Nat.log2_le_self N; omega)
  have h2V : 2 ^ V ≤ 2 ^ At * X ^ At := sr2lvkdn_two_pow_log At N
  have r1 : sr2lvkprnR c V ≤ C1 * (X * X) := by
    refine (sr2lvkprn_R_le c hV).trans ?_
    calc sr2lvkprnR c (At * X) = 4 * a * X + a * a * Y * (X * X) := by
          unfold sr2lvkprnR; ring
      _ ≤ 4 * a * (X * X) + a * a * Y * (X * X) := by gcongr
      _ = C1 * (X * X) := by ring
  have q1 : sr2lvkproQ c V ≤ C2 * (X * X) := by
    refine (sr2lvkprn_Q_le c hV).trans ?_
    set D := Z + c.K + c.tab.sum + c.tab.length + (c.cap + 1) ^ 3 + 8 + sr2lvkproCx c
    calc sr2lvkproQ c (At * X) = (16 * a + 4 * a * Y + a * Z + 8 * At) * X +
          4 * (a * a * Y) * (X * X) + D := by
          unfold sr2lvkproQ; ring
      _ ≤ (16 * a + 4 * a * Y + a * Z + 8 * At) * (X * X) + 4 * (a * a * Y) * (X * X) +
          D * (X * X) := by gcongr; exact Nat.le_mul_of_pos_right _ hXX1
      _ = C2 * (X * X) := by ring
  set P := X ^ (At + 2)
  have hP : X ^ At * (X * X) = P := by rw [← pow_two, ← pow_add]
  have hP1 : X ^ At ≤ P := Nat.pow_le_pow_right hX (by omega)
  have hP2 : X * X ≤ P := by rw [← pow_two]; exact Nat.pow_le_pow_right hX (by omega)
  show 2 ^ V * sr2lvkprnR c V + 3 * 2 ^ V + sr2lvkproQ c V ≤ _
  have t1 : 2 ^ V * sr2lvkprnR c V ≤ 2 ^ At * C1 * P := by
    calc 2 ^ V * sr2lvkprnR c V ≤ (2 ^ At * X ^ At) * (C1 * (X * X)) := Nat.mul_le_mul h2V r1
      _ = 2 ^ At * C1 * (X ^ At * (X * X)) := by ring
      _ = 2 ^ At * C1 * P := by rw [hP]
  have t2 : 3 * 2 ^ V ≤ 3 * 2 ^ At * P := by
    calc 3 * 2 ^ V ≤ 3 * (2 ^ At * X ^ At) := Nat.mul_le_mul_left _ h2V
      _ ≤ 3 * (2 ^ At * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP1)
      _ = 3 * 2 ^ At * P := by ring
  have t3 : C2 * (X * X) ≤ C2 * P := Nat.mul_le_mul_left _ hP2
  have eq : (2 ^ At * C1 + 3 * 2 ^ At + C2) * P = 2 ^ At * C1 * P + 3 * 2 ^ At * P + C2 * P := by
    ring
  rw [eq]
  omega

/-- The linear-form word bound `Wl(U) = Cw · U^{nb+1}`. -/
theorem sr2lvkprn_wl (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (U : ℕ) :
    sr2lvkprqWl L W η U = ((sr2lvkprqSs L W η).map fun s =>
      4 * (sr2lvkdrAbs s.as + 1) * (s.pa + s.qa + s.Dd + 1)).sum * U ^ (L.nb + 1) := by
  unfold sr2lvkprqWl
  rw [← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  obtain ⟨x, -, -, rfl⟩ := sr2lvkprq_ss_mem hs
  rw [Sr2lvkdrLS.W, (sr2lvkprq_sp_shape L W hη x).1]

/-- **The need of the projected param procedure is polynomial.** -/
theorem sr2lvkprn_need_poly (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η)
    (KL : ℕ) {needL : List ℕ → Need} (hpl : PolyNeedN needL) :
    PolyNeedN (sr2lvkprqNeed L W η KL needL (sr2lvkproVeng L W η)) := by
  obtain ⟨s, k, hsk⟩ := hpl
  obtain ⟨Av, hAv⟩ := sr2lvkprn_veng L W η
  set At := sr2lvkproAt L W η
  set Cw := ((sr2lvkprqSs L W η).map fun s =>
      4 * (sr2lvkdrAbs s.as + 1) * (s.pa + s.qa + s.Dd + 1)).sum
  set e := k + (KL + 1) * (L.nb + 1) + At + 2
  refine sr2lvkdn_polyNeedN (2 ^ s + Cw * 2 ^ ((KL + 1) * (L.nb + 1)) + Av + 4 +
    sr2lvkprpNp L.nb + 2 * L.nb + 1) e fun ps => ?_
  set N := ps.getD 0 0
  set X := N + 1
  have hX : 1 ≤ X := by omega
  set Pr := (ps.map (· + 1)).prod
  have hXP : X ≤ Pr := sr2lvkdn_getD_le_prod ps 0
  set Q := Pr ^ e
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hXe : ∀ a ≤ e, X ^ a ≤ Q := fun a ha =>
    (sr2lvkdn_pow_le hX ha).trans (Nat.pow_le_pow_left hXP e)
  have hXQ : X ≤ Q := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ Q := hXe 1 (by omega)
  obtain ⟨w1, c1, d1⟩ := hsk [N]
  have hpb : polyBound s k [N] = 2 ^ s * X ^ k := by simp [polyBound, X]
  rw [hpb] at w1 c1 d1
  have hL1 : 2 ^ s * X ^ k ≤ 2 ^ s * Q := Nat.mul_le_mul_left _ (hXe k (by omega))
  have hU : sr2lvkdqU KL N ≤ 2 ^ (KL + 1) * X ^ (KL + 1) := by
    unfold sr2lvkdqU
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have hWl : sr2lvkprqWl L W η (sr2lvkdqU KL N) ≤ Cw * 2 ^ ((KL + 1) * (L.nb + 1)) * Q := by
    rw [sr2lvkprn_wl L W hη]
    calc Cw * sr2lvkdqU KL N ^ (L.nb + 1) ≤ Cw * (2 ^ (KL + 1) * X ^ (KL + 1)) ^ (L.nb + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU _)
      _ = Cw * 2 ^ ((KL + 1) * (L.nb + 1)) * X ^ ((KL + 1) * (L.nb + 1)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      _ ≤ Cw * 2 ^ ((KL + 1) * (L.nb + 1)) * Q :=
          Nat.mul_le_mul_left _ (hXe _ (by omega))
  have hVe : sr2lvkproVeng L W η N ≤ Av * Q :=
    (hAv N).trans (Nat.mul_le_mul_left _ (hXe _ (by omega)))
  have e1 : (sr2lvkprqNeed L W η KL needL (sr2lvkproVeng L W η) ps).word =
      (needL [N]).word + sr2lvkprqWl L W η (sr2lvkdqU KL N) + sr2lvkproVeng L W η N + 2 * N + 2 :=
    rfl
  have e2 : (sr2lvkprqNeed L W η KL needL (sr2lvkproVeng L W η) ps).cells =
      sr2lvkprpNp L.nb + 2 * L.nb + (needL [N]).cells := rfl
  have e3 : (sr2lvkprqNeed L W η KL needL (sr2lvkproVeng L W η) ps).depth =
      (needL [N]).depth + 1 := rfl
  have eq : (2 ^ s + Cw * 2 ^ ((KL + 1) * (L.nb + 1)) + Av + 4 + sr2lvkprpNp L.nb + 2 * L.nb + 1) *
      Q = 2 ^ s * Q + Cw * 2 ^ ((KL + 1) * (L.nb + 1)) * Q + Av * Q + 4 * Q +
      (sr2lvkprpNp L.nb + 2 * L.nb + 1) * Q := by ring
  have hcQ : sr2lvkprpNp L.nb + 2 * L.nb + 1 ≤ (sr2lvkprpNp L.nb + 2 * L.nb + 1) * Q :=
    Nat.le_mul_of_pos_right _ hQ1
  rw [e1, e2, e3, eq]
  refine ⟨by omega, by omega, by omega⟩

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
# Shared-rows 2.8532298: projected visible kind RAM, the program and the `par`, `dims` fields
(`ModSr2LayVisKindProjRamProg`)

Prefix `sr2lvkprm`. The program of the projected kind's parts (`Sr2lkrwParts`) is

    Pl ++ [srLog2Body, srDivNatBody, paPow2Body, sr2lvkprqBody …, sr2lkrdBody m] ++ Cs

with `Pl` the λ program of `hlam : Sr2LamImpl S L m` (procedure `il`, unpacked by
`sr2lvkdk_lam` into `Sr2lvkdkLam`), at `nl = Pl.length`: `log2 = nl`, `div = nl + 1`,
`pow2 = nl + 2`, **`iPar = nl + 3`**, **`iDm = nl + 4`**, consumers `Cs` from `nl + 5`
(the same layout as the dense kind, ModSr2LayVisKindDenseRamProg).

* `sr2lvkprm_par`: the `par` field (param block `sr2lvkpRamPar`, need
  `sr2lvkprqNeed … sr2lvkproVeng`, polynomial by `sr2lvkprn_need_poly`; time `sr2lvkprqT`).
* `sr2lvkprm_dims`: the `dims` field (time `40`), for any output bound with `4 ≤ bnd`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The fixed procedures after the λ program. -/
noncomputable def sr2lvkprmTail (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (m il nl : ℕ) : Program :=
  [srLog2Body, srDivNatBody, paPow2Body, sr2lvkprqBody L W η m il nl (nl + 1) (nl + 2),
    sr2lkrdBody m]

/-- The program of the parts. -/
noncomputable def sr2lvkprmP (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (m : ℕ)
    (Pl : Program) (il : ℕ) (Cs : Program) : Program :=
  Pl ++ sr2lvkprmTail L W η m il Pl.length ++ Cs

theorem sr2lvkprm_get (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (m : ℕ)
    (Pl : Program) (il : ℕ) (Cs R : Program) (i : ℕ) (hi : i < 5) :
    (sr2lvkprmP L W η m Pl il Cs ++ R)[Pl.length + i]? =
      (sr2lvkprmTail L W η m il Pl.length)[i]? := by
  unfold sr2lvkprmP
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
    show Pl.length + i - Pl.length = i by omega,
    List.getElem?_append_left (by simp [sr2lvkprmTail]; omega)]

theorem sr2lvkprm_get_cs (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (m : ℕ)
    (Pl : Program) (il : ℕ) (Cs R : Program) (i : ℕ) (hi : i < Cs.length) :
    (sr2lvkprmP L W η m Pl il Cs ++ R)[Pl.length + 5 + i]? = Cs[i]? := by
  unfold sr2lvkprmP
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
    show Pl.length + 5 + i - Pl.length = 5 + i by omega,
    List.getElem?_append_right (by simp [sr2lvkprmTail]),
    List.getElem?_append_left (by simp [sr2lvkprmTail]; omega)]
  simp [sr2lvkprmTail]

/-- **The `par` field.** -/
theorem sr2lvkprm_par {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {m : ℕ} (har : Sr2Arity S m)
    {Pl : Program} {il CL KL : ℕ} {needL : List ℕ → Need}
    (hlam : Sr2lvkdkLam S L m Pl il CL KL needL) (Cs R : Program) (lim : Limits) (dp N : ℕ)
    (es : List ℕ) (μ : ℕ → ℤ) (PB : ℕ) (hdom : S.dom (es.map (srExchRate N)))
    (hneed : (sr2lvkprqNeed L W η KL needL (sr2lvkproVeng L W η) [N]).Ok lim PB dp) :
    Meets lim (sr2lvkprmP L W η m Pl il Cs ++ R) (Pl.length + 3) dp
      ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2lvkprqT L W η m CL KL N es)
      (fun _ μ' => Seg μ' PB (sr2lvkpRamPar S L W η N es) ∧ ∀ a < PB, μ' a = μ a) := by
  have g := sr2lvkprm_get L W η m Pl il Cs R
  refine sr2lvkpro_par_meets S L hL W hη har (iLam := il) (iLog := Pl.length)
    (iDiv := Pl.length + 1) (iPow := Pl.length + 2) (CL := CL) (KL := KL) (needL := needL)
    (by rw [g 3 (by norm_num)]; rfl) (by rw [← Nat.add_zero Pl.length, g 0 (by norm_num)]; rfl)
    (by rw [g 1 (by norm_num)]; rfl) (by rw [g 2 (by norm_num)]; rfl) ?_ lim dp N es μ PB hdom
    hneed
  intro lim dp N es OUT μ hm hdom hok
  have := hlam (sr2lvkprmTail L W η m il Pl.length ++ Cs ++ R) lim dp N es OUT μ hm hdom hok
  have e : sr2lvkprmP L W η m Pl il Cs ++ R =
      Pl ++ (sr2lvkprmTail L W η m il Pl.length ++ Cs ++ R) := by
    simp [sr2lvkprmP]
  rw [e]
  exact this

/-- **The `dims` field** (the consumer `sr2lkrdBody m` at `Pl.length + 4`). -/
theorem sr2lvkprm_dims {S : Sr2NodeSpec} {L : Sr2LaySpec} (W : Fin L.nb → Sr2VisWord) {η : ℚ}
    {m : ℕ} (har : Sr2Arity S m)
    (Pl : Program) (il : ℕ) (Cs R : Program) (bnd : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (hbnd : ∀ N numR numI numJ w, 4 ≤ bnd N numR numI numJ w) (needC : List ℕ → Need)
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS OUT : ℕ)
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT)
    (hseg : Seg μ (OUT + bnd N numR numI numJ w) (sr2lvkpRamPar S L W η N es))
    (hneed : (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (OUT + bnd N numR numI numJ w + sr2lvkprpNp L.nb) dp) :
    Meets lim (sr2lvkprmP L W η m Pl il Cs ++ R) (Pl.length + 4) dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++
        [((OUT + bnd N numR numI numJ w : ℕ) : ℤ)]) μ 40
      (fun _ μ' => μ' OUT = ((sr2lvkpFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd : ℤ) ∧
        μ' (OUT + 1) = ((sr2lvkpFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).rad : ℤ) ∧
        μ' (OUT + 2) = ((sr2lvkpFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).si : ℤ) ∧
        μ' (OUT + 3) = ((sr2lvkpFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nPv : ℤ) ∧
        ∀ a < OUT, μ' a = μ a) := by
  have hm : es.length = m := by simpa using har _ hpre.dom
  obtain ⟨f0, f1, f2⟩ := sr2lvkpRamPar_dims S L W η N es inst π (Sr2lcRd.ofCsr csr)
  have hnp : 3 ≤ (sr2lvkpRamPar S L W η N es).length := by
    rw [sr2lvkpRamPar_length]; unfold sr2lvkprpNp; omega
  have hb := hbnd N numR numI numJ w
  refine (sr2lkrd_meets (by rw [sr2lvkprm_get L W η m Pl il Cs R 4 (by norm_num)]; rfl) csr es
    hm hseg hnp (by omega) (by have := hneed.cells; unfold sr2lvkprpNp at this; omega)
    hneed.space).mono le_rfl fun r μ' h => ?_
  have e : ∀ x (hx : x < sr2lvkprpNp L.nb),
      (sr2lvkpRamPar S L W η N es)[x]'(by rw [sr2lvkpRamPar_length]; exact hx) =
        sr2lvkprpF S L W η N es x := by
    intro x hx
    simp [sr2lvkpRamPar]
  have n3 : 3 ≤ sr2lvkprpNp L.nb := by unfold sr2lvkprpNp; omega
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_, h4⟩
  · rw [h0, e 0 (by omega), f0]
  · rw [h1, e 1 (by omega), f1]
  · rw [h2, e 2 (by omega), f2]
  · rw [h3]; rfl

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
# Visible kind pe: the CSR facts of the weight builder (`ModSr2LayVisKindProjRamPeCs`)

Prefix `sr2vpe`. Shared by the projected and the dense pe. **`sr2vpe_wt_csr`**: from
`Sr2lcPre … BASE` and a memory `ν` that agrees with `μ` below `BASE` (the arguments block of
`sr2lnkrex_meets` starts at `BASE`), the hypotheses of `sr2lvkdpx_wt_G` / `sr2lvkdpe_wt_G` hold
with `PO = POOL`, `LO = L_OFF`, `pj = sr2lvkdpxPj π`, `lo = csr.lOff`, `P = nP`,
`T = numR · numJ · 2^w`, and the block sizes are the list cardinalities (`hcard`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Cs

variable {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

theorem sr2vpe_lOff_le (csr : SrListCsr inst μ) :
    ∀ i ≤ numR * numJ, csr.lOff i ≤ i * 2 ^ w := by
  intro i
  induction i with
  | zero => intro _; simp [csr.hlOff_zero]
  | succ i ih =>
    intro hi
    have hJ : 0 < numJ := by
      rcases Nat.eq_zero_or_pos numJ with h | h
      · rw [h, Nat.mul_zero] at hi; omega
      · exact h
    have hv : i / numJ < numR := by
      rw [Nat.div_lt_iff_lt_mul hJ]; omega
    have hj : i % numJ < numJ := Nat.mod_lt _ hJ
    have e : i / numJ * numJ + i % numJ = i := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod i numJ
    have hl := csr.hl_len ⟨i / numJ, hv⟩ ⟨i % numJ, hj⟩
    simp only [e] at hl
    have hm := csr.hlOff_mono i (by omega)
    have := ih (by omega)
    rw [Nat.succ_mul]
    omega

variable {S : Sr2NodeSpec} {η : ℚ} {N : ℕ} {es : List ℕ} {lim : Limits}
  {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}

/-- **The CSR facts of the weight builder.** -/
theorem sr2vpe_wt_csr (csr : SrListCsr inst μ) (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
    {ν : ℕ → ℤ} (hν : ∀ a < BASE, ν a = μ a) {Sm Z D : ℕ} (hSm : BASE ≤ Sm) (hZ : BASE ≤ Z) :
    Sr2lvkdpxWtMem Sm Z D ν numR numJ POOL csr.L_OFF (sr2lvkdpxPj π) csr.lOff ∧
    (∀ j < numJ, sr2lvkdpxPj π j ≤ nP) ∧
    (∀ i ≤ numR * numJ, csr.lOff i ≤ numR * numJ * 2 ^ w) ∧
    (∀ j < numJ, ∑ v ∈ range numR, sr2lvkdpxLc csr.lOff numJ v j ≤ numR * numJ * 2 ^ w) ∧
    (∀ M l, sr2lvkdpxMassV numR numJ M l (sr2lvkdpxPj π) csr.lOff ≤ numR * numJ * 2 ^ w) ∧
    (∀ (v : Fin numR) (j : Fin numJ), (inst.L v j).card =
      csr.lOff (v.val * numJ + j.val + 1) - csr.lOff (v.val * numJ + j.val)) := by
  have hout : ∀ a < BASE, sr2lvkdpxOut Sm Z D a := fun a ha => ⟨by omega, Or.inl (by omega)⟩
  have hPO := hpre.pool_below
  obtain ⟨hpa, -, -, -, -, -⟩ := hpre.pool
  have hLc : ∀ v < numR, ∀ j < numJ, sr2lvkdpxLc csr.lOff numJ v j ≤ 2 ^ w := fun v hv j hj =>
    csr.hl_len ⟨v, hv⟩ ⟨j, hj⟩
  have hsum : ∀ j < numJ, ∑ v ∈ range numR, sr2lvkdpxLc csr.lOff numJ v j ≤
      numR * numJ * 2 ^ w := fun j hj => by
    calc _ ≤ ∑ _v ∈ range numR, 2 ^ w := sum_le_sum fun v hv => hLc v (mem_range.1 hv) j hj
      _ = numR * 2 ^ w := by simp
      _ ≤ numR * numJ * 2 ^ w := by
        apply Nat.mul_le_mul_right; exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨⟨fun j hj => ⟨?_, hout _ (by omega)⟩, fun i hi => ⟨?_, hout _ ?_⟩⟩, fun j hj => ?_,
    fun i hi => ?_, hsum, fun M l => ?_, fun v j => ?_⟩
  · rw [hν (POOL + j) (by omega), hpa ⟨j, hj⟩]; simp [sr2lvkdpxPj, hj]
  · rw [hν (csr.L_OFF + i) (hpre.room.below _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))]
    exact csr.hlOff_mem i hi
  · exact hpre.room.below _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  · simp only [sr2lvkdpxPj, hj, dite_true]; exact (π ⟨j, hj⟩).isLt.le
  · exact le_trans (sr2vpe_lOff_le csr i hi) (Nat.mul_le_mul_right _ hi)
  · unfold sr2lvkdpxMassV
    rcases Nat.eq_zero_or_pos numJ with h0 | h0
    · simp [h0]
    calc _ ≤ ∑ _j ∈ range numJ, numR * 2 ^ w := sum_le_sum fun j hj => by
          split_ifs
          · calc _ ≤ ∑ _v ∈ range numR, 2 ^ w :=
                  sum_le_sum fun v hv => hLc v (mem_range.1 hv) j (mem_range.1 hj)
              _ = numR * 2 ^ w := by simp
          · exact Nat.zero_le _
      _ = numR * numJ * 2 ^ w := by simp; ring
  · exact sr2lcp_card_L csr (fun p hp => by
      have := hpre.room.lrange p hp; push_cast; exact this) v j

end Cs

end APSPResearch.Modular.SharedRows

end
end

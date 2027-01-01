module

public import Submission.M109
public import Submission.M110
public import Submission.M111
public import Submission.M114
public import Submission.M115
public meta import Submission.M3
public import Submission.M32
public import Submission.M39
public import Submission.M53
public import Submission.M54
public import Submission.M57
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
# Shared-Rows Cyclic-Monomial `ThreeKeyProducer` & Light-RAM `incProdTask` Wrapper (`ModSrCyclicThreeKey`)

1. **`SrCyclicPackArena`, `srPackCyclicMenuBody`, `srPackCyclicMenu_ends`**:
   Packs `Φ_OUT`, `X_OUT` (from `L_OFF`/`L_VAL` + `POINT_PHASE` in `O(|X| + |L|)` steps), and
   `Y_OUT` (from `T_TAB` + `DECODE` in `O(|Y| + numI * nMid)` steps — **ZERO `RW_IN`**!),
   discharging `IncProdInst.Pre` for `srCyclicMenuIncInst` at `L = 2 * 2^w`.
2. **`srCyclicMenuCallBody`, `srCyclicMenuCall_ends`, `srCyclicMenuCall_ends_own_add_foreign`**:
   Composes `srPackCyclicMenuBody` → `iIP` (`SolvesN incProdTask P_IP iIP T_IP need_IP` at `L = 2 * 2^w`)
   → `srExtractCyclicZBody`, writing the exact two-lift cyclic sum into `RAW_OUT[2 * q .. 2 * q + 1]`
   in `O(|X| + |Y| + |Φ| + |L| + numI * nMid + |Q| + nRow + nMid + T_IP (incProdTask.pars x))` steps,
   reproducing:
   `((bucketCount (srInstSolSet ...) p (qRead q) (qPool q) : ℤ), (bucketSum (srInstSolSet ...) p (qRead q) (qPool q) : ℤ)) + ∑ τ, srCyclicForeignTupleSum ... τ (qRead q) (qPool q)`.
3.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Combined Cyclic Menu-Shape `IncProdInst` Packer (`srPackCyclicMenuBody`) -/

/-- Contiguous non-overlapping memory arena for packing `srCyclicMenuIncInst`, running `iIP`,
and extracting `RAW_OUT`. **ZERO `RW_IN`!** All input buffers lie below `ROW_QUOT`; all
scratch/output buffers lie sequentially in `[ROW_QUOT, limSp)`. -/
structure SrCyclicPackArena (nB numI nJ w nP nBin nRow nMid nR nQueries nDonors totalL : ℕ)
    (d : ShareDims) (t limSp : ℕ) where
  POOL : ℕ
  POINT_BIN : ℕ
  POINT_ROW : ℕ
  POINT_PHASE : ℕ
  L_VAL : ℕ
  L_OFF : ℕ
  LEFT_MID : ℕ
  DONORS : ℕ
  DECODE : ℕ
  T_TAB : ℕ
  Q_READ : ℕ
  Q_POOL : ℕ
  READ_BLK : ℕ
  READ_I : ℕ
  READ_D : ℕ
  PHI_IN : ℕ
  ROW_QUOT : ℕ
  ROW_REM : ℕ
  MID_QUOT : ℕ
  MID_REM : ℕ
  PHI_OUT : ℕ
  X_OUT : ℕ
  Y_OUT : ℕ
  Z_OUT : ℕ
  ipFr : ℕ
  RAW_OUT : ℕ
  hin_P : POOL + nJ ≤ ROW_QUOT
  hin_PB : POINT_BIN + nB * nP ≤ ROW_QUOT
  hin_PR : POINT_ROW + nB * nP ≤ ROW_QUOT
  hin_PP : POINT_PHASE + nB * nP ≤ ROW_QUOT
  hin_LV : L_VAL + totalL ≤ ROW_QUOT
  hin_LO : L_OFF + nB * nJ + 1 ≤ ROW_QUOT
  hin_LM : LEFT_MID + nB * nJ ≤ ROW_QUOT
  hin_DON : DONORS + 2 * nDonors ≤ ROW_QUOT
  hin_DEC : DECODE + nMid ≤ ROW_QUOT
  hin_T : T_TAB + numI * nJ ≤ ROW_QUOT
  hin_QR : Q_READ + nQueries ≤ ROW_QUOT
  hin_QP : Q_POOL + nQueries ≤ ROW_QUOT
  hin_RB : READ_BLK + nR ≤ ROW_QUOT
  hin_RI : READ_I + nR ≤ ROW_QUOT
  hin_RD : READ_D + nR ≤ ROW_QUOT
  hin_PHI : PHI_IN + d.ACU * d.ABU * d.CU ≤ ROW_QUOT
  ho1 : ROW_QUOT + nRow ≤ ROW_REM
  ho2 : ROW_REM + nRow ≤ MID_QUOT
  ho3 : MID_QUOT + nMid ≤ MID_REM
  ho4 : MID_REM + nMid ≤ PHI_OUT
  ho5 : PHI_OUT + d.ACU * d.ABU * d.CU ≤ X_OUT
  ho6 : X_OUT + d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t * (2 * 2 ^ w) ≤ Y_OUT
  ho7 : Y_OUT + d.BC ^ t * d.AB ^ t * d.ABU ^ t * (2 * 2 ^ w) ≤ Z_OUT
  ho8 : Z_OUT + d.BC ^ t * d.AC ^ t * d.ACU ^ t * d.CU ^ t * (4 * 2 ^ w - 1) ≤ ipFr
  ho9 : ipFr ≤ RAW_OUT
  ho10 : RAW_OUT + 2 * nQueries ≤ limSp

/-- **Combined Cyclic Menu-Shape `IncProdInst` Packer (`srPackCyclicMenuBody`)**:
builds `ROW_QUOT`/`ROW_REM`, `MID_QUOT`/`MID_REM`, copies `Φ_block` (`PHI_IN → PHI_OUT`),
packs `X_OUT` from `L_OFF`/`L_VAL` + `POINT_PHASE` (`O(|X| + |L|)`), and packs `Y_OUT` from
`T_TAB` + `DECODE` (`O(|Y| + numI * nMid)` — **ZERO `RW_IN`**!).
Args (`0..31`): `0: nRow`, `1: nMid`, `2: numI`, `3: nP`, `4: nJ`, `5: Q`, `6: nDonors`,
`7: nBC`, `8: nAB`, `9: nAC`, `10: nACU`, `11: nABU`, `12: nCU`, `13: lenΦ`,
`14: POOL`, `15: POINT_BIN`, `16: POINT_ROW`, `17: POINT_PHASE`,
`18: L_VAL`, `19: L_OFF`, `20: LEFT_MID`, `21: DONORS`, `22: DECODE`, `23: T_TAB`, `24: PHI_IN`,
`25: ROW_QUOT`, `26: ROW_REM`, `27: MID_QUOT`, `28: MID_REM`, `29: PHI_OUT`, `30: X_OUT`, `31: Y_OUT`. -/
def srPackCyclicMenuBody (iDivMod iCopy iPackX iPackY : ℕ) : Stmt :=
  .call iDivMod [v 0, v 12, v 25, v 26] 32 ;;
  .call iDivMod [v 1, v 11, v 27, v 28] 32 ;;
  .call iCopy [v 13, v 24, v 29] 32 ;;
  .call iPackX [v 8, v 9, v 10, v 11, v 5, v 3, v 4, v 6, v 14, v 15, v 16, v 17, v 18, v 19, v 20, v 21, v 25, v 27, v 28, v 30] 32 ;;
  .call iPackY [v 2, v 7, v 8, v 11, v 5, v 1, v 4, v 22, v 23, v 31] 0

def srPackCyclicMenuSteps (d : ShareDims) (t w nRow nMid numI nDonors totalL : ℕ) : ℕ :=
  srDivModTabSteps nRow + srDivModTabSteps nMid + srCopyArrSteps (d.ACU * d.ABU * d.CU) +
  srPackCyclicXSteps (d.AB ^ t) (d.AC ^ t) (d.ACU ^ t) (d.ABU ^ t) (2 ^ w) nDonors totalL +
  srPackCyclicYSteps (d.BC ^ t) (d.AB ^ t) (d.ABU ^ t) (2 ^ w) numI nMid + 160

private lemma srCyclicY_coord_eq (nAB nABU r : ℕ) :
    r / nABU / nAB = r / (nAB * nABU) ∧
    (r / nABU % nAB) * nABU + r % nABU = r % (nAB * nABU) := by
  constructor
  · rw [Nat.div_div_eq_div_mul, mul_comm]
  · have h1 := Nat.div_add_mod r nABU
    have h2 := Nat.div_add_mod (r / nABU) nAB
    have h3 := Nat.div_add_mod r (nAB * nABU)
    have hdiv : r / (nAB * nABU) = r / nABU / nAB := by rw [Nat.div_div_eq_div_mul, mul_comm]
    rw [hdiv] at h3
    have h4 : nAB * nABU * (r / nABU / nAB) + ((r / nABU % nAB) * nABU + r % nABU) = r := by
      have : nAB * nABU * (r / nABU / nAB) + (r / nABU % nAB) * nABU =
          nABU * (nAB * (r / nABU / nAB) + r / nABU % nAB) := by ring
      rw [← add_assoc, this, h2, h1]
    omega

set_option maxHeartbeats 1200000 in
/-- **Exact Masked Light-RAM Specification of `srPackCyclicMenuBody`**:
packs `Φ_OUT`, `X_OUT`, `Y_OUT` in `O(|X| + |Y| + |Φ| + |L| + numI * nMid + nRow + nMid)` steps
(**ZERO `RW_IN`**, **ZERO `allSols`**) and discharges `IncProdInst.Pre` for `srCyclicMenuIncInstMasked`,
skipping `(i, j)` with `eyMask i j = false` (encoded as `ar.T_TAB[i * nJ + j] = -1`). -/
theorem srPackCyclicMenu_ends_masked {lim : Limits} {Prog : Program}
    {dp iDivMod iCopy iPackX iPackY nB numI nJ w nP nBin nRow nMid nR nQueries Bd : ℕ}
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
    {inst : SrListInst nB numI nJ w} {μ : ℕ → ℤ}
    (eyMask : Fin numI → Fin nJ → Bool)
    (csr : SrListCsr inst μ)
    (hL_val : ∀ p < csr.lOff (nB * nJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (decodeMid : Fin nMid → Option (Fin nJ))
    (donors : List (Fin nB × Fin nJ)) (hnd : donors.Nodup)
    (hen : ∀ bj : Fin nB × Fin nJ, bj ∈ donors ↔ (inst.L bj.1 bj.2).Nonempty)
    (ar : SrCyclicPackArena nB numI nJ w nP nBin nRow nMid nR nQueries donors.length (csr.lOff (nB * nJ))
      (incMixDims s.1 s.2) t lim.space)
    (hLV_eq : csr.L_VAL = ar.L_VAL) (hLO_eq : csr.L_OFF = ar.L_OFF)
    (hT : ∀ (i : Fin numI) (j : Fin nJ),
      μ (ar.T_TAB + i.val * nJ + j.val) = if eyMask i j then ((inst.T i j).val : ℤ) else -1)
    (hDivMod : Prog[iDivMod]? = some srDivModTabBody)
    (hCopy : Prog[iCopy]? = some srCopyArrBody)
    (hPackX : Prog[iPackX]? = some srPackCyclicXBody)
    (hPackY : Prog[iPackY]? = some srPackCyclicYBody)
    (hdp : dp < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word)
    (hQ2_w : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hBd_ge1 : 1 ≤ Bd) (hBd_w : (Bd : ℤ) ≤ lim.word)
    (hd_pos : 0 < (incMixDims s.1 s.2).BC ^ t ∧ 0 < (incMixDims s.1 s.2).AB ^ t ∧
      0 < (incMixDims s.1 s.2).AC ^ t ∧ 0 < (incMixDims s.1 s.2).ACU ^ t ∧
      0 < (incMixDims s.1 s.2).ABU ^ t ∧ 0 < (incMixDims s.1 s.2).CU ^ t)
    (hnI : numI ≤ (incMixDims s.1 s.2).BC ^ t)
    (hnBin : nBin ≤ (incMixDims s.1 s.2).ACU ^ t)
    (hnMid : nMid ≤ (incMixDims s.1 s.2).AB ^ t * (incMixDims s.1 s.2).ABU ^ t)
    (hnRow : nRow ≤ (incMixDims s.1 s.2).AC ^ t * (incMixDims s.1 s.2).CU ^ t)
    (hsplit : IncPhiSplit (incMixUs s.1 s.2) (incMixDims s.1 s.2) Φ_block)
    (hlenΦ : Φ_block.length = (incMixDims s.1 s.2).ACU * (incMixDims s.1 s.2).ABU * (incMixDims s.1 s.2).CU)
    (hbinΦ : ∀ v ∈ Φ_block, v = 0 ∨ v = 1)
    (hPOOL : ∀ j : Fin nJ, μ (ar.POOL + j.val) = ((pool j).val : ℤ))
    (hPB : ∀ (b : Fin nB) (a : Fin nP), μ (ar.POINT_BIN + b.val * nP + a.val) = ((pointBin (b, a)).val : ℤ))
    (hPR : ∀ (b : Fin nB) (a : Fin nP), μ (ar.POINT_ROW + b.val * nP + a.val) = ((pointFullRow (b, a)).val : ℤ))
    (hPP : ∀ (b : Fin nB) (a : Fin nP), μ (ar.POINT_PHASE + b.val * nP + a.val) = ((pointPhase (b, a)).val : ℤ))
    (hLM : ∀ (b : Fin nB) (j : Fin nJ), μ (ar.LEFT_MID + b.val * nJ + j.val) = ((leftMiddle b j).val : ℤ))
    (hDON : ∀ k (hk : k < donors.length),
      μ (ar.DONORS + 2 * k) = ((donors[k]'hk).1.val : ℤ) ∧ μ (ar.DONORS + 2 * k + 1) = ((donors[k]'hk).2.val : ℤ))
    (hDEC : ∀ mid : Fin nMid, μ (ar.DECODE + mid.val) = match decodeMid mid with | some j => (j.val : ℤ) | none => -1)
    (hPHI : Seg μ ar.PHI_IN Φ_block)
    (hCU_w : ((incMixDims s.1 s.2).CU ^ t : ℤ) ≤ lim.word)
    (hABU_w : ((incMixDims s.1 s.2).ABU ^ t : ℤ) ≤ lim.word)
    (hbdX : ∀ ac (bin : Fin nBin) (mid : Fin nMid) (e₁ : ℕ),
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
        ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).1 ≤ Bd ∧
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
        ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).2 ≤ Bd) :
    let d := incMixDims s.1 s.2
    let Q : ℕ := 2 ^ w
    let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase leftMiddle
      decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
    Ends lim Prog dp (srPackCyclicMenuBody iDivMod iCopy iPackX iPackY)
      ⟨frame [(nRow : ℤ), nMid, numI, nP, nJ, Q, donors.length,
              d.BC ^ t, d.AB ^ t, d.AC ^ t, d.ACU ^ t, d.ABU ^ t, d.CU ^ t,
              d.ACU * d.ABU * d.CU,
              ar.POOL, ar.POINT_BIN, ar.POINT_ROW, ar.POINT_PHASE,
              ar.L_VAL, ar.L_OFF, ar.LEFT_MID, ar.DONORS, ar.DECODE, ar.T_TAB, ar.PHI_IN,
              ar.ROW_QUOT, ar.ROW_REM, ar.MID_QUOT, ar.MID_REM, ar.PHI_OUT, ar.X_OUT, ar.Y_OUT], μ⟩
      (srPackCyclicMenuSteps d t w nRow nMid numI donors.length (csr.lOff (nB * nJ))) fun σ =>
        σ.loc 0 = ((d.BC ^ t * d.AB ^ t * d.ABU ^ t * (2 * Q) : ℕ) : ℤ) ∧
        x.Pre σ.mem ar.ipFr ∧
        (∀ row < nRow, σ.mem (ar.ROW_QUOT + row) = ((row / x.nCU : ℕ) : ℤ) ∧
          σ.mem (ar.ROW_REM + row) = ((row % x.nCU : ℕ) : ℤ)) ∧
        (∀ a, a < ar.ROW_QUOT ∨ ar.Z_OUT ≤ a → σ.mem a = μ a) := by
  dsimp only; unfold srPackCyclicMenuBody srPackCyclicMenuSteps
  let d := incMixDims s.1 s.2
  let Q := 2 ^ w; have hQ_pos : 0 < Q := Nat.two_pow_pos w
  let nBC := d.BC ^ t; let nAB := d.AB ^ t; let nAC := d.AC ^ t
  let nACU := d.ACU ^ t; let nABU := d.ABU ^ t; let nCU := d.CU ^ t
  let lenΦ := d.ACU * d.ABU * d.CU
  let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase leftMiddle
    decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
  have o1 := ar.ho1; have o2 := ar.ho2; have o3 := ar.ho3; have o4 := ar.ho4
  have o5 : ar.PHI_OUT + lenΦ ≤ ar.X_OUT := ar.ho5
  have o6 : ar.X_OUT + nAB * nAC * nACU * nABU * (2 * Q) ≤ ar.Y_OUT := ar.ho6
  have o7 : ar.Y_OUT + nBC * nAB * nABU * (2 * Q) ≤ ar.Z_OUT := ar.ho7
  have o8 : ar.Z_OUT + nBC * nAC * nACU * nCU * (4 * Q - 1) ≤ ar.ipFr := ar.ho8
  have o9 := ar.ho9; have o10 := ar.ho10
  have iP := ar.hin_P; have iPB := ar.hin_PB; have iPR := ar.hin_PR; have iPP := ar.hin_PP
  have iLV := ar.hin_LV; have iLO := ar.hin_LO; have iLM := ar.hin_LM; have iDON := ar.hin_DON
  have iDEC := ar.hin_DEC; have iT := ar.hin_T; have iPHI : ar.PHI_IN + lenΦ ≤ ar.ROW_QUOT := ar.hin_PHI
  -- 1. ROW_QUOT, ROW_REM
  have m1 : Meets lim Prog iDivMod (dp + 1) [(nRow : ℤ), nCU, ar.ROW_QUOT, ar.ROW_REM] μ
      (srDivModTabSteps nRow) fun res μ1 =>
        res = (nRow : ℤ) ∧
        (∀ i < nRow, μ1 (ar.ROW_QUOT + i) = ((i / nCU : ℕ) : ℤ) ∧ μ1 (ar.ROW_REM + i) = ((i % nCU : ℕ) : ℤ)) ∧
        (∀ a, (a < ar.ROW_QUOT ∨ ar.ROW_QUOT + nRow ≤ a) → (a < ar.ROW_REM ∨ ar.ROW_REM + nRow ≤ a) → μ1 a = μ a) :=
    Meets.of_body hDivMod (srDivModTab_ends hd_pos.2.2.2.2.2 hsw (by exact_mod_cast hCU_w) (by omega) (by omega) (by omega))
  refine Ends.callThen m1 ?_ (by simp [Expr.Safe, Expr.val, frame, nCU, d]) hdp
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro _ μ1 ⟨_, hR1, hp1⟩
  -- 2. MID_QUOT, MID_REM
  have m2 : Meets lim Prog iDivMod (dp + 1) [(nMid : ℤ), nABU, ar.MID_QUOT, ar.MID_REM] μ1
      (srDivModTabSteps nMid) fun res μ2 =>
        res = (nMid : ℤ) ∧
        (∀ i < nMid, μ2 (ar.MID_QUOT + i) = ((i / nABU : ℕ) : ℤ) ∧ μ2 (ar.MID_REM + i) = ((i % nABU : ℕ) : ℤ)) ∧
        (∀ a, (a < ar.MID_QUOT ∨ ar.MID_QUOT + nMid ≤ a) → (a < ar.MID_REM ∨ ar.MID_REM + nMid ≤ a) → μ2 a = μ1 a) :=
    Meets.of_body hDivMod (srDivModTab_ends hd_pos.2.2.2.2.1 hsw (by exact_mod_cast hABU_w) (by omega) (by omega) (by omega))
  refine Ends.callThen m2 ?_ (by simp [Expr.Safe, Expr.val, frame, nABU, d]) hdp
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro _ μ2 ⟨_, hM2, hp2⟩
  -- 3. Copy PHI_IN -> PHI_OUT
  have m3 : Meets lim Prog iCopy (dp + 1) [(lenΦ : ℤ), ar.PHI_IN, ar.PHI_OUT] μ2
      (srCopyArrSteps lenΦ) fun res μ3 =>
        res = (lenΦ : ℤ) ∧ (∀ i < lenΦ, μ3 (ar.PHI_OUT + i) = μ2 (ar.PHI_IN + i)) ∧
        (∀ a, a < ar.PHI_OUT ∨ ar.PHI_OUT + lenΦ ≤ a → μ3 a = μ2 a) :=
    Meets.of_body hCopy (srCopyArr_ends (by omega) (by omega) hsw (fun a _ _ => by omega))
  refine Ends.callThen m3 ?_ (by simp [Expr.Safe, Expr.val, frame, lenΦ, d]) hdp
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; dsimp only [d, lenΦ]; omega)
  rintro _ μ3 ⟨_, hPhi3, hp3⟩
  have hlt3 : ∀ a, a < ar.ROW_QUOT → μ3 a = μ a := fun a ha => by
    rw [hp3 a (by omega), hp2 a (by omega) (by omega), hp1 a (by omega) (by omega)]
  -- 4. Pack X_OUT
  have m4 : Meets lim Prog iPackX (dp + 1)
      [(nAB : ℤ), nAC, nACU, nABU, Q, nP, nJ, donors.length,
       ar.POOL, ar.POINT_BIN, ar.POINT_ROW, ar.POINT_PHASE,
       ar.L_VAL, ar.L_OFF, ar.LEFT_MID, ar.DONORS,
       ar.ROW_QUOT, ar.MID_QUOT, ar.MID_REM, ar.X_OUT] μ3
      (srPackCyclicXSteps nAB nAC nACU nABU Q donors.length (csr.lOff (nB * nJ))) fun res μ4 =>
        res = ((nAB * nAC * nACU * nABU * (2 * Q) : ℕ) : ℤ) ∧
        (∀ ab < nAB, ∀ ac < nAC, ∀ acu < nACU, ∀ abu < nABU, ∀ e₁ < Q,
          let idx := (((ab * nAC + ac) * nACU + acu) * nABU + abu) * (2 * Q) + 2 * e₁
          (μ4 (ar.X_OUT + idx), μ4 (ar.X_OUT + idx + 1)) =
            if h : acu < nBin ∧ ab * nABU + abu < nMid then
              srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                nCU ac ⟨acu, h.1⟩ ⟨ab * nABU + abu, h.2⟩ e₁
            else (0, 0)) ∧
        (∀ a, a < ar.X_OUT ∨ ar.X_OUT + nAB * nAC * nACU * nABU * (2 * Q) ≤ a → μ4 a = μ3 a) := by
    have h4 := srPackCyclicX_ends (Prog := Prog) (dp := dp + 1) (nCU := nCU) (μ := μ3)
      (POOL := ar.POOL) (POINT_BIN := ar.POINT_BIN) (POINT_ROW := ar.POINT_ROW)
      (POINT_PHASE := ar.POINT_PHASE) (LEFT_MID := ar.LEFT_MID) (DONORS := ar.DONORS)
      (ROW_QUOT := ar.ROW_QUOT) (MID_QUOT := ar.MID_QUOT) (MID_REM := ar.MID_REM) (X_OUT := ar.X_OUT) csr
      (fun p hp => hlt3 _ (by omega))
      (fun idx hidx => by rw [hlt3 _ (by omega)]; exact csr.hlOff_mem idx hidx)
      hL_val
      pool pointBin pointFullRow pointPhase leftMiddle donors hnd hen
      hd_pos.2.1 hd_pos.2.2.1 hd_pos.2.2.2.1 hd_pos.2.2.2.2.1 hd_pos.2.2.2.2.2 hnBin hnMid hnRow
      (fun j => by have := j.isLt; rw [hlt3 _ (by omega)]; exact hPOOL j)
      (fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                     rw [hlt3 _ (by omega)]; exact hPB b a)
      (fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                     rw [hlt3 _ (by omega)]; exact hPR b a)
      (fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                     rw [hlt3 _ (by omega)]; exact hPP b a)
      (fun b j => by have hbj : b.val * nJ + j.val < nB * nJ := by have := Nat.mul_le_mul_right nJ b.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
                     rw [hlt3 _ (by omega)]; exact hLM b j)
      (fun k hk => by rw [hlt3 _ (by omega), hlt3 _ (by omega)]; exact hDON k hk)
      (fun row hr => by rw [hp3 _ (by omega), hp2 _ (by omega) (by omega)]; exact (hR1 row hr).1)
      (fun mid hm => by rw [hp3 _ (by omega)]; exact (hM2 mid hm).1)
      (fun mid hm => by rw [hp3 _ (by omega)]; exact (hM2 mid hm).2)
      hsw (by omega) hQ2_w (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by have := ar.ho6; omega)
      (fun a ha1 ha2 => by omega)
      (fun ac bin mid e₁ => ⟨le_trans (hbdX ac bin mid e₁).1 hBd_w, le_trans (hbdX ac bin mid e₁).2 hBd_w⟩)
    rw [hLV_eq, hLO_eq] at h4
    exact Meets.of_body hPackX h4
  refine Ends.callThen m4 ?_ (by simp [Expr.Safe, Expr.val, frame, nAB, nAC, nACU, nABU, Q, d]) hdp
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; dsimp only [d, nAB, nAC, nACU, nABU, lenΦ, Q]; omega)
  rintro _ μ4 ⟨_, hX4, hp4⟩
  have hlt4 : ∀ a, a < ar.ROW_QUOT → μ4 a = μ a := fun a ha => by rw [hp4 a (by omega), hlt3 a ha]
  -- 5. Pack Y_OUT
  have m5 : Meets lim Prog iPackY (dp + 1)
      [(numI : ℤ), nBC, nAB, nABU, Q, nMid, nJ, ar.DECODE, ar.T_TAB, ar.Y_OUT] μ4
      (srPackCyclicYSteps nBC nAB nABU Q numI nMid) fun res μ5 =>
        res = ((nBC * nAB * nABU * (2 * Q) : ℕ) : ℤ) ∧
        (∀ k < nBC * nAB * nABU * (2 * Q),
          let e := k % (2 * Q); let r := k / (2 * Q)
          let mid := r % (nAB * nABU); let bc := r / (nAB * nABU)
          μ5 (ar.Y_OUT + k) =
            if h : bc < numI ∧ mid < nMid then
              match decodeMid ⟨mid, h.2⟩ with
              | some j => if eyMask ⟨bc, h.1⟩ j = true ∧ e = 2 * (inst.T ⟨bc, h.1⟩ j).val then 1 else 0
              | none => 0
            else 0) ∧
        (∀ a, a < ar.Y_OUT ∨ ar.Y_OUT + nBC * nAB * nABU * (2 * Q) ≤ a → μ5 a = μ4 a) :=
    Meets.of_body hPackY (srPackCyclicY_ends_masked (dp := dp + 1) (inst := inst) eyMask decodeMid
      hd_pos.1 hd_pos.2.1 hd_pos.2.2.2.2.1 hnI hnMid
      (fun mid => by have := mid.isLt; rw [hlt4 _ (by omega)]; exact hDEC mid)
      (fun i j => by have hij : i.val * nJ + j.val < numI * nJ := by have := Nat.mul_le_mul_right nJ i.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
                     rw [hlt4 _ (by omega)]; exact hT i j)
      hsw (by omega) hQ2_w (by omega) (by omega) (by dsimp only [Q] at o7; omega) (fun a ha1 ha2 => by omega))
  refine Ends.callLast m5 ?_ (by simp [Expr.Safe, Expr.val, frame, nBC, nAB, nABU, Q, d]) hdp
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; dsimp only [d, nBC, nAB, nAC, nACU, nABU, lenΦ, Q]; omega)
  rintro rY μ5 ⟨hrY, hY5, hp5⟩
  refine ⟨hrY, ?_, fun row hrow => ?_, fun a ha => by
    dsimp only
    rw [hp5 a (by omega), hp4 a (by omega), hp3 a (by omega),
        hp2 a (by omega) (by omega), hp1 a (by omega) (by omega)]⟩
  · -- Discharge x.Pre μ5 ar.ipFr
    refine ⟨by dsimp only [x, srCyclicMenuIncInstMasked]; omega, hsplit, hlenΦ,
      by simp [srCyclicMenuIncInstMasked, IncProdInst.lenX, IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nABU],
      by simp [srCyclicMenuIncInstMasked, IncProdInst.lenY, IncProdInst.nBC, IncProdInst.nAB, IncProdInst.nABU],
      hbinΦ, ?_, ?_, ?_, ?_, ?_,
      by simpa [x, srCyclicMenuIncInstMasked, IncProdInst.lenΦ] using (by omega : ar.PHI_OUT + lenΦ ≤ ar.Z_OUT),
      by simpa [x, srCyclicMenuIncInstMasked, IncProdInst.lenX, IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nABU] using (by omega : ar.X_OUT + nAB * nAC * nACU * nABU * (2 * Q) ≤ ar.Z_OUT),
      by simpa [x, srCyclicMenuIncInstMasked, IncProdInst.lenY, IncProdInst.nBC, IncProdInst.nAB, IncProdInst.nABU] using (by omega : ar.Y_OUT + nBC * nAB * nABU * (2 * Q) ≤ ar.Z_OUT),
      by have h2L : 2 * (2 * 2 ^ w) - 1 = 4 * 2 ^ w - 1 := by omega
         simpa [x, srCyclicMenuIncInstMasked, IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nCU, h2L] using ar.ho8⟩
    · intro i hi
      have hi' : i < lenΦ := by dsimp only [lenΦ, d]; rw [← hlenΦ]; exact hi
      change μ5 (ar.PHI_OUT + i) = Φ_block[i]'hi
      rw [hp5 _ (by omega), hp4 _ (by omega), hPhi3 i hi',
          hp2 _ (by omega) (by omega), hp1 _ (by omega) (by omega)]
      exact hPHI i hi
    · intro k hk
      have hk' : k < nAB * nAC * nACU * nABU * (2 * Q) := by simpa [x, srCyclicMenuIncInstMasked] using hk
      change μ5 (ar.X_OUT + k) = _
      rw [hp5 _ (by omega)]
      let e := k % (2 * Q); let r := k / (2 * Q); let e₁ := e / 2; let ch := e % 2
      let abu := r % nABU; let r1 := r / nABU; let acu := r1 % nACU; let r2 := r1 / nACU
      let ac := r2 % nAC; let ab := r2 / nAC
      have he : e < 2 * Q := Nat.mod_lt _ (by omega)
      have he₁ : e₁ < Q := by omega
      have habu : abu < nABU := Nat.mod_lt _ hd_pos.2.2.2.2.1
      have hacu : acu < nACU := Nat.mod_lt _ hd_pos.2.2.2.1
      have hac : ac < nAC := Nat.mod_lt _ hd_pos.2.2.1
      have hab : ab < nAB := by
        have hr : r < nAB * nAC * nACU * nABU := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk')
        have hr1 : r1 < nAB * nAC * nACU := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr)
        have hr2 : r2 < nAB * nAC := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr1)
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr2)
      have hk_eq : (((ab * nAC + ac) * nACU + acu) * nABU + abu) * (2 * Q) + (2 * e₁ + ch) = k := by
        have h1 : ab * nAC + ac = r2 := Nat.div_add_mod' r2 nAC
        have h2 : r2 * nACU + acu = r1 := Nat.div_add_mod' r1 nACU
        have h3 : r1 * nABU + abu = r := Nat.div_add_mod' r nABU
        have h4 : r * (2 * Q) + e = k := Nat.div_add_mod' k (2 * Q)
        have h5 : 2 * e₁ + ch = e := Nat.div_add_mod e 2
        rw [h1, h2, h3, h5, h4]
      have hval := hX4 ab hab ac hac acu hacu abu habu e₁ he₁
      simp only [srCyclicMenuIncInstMasked, List.getElem_map, List.getElem_range]
      change μ4 (ar.X_OUT + k) =
        if h : acu < nBin ∧ ab * nABU + abu < nMid then
          let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle nCU ac ⟨acu, h.1⟩ ⟨ab * nABU + abu, h.2⟩ e₁
          if ch = 0 then val.1 else val.2
        else 0
      rcases (by omega : ch = 0 ∨ ch = 1) with hch | hch
      · have haddr : ar.X_OUT + k = ar.X_OUT + ((((ab * nAC + ac) * nACU + acu) * nABU + abu) * (2 * Q) + 2 * e₁) := by omega
        have hf := congrArg Prod.fst hval; dsimp only at hf
        rw [haddr, hf, hch]; by_cases hc : acu < nBin ∧ ab * nABU + abu < nMid <;> simp [hc]
      · have haddr : ar.X_OUT + k = ar.X_OUT + ((((ab * nAC + ac) * nACU + acu) * nABU + abu) * (2 * Q) + 2 * e₁) + 1 := by omega
        have hs := congrArg Prod.snd hval; dsimp only at hs
        rw [haddr, hs, hch]; by_cases hc : acu < nBin ∧ ab * nABU + abu < nMid <;> simp [hc]
    · intro k hk
      have hk' : k < nBC * nAB * nABU * (2 * Q) := by simpa [x, srCyclicMenuIncInstMasked] using hk
      change μ5 (ar.Y_OUT + k) = _
      rw [hY5 k hk']
      have hcoord := srCyclicY_coord_eq ((incMixDims s.1 s.2).AB ^ t) ((incMixDims s.1 s.2).ABU ^ t) (k / (2 * 2 ^ w))
      simp only [srCyclicMenuIncInstMasked, List.getElem_map, List.getElem_range]
      dsimp only [nAB, nABU, d, Q]
      simp only [hcoord.1, hcoord.2]; rfl
    · intro v hv
      simp only [srCyclicMenuIncInstMasked, List.mem_map, List.mem_range] at hv
      rcases hv with ⟨k, _, rfl⟩
      split_ifs with h1 h2
      · rw [abs_of_nonneg (srCyclicLeftEntry_nonneg inst pool pointBin pointFullRow pointPhase leftMiddle _ _ _ _ _).1]
        exact (hbdX _ _ _ _).1
      · rw [abs_of_nonneg (srCyclicLeftEntry_nonneg inst pool pointBin pointFullRow pointPhase leftMiddle _ _ _ _ _).2]
        exact (hbdX _ _ _ _).2
      · simp
    · intro v hv
      simp only [srCyclicMenuIncInstMasked, List.mem_map, List.mem_range] at hv
      rcases hv with ⟨k, _, rfl⟩
      split_ifs with h1
      · split
        · split_ifs <;> simp
          exact_mod_cast hBd_ge1
        · simp
      · simp
  · dsimp only
    rw [hp5 _ (by omega), hp4 _ (by omega), hp3 _ (by omega), hp2 _ (by omega) (by omega)]
    rw [hp5 _ (by omega), hp4 _ (by omega), hp3 _ (by omega), hp2 _ (by omega) (by omega)]
    exact hR1 row hrow


/-! ## 2. End-to-End Cyclic Menu-Shape Call (`srCyclicMenuCallBody` + `srCyclicMenuCall_ends`) -/

/-- **End-to-End Cyclic Menu-Shape Incidence-Product Call (`srCyclicMenuCallBody`)**:
composes `iPack` (`srPackCyclicMenuBody`) → `iIP` (`incProdTask` at `L = 2 * Q`) →
`iExtract` (`srExtractCyclicZBody`), writing exact two-lift cyclic answers into `RAW_OUT`.
**ZERO `RW_IN`, ZERO `allSols` oracle!** -/
def srCyclicMenuCallBody (iPack iIP iExtract : ℕ) : Stmt :=
  .call iPack ((List.range 32).map Expr.var) 49 ;;
  .call iIP [v 32, v 33, v 34, v 35, v 36, v 37, v 38, k 2 *' v 5, v 39, v 29, v 30, v 31, v 40, v 41] 49 ;;
  .call iExtract [v 43, v 9, v 10, v 12, v 5, v 3, v 44, v 45, v 46, v 47, v 48, v 15, v 16, v 17, v 25, v 26, v 40, v 42] 0

def srCyclicMenuCallSteps (d : ShareDims) (t w nRow nMid numI nDonors totalL nQueries tIP : ℕ) : ℕ :=
  srPackCyclicMenuSteps d t w nRow nMid numI nDonors totalL + tIP + srExtractCyclicZSteps nQueries + 160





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
# Shared-Rows Cyclic-Monomial Tally Base (`ModSrCyclicTallyBase`)

1. **`srCyclicMenuCall_ends_pres`**: preservation version of `srCyclicMenuCall_ends`
   (`∀ a, a < ar.ROW_QUOT → σ.mem a = μ a`).
2.
3. **`(r, j) → 5-word SrSol` Output Decoder (`srKnownToSubSolsBody`, `srKnownToSubSols_ends`)**:
   maps `KNOWN[0 .. 2 * nKnown)` (from `srOracleFreeRecoveryLoop_ends`) to 5-word
   `SrSol nB numI nJ w` records in `SUB_SOLS`, preserving `Nodup` and exact `srListSols inst`
   equality in `O(nKnown)` steps!
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## Section 1: Preservation Version of `srCyclicMenuCall_ends` -/

set_option maxHeartbeats 1200000 in
/-- Masked preservation version of `srCyclicMenuCall_ends_masked`: additionally guarantees
`∀ a, a < ar.ROW_QUOT → σ.mem a = μ a`. -/
theorem srCyclicMenuCall_ends_pres_masked {lim : Limits} {P_IP R : Program}
    {dp iPack iIP iExtract iDivMod iCopy iPackX iPackY : ℕ}
    {T_IP : List ℕ → ℕ} {need_IP : List ℕ → Need}
    (hIP : SolvesN incProdTask P_IP iIP T_IP need_IP)
    {nB numI nJ w nP nBin nRow nMid nR nQueries Bd : ℕ}
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
    {inst : SrListInst nB numI nJ w} {μ : ℕ → ℤ}
    (eyMask : Fin numI → Fin nJ → Bool)
    (csr : SrListCsr inst μ)
    (hL_val : ∀ p < csr.lOff (nB * nJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (decodeMid : Fin nMid → Option (Fin nJ))
    (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (qRead : Fin nQueries → Fin nR) (qPool : Fin nQueries → Fin nP)
    (donors : List (Fin nB × Fin nJ)) (hnd : donors.Nodup)
    (hen : ∀ bj : Fin nB × Fin nJ, bj ∈ donors ↔ (inst.L bj.1 bj.2).Nonempty)
    (ar : SrCyclicPackArena nB numI nJ w nP nBin nRow nMid nR nQueries donors.length (csr.lOff (nB * nJ))
      (incMixDims s.1 s.2) t lim.space)
    (hLV_eq : csr.L_VAL = ar.L_VAL) (hLO_eq : csr.L_OFF = ar.L_OFF)
    (hT : ∀ (i : Fin numI) (j : Fin nJ),
      μ (ar.T_TAB + i.val * nJ + j.val) = if eyMask i j then ((inst.T i j).val : ℤ) else -1)
    (hPack : (P_IP ++ R)[iPack]? = some (srPackCyclicMenuBody iDivMod iCopy iPackX iPackY))
    (hExtract : (P_IP ++ R)[iExtract]? = some srExtractCyclicZBody)
    (hDivMod : (P_IP ++ R)[iDivMod]? = some srDivModTabBody)
    (hCopy : (P_IP ++ R)[iCopy]? = some srCopyArrBody)
    (hPackX : (P_IP ++ R)[iPackX]? = some srPackCyclicXBody)
    (hPackY : (P_IP ++ R)[iPackY]? = some srPackCyclicYBody)
    (hdp : dp + 1 < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word)
    (hQ4_w : ((4 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hBd_ge1 : 1 ≤ Bd) (hBd_w : (Bd : ℤ) ≤ lim.word)
    (hd_pos : 0 < (incMixDims s.1 s.2).BC ^ t ∧ 0 < (incMixDims s.1 s.2).AB ^ t ∧
      0 < (incMixDims s.1 s.2).AC ^ t ∧ 0 < (incMixDims s.1 s.2).ACU ^ t ∧
      0 < (incMixDims s.1 s.2).ABU ^ t ∧ 0 < (incMixDims s.1 s.2).CU ^ t)
    (hnI : numI ≤ (incMixDims s.1 s.2).BC ^ t)
    (hnBin : nBin ≤ (incMixDims s.1 s.2).ACU ^ t)
    (hnMid : nMid ≤ (incMixDims s.1 s.2).AB ^ t * (incMixDims s.1 s.2).ABU ^ t)
    (hnRow : nRow ≤ (incMixDims s.1 s.2).AC ^ t * (incMixDims s.1 s.2).CU ^ t)
    (hsplit : IncPhiSplit (incMixUs s.1 s.2) (incMixDims s.1 s.2) Φ_block)
    (hlenΦ : Φ_block.length = (incMixDims s.1 s.2).ACU * (incMixDims s.1 s.2).ABU * (incMixDims s.1 s.2).CU)
    (hbinΦ : ∀ v ∈ Φ_block, v = 0 ∨ v = 1)
    (hPOOL : ∀ j : Fin nJ, μ (ar.POOL + j.val) = ((pool j).val : ℤ))
    (hPB : ∀ (b : Fin nB) (a : Fin nP), μ (ar.POINT_BIN + b.val * nP + a.val) = ((pointBin (b, a)).val : ℤ))
    (hPR : ∀ (b : Fin nB) (a : Fin nP), μ (ar.POINT_ROW + b.val * nP + a.val) = ((pointFullRow (b, a)).val : ℤ))
    (hPP : ∀ (b : Fin nB) (a : Fin nP), μ (ar.POINT_PHASE + b.val * nP + a.val) = ((pointPhase (b, a)).val : ℤ))
    (hLM : ∀ (b : Fin nB) (j : Fin nJ), μ (ar.LEFT_MID + b.val * nJ + j.val) = ((leftMiddle b j).val : ℤ))
    (hDON : ∀ k (hk : k < donors.length),
      μ (ar.DONORS + 2 * k) = ((donors[k]'hk).1.val : ℤ) ∧ μ (ar.DONORS + 2 * k + 1) = ((donors[k]'hk).2.val : ℤ))
    (hDEC : ∀ mid : Fin nMid, μ (ar.DECODE + mid.val) = match decodeMid mid with | some j => (j.val : ℤ) | none => -1)
    (hQR : ∀ q : Fin nQueries, μ (ar.Q_READ + q.val) = ((qRead q).val : ℤ))
    (hQP : ∀ q : Fin nQueries, μ (ar.Q_POOL + q.val) = ((qPool q).val : ℤ))
    (hRB : ∀ r : Fin nR, μ (ar.READ_BLK + r.val) = ((readBlock r).val : ℤ))
    (hRI : ∀ r : Fin nR, μ (ar.READ_I + r.val) = ((readI r).val : ℤ))
    (hRD : ∀ r : Fin nR, μ (ar.READ_D + r.val) = ((readD r).val : ℤ))
    (hPHI : Seg μ ar.PHI_IN Φ_block)
    (hCU_w : ((incMixDims s.1 s.2).CU ^ t : ℤ) ≤ lim.word)
    (hABU_w : ((incMixDims s.1 s.2).ABU ^ t : ℤ) ≤ lim.word)
    (hbdX : ∀ ac (bin : Fin nBin) (mid : Fin nMid) (e₁ : ℕ),
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
        ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).1 ≤ Bd ∧
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
        ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).2 ≤ Bd)
    (hwb_ans : ∀ q : Fin nQueries,
      let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase leftMiddle
        decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
      let ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD (qRead q) (qPool q)
      |ans.1| ≤ lim.word ∧ |ans.2| ≤ lim.word)
    (hneed : (need_IP (incProdTask.pars
      (srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase leftMiddle
        decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT))).Ok lim ar.ipFr (dp + 1)) :
    let d := incMixDims s.1 s.2
    let Q : ℕ := 2 ^ w
    let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase leftMiddle
      decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
    Ends lim (P_IP ++ R) dp (srCyclicMenuCallBody iPack iIP iExtract)
      ⟨frame [(nRow : ℤ), nMid, numI, nP, nJ, Q, donors.length,
              d.BC ^ t, d.AB ^ t, d.AC ^ t, d.ACU ^ t, d.ABU ^ t, d.CU ^ t,
              d.ACU * d.ABU * d.CU,
              ar.POOL, ar.POINT_BIN, ar.POINT_ROW, ar.POINT_PHASE,
              ar.L_VAL, ar.L_OFF, ar.LEFT_MID, ar.DONORS, ar.DECODE, ar.T_TAB, ar.PHI_IN,
              ar.ROW_QUOT, ar.ROW_REM, ar.MID_QUOT, ar.MID_REM, ar.PHI_OUT, ar.X_OUT, ar.Y_OUT,
              d.BC, d.AB, d.AC, d.ACU, d.ABU, d.CU, t, Bd, ar.Z_OUT, ar.ipFr, ar.RAW_OUT,
              nQueries, ar.Q_READ, ar.Q_POOL, ar.READ_BLK, ar.READ_I, ar.READ_D], μ⟩
      (srCyclicMenuCallSteps d t w nRow nMid numI donors.length (csr.lOff (nB * nJ)) nQueries (T_IP (incProdTask.pars x)))
      fun σ =>
        σ.loc 0 = (nQueries : ℤ) ∧
        (∀ q : Fin nQueries,
          let ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD (qRead q) (qPool q)
          σ.mem (ar.RAW_OUT + 2 * q.val) = ans.1 ∧ σ.mem (ar.RAW_OUT + 2 * q.val + 1) = ans.2) ∧
        (∀ a, a < ar.ROW_QUOT → σ.mem a = μ a) := by
  dsimp only; unfold srCyclicMenuCallBody srCyclicMenuCallSteps
  let d := incMixDims s.1 s.2; let Q := 2 ^ w
  let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase leftMiddle
    decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
  let packArgs : List ℤ := [(nRow : ℤ), nMid, numI, nP, nJ, Q, donors.length,
    d.BC ^ t, d.AB ^ t, d.AC ^ t, d.ACU ^ t, d.ABU ^ t, d.CU ^ t, d.ACU * d.ABU * d.CU,
    ar.POOL, ar.POINT_BIN, ar.POINT_ROW, ar.POINT_PHASE,
    ar.L_VAL, ar.L_OFF, ar.LEFT_MID, ar.DONORS, ar.DECODE, ar.T_TAB, ar.PHI_IN,
    ar.ROW_QUOT, ar.ROW_REM, ar.MID_QUOT, ar.MID_REM, ar.PHI_OUT, ar.X_OUT, ar.Y_OUT]
  let initL : List ℤ := packArgs ++ [(d.BC : ℤ), d.AB, d.AC, d.ACU, d.ABU, d.CU, t, Bd, ar.Z_OUT, ar.ipFr, ar.RAW_OUT,
    nQueries, ar.Q_READ, ar.Q_POOL, ar.READ_BLK, ar.READ_I, ar.READ_D]
  have mPack : Meets lim (P_IP ++ R) iPack (dp + 1) packArgs μ
      (srPackCyclicMenuSteps d t w nRow nMid numI donors.length (csr.lOff (nB * nJ))) fun res μ1 =>
        res = ((d.BC ^ t * d.AB ^ t * d.ABU ^ t * (2 * Q) : ℕ) : ℤ) ∧
        x.Pre μ1 ar.ipFr ∧
        (∀ row < nRow, μ1 (ar.ROW_QUOT + row) = ((row / x.nCU : ℕ) : ℤ) ∧
          μ1 (ar.ROW_REM + row) = ((row % x.nCU : ℕ) : ℤ)) ∧
        (∀ a, a < ar.ROW_QUOT ∨ ar.Z_OUT ≤ a → μ1 a = μ a) :=
    Meets.of_body hPack (srPackCyclicMenu_ends_masked (dp := dp + 1) s t Φ_block eyMask csr hL_val pool
      pointBin pointFullRow pointPhase leftMiddle decodeMid donors hnd hen ar hLV_eq hLO_eq hT
      hDivMod hCopy hPackX hPackY hdp hsw hw4 (by omega) hBd_ge1 hBd_w hd_pos hnI hnBin hnMid hnRow
      hsplit hlenΦ hbinΦ hPOOL hPB hPR hPP hLM hDON hDEC hPHI hCU_w hABU_w hbdX)
  have hpack_eval : (((List.range 32).map Expr.var).map (·.val ⟨frame initL, μ⟩)) = packArgs := by
    simp [initL, packArgs, frame, Expr.val, List.range_succ]
  have hpack_safe : ∀ e ∈ (List.range 32).map Expr.var, e.Safe lim ⟨frame initL, μ⟩ := by
    intro e he; simp only [List.mem_map] at he; rcases he with ⟨_, _, rfl⟩; trivial
  have hpack_cost : (((List.range 32).map Expr.var).map Expr.cost).sum = 32 := by decide
  refine Ends.callThen mPack ?_ ⟨hpack_safe, hpack_eval⟩ (by omega) (by rw [hpack_cost]; dsimp only [d]; omega)
  rintro rP μ1 ⟨_, hPre1, hR1, hpres1⟩
  have mIP : Meets lim (P_IP ++ R) iIP (dp + 1) (incProdTask.args x ++ [(ar.ipFr : ℤ)]) μ1
      (T_IP (incProdTask.pars x)) fun r μ2 => incProdTask.Post x μ1 ar.ipFr r μ2 :=
    hIP.meets R (μ := μ1) x hPre1 hneed
  have hIP_eval : ([v 32, v 33, v 34, v 35, v 36, v 37, v 38, k 2 *' v 5, v 39, v 29, v 30, v 31, v 40, v 41].map
      (·.val ⟨Function.update (frame initL) 49 rP, μ1⟩)) = incProdTask.args x ++ [(ar.ipFr : ℤ)] := by
    simp [initL, packArgs, frame, Expr.val, Op.eval, incProdTask, x, srCyclicMenuIncInstMasked, d, Q]
  have hIP_safe : ∀ e ∈ [v 32, v 33, v 34, v 35, v 36, v 37, v 38, k 2 *' v 5, v 39, v 29, v 30, v 31, v 40, v 41],
      e.Safe lim ⟨Function.update (frame initL) 49 rP, μ1⟩ := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try trivial
    simp [initL, packArgs, frame, Expr.Safe, Expr.val, Op.eval, Q]; push_cast at hQ4_w; omega
  refine Ends.callThen mIP ?_ ⟨hIP_safe, hIP_eval⟩ (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; dsimp only [d, x]; omega)
  rintro rIP μ2 ⟨hZ2, hpres2⟩
  have hlt2 : ∀ a, a < ar.ROW_QUOT → μ2 a = μ a := fun a ha => by
    have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4
    have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8
    rw [hpres2 a ⟨by omega, Or.inl (by change a < ar.Z_OUT; omega)⟩, hpres1 a (Or.inl ha)]
  have hR2 : ∀ row < nRow, μ2 (ar.ROW_QUOT + row) = ((row / x.nCU : ℕ) : ℤ) ∧
      μ2 (ar.ROW_REM + row) = ((row % x.nCU : ℕ) : ℤ) := fun row hrow => by
    have o1 := ar.ho1; have o2 := ar.ho2; have o3 := ar.ho3; have o4 := ar.ho4
    have o5 := ar.ho5; have o6 := ar.ho6; have o7 := ar.ho7; have o8 := ar.ho8
    rw [hpres2 _ ⟨by omega, Or.inl (by change ar.ROW_QUOT + row < ar.Z_OUT; omega)⟩,
        hpres2 _ ⟨by omega, Or.inl (by change ar.ROW_REM + row < ar.Z_OUT; omega)⟩]
    exact hR1 row hrow
  have hZ_sp : ar.Z_OUT + x.lenZ ≤ lim.space := by
    have h2L : 2 * (2 * 2 ^ w) - 1 = 4 * 2 ^ w - 1 := by omega
    have hlenZ : x.lenZ = (incMixDims s.1 s.2).BC ^ t * (incMixDims s.1 s.2).AC ^ t *
        (incMixDims s.1 s.2).ACU ^ t * (incMixDims s.1 s.2).CU ^ t * (4 * 2 ^ w - 1) := by
      simp [IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nCU, x, srCyclicMenuIncInstMasked, h2L]
    have := ar.ho8; have := ar.ho9; have := ar.ho10; omega
  have mExt : Meets lim (P_IP ++ R) iExtract (dp + 1)
      [(nQueries : ℤ), x.nAC, x.nACU, x.nCU, Q, nP,
       ar.Q_READ, ar.Q_POOL, ar.READ_BLK, ar.READ_I, ar.READ_D,
       ar.POINT_BIN, ar.POINT_ROW, ar.POINT_PHASE, ar.ROW_QUOT, ar.ROW_REM, ar.Z_OUT, ar.RAW_OUT] μ2
      (srExtractCyclicZSteps nQueries) fun res μ3 =>
        res = (nQueries : ℤ) ∧
        (∀ q : Fin nQueries,
          let ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD (qRead q) (qPool q)
          μ3 (ar.RAW_OUT + 2 * q.val) = ans.1 ∧ μ3 (ar.RAW_OUT + 2 * q.val + 1) = ans.2) ∧
        (∀ a, a < ar.RAW_OUT ∨ ar.RAW_OUT + 2 * nQueries ≤ a → μ3 a = μ2 a) :=
    Meets.of_body hExtract (srExtractCyclicZ_ends (dp := dp + 1) x rfl pointBin pointFullRow pointPhase
      readBlock readI readD qRead qPool hnI hnBin hnRow hd_pos.2.2.2.2.2 hZ2
      (fun q => by have := q.isLt; have := ar.hin_QR; rw [hlt2 _ (by omega)]; exact hQR q)
      (fun q => by have := q.isLt; have := ar.hin_QP; rw [hlt2 _ (by omega)]; exact hQP q)
      (fun r => by have := r.isLt; have := ar.hin_RB; rw [hlt2 _ (by omega)]; exact hRB r)
      (fun r => by have := r.isLt; have := ar.hin_RI; rw [hlt2 _ (by omega)]; exact hRI r)
      (fun r => by have := r.isLt; have := ar.hin_RD; rw [hlt2 _ (by omega)]; exact hRD r)
      (fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                     have := ar.hin_PB; rw [hlt2 _ (by omega)]; exact hPB b a)
      (fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                     have := ar.hin_PR; rw [hlt2 _ (by omega)]; exact hPR b a)
      (fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                     have := ar.hin_PP; rw [hlt2 _ (by omega)]; exact hPP b a)
      (fun row hrow => (hR2 row hrow).1)
      (fun row hrow => (hR2 row hrow).2)
      hsw hw4 hQ4_w
      (by have := ar.hin_QR; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.hin_QP; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.hin_RB; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.hin_RI; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.hin_RD; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.hin_PB; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.hin_PR; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.hin_PP; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      hZ_sp ar.ho10
      (fun a ha1 ha2 => by
        have := ar.hin_QR; have := ar.hin_QP; have := ar.hin_RB; have := ar.hin_RI; have := ar.hin_RD
        have := ar.hin_PB; have := ar.hin_PR; have := ar.hin_PP
        have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5
        have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10
        have h2L : 2 * (2 * 2 ^ w) - 1 = 4 * 2 ^ w - 1 := by omega
        have hlenZ : x.lenZ = (incMixDims s.1 s.2).BC ^ t * (incMixDims s.1 s.2).AC ^ t *
            (incMixDims s.1 s.2).ACU ^ t * (incMixDims s.1 s.2).CU ^ t * (4 * 2 ^ w - 1) := by
          simp [IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nCU, x, srCyclicMenuIncInstMasked, h2L]
        omega)
      hwb_ans)
  refine Ends.callLast mExt ?_
    (by simp [frame, Expr.Safe, Expr.val, x, srCyclicMenuIncInstMasked, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nCU, Q])
    (by omega) (by rw [hpack_cost]; simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; dsimp only [d, x]; omega)
  rintro rE μ3 ⟨hrE, hRAW3, hpres3⟩
  refine ⟨by simpa using hrE, hRAW3, fun a ha => ?_⟩
  dsimp only
  have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5
  have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9
  rw [hpres3 a (Or.inl (by omega)), hlt2 a ha]


/-! ## Section 2: Generic Specification of `srThreeKeySubtractBody` -/





/-! ## Section 3: `(r, j) → 5-word SrSol` Output Decoder (`srKnownToSubSolsBody`) -/

/-- **`(r, j) → 5-word SrSol` Output Decoder (`srKnownToSubSolsBody`)**:
maps 2-word `(r, j)` pairs in `KNOWN[0..2*nKnown)` to 5-word `SrSol nB numI nJ w` records
`(READ_BLK[r], READ_I[r], READ_D[r], j, (T_TAB[READ_I[r] * nJ + j] - READ_D[r]) % Q)` in
`SUB_SOLS[0..5*nKnown)`, returning `nKnown` in `v 0`.
Args (`0..8`): `0: nKnown`, `1: nJ`, `2: Q`, `3: KNOWN`, `4: READ_BLK`, `5: READ_I`, `6: READ_D`,
`7: T_TAB`, `8: SUB_SOLS`.
Temps (`9..17`): `9: k`, `10: r`, `11: j`, `12: v'`, `13: i'`, `14: dVal`, `15: tVal`, `16: lVal`, `17: dst`. -/
def srKnownToSubSolsBody : Stmt :=
  .set 9 (k 0) ;;
  .while (v 9 <' v 0)
    (.set 10 (M (v 3 +' k 2 *' v 9)) ;;
     .set 11 (M (v 3 +' k 2 *' v 9 +' k 1)) ;;
     .set 12 (M (v 4 +' v 10)) ;;
     .set 13 (M (v 5 +' v 10)) ;;
     .set 14 (M (v 6 +' v 10)) ;;
     .set 15 (M (v 7 +' v 13 *' v 1 +' v 11)) ;;
     .ite (v 15 <' v 14)
       (.set 16 (v 15 +' v 2 -' v 14))
       (.set 16 (v 15 -' v 14)) ;;
     .set 17 (v 8 +' k 5 *' v 9) ;;
     .store (v 17) (v 12) ;;
     .store (v 17 +' k 1) (v 13) ;;
     .store (v 17 +' k 2) (v 14) ;;
     .store (v 17 +' k 3) (v 11) ;;
     .store (v 17 +' k 4) (v 16) ;;
     .set 9 (v 9 +' k 1)) ;;
  .set 0 (v 0)

def srKnownToSubSolsSteps (nKnown : ℕ) : ℕ :=
  125 * nKnown + 30

private lemma srCyclicZModSubVal {w : ℕ} (t d : ZMod (2 ^ w)) :
    (t - d).val = if t.val < d.val then t.val + 2 ^ w - d.val else t.val - d.val := by
  have hQ : 0 < 2 ^ w := Nat.two_pow_pos w
  have ht : t.val < 2 ^ w := ZMod.val_lt t
  have hd : d.val < 2 ^ w := ZMod.val_lt d
  have hadd : d + (t - d) = t := add_sub_cancel d t
  have hval := congrArg ZMod.val hadd
  rw [srZModAddVal] at hval
  have hsub_lt : (t - d).val < 2 ^ w := ZMod.val_lt (t - d)
  split_ifs at hval ⊢ <;> omega

private lemma seg_append_srSol_gen {numR numI numJ w : ℕ} {μ : ℕ → ℤ} {base : ℕ}
    {acc : List (SrSol numR numI numJ w)} (hseg : Seg μ base (acc.flatMap srSolWords))
    (g : SrSol numR numI numJ w) :
    let dst := base + 5 * acc.length
    let μ' :=
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update μ dst (g.v.val : ℤ))
              (dst + 1) (g.i.val : ℤ))
            (dst + 2) (g.d.val : ℤ))
          (dst + 3) (g.j.val : ℤ))
        (dst + 4) (g.l.val : ℤ)
    Seg μ' base ((acc ++ [g]).flatMap srSolWords) := by
  intro dst μ' idx hidx
  have hlen : (acc.flatMap srSolWords).length = 5 * acc.length := srSolWords_flatMap_length acc
  simp only [List.flatMap_append, List.flatMap_singleton] at hidx ⊢
  by_cases hlt : idx < 5 * acc.length
  · rw [List.getElem_append_left (by omega)]
    have hmem : μ' (base + idx) = μ (base + idx) := by
      dsimp only [μ', dst]; repeat rw [Function.update_of_ne (by omega)]
    rw [hmem]; exact hseg idx (by omega)
  · rw [List.getElem_append_right (by omega)]
    have hr : idx - 5 * acc.length = 0 ∨ idx - 5 * acc.length = 1 ∨ idx - 5 * acc.length = 2 ∨
        idx - 5 * acc.length = 3 ∨ idx - 5 * acc.length = 4 := by
      simp only [List.length_append, hlen, srSolWords_length] at hidx; omega
    rcases hr with h | h | h | h | h
    · rw [show base + idx = dst by dsimp only [dst]; omega]
      dsimp only [μ']; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
      simp [hlen, h, srSolWords]
    · rw [show base + idx = dst + 1 by dsimp only [dst]; omega]
      dsimp only [μ']; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]; simp [hlen, h, srSolWords]
    · rw [show base + idx = dst + 2 by dsimp only [dst]; omega]
      dsimp only [μ']; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
      simp [hlen, h, srSolWords]
    · rw [show base + idx = dst + 3 by dsimp only [dst]; omega]
      dsimp only [μ']; rw [Function.update_of_ne (by omega), Function.update_self]; simp [hlen, h, srSolWords]
    · rw [show base + idx = dst + 4 by dsimp only [dst]; omega]
      dsimp only [μ']; rw [Function.update_self]; simp [hlen, h, srSolWords]

set_option maxHeartbeats 1200000 in
/-- **Deliverable 3 (Masked & Active-Safe) — `(r, j) → 5-word SrSol` Output Decoder (`srKnownToSubSols_ends_masked`)**:
decodes `KNOWN[0 .. 2 * known.length)` (from `srOracleFreeRecoveryLoop_ends` on
`allSols := srInstSolSetMasked inst eyMask readBlock readI readD`) into 5-word `SrSol nB numI nJ w`
records in `SUB_SOLS`, proving `subList.Nodup`, exact
`∀ s, s ∈ subList ↔ s ∈ (srListSols inst).filter (fun s => eyMask s.i s.j = true)`, and
`Seg σ.mem SUB_SOLS (subList.flatMap srSolWords)` in `O(known.length)` steps!
Notice `hread_mem` is only required for reads with at least one solution in `allSols r`, so it
holds trivially even when `inst.E v i = ∅` for inactive reads (e.g. `RQ = 0` or `v ≥ N`). -/
theorem srKnownToSubSols_ends_masked {lim : Limits} {Prog : Program}
    {dp nB numI nJ w R KNOWN READ_BLK READ_I READ_D T_TAB SUB_SOLS : ℕ}
    {inst : SrListInst nB numI nJ w} {μ : ℕ → ℤ}
    (eyMask : Fin numI → Fin nJ → Bool)
    (readBlock : Fin R → Fin nB) (readI : Fin R → Fin numI) (readD : Fin R → ZMod (2 ^ w))
    (hread_inj : Function.Injective fun r : Fin R => (readBlock r, readI r, readD r))
    (hread_mem : ∀ r : Fin R, (∃ u, u ∈ srInstSolSetMasked inst eyMask readBlock readI readD r) →
      readD r ∈ inst.E (readBlock r) (readI r))
    (hread_surj : ∀ (v : Fin nB) (i : Fin numI) (d : ZMod (2 ^ w)),
      d ∈ inst.E v i → ∃ r : Fin R, readBlock r = v ∧ readI r = i ∧ readD r = d)
    (known : List (Fin R × ℕ)) (hnd : known.Nodup)
    (hcov : ∀ r u, (r, u) ∈ known ↔ u ∈ srInstSolSetMasked inst eyMask readBlock readI readD r)
    (hKNOWN : ∀ k (hk : k < known.length),
      μ (KNOWN + 2 * k) = ((known[k]'hk).1.val : ℤ) ∧ μ (KNOWN + 2 * k + 1) = ((known[k]'hk).2 : ℤ))
    (hRB : ∀ r : Fin R, μ (READ_BLK + r.val) = ((readBlock r).val : ℤ))
    (hRI : ∀ r : Fin R, μ (READ_I + r.val) = ((readI r).val : ℤ))
    (hRD : ∀ r : Fin R, μ (READ_D + r.val) = ((readD r).val : ℤ))
    (hT : ∀ (i : Fin numI) (j : Fin nJ), μ (T_TAB + i.val * nJ + j.val) = ((inst.T i j).val : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw5 : (5 : ℤ) ≤ lim.word)
    (hQ2_w : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hK_sp : KNOWN + 2 * known.length ≤ lim.space)
    (hRB_sp : READ_BLK + R ≤ lim.space) (hRI_sp : READ_I + R ≤ lim.space) (hRD_sp : READ_D + R ≤ lim.space)
    (hT_sp : T_TAB + numI * nJ ≤ lim.space) (hS_sp : SUB_SOLS + 5 * known.length ≤ lim.space)
    (hdisj : ∀ a, SUB_SOLS ≤ a → a < SUB_SOLS + 5 * known.length →
      (a < KNOWN ∨ KNOWN + 2 * known.length ≤ a) ∧
      (a < READ_BLK ∨ READ_BLK + R ≤ a) ∧ (a < READ_I ∨ READ_I + R ≤ a) ∧
      (a < READ_D ∨ READ_D + R ≤ a) ∧ (a < T_TAB ∨ T_TAB + numI * nJ ≤ a)) :
    Ends lim Prog dp srKnownToSubSolsBody
      ⟨frame [(known.length : ℤ), nJ, ((2 ^ w : ℕ) : ℤ), KNOWN, READ_BLK, READ_I, READ_D, T_TAB, SUB_SOLS], μ⟩
      (srKnownToSubSolsSteps known.length) fun σ =>
        ∃ subList : List (SrSol nB numI nJ w),
          subList.Nodup ∧
          (∀ s, s ∈ subList ↔ s ∈ (srListSols inst).filter fun s => eyMask s.i s.j = true) ∧
          subList.length = known.length ∧
          σ.loc 0 = (subList.length : ℤ) ∧
          Seg σ.mem SUB_SOLS (subList.flatMap srSolWords) ∧
          (∀ a, a < SUB_SOLS ∨ SUB_SOLS + 5 * known.length ≤ a → σ.mem a = μ a) := by
  have hknown_lt : ∀ p ∈ known, p.2 < nJ := by
    intro ⟨r, u⟩ hmem
    have hsol := (hcov r u).mp hmem
    simp only [srInstSolSetMasked, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hsol
    rcases hsol with ⟨j, _, rfl⟩; exact j.isLt
  let toSol : (p : Fin R × ℕ) → p ∈ known → SrSol nB numI nJ w := fun p hp =>
    let j : Fin nJ := ⟨p.2, hknown_lt p hp⟩
    ⟨readBlock p.1, readI p.1, readD p.1, j, inst.T (readI p.1) j - readD p.1⟩
  let subList : List (SrSol nB numI nJ w) :=
    (List.range known.length).pmap
      (fun k hk => toSol (known[k]'(List.mem_range.mp hk)) (List.getElem_mem _))
      (fun k hk => hk)
  have hsub_len : subList.length = known.length := by simp [subList]
  have hsub_get : ∀ k (hk : k < known.length),
      subList[k]'(by omega) = toSol (known[k]'hk) (List.getElem_mem hk) := by
    intro k hk; simp [subList]
  have hsub_nd : subList.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq
    have hk₁' : k₁ < known.length := by omega
    have hk₂' : k₂ < known.length := by omega
    simp only [Fin.ext_iff] at heq ⊢
    rw [hsub_get k₁ hk₁', hsub_get k₂ hk₂'] at heq
    dsimp only [toSol] at heq
    have hv := congrArg SrSol.v heq; have hi := congrArg SrSol.i heq
    have hd := congrArg SrSol.d heq; have hj := congrArg (fun s => s.j.val) heq
    dsimp only at hv hi hd hj
    have hr : (known[k₁]'hk₁').1 = (known[k₂]'hk₂').1 :=
      hread_inj (Prod.ext hv (Prod.ext hi hd))
    have hp : known[k₁]'hk₁' = known[k₂]'hk₂' := Prod.ext hr hj
    exact (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨k₁, hk₁'⟩) (a₂ := ⟨k₂, hk₂'⟩) hp |> congrArg Fin.val)
  have hsub_cov : ∀ s, s ∈ subList ↔ s ∈ (srListSols inst).filter fun s => eyMask s.i s.j = true := by
    intro s; rw [Finset.mem_filter, mem_srListSols]; constructor
    · intro hs
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
      have hk' : k < known.length := by omega
      rw [hsub_get k hk']
      set p := known[k]'hk'
      have hsol_mem : p.2 ∈ srInstSolSetMasked inst eyMask readBlock readI readD p.1 :=
        (hcov p.1 p.2).mp (List.getElem_mem hk')
      have hsol := hsol_mem
      simp only [srInstSolSetMasked, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hsol
      rcases hsol with ⟨j, ⟨hmask, hjL⟩, hjv⟩
      have hjeq : (⟨p.2, hknown_lt p (List.getElem_mem hk')⟩ : Fin nJ) = j := Fin.ext hjv.symm
      dsimp only [toSol]; rw [hjeq]
      exact ⟨⟨hread_mem p.1 ⟨p.2, hsol_mem⟩, hjL, add_sub_cancel _ _⟩, hmask⟩
    · rintro ⟨⟨hdE, hlL, heq⟩, hmask⟩
      obtain ⟨r, hr1, hr2, hr3⟩ := hread_surj s.v s.i s.d hdE
      have hl_eq : s.l = inst.T (readI r) s.j - readD r := by
        rw [hr2, hr3]; exact eq_sub_of_add_eq' heq
      have hmem_sol : s.j.val ∈ srInstSolSetMasked inst eyMask readBlock readI readD r := by
        simp only [srInstSolSetMasked, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨s.j, ⟨hr2.symm ▸ hmask, by rw [hr1, ← hl_eq]; exact hlL⟩, rfl⟩
      have hmem_k : (r, s.j.val) ∈ known := (hcov r s.j.val).mpr hmem_sol
      obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem hmem_k
      refine List.mem_of_getElem (i := k) (h := by omega) ?_
      rw [hsub_get k hk]
      ext <;> simp [toSol, hkp, hr1, hr2, hr3, hl_eq]
  unfold srKnownToSubSolsBody srKnownToSubSolsSteps
  let initL : List ℤ := [(known.length : ℤ), nJ, ((2 ^ w : ℕ) : ℤ), KNOWN, READ_BLK, READ_I, READ_D, T_TAB, SUB_SOLS]
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega) (by simp only [Expr.cost]; omega)
  let I (k : ℕ) (σ : State) : Prop :=
    k ≤ known.length ∧ (∀ r < 9, σ.loc r = frame initL r) ∧ σ.loc 9 = (k : ℤ) ∧
    Seg σ.mem SUB_SOLS ((subList.take k).flatMap srSolWords) ∧
    (∀ a, a < SUB_SOLS ∨ SUB_SOLS + 5 * known.length ≤ a → σ.mem a = μ a)
  refine Ends.pieceThen (T₁ := known.length * (3 + 1 + 115) + (3 + 1)) (R := I known.length)
    (Ends.whileConst I known.length 115 ?s1 ?r1 ?d1 (by simp [Cond.cost, Expr.cost])) ?_
    (by simp only [Expr.cost]; omega)
  case s1 =>
    refine ⟨Nat.zero_le _, fun r hr => by simp [initL, Function.update_of_ne (by omega : r ≠ 9)],
      by simp, fun i hi => by simp at hi, fun _ _ => rfl⟩
  case r1 =>
    intro k ⟨lock, μk⟩ hk ⟨_, hloc, h9, hseg, hpres⟩
    dsimp only at hloc h9 hseg hpres
    have h0k : lock 0 = (known.length : ℤ) := by simpa [initL, frame] using hloc 0 (by omega)
    have h1k : lock 1 = (nJ : ℤ) := by simpa [initL, frame] using hloc 1 (by omega)
    have h2k : lock 2 = ((2 ^ w : ℕ) : ℤ) := by simpa [initL, frame] using hloc 2 (by omega)
    have h3k : lock 3 = (KNOWN : ℤ) := by simpa [initL, frame] using hloc 3 (by omega)
    have h4k : lock 4 = (READ_BLK : ℤ) := by simpa [initL, frame] using hloc 4 (by omega)
    have h5k : lock 5 = (READ_I : ℤ) := by simpa [initL, frame] using hloc 5 (by omega)
    have h6k : lock 6 = (READ_D : ℤ) := by simpa [initL, frame] using hloc 6 (by omega)
    have h7k : lock 7 = (T_TAB : ℤ) := by simpa [initL, frame] using hloc 7 (by omega)
    have h8k : lock 8 = (SUB_SOLS : ℤ) := by simpa [initL, frame] using hloc 8 (by omega)
    let p := known[k]'hk
    let rF := p.1
    let jF : Fin nJ := ⟨p.2, hknown_lt p (List.getElem_mem hk)⟩
    let vF := readBlock rF; let iF := readI rF; let dF := readD rF
    let tF := inst.T iF jF; let lF := tF - dF
    have hK0 : μk (KNOWN + 2 * k) = (rF.val : ℤ) := by
      rw [hpres _ (by by_contra h; rcases (hdisj (KNOWN + 2 * k) (by omega) (by omega)).1 with h1 | h1 <;> omega)]; exact (hKNOWN k hk).1
    have hK1 : μk (KNOWN + 2 * k + 1) = (jF.val : ℤ) := by
      rw [hpres _ (by by_contra h; rcases (hdisj (KNOWN + 2 * k + 1) (by omega) (by omega)).1 with h1 | h1 <;> omega)]; exact (hKNOWN k hk).2
    have hRBk : μk (READ_BLK + rF.val) = (vF.val : ℤ) := by
      have := rF.isLt
      rw [hpres _ (by by_contra h; rcases (hdisj (READ_BLK + rF.val) (by omega) (by omega)).2.1 with h1 | h1 <;> omega)]; exact hRB rF
    have hRIk : μk (READ_I + rF.val) = (iF.val : ℤ) := by
      have := rF.isLt
      rw [hpres _ (by by_contra h; rcases (hdisj (READ_I + rF.val) (by omega) (by omega)).2.2.1 with h1 | h1 <;> omega)]; exact hRI rF
    have hRDk : μk (READ_D + rF.val) = (dF.val : ℤ) := by
      have := rF.isLt
      rw [hpres _ (by by_contra h; rcases (hdisj (READ_D + rF.val) (by omega) (by omega)).2.2.2.1 with h1 | h1 <;> omega)]; exact hRD rF
    have hij_lt : iF.val * nJ + jF.val < numI * nJ := by
      have := Nat.mul_le_mul_right nJ iF.isLt; rw [Nat.succ_mul] at this; have := jF.isLt; omega
    have hTk : μk (T_TAB + iF.val * nJ + jF.val) = (tF.val : ℤ) := by
      rw [hpres _ (by by_contra h; rcases (hdisj (T_TAB + iF.val * nJ + jF.val) (by omega) (by omega)).2.2.2.2 with h1 | h1 <;> omega)]; exact hT iF jF
    have hk_abs : |(k : ℤ)| = (k : ℤ) := abs_of_nonneg (by positivity)
    have h2k_to0 : ((KNOWN : ℤ) + 2 * (k : ℤ)).toNat = KNOWN + 2 * k := by omega
    have h2k_to1 : ((KNOWN : ℤ) + 2 * (k : ℤ) + 1).toNat = KNOWN + 2 * k + 1 := by omega
    have hrb_to : ((READ_BLK : ℤ) + (rF.val : ℤ)).toNat = READ_BLK + rF.val := by omega
    have hri_to : ((READ_I : ℤ) + (rF.val : ℤ)).toNat = READ_I + rF.val := by omega
    have hrd_to : ((READ_D : ℤ) + (rF.val : ℤ)).toNat = READ_D + rF.val := by omega
    have hT_to : ((T_TAB : ℤ) + (iF.val : ℤ) * (nJ : ℤ) + (jF.val : ℤ)).toNat = T_TAB + iF.val * nJ + jF.val := by
      have : (iF.val : ℤ) * (nJ : ℤ) = ((iF.val * nJ : ℕ) : ℤ) := by push_cast; ring
      omega
    have hiF_abs : |(iF.val : ℤ)| = (iF.val : ℤ) := abs_of_nonneg (by positivity)
    have hnJ_abs : |(nJ : ℤ)| = (nJ : ℤ) := abs_of_nonneg (by positivity)
    have hnJ_le_w : (nJ : ℤ) ≤ lim.word := by
      have : 1 ≤ numI := by have := iF.isLt; omega
      have : nJ ≤ numI * nJ := Nat.le_mul_of_pos_left nJ this
      omega
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h9, h0k]; omega, ?_⟩
    refine sr_setToThen (rF.val : ℤ) ?_
      ⟨by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, h3k, h9, hk_abs, abs_le]; omega,
       by simp [Expr.val, Op.eval, h3k, h9, h2k_to0, hK0]⟩ (by simp only [Expr.cost]; omega)
    set l1 := Function.update lock 10 (rF.val : ℤ)
    refine sr_setToThen (jF.val : ℤ) ?_
      ⟨by simp [l1, Expr.Safe, Expr.val, Op.eval, Limits.Addr, h3k, h9, hk_abs, abs_le]; omega,
       by simp [l1, Expr.val, Op.eval, h3k, h9, h2k_to1, hK1]⟩ (by simp only [Expr.cost]; omega)
    set l2 := Function.update l1 11 (jF.val : ℤ)
    refine sr_setToThen (vF.val : ℤ) ?_
      ⟨by simp [l2, l1, Expr.Safe, Expr.val, Op.eval, Limits.Addr, h4k, abs_le]; have := rF.isLt; omega,
       by simp [l2, l1, Expr.val, Op.eval, h4k, hrb_to, hRBk]⟩ (by simp only [Expr.cost]; omega)
    set l3 := Function.update l2 12 (vF.val : ℤ)
    refine sr_setToThen (iF.val : ℤ) ?_
      ⟨by simp [l3, l2, l1, Expr.Safe, Expr.val, Op.eval, Limits.Addr, h5k, abs_le]; have := rF.isLt; omega,
       by simp [l3, l2, l1, Expr.val, Op.eval, h5k, hri_to, hRIk]⟩ (by simp only [Expr.cost]; omega)
    set l4 := Function.update l3 13 (iF.val : ℤ)
    refine sr_setToThen (dF.val : ℤ) ?_
      ⟨by simp [l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, Limits.Addr, h6k, abs_le]; have := rF.isLt; omega,
       by simp [l4, l3, l2, l1, Expr.val, Op.eval, h6k, hrd_to, hRDk]⟩ (by simp only [Expr.cost]; omega)
    set l5 := Function.update l4 14 (dF.val : ℤ)
    refine sr_setToThen (tF.val : ℤ) ?_
      ⟨by simp [l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, Limits.Addr, h7k, h1k, hiF_abs, hnJ_abs, abs_le]
          have : (iF.val : ℤ) * (nJ : ℤ) = ((iF.val * nJ : ℕ) : ℤ) := by push_cast; ring
          omega,
       by simp [l5, l4, l3, l2, l1, Expr.val, Op.eval, h7k, h1k, hT_to, hTk]⟩ (by simp only [Expr.cost]; omega)
    set l6 := Function.update l5 15 (tF.val : ℤ)
    have ht_lt : tF.val < 2 ^ w := ZMod.val_lt tF
    have hd_lt : dF.val < 2 ^ w := ZMod.val_lt dF
    have hl_val := srCyclicZModSubVal tF dF
    have hl6_15 : l6 15 = (tF.val : ℤ) := by simp [l6]
    have hl6_14 : l6 14 = (dF.val : ℤ) := by simp [l6, l5]
    have hl6_2 : l6 2 = ((2 ^ w : ℕ) : ℤ) := by simp [l6, l5, l4, l3, l2, l1, h2k]
    refine Ends.pieceThen (T₁ := 16) (R := fun σ => σ = ⟨Function.update l6 16 (lF.val : ℤ), μk⟩)
      (Ends.ite 10 (by simp [Cond.Safe, Expr.Safe])
        (fun hlt => by
          have hlt' : tF.val < dF.val := by simp only [Cond.Holds, Expr.val, hl6_15, hl6_14] at hlt; omega
          have hl_eq : (tF.val : ℤ) + ((2 ^ w : ℕ) : ℤ) - (dF.val : ℤ) = (lF.val : ℤ) := by
            dsimp only [lF]; rw [hl_val]; simp only [hlt', ↓reduceIte]; omega
          refine Ends.setLast ?_
            (by simp only [Expr.Safe, Expr.val, Op.eval, hl6_15, hl6_14, hl6_2, abs_le]; refine ⟨⟨trivial, trivial, by omega⟩, trivial, by omega⟩)
            (by simp only [Expr.cost]; omega)
          simp only [Expr.val, Op.eval, hl6_15, hl6_14, hl6_2, hl_eq])
        (fun hge => by
          have hge' : ¬ (tF.val < dF.val) := by simp only [Cond.Holds, Expr.val, hl6_15, hl6_14] at hge; omega
          have hl_eq : (tF.val : ℤ) - (dF.val : ℤ) = (lF.val : ℤ) := by
            dsimp only [lF]; rw [hl_val]; simp only [hge', ↓reduceIte]; omega
          refine Ends.setLast ?_
            (by simp only [Expr.Safe, Expr.val, Op.eval, hl6_15, hl6_14, abs_le]; refine ⟨trivial, trivial, by omega⟩)
            (by simp only [Expr.cost]; omega)
          simp only [Expr.val, Op.eval, hl6_15, hl6_14, hl_eq])
        (by simp [Cond.cost, Expr.cost])) ?_ (by simp only [Expr.cost]; omega)
    rintro _ rfl
    set l7 := Function.update l6 16 (lF.val : ℤ)
    refine sr_setToThen ((SUB_SOLS + 5 * k : ℕ) : ℤ) ?_
      ⟨by simp [l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h8k, h9, hk_abs, abs_le]; omega,
       by simp [l7, l6, l5, l4, l3, l2, l1, Expr.val, Op.eval, h8k, h9]⟩ (by simp only [Expr.cost]; omega)
    set l8 := Function.update l7 17 ((SUB_SOLS + 5 * k : ℕ) : ℤ)
    refine sr_storeToThen (SUB_SOLS + 5 * k) (vF.val : ℤ) ?_
      (by simp [l8, l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val]; omega) (by simp only [Expr.cost]; omega)
    set μ1 := Function.update μk (SUB_SOLS + 5 * k) (vF.val : ℤ)
    refine sr_storeToThen (SUB_SOLS + 5 * k + 1) (iF.val : ℤ) ?_
      (by simp [l8, l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, abs_le]; omega) (by simp only [Expr.cost]; omega)
    set μ2 := Function.update μ1 (SUB_SOLS + 5 * k + 1) (iF.val : ℤ)
    refine sr_storeToThen (SUB_SOLS + 5 * k + 2) (dF.val : ℤ) ?_
      (by simp [l8, l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, abs_le]; omega) (by simp only [Expr.cost]; omega)
    set μ3 := Function.update μ2 (SUB_SOLS + 5 * k + 2) (dF.val : ℤ)
    refine sr_storeToThen (SUB_SOLS + 5 * k + 3) (jF.val : ℤ) ?_
      (by simp [l8, l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, abs_le]; omega) (by simp only [Expr.cost]; omega)
    set μ4 := Function.update μ3 (SUB_SOLS + 5 * k + 3) (jF.val : ℤ)
    refine sr_storeToThen (SUB_SOLS + 5 * k + 4) (lF.val : ℤ) ?_
      (by simp [l8, l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, abs_le]; omega) (by simp only [Expr.cost]; omega)
    set μ5 := Function.update μ4 (SUB_SOLS + 5 * k + 4) (lF.val : ℤ)
    refine Ends.setLast ?_
      (by simp [l8, l7, l6, l5, l4, l3, l2, l1, Expr.Safe, Expr.val, Op.eval, h9, abs_le]; omega) (by simp only [Expr.cost]; omega)
    have htake_s : subList.take (k + 1) = subList.take k ++ [toSol p (List.getElem_mem hk)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, hsub_get k hk]
    have htake_len : (subList.take k).length = k := by rw [List.length_take, hsub_len, Nat.min_eq_left (by omega)]
    refine ⟨by omega,
      fun r hr => by
        dsimp only; rw [Function.update_of_ne (by omega : r ≠ 9)]
        simp [l8, l7, l6, l5, l4, l3, l2, l1,
          Function.update_of_ne (by omega : r ≠ 17), Function.update_of_ne (by omega : r ≠ 16),
          Function.update_of_ne (by omega : r ≠ 15), Function.update_of_ne (by omega : r ≠ 14),
          Function.update_of_ne (by omega : r ≠ 13), Function.update_of_ne (by omega : r ≠ 12),
          Function.update_of_ne (by omega : r ≠ 11), Function.update_of_ne (by omega : r ≠ 10), hloc r hr],
      by simp [l8, l7, l6, l5, l4, l3, l2, l1, Expr.val, Op.eval, h9],
      by rw [htake_s]; simpa [htake_len, μ5, μ4, μ3, μ2, μ1, toSol, vF, iF, dF, jF, lF, tF] using
           seg_append_srSol_gen hseg (toSol p (List.getElem_mem hk)),
      fun a ha => by
        dsimp only [μ5, μ4, μ3, μ2, μ1]
        repeat rw [Function.update_of_ne (by omega)]
        exact hpres a ha⟩
  case d1 =>
    rintro ⟨locf, μf⟩ ⟨_, hloc, h9, hseg, hpres⟩
    dsimp only at hloc h9
    have h0f : locf 0 = (known.length : ℤ) := by simpa [initL, frame] using hloc 0 (by omega)
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h9, h0f],
      ⟨le_rfl, hloc, h9, hseg, hpres⟩⟩
  rintro ⟨locB, μB⟩ ⟨_, hlocB, _, hsegB, hpresB⟩
  have h0B : locB 0 = (known.length : ℤ) := by simpa [initL, frame] using hlocB 0 (by omega)
  refine Ends.setLast ?_ (by simp [Expr.Safe]) (by simp only [Expr.cost]; omega)
  have htake_full : subList.take known.length = subList := by rw [← hsub_len, List.take_length]
  rw [htake_full] at hsegB
  exact ⟨subList, hsub_nd, hsub_cov, hsub_len, by simp [Expr.val, h0B, hsub_len], hsegB, hpresB⟩

/-- **Deliverable 3 — `(r, j) → 5-word SrSol` Output Decoder (`srKnownToSubSols_ends`)**
(trivial mask `eyMask := fun _ _ => true`, with relaxed `hread_mem` for empty `inst.E v i`). -/
theorem srKnownToSubSols_ends {lim : Limits} {Prog : Program}
    {dp nB numI nJ w R KNOWN READ_BLK READ_I READ_D T_TAB SUB_SOLS : ℕ}
    {inst : SrListInst nB numI nJ w} {μ : ℕ → ℤ}
    (readBlock : Fin R → Fin nB) (readI : Fin R → Fin numI) (readD : Fin R → ZMod (2 ^ w))
    (hread_inj : Function.Injective fun r : Fin R => (readBlock r, readI r, readD r))
    (hread_mem : ∀ r : Fin R, (∃ u, u ∈ srInstSolSet inst readBlock readI readD r) →
      readD r ∈ inst.E (readBlock r) (readI r))
    (hread_surj : ∀ (v : Fin nB) (i : Fin numI) (d : ZMod (2 ^ w)),
      d ∈ inst.E v i → ∃ r : Fin R, readBlock r = v ∧ readI r = i ∧ readD r = d)
    (known : List (Fin R × ℕ)) (hnd : known.Nodup)
    (hcov : ∀ r u, (r, u) ∈ known ↔ u ∈ srInstSolSet inst readBlock readI readD r)
    (hKNOWN : ∀ k (hk : k < known.length),
      μ (KNOWN + 2 * k) = ((known[k]'hk).1.val : ℤ) ∧ μ (KNOWN + 2 * k + 1) = ((known[k]'hk).2 : ℤ))
    (hRB : ∀ r : Fin R, μ (READ_BLK + r.val) = ((readBlock r).val : ℤ))
    (hRI : ∀ r : Fin R, μ (READ_I + r.val) = ((readI r).val : ℤ))
    (hRD : ∀ r : Fin R, μ (READ_D + r.val) = ((readD r).val : ℤ))
    (hT : ∀ (i : Fin numI) (j : Fin nJ), μ (T_TAB + i.val * nJ + j.val) = ((inst.T i j).val : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw5 : (5 : ℤ) ≤ lim.word)
    (hQ2_w : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hK_sp : KNOWN + 2 * known.length ≤ lim.space)
    (hRB_sp : READ_BLK + R ≤ lim.space) (hRI_sp : READ_I + R ≤ lim.space) (hRD_sp : READ_D + R ≤ lim.space)
    (hT_sp : T_TAB + numI * nJ ≤ lim.space) (hS_sp : SUB_SOLS + 5 * known.length ≤ lim.space)
    (hdisj : ∀ a, SUB_SOLS ≤ a → a < SUB_SOLS + 5 * known.length →
      (a < KNOWN ∨ KNOWN + 2 * known.length ≤ a) ∧
      (a < READ_BLK ∨ READ_BLK + R ≤ a) ∧ (a < READ_I ∨ READ_I + R ≤ a) ∧
      (a < READ_D ∨ READ_D + R ≤ a) ∧ (a < T_TAB ∨ T_TAB + numI * nJ ≤ a)) :
    Ends lim Prog dp srKnownToSubSolsBody
      ⟨frame [(known.length : ℤ), nJ, ((2 ^ w : ℕ) : ℤ), KNOWN, READ_BLK, READ_I, READ_D, T_TAB, SUB_SOLS], μ⟩
      (srKnownToSubSolsSteps known.length) fun σ =>
        ∃ subList : List (SrSol nB numI nJ w),
          subList.Nodup ∧
          (∀ s, s ∈ subList ↔ s ∈ srListSols inst) ∧
          subList.length = known.length ∧
          σ.loc 0 = (subList.length : ℤ) ∧
          Seg σ.mem SUB_SOLS (subList.flatMap srSolWords) ∧
          (∀ a, a < SUB_SOLS ∨ SUB_SOLS + 5 * known.length ≤ a → σ.mem a = μ a) := by
  have h := srKnownToSubSols_ends_masked (lim := lim) (Prog := Prog) (dp := dp) (inst := inst)
    (fun _ _ => true) readBlock readI readD hread_inj
    (fun r hu => hread_mem r (by simpa [srInstSolSetMasked_true] using hu))
    hread_surj known hnd (fun r u => by simpa [srInstSolSetMasked_true] using hcov r u)
    hKNOWN hRB hRI hRD hT hsw hw5 hQ2_w hK_sp hRB_sp hRI_sp hRD_sp hT_sp hS_sp hdisj
  exact h.mono le_rfl fun σ ⟨subList, hndS, hcovS, hlenS, h0S, hsegS, hpresS⟩ =>
    ⟨subList, hndS, fun s => by simpa using hcovS s, hlenS, h0S, hsegS, hpresS⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Prime-17 Derandomization Light-RAM Driver & Cyclic-Menu Bridge (`ModSrPrime17Derand`)

Re-exports `ModSrPrime17DerandSub` (`SrPrime17DerandWitness`, `srPrime17_derand_exists`,
`srPrime17_derand_exists_of_six_class`, `srPrime17ToPhys`, `srPrime17PointBin`,
`srPrime17PointRow`, `srPrime17LookupRoute`, `srPrime17_cyclicLayout_sound`), and completes
Deliverable 2:

1. **Contiguous Derandomization Arena & 26-Word Descriptor (`SrPrime17DerandArena`,
   `srPrime17DerandCtxList`, `srLoadCtxStmt`, `srLoadCtx_ends`)**:
   Packs all parameters and buffer pointers for the 4 deterministic builders into a single
   26-word descriptor at `DCTX`.
2. **Unified Light-RAM Prime-17 Derandomization Driver (`srPrime17DerandDriverBody`,
   `srPrime17DerandDriverSteps`, `srPrime17DerandDriver_ends`)**:
   Takes a single descriptor pointer `DCTX` in `v 0` and composes:
3. **End-to-End Memory-to-Routing Soundness (`srPrime17DerandDriver_lookupRoute_sound`)**:
   Reads the realized `LOOKUP_TAB` directly out of Light-RAM memory `st.mem` and proves exact
   functional-suffix routing recovery (`srPrime17LookupRoute`) for `srCyclicMenuCallBody`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Contiguous Arena & 26-Word Descriptor Loader -/

/-- Contiguous non-overlapping memory arena for `srPrime17DerandDriverBody`.
All input buffers (including the 26-word descriptor `DCTX`) lie below `CHOICE`;
all output/scratch buffers lie sequentially in `[CHOICE, limSp)`. -/
structure SrPrime17DerandArena (K D M nCand nAnn nPerms nKeys A B hOrd maxS limSp : ℕ) where
  DCTX : ℕ
  TEST_POT : ℕ
  ANN_TAB : ℕ
  S_LEN : ℕ
  S_MEM : ℕ
  CAND_PRE : ℕ
  CAND_SUF : ℕ
  EDGE_TAB : ℕ
  CHOICE : ℕ
  PROJ_STAR : ℕ
  CNT : ℕ
  PERM_PRE : ℕ
  PERM_SUF : ℕ
  CNT_TAB : ℕ
  LOOKUP_TAB : ℕ
  hin_ctx : DCTX + 26 ≤ CHOICE
  hin_pot : TEST_POT + K * D * M ≤ CHOICE
  hin_ann : ANN_TAB + nCand * nAnn ≤ CHOICE
  hin_sl : S_LEN + nKeys ≤ CHOICE
  hin_sm : S_MEM + nKeys * maxS ≤ CHOICE
  hin_cp : CAND_PRE + nPerms * (A * B) ≤ CHOICE
  hin_cs : CAND_SUF + nPerms * (A * B) ≤ CHOICE
  hin_ed : EDGE_TAB + nKeys * (A * B) ≤ CHOICE
  ho1 : CHOICE + K ≤ PROJ_STAR
  ho2 : PROJ_STAR + 1 ≤ CNT
  ho3 : CNT + A ≤ PERM_PRE
  ho4 : PERM_PRE + A * B ≤ PERM_SUF
  ho5 : PERM_SUF + A * B ≤ CNT_TAB
  ho6 : CNT_TAB + nKeys * A ≤ LOOKUP_TAB
  ho7 : LOOKUP_TAB + nKeys * A * hOrd ≤ limSp




/-! ## 2. Deliverable 2: Unified Light-RAM Prime-17 Derandomization Driver -/




/-! ## 3. Memory-to-Routing Soundness Bridge to `srCyclicMenuCallBody` -/



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Unified Prime-17 Input-Table Builder & Modulo Table (`ModSrDerandInputRamPrime17`)

1.
2.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Unified Prime-17 Input-Table Builder (`srBuildPrime17InputsBody`) -/

/-- Non-overlapping scratch/source layout for `srBuildPrime17InputsBody` feeding
`ar : SrPrime17DerandArena`. All source tables (`ICTX`, `OFF`, `WT`, `PROJ_MAT`, `VEC_TAB`,
`INC_SRC`, `CAND_PERM`) lie below `ar.TEST_POT`, and all 7 target tables plus `(DIV_B, MOD_B)`
lie sequentially below `ar.CHOICE` so `ar.DCTX` and `[ar.CHOICE, limSp)` are preserved. -/
structure SrPrime17InputArena
    {K D M nCand nAnn nPerms nKeys A B hOrd maxS limSp : ℕ}
    (ar : SrPrime17DerandArena K D M nCand nAnn nPerms nKeys A B hOrd maxS limSp)
    (histLen dIn dOut : ℕ) where
  ICTX : ℕ
  OFF : ℕ
  WT : ℕ
  PROJ_MAT : ℕ
  VEC_TAB : ℕ
  INC_SRC : ℕ
  CAND_PERM : ℕ
  DIV_B : ℕ
  MOD_B : ℕ
  hro_ictx : ICTX + 29 ≤ ar.TEST_POT
  hro_dctx : ar.DCTX + 26 ≤ ar.TEST_POT
  hro_off : OFF + histLen + 1 ≤ ar.TEST_POT
  hro_wt : WT + K * D * M * histLen ≤ ar.TEST_POT
  hro_proj : PROJ_MAT + nCand * dIn * dOut ≤ ar.TEST_POT
  hro_vec : VEC_TAB + nAnn * dOut ≤ ar.TEST_POT
  hro_inc : INC_SRC + nKeys * (A * B) ≤ ar.TEST_POT
  hro_cperm : CAND_PERM + nPerms * (A * B) ≤ ar.TEST_POT
  ht1 : ar.TEST_POT + K * D * M ≤ ar.ANN_TAB
  ht2 : ar.ANN_TAB + nCand * nAnn ≤ ar.S_LEN
  ht3 : ar.S_LEN + nKeys ≤ ar.S_MEM
  ht4 : ar.S_MEM + nKeys * maxS ≤ ar.EDGE_TAB
  ht5 : ar.EDGE_TAB + nKeys * (A * B) ≤ DIV_B
  ht6 : DIV_B + A * B ≤ MOD_B
  ht7 : MOD_B + A * B ≤ ar.CAND_PRE
  ht8 : ar.CAND_PRE + nPerms * (A * B) ≤ ar.CAND_SUF
  ht9 : ar.CAND_SUF + nPerms * (A * B) ≤ ar.CHOICE






/-! ## 2. Division-Free Modulo Table Builder (`srBuildModTabBody`) -/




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
# Hub split, bin wrapper: the scatter-add loop (`ModSr2HubBinScatter`)

Part of `sr2hb_binLib` (R3 bin wrapper). After the menu call has written the answers of the bin's
queries into its own answer block `ANS`, the wrapper adds answer `q` into the tally slot
`qR q · nPools + orig (qP q)` (`RAW_T + 2·slot`, two words). This file proves that loop
(`sr2hbBScatter`) once, for abstract tables, so it survives changes of the bin format:

* `sr2hbB_scatter_step`: one round, on concrete values;
* `sr2hbB_scatter_ends`: the whole loop. Pre: the tally holds `raw`, answers are nonnegative
  (slots may repeat), `0 ≤ raw` and `raw + V ≤ word` where
  `V = Σ_q single (slot q) (ans q)`; post: the tally holds `raw + V`, nothing outside the tally
  block changed, locals other than `57, 58` unchanged.

Locals: `50` RAW_T, `51` nPools, `52` nQ, `53` Q_READ, `54` Q_POOL, `55` ANS, `56` OP (pool map
table), `57` q, `58` target address.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Partial sum `Σ_{i < b} f i` over `Fin m` (local copy of `sr2plpPartial`). -/
def sr2hbBPartial {α : Type*} [AddCommMonoid α] {m : ℕ} (f : Fin m → α) (b : ℕ) : α :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < b), f i

lemma sr2hbBPartial_zero {α : Type*} [AddCommMonoid α] {m : ℕ} (f : Fin m → α) :
    sr2hbBPartial f 0 = 0 := by
  simp [sr2hbBPartial]

lemma sr2hbBPartial_succ {α : Type*} [AddCommMonoid α] {m : ℕ} (f : Fin m → α) (b : Fin m) :
    sr2hbBPartial f (b.val + 1) = sr2hbBPartial f b.val + f b := by
  unfold sr2hbBPartial
  have hset : Finset.univ.filter (fun i : Fin m => i.val < b.val + 1) =
      insert b (Finset.univ.filter (fun i : Fin m => i.val < b.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | h) <;> omega
  rw [hset, Finset.sum_insert (by simp), add_comm]

lemma sr2hbBPartial_full {α : Type*} [AddCommMonoid α] {m : ℕ} (f : Fin m → α) :
    sr2hbBPartial f m = ∑ i, f i := by
  unfold sr2hbBPartial
  congr 1
  ext i
  simp

lemma sr2hbBPartial_bounds {m Q : ℕ} (f : Fin m → Fin Q → ℤ × ℤ)
    (hf : ∀ i q, 0 ≤ (f i q).1 ∧ 0 ≤ (f i q).2) (k : ℕ) (q : Fin Q) :
    0 ≤ (sr2hbBPartial f k q).1 ∧ 0 ≤ (sr2hbBPartial f k q).2 ∧
      (sr2hbBPartial f k q).1 ≤ ((∑ i, f i) q).1 ∧ (sr2hbBPartial f k q).2 ≤ ((∑ i, f i) q).2 := by
  unfold sr2hbBPartial
  simp only [Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
  refine ⟨Finset.sum_nonneg fun i _ => (hf i q).1, Finset.sum_nonneg fun i _ => (hf i q).2,
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => (hf i q).1,
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => (hf i q).2⟩

/-- One round of the scatter loop. -/
def sr2hbBScatterBody : Stmt :=
  .set 58 (v 50 +' k 2 *' (M (v 53 +' v 57) *' v 51 +' M (v 56 +' M (v 54 +' v 57)))) ;;
  .store (v 58) (M (v 58) +' M (v 55 +' k 2 *' v 57)) ;;
  .store (v 58 +' k 1) (M (v 58 +' k 1) +' M (v 55 +' k 2 *' v 57 +' k 1)) ;;
  .set 57 (v 57 +' k 1)

/-- The scatter loop: `for q < nQ: tally[slot q] += ans q`. -/
def sr2hbBScatter : Stmt :=
  .set 57 (k 0) ;; .while (v 57 <' v 52) sr2hbBScatterBody

lemma sr2hbB_scatter_step {lim : Limits} {P : Program} {d : ℕ} (l m : ℕ → ℤ)
    (RAW_T nPools QR QP ANS OP i rq pq og sl : ℕ) (c1 c2 x1 x2 : ℤ)
    (h50 : l 50 = RAW_T) (h51 : l 51 = nPools) (h53 : l 53 = QR) (h54 : l 54 = QP)
    (h55 : l 55 = ANS) (h56 : l 56 = OP) (h57 : l 57 = i)
    (hrq : m (QR + i) = rq) (hpq : m (QP + i) = pq) (hog : m (OP + pq) = og)
    (hsl : sl = rq * nPools + og)
    (ha1 : m (ANS + 2 * i) = x1) (ha2 : m (ANS + 2 * i + 1) = x2)
    (hc1 : m (RAW_T + 2 * sl) = c1) (hc2 : m (RAW_T + 2 * sl + 1) = c2)
    (hne : ANS + 2 * i + 1 ≠ RAW_T + 2 * sl)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw2 : (2 : ℤ) ≤ lim.word)
    (hA : RAW_T + 2 * sl + 1 < lim.space) (hQR : QR + i < lim.space) (hQP : QP + i < lim.space)
    (hOP : OP + pq < lim.space) (hANS : ANS + 2 * i + 1 < lim.space)
    (hx1 : |c1 + x1| ≤ lim.word) (hx2 : |c2 + x2| ≤ lim.word) :
    Ends lim P d sr2hbBScatterBody ⟨l, m⟩ 51 (fun σ =>
      σ.loc = Function.update (Function.update l 58 ((RAW_T + 2 * sl : ℕ) : ℤ)) 57 ((i : ℤ) + 1) ∧
      σ.mem = Function.update (Function.update m (RAW_T + 2 * sl) (c1 + x1))
        (RAW_T + 2 * sl + 1) (c2 + x2)) := by
  have hog_le : og ≤ sl := by rw [hsl]; omega
  have hrq_le : rq * nPools ≤ sl := by rw [hsl]; omega
  have hsp0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  have hx1' := abs_le.mp hx1
  have hx2' := abs_le.mp hx2
  have hne1 : RAW_T + 2 * sl + 1 ≠ RAW_T + 2 * sl := by omega
  have hp0 : (0 : ℤ) ≤ (rq : ℤ) * (nPools : ℤ) := by positivity
  have hp1 : (rq : ℤ) * (nPools : ℤ) + og = sl := by rw [hsl]; push_cast; ring
  unfold sr2hbBScatterBody
  refine Ends.seq 19 32 ?_ (by omega)
  have eA : ((RAW_T : ℤ) + 2 * ((rq : ℤ) * (nPools : ℤ) + (og : ℤ))) = ((RAW_T + 2 * sl : ℕ) : ℤ) := by
    rw [hsl]; push_cast; ring
  refine Ends.set ?_ (by simp) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, h50, h51, h53, h54, h56, h57,
      toNat_natCast_add_natCast, hrq, hpq, hog, Limits.Addr]
    simp only [abs_le, true_and]
    constructorm* _ ∧ _ <;> omega
  · have hv1 : ((RAW_T : ℤ) + 2 * (sl : ℤ)) = ((RAW_T + 2 * sl : ℕ) : ℤ) := by push_cast; ring
    have hv2 : ((ANS : ℤ) + 2 * (i : ℤ)) = ((ANS + 2 * i : ℕ) : ℤ) := by push_cast; ring
    have hv3 : ((RAW_T + 2 * sl : ℕ) : ℤ) + 1 = ((RAW_T + 2 * sl + 1 : ℕ) : ℤ) := by push_cast; ring
    have hv4 : ((ANS + 2 * i : ℕ) : ℤ) + 1 = ((ANS + 2 * i + 1 : ℕ) : ℤ) := by push_cast; ring
    simp only [Expr.val, Op.eval, h50, h51, h53, h54, h56, h57, toNat_natCast_add_natCast, hrq,
      hpq, hog, hp1, Nat.cast_ofNat, hv1]
    refine Ends.seq 11 21 ?_ (by omega)
    refine Ends.store ?_ ?_ ?_ (by simp) ?_
    · trivial
    · light_norm [h55, h57, hv2, Int.toNat_natCast, hc1, ha1, Limits.Addr, abs_le]
      constructorm* _ ∧ _ <;> omega
    · light_norm [Limits.Addr]; omega
    · light_norm [h55, h57, hv2, Int.toNat_natCast, hc1, ha1]
      refine Ends.seq 17 4 ?_ (by omega)
      refine Ends.store ?_ ?_ ?_ (by simp) ?_
      · light_norm [hv3, abs_le]; constructorm* _ ∧ _ <;> omega
      · light_norm [hv3, hv4, h55, h57, hv2, Int.toNat_natCast, Limits.Addr, abs_le, hne1, hne,
          hc2, ha2]
        constructorm* _ ∧ _ <;> omega
      · light_norm [hv3, Limits.Addr]; omega
      · light_norm [hv3, hv4, h55, h57, hv2, Int.toNat_natCast, hne1, hne, hc2, ha2]
        refine Ends.set (by light_norm [abs_le]; constructorm* _ ∧ _ <;> omega) (by simp) ?_
        light_norm [h57]

/-- **Scatter-add loop.** Duplicate slots are allowed; answers are nonnegative, so every
intermediate tally value lies between `raw` and `raw + V`. -/
theorem sr2hbB_scatter_ends {lim : Limits} {P : Program} {d : ℕ} (loc μ : ℕ → ℤ)
    {RAW_T nPools nQ QR QP ANS OP S : ℕ} (qR qP : Fin nQ → ℕ) (orig : ℕ → ℕ)
    (ans : Fin nQ → ℤ × ℤ) (slot : Fin nQ → Fin S) (raw : Fin S → ℤ × ℤ)
    (h50 : loc 50 = RAW_T) (h51 : loc 51 = nPools) (h52 : loc 52 = nQ) (h53 : loc 53 = QR)
    (h54 : loc 54 = QP) (h55 : loc 55 = ANS) (h56 : loc 56 = OP)
    (hslot : ∀ q, (slot q).val = qR q * nPools + orig (qP q))
    (hQ : ∀ q : Fin nQ, μ (QR + q.val) = qR q ∧ μ (QP + q.val) = qP q ∧
      μ (OP + qP q) = orig (qP q) ∧ μ (ANS + 2 * q.val) = (ans q).1 ∧
      μ (ANS + 2 * q.val + 1) = (ans q).2)
    (hraw : ∀ s : Fin S, μ (RAW_T + 2 * s.val) = (raw s).1 ∧
      μ (RAW_T + 2 * s.val + 1) = (raw s).2)
    (hout : ∀ q : Fin nQ, ∀ c ∈ [QR + q.val, QP + q.val, OP + qP q, ANS + 2 * q.val,
      ANS + 2 * q.val + 1], c < RAW_T ∨ RAW_T + 2 * S ≤ c)
    (hsp : ∀ q : Fin nQ, RAW_T + 2 * S ≤ lim.space ∧ QR + q.val < lim.space ∧
      QP + q.val < lim.space ∧ OP + qP q < lim.space ∧ ANS + 2 * q.val + 1 < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw2 : (2 : ℤ) ≤ lim.word)
    (hnn : ∀ q, 0 ≤ (ans q).1 ∧ 0 ≤ (ans q).2)
    (hpre : ∀ s, 0 ≤ (raw s).1 ∧ 0 ≤ (raw s).2 ∧
      (raw s + (∑ q, (Pi.single (slot q) (ans q) : Fin S → ℤ × ℤ)) s).1 ≤ lim.word ∧
      (raw s + (∑ q, (Pi.single (slot q) (ans q) : Fin S → ℤ × ℤ)) s).2 ≤ lim.word) :
    Ends lim P d sr2hbBScatter ⟨loc, μ⟩ (55 * nQ + 6) (fun σ =>
      (∀ s : Fin S,
        σ.mem (RAW_T + 2 * s.val) = (raw s + (∑ q, (Pi.single (slot q) (ans q) : Fin S → ℤ × ℤ)) s).1 ∧
        σ.mem (RAW_T + 2 * s.val + 1) =
          (raw s + (∑ q, (Pi.single (slot q) (ans q) : Fin S → ℤ × ℤ)) s).2) ∧
      (∀ a, (a < RAW_T ∨ RAW_T + 2 * S ≤ a) → σ.mem a = μ a) ∧
      (∀ y, y ≠ 57 → y ≠ 58 → σ.loc y = loc y)) := by
  classical
  set F : Fin nQ → Fin S → ℤ × ℤ := fun q => Pi.single (slot q) (ans q) with hF
  have hFnn : ∀ q s, 0 ≤ (F q s).1 ∧ 0 ≤ (F q s).2 := by
    intro q s
    simp only [hF, Pi.single_apply]
    split_ifs
    · exact hnn q
    · simp
  let I : ℕ → State → Prop := fun i σ =>
    σ.loc 57 = i ∧ (∀ y, y ≠ 57 → y ≠ 58 → σ.loc y = loc y) ∧
    (∀ s : Fin S, σ.mem (RAW_T + 2 * s.val) = (raw s + sr2hbBPartial F i s).1 ∧
       σ.mem (RAW_T + 2 * s.val + 1) = (raw s + sr2hbBPartial F i s).2) ∧
    (∀ a, (a < RAW_T ∨ RAW_T + 2 * S ≤ a) → σ.mem a = μ a)
  unfold sr2hbBScatter
  refine Ends.seq 2 (55 * nQ + 4) ?_ (by omega)
  refine Ends.set (by light_norm; omega) (by simp) ?_
  refine Ends.whileConst I nQ 51 ?_ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
  · refine ⟨by simp, fun y hy _ => by simp [Function.update_of_ne hy], fun s => ?_,
      fun a _ => rfl⟩
    simpa [sr2hbBPartial_zero] using hraw s
  · rintro i ⟨l, m⟩ hi ⟨hl57, hlo, hmem, hrest⟩
    simp only at hl57 hlo hmem hrest
    let q0 : Fin nQ := ⟨i, hi⟩
    obtain ⟨hqr, hqp, hop, ha1, ha2⟩ := hQ q0
    obtain ⟨hspS, hspR, hspP, hspO, hspA⟩ := hsp q0
    have ho := hout q0
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at ho
    obtain ⟨oR, oP, oO, oA1, oA2⟩ := ho
    have hsl := (slot q0).isLt
    have hq0 : q0.val = i := rfl
    have hsucc := sr2hbBPartial_succ F q0
    have hFq0 : F q0 (slot q0) = ans q0 := by simp [hF]
    obtain ⟨hr1, hr2⟩ := hmem (slot q0)
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hpre (slot q0)
    obtain ⟨_, _, hb1, hb2⟩ := sr2hbBPartial_bounds F hFnn (i + 1) (slot q0)
    have hnx := hnn q0
    have e1 : (raw (slot q0) + sr2hbBPartial F (i + 1) (slot q0)).1 =
        (raw (slot q0) + sr2hbBPartial F i (slot q0)).1 + (ans q0).1 := by
      rw [show i + 1 = q0.val + 1 from rfl, hsucc, Pi.add_apply, hFq0]
      simp only [Prod.fst_add]; ring
    have e2 : (raw (slot q0) + sr2hbBPartial F (i + 1) (slot q0)).2 =
        (raw (slot q0) + sr2hbBPartial F i (slot q0)).2 + (ans q0).2 := by
      rw [show i + 1 = q0.val + 1 from rfl, hsucc, Pi.add_apply, hFq0]
      simp only [Prod.snd_add]; ring
    have hx1 : |(raw (slot q0) + sr2hbBPartial F i (slot q0)).1 + (ans q0).1| ≤ lim.word := by
      rw [← e1, abs_le]
      simp only [Prod.fst_add, Pi.add_apply] at hp3 hb1 ⊢
      obtain ⟨b0, _⟩ := sr2hbBPartial_bounds F hFnn (i + 1) (slot q0)
      constructor <;> linarith
    have hx2 : |(raw (slot q0) + sr2hbBPartial F i (slot q0)).2 + (ans q0).2| ≤ lim.word := by
      rw [← e2, abs_le]
      simp only [Prod.snd_add, Pi.add_apply] at hp4 hb2 ⊢
      obtain ⟨_, b0, _⟩ := sr2hbBPartial_bounds F hFnn (i + 1) (slot q0)
      constructor <;> linarith
    refine ⟨by light_norm, by light_norm; rw [hl57, hlo 52 (by omega) (by omega), h52]; exact_mod_cast hi, ?_⟩
    have hstep := sr2hbB_scatter_step (P := P) (d := d) l m RAW_T nPools QR QP ANS OP i (qR q0)
      (qP q0) (orig (qP q0)) (slot q0).val _ _ (ans q0).1 (ans q0).2
      (by rw [hlo 50 (by omega) (by omega), h50]) (by rw [hlo 51 (by omega) (by omega), h51])
      (by rw [hlo 53 (by omega) (by omega), h53]) (by rw [hlo 54 (by omega) (by omega), h54])
      (by rw [hlo 55 (by omega) (by omega), h55]) (by rw [hlo 56 (by omega) (by omega), h56]) hl57
      (by rw [hrest _ oR]; exact hqr) (by rw [hrest _ oP]; exact hqp)
      (by rw [hrest _ oO]; exact hop) (hslot q0)
      (by rw [hrest _ oA1]; exact ha1) (by rw [hrest _ oA2]; exact ha2)
      hr1 hr2 (by omega) hsw hw2 (by omega) hspR hspP hspO hspA hx1 hx2
    refine hstep.mono le_rfl ?_
    rintro ⟨l', m'⟩ ⟨hl', hm'⟩
    simp only at hl' hm'
    subst hl' hm'
    refine ⟨by simp, fun y h1 h2 => ?_, fun s => ?_, fun a ha => ?_⟩
    · simp [Function.update_of_ne h1, Function.update_of_ne h2, hlo y h1 h2]
    · by_cases hs : s = slot q0
      · subst hs
        rw [e1, e2]
        simp [q0]
      · have hs' : (s.val ≠ (slot q0).val) := fun h => hs (Fin.ext h)
        have hF0 : F q0 s = 0 := by simp only [hF]; exact Pi.single_eq_of_ne hs _
        rw [show i + 1 = q0.val + 1 from rfl, hsucc]
        simp only [Function.update_apply, Pi.add_apply, hF0, add_zero]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact hmem s
    · simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega)]
      exact hrest a ha
  · rintro ⟨l, m⟩ ⟨hl57, hlo, hmem, hrest⟩
    simp only at hl57 hlo hmem hrest
    refine ⟨by light_norm, by light_norm; rw [hl57, hlo 52 (by omega) (by omega), h52]; simp, ?_,
      hrest, hlo⟩
    intro s
    have := hmem s
    rwa [sr2hbBPartial_full] at this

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
# Hub split, bin wrapper: menu call + scatter (`ModSr2HubBinWrap`)

The bin callee body `sr2hbBWrapBody`: it runs `srCyclicMenuCallBody` on its 49 frame words
(answers into the bin's own `RAW_OUT` block, frame word 42), then reads the context cells below
`ROW_QUOT` (frame word 25): `ROW_QUOT − 1` the tally `RAW_OUT` base, `ROW_QUOT − 2` `nPools`,
`ROW_QUOT − 3` the pool map table `ORIG_POOL`, and scatters answer `q` into tally slot
`Q_READ[q]·nPools + ORIG_POOL[Q_POOL[q]]` (`sr2hbBScatter`).

`sr2hbB_wrap_ends` is format-independent: it takes the menu call's `Ends` as a hypothesis.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The bin callee body. -/
def sr2hbBWrapBody (iPack iIP iExtract : ℕ) : Stmt :=
  srCyclicMenuCallBody iPack iIP iExtract ;;
  .set 50 (M (v 25 -' k 1)) ;;
  .set 51 (M (v 25 -' k 2)) ;;
  .set 56 (M (v 25 -' k 3)) ;;
  .set 52 (v 43) ;;
  .set 53 (v 44) ;;
  .set 54 (v 45) ;;
  .set 55 (v 42) ;;
  sr2hbBScatter ;;
  .set 0 (k 0)

lemma sr2hbB_menu_assigns (iPack iIP iExtract : ℕ) :
    (srCyclicMenuCallBody iPack iIP iExtract).assigns = [49, 49, 0] := by
  simp [srCyclicMenuCallBody]

/-- **Bin wrapper, generic.** -/
theorem sr2hbB_wrap_ends {lim : Limits} {P : Program} {d iPack iIP iExtract : ℕ}
    (words : List ℤ) (μ : ℕ → ℤ) {Tm ROW_QUOT ANS nQ QR QP RAW_T nPools OP S : ℕ}
    (hw25 : words.getD 25 0 = ROW_QUOT) (hw42 : words.getD 42 0 = ANS)
    (hw43 : words.getD 43 0 = nQ) (hw44 : words.getD 44 0 = QR) (hw45 : words.getD 45 0 = QP)
    (qR qP : Fin nQ → ℕ) (orig : ℕ → ℕ) (ans : Fin nQ → ℤ × ℤ) (slot : Fin nQ → Fin S)
    (raw : Fin S → ℤ × ℤ)
    (hMenu : Ends lim P d (srCyclicMenuCallBody iPack iIP iExtract) ⟨frame words, μ⟩ Tm
      (fun σ => σ.loc 0 = (nQ : ℤ) ∧
        (∀ q : Fin nQ, σ.mem (ANS + 2 * q.val) = (ans q).1 ∧
          σ.mem (ANS + 2 * q.val + 1) = (ans q).2) ∧
        (∀ a, a < ROW_QUOT → σ.mem a = μ a)))
    (hctx : 3 ≤ ROW_QUOT ∧ μ (ROW_QUOT - 1) = RAW_T ∧ μ (ROW_QUOT - 2) = nPools ∧
      μ (ROW_QUOT - 3) = OP)
    (hslot : ∀ q, (slot q).val = qR q * nPools + orig (qP q))
    (hQ : ∀ q : Fin nQ, μ (QR + q.val) = qR q ∧ μ (QP + q.val) = qP q ∧
      μ (OP + qP q) = orig (qP q))
    (hraw : ∀ s : Fin S, μ (RAW_T + 2 * s.val) = (raw s).1 ∧
      μ (RAW_T + 2 * s.val + 1) = (raw s).2)
    (htab : ∀ q : Fin nQ, ∀ c ∈ [QR + q.val, QP + q.val, OP + qP q],
      c < ROW_QUOT ∧ (c < RAW_T ∨ RAW_T + 2 * S ≤ c))
    (hRT : RAW_T + 2 * S ≤ ROW_QUOT) (hANS : ROW_QUOT ≤ ANS)
    (hANSsp : ANS + 2 * nQ ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw3 : (3 : ℤ) ≤ lim.word)
    (hnn : ∀ q, 0 ≤ (ans q).1 ∧ 0 ≤ (ans q).2)
    (hpre : ∀ s, 0 ≤ (raw s).1 ∧ 0 ≤ (raw s).2 ∧
      (raw s + (∑ q, (Pi.single (slot q) (ans q) : Fin S → ℤ × ℤ)) s).1 ≤ lim.word ∧
      (raw s + (∑ q, (Pi.single (slot q) (ans q) : Fin S → ℤ × ℤ)) s).2 ≤ lim.word) :
    Ends lim P d (sr2hbBWrapBody iPack iIP iExtract) ⟨frame words, μ⟩ (Tm + 55 * nQ + 40)
      (fun σ =>
        (∀ s : Fin S,
          σ.mem (RAW_T + 2 * s.val) =
            (raw s + (∑ q, (Pi.single (slot q) (ans q) : Fin S → ℤ × ℤ)) s).1 ∧
          σ.mem (RAW_T + 2 * s.val + 1) =
            (raw s + (∑ q, (Pi.single (slot q) (ans q) : Fin S → ℤ × ℤ)) s).2) ∧
        (∀ a, a < ROW_QUOT → (a < RAW_T ∨ RAW_T + 2 * S ≤ a) → σ.mem a = μ a)) := by
  obtain ⟨h3, hc1, hc2, hc3⟩ := hctx
  have hRQsp : ROW_QUOT ≤ lim.space := by omega
  unfold sr2hbBWrapBody
  refine Ends.seq Tm (55 * nQ + 40) ?_ (by omega)
  refine (hMenu.keeping).mono le_rfl ?_
  rintro ⟨l1, m1⟩ ⟨⟨_, hans, hpres⟩, hkeep⟩
  simp only at hans hpres hkeep
  rw [sr2hbB_menu_assigns] at hkeep
  have hl : ∀ y, y ≠ 49 → y ≠ 0 → l1 y = words.getD y 0 := fun y h1 h2 => by
    rw [hkeep y (by simp [h1, h2])]; rfl
  have e1 : ((ROW_QUOT : ℤ) - 1) = ((ROW_QUOT - 1 : ℕ) : ℤ) := by omega
  have e2 : ((ROW_QUOT : ℤ) - 2) = ((ROW_QUOT - 2 : ℕ) : ℤ) := by omega
  have e3 : ((ROW_QUOT : ℤ) - 3) = ((ROW_QUOT - 3 : ℕ) : ℤ) := by omega
  have m1a : m1 (ROW_QUOT - 1) = RAW_T := by rw [hpres _ (by omega), hc1]
  have m1b : m1 (ROW_QUOT - 2) = nPools := by rw [hpres _ (by omega), hc2]
  have m1c : m1 (ROW_QUOT - 3) = OP := by rw [hpres _ (by omega), hc3]
  have l25 := hl 25 (by omega) (by omega)
  have l42 := hl 42 (by omega) (by omega)
  have l43 := hl 43 (by omega) (by omega)
  have l44 := hl 44 (by omega) (by omega)
  have l45 := hl 45 (by omega) (by omega)
  rw [hw25] at l25; rw [hw42] at l42; rw [hw43] at l43; rw [hw44] at l44; rw [hw45] at l45
  refine Ends.seq 5 (55 * nQ + 35) ?_ (by omega)
  refine Ends.set (by light_norm [l25, e1, Limits.Addr, abs_le]; omega) (by simp) ?_
  refine Ends.seq 5 (55 * nQ + 30) ?_ (by omega)
  refine Ends.set (by light_norm [l25, e2, Limits.Addr, abs_le]; omega) (by simp) ?_
  refine Ends.seq 5 (55 * nQ + 25) ?_ (by omega)
  refine Ends.set (by light_norm [l25, e3, Limits.Addr, abs_le]; omega) (by simp) ?_
  refine Ends.seq 2 (55 * nQ + 23) ?_ (by omega)
  refine Ends.set (by light_norm) (by simp) ?_
  refine Ends.seq 2 (55 * nQ + 21) ?_ (by omega)
  refine Ends.set (by light_norm) (by simp) ?_
  refine Ends.seq 2 (55 * nQ + 19) ?_ (by omega)
  refine Ends.set (by light_norm) (by simp) ?_
  refine Ends.seq 2 (55 * nQ + 17) ?_ (by omega)
  refine Ends.set (by light_norm) (by simp) ?_
  light_norm [l25, e1, e2, e3, Int.toNat_natCast, m1a, m1b, m1c, l42, l43, l44, l45]
  refine Ends.seq (55 * nQ + 6) 2 ?_ (by omega)
  have htab' : ∀ q : Fin nQ, (QR + q.val < ROW_QUOT ∧ (QR + q.val < RAW_T ∨ RAW_T + 2 * S ≤ QR + q.val)) ∧
      (QP + q.val < ROW_QUOT ∧ (QP + q.val < RAW_T ∨ RAW_T + 2 * S ≤ QP + q.val)) ∧
      (OP + qP q < ROW_QUOT ∧ (OP + qP q < RAW_T ∨ RAW_T + 2 * S ≤ OP + qP q)) := fun q => by
    have h := htab q
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
    exact h
  refine (sr2hbB_scatter_ends (P := P) (d := d) (RAW_T := RAW_T) (nPools := nPools) (QR := QR)
    (QP := QP) (ANS := ANS) (OP := OP) _ m1 qR qP orig ans slot raw
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) hslot ?_ ?_ ?_ ?_ hsw (by omega) hnn hpre).mono le_rfl ?_
  · intro q
    obtain ⟨⟨t1, _⟩, ⟨t2, _⟩, ⟨t3, _⟩⟩ := htab' q
    obtain ⟨q1, q2, q3⟩ := hQ q
    exact ⟨by rw [hpres _ t1, q1], by rw [hpres _ t2, q2], by rw [hpres _ t3, q3], (hans q).1,
      (hans q).2⟩
  · intro s
    have hs := s.isLt
    rw [hpres _ (by omega), hpres _ (by omega)]
    exact hraw s
  · intro q c hc
    obtain ⟨⟨_, o1⟩, ⟨_, o2⟩, ⟨_, o3⟩⟩ := htab' q
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact o1
    · exact o2
    · exact o3
    · right; omega
    · right; omega
  · intro q
    obtain ⟨⟨t1, _⟩, ⟨t2, _⟩, ⟨t3, _⟩⟩ := htab' q
    have := q.isLt
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨l3, m3⟩ ⟨hm3, hrest, _⟩
    refine Ends.set (by light_norm; omega) (by simp) ?_
    refine ⟨hm3, fun a ha hout => ?_⟩
    simp only at hrest ⊢
    rw [hrest a hout, hpres a ha]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Prime-17 Source-Table Builders 5–6 & Unified 6-Table Generator (`ModSrPrime17SrcRamTabs`)

Completes Deliverable 1:
1. **Source-Table Builder 5: `INC_SRC` (`srBuildIncSrcBody`, `srBuildIncSrcSteps`, `srBuildIncSrc_ends`)**:
   Materializes `INC_SRC[k * AB + x] = if x ∈ srCsrKeySet keyOff keyRow k then 1 else 0`
   directly from CSR `(KEY_OFF, KEY_ROW)` in `O(nKeys * AB + nKeys * maxS)` Light-RAM steps.
2. **Source-Table Builder 6: `CAND_PERM` (`srBuildCandPermBody`, `srBuildCandPermSteps`, `srBuildCandPerm_ends`)**:
   Division-free affine permutation generator materializing `CAND_PERM[p * AB + x] = (a_p * x + b_p) % AB`
   matching `srAffinePerm` in `O(nPerms * AB)` Light-RAM steps.
3.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Source-Table Builder 5: `INC_SRC` from CSR `(KEY_OFF, KEY_ROW)` -/






/-! ## 2. Source-Table Builder 6: `CAND_PERM` from `(PERM_A, PERM_B)` -/




/-! ## 3. Deliverable 1: Unified 6-Table Generator (`srBuildPrime17SrcTablesBody`) -/

/-- Non-overlapping raw-parameter and scratch arena for `srBuildPrime17SrcTablesBody` feeding
`iar : SrPrime17InputArena ar (mF + mO) dIn dOut`. All raw parameter buffers (`SCTX`, `MASK_F`,
`MASK_O`, `WT_F`, `WT_O`, `KEY_OFF`, `KEY_ROW`, `PERM_A`, `PERM_B`) as well as `iar.ICTX` and
`ar.DCTX` lie below `iar.OFF`, and the 6 generated source tables lie sequentially in
`[iar.OFF, ar.TEST_POT)`. -/
structure SrPrime17SrcArena
    {K D M nCand nAnn nPerms nKeys A B hOrd maxS limSp mF mO dIn dOut : ℕ}
    {ar : SrPrime17DerandArena K D M nCand nAnn nPerms nKeys A B hOrd maxS limSp}
    (iar : SrPrime17InputArena ar (mF + mO) dIn dOut)
    (totalEdges : ℕ) where
  SCTX : ℕ
  MASK_F : ℕ
  MASK_O : ℕ
  WT_F : ℕ
  WT_O : ℕ
  KEY_OFF : ℕ
  KEY_ROW : ℕ
  PERM_A : ℕ
  PERM_B : ℕ
  hro_sctx : SCTX + 25 ≤ iar.OFF
  hro_ictx : iar.ICTX + 29 ≤ iar.OFF
  hro_dctx : ar.DCTX + 26 ≤ iar.OFF
  hro_mf : MASK_F + mF ≤ iar.OFF
  hro_mo : MASK_O + mO ≤ iar.OFF
  hro_wtf : WT_F + D * M * mF ≤ iar.OFF
  hro_wto : WT_O + D * M * mO ≤ iar.OFF
  hro_ko : KEY_OFF + nKeys + 1 ≤ iar.OFF
  hro_kr : KEY_ROW + totalEdges ≤ iar.OFF
  hro_pa : PERM_A + nPerms ≤ iar.OFF
  hro_pb : PERM_B + nPerms ≤ iar.OFF
  hs1 : iar.OFF + (mF + mO) + 1 ≤ iar.WT
  hs2 : iar.WT + K * D * M * (mF + mO) ≤ iar.PROJ_MAT
  hs3 : iar.PROJ_MAT + nCand * dIn * dOut ≤ iar.VEC_TAB
  hs4 : iar.VEC_TAB + nAnn * dOut ≤ iar.INC_SRC
  hs5 : iar.INC_SRC + nKeys * (A * B) ≤ iar.CAND_PERM
  hs6 : iar.CAND_PERM + nPerms * (A * B) ≤ ar.TEST_POT






end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Prime-17 Source-Table Generator, End-to-End Derandomization Pipeline & Moment Bridge (`ModSrPrime17SrcRam`)

Re-exports `ModSrPrime17SrcRamSub`, `ModSrPrime17SrcRamPV`, and `ModSrPrime17SrcRamTabs`
(Deliverable 1: `SrPrime17SrcArena`, `srPrime17SrcCtxList`, `srBuildPrime17SrcTablesBody`,
`srBuildPrime17SrcTablesSteps`, `srBuildPrime17SrcTables_ends`), and completes Deliverables 2 & 3:

1. **Deliverable 2 — End-to-End Prime-17 Derandomization Pipeline (`srPrime17FullDerandBody`,
   `srPrime17FullDerandSteps`, `srPrime17FullDerand_ends`)**:
   Composes `srBuildPrime17SrcTablesBody` → `srBuildPrime17InputsBody` → `srPrime17DerandDriverBody`
   directly from raw parameters (`WT_F, WT_O, KEY_OFF, KEY_ROW, PERM_A, PERM_B`) with ZERO
   pre-materialized intermediate tables, materializing `(CHOICE, PROJ_STAR, PERM_PRE, PERM_SUF,
   LOOKUP_TAB)` in Light-RAM memory.
2.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Deliverable 2: End-to-End Prime-17 Derandomization Pipeline -/




/-! ## 2. Deliverable 3: Realized `srEvalMaskSection` / `srIntercepts` Moment Bridge -/

def srClassPenalty (k y tag z : ℚ) : SrTupleClass → ℚ
  | .SN => k - y - tag
  | .DN => (k - y - tag) + tag
  | .SK => z
  | .DK => z + tag
  | .DS => (k - y - tag) + y
  | .DD => (k - y - tag) + y + tag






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
# Shared rows at 2.8532298: two-moment selection (W17, `ModSr2Moments`)

## Notation

At a mask-section pair `(F, O)` (`SrMaskEval`) and powers `pw = (u, v)`, read
`Of, Df` = F joint/sep at `u`; `Oo, Do` = O joint/sep at `u`; `Oo', Do'` = O joint/sep at `v`.
With labels `k y t z xf vy vt ρ` of `Sr2Affine` (root keys `k v s k0 xf pa pb`):

* main gain  `sr2MomGainMain = min(Do + min(Df, Of + y), vt + min(Oo, ρ + xf) + min(Df + vy, Of + y)) − k`
* pure gain  `sr2MomGainPure = min(Do', vt + min(Oo', ρ)) − z − t`

## Statement shapes consumed by W3 (ledger soundness) / W6 (root rate)

Hypotheses are always the two checker guards `0 < t` (`.guard .affine a.t`) and `0 < t − vt`
(`.guard .columns (a.t - a.vt)`); `sr2MomLedger_guards` (in `ModSr2MomentsLedger`) extracts them,
and the power bounds, from an all-OK `sr2LAffineLog`.

* `sr2Mom_gain_le_intercept` : `∀ c, gain (sr2MomOf c) ≤ sr2MomIcQ F O pw … c`
  where `sr2MomIcQ … c = srClassScore(at power sr2MomClassPow pw c) − srClassPenalty k y t z c`
  (as a rational; `sr2MomIcQ_cast` gives the `ℝ` form with `srClassScore`).
* `sr2Mom_gainMain_eq_min`, `sr2Mom_gainPure_eq_min` : the gains are the minima over
  `{SN, DN, DS, DD}` and `{SK, DK}` (so nothing is lost).
* `sr2Mom_intercepts_eq` : `srIntercepts F O (sr2MomList pw) k y t z xf vy vt ρ = some (sr2MomInts …)`
  for `0 < u, v ≤ 1`, with the explicit six-entry list, and `sr2Mom_intercepts_all` : any test
  `P t ic` monotone in `ic` that holds at `(u, main gain)` and `(v, pure gain)` holds on every
  entry (Bool `List.all` form `sr2Mom_intercepts_all_bool`). This is the `hIntOk` hypothesis of
  `srPrime17FullDerand_maskedInner_moments` / `_small_moments` with `powers := sr2MomList pw`.
* `sr2Mom_expect_bound` : a class mean bounded as in `srPrime17_six_class_expect_bound` is at most
  `3 · 2^{−(gain (sr2MomOf c) + pen c)}`.
* `sr2Mom_derand_exists` : the conditional-expectation selection (`srPrime17_derand_exists`) at the
  two-moment powers `sr2MomClassPow pw`, together with `∀ c, gain ≤ score_c − pen_c` in `ℝ`.
* `sr2Mom_root_powers` : the root pair is `(srPowMain2, srPowPure2)` expanded as above.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

/-! ## 1. Two moments and the `(u, u, v, v, u, u)` expansion -/

inductive Sr2Moment : Type
  | main | pure
deriving DecidableEq, Repr

/-- The moment of a six-class tuple class: `SK, DK` are pure, the rest main. -/
def sr2MomOf : SrTupleClass → Sr2Moment
  | .SN => .main
  | .DN => .main
  | .SK => .pure
  | .DK => .pure
  | .DS => .main
  | .DD => .main

/-- The power of a moment in a pair `(u, v)`. -/
def sr2MomPow (pw : ℚ × ℚ) : Sr2Moment → ℚ
  | .main => pw.1
  | .pure => pw.2

/-- The power of a tuple class under the `(u, u, v, v, u, u)` expansion. -/
def sr2MomClassPow (pw : ℚ × ℚ) (c : SrTupleClass) : ℚ := sr2MomPow pw (sr2MomOf c)

/-- The six-entry power list `(u, u, v, v, u, u)` of the contact-era convention. -/
def sr2MomList (pw : ℚ × ℚ) : List ℚ := [pw.1, pw.1, pw.2, pw.2, pw.1, pw.1]




/-! ## 2. The two formulas -/

def sr2MomMainQ (Of Df Oo Do y xf vy vt rho : ℚ) : ℚ :=
  min (Do + min Df (Of + y)) (vt + min Oo (rho + xf) + min (Df + vy) (Of + y))

def sr2MomPureQ (Oo Do vt rho : ℚ) : ℚ :=
  min Do (vt + min Oo rho)

/-- Rational six-class score at explicit section values (`= srClassScore`, see `sr2MomScoreQ_cast`). -/
def sr2MomScoreQ (Of Df Oo Do rho xf a' b' : ℚ) : SrTupleClass → ℚ
  | .SN => Of + min Oo (rho + xf)
  | .DN => Of + min Do (b' + min Oo (rho + xf))
  | .SK => min Oo rho
  | .DK => min Do (b' + min Oo rho)
  | .DS => Df + min Do (a' + min Oo (rho + xf))
  | .DD => Df + min Do (a' + b' + min Oo (rho + xf))


/-! ### Main: gain `≤` every main-class intercept, and `=` their minimum -/

section MainAlg
variable (Of Df Oo Do y xf vy vt rho k t z : ℚ)

theorem sr2Mom_main_le_SN (ht : vt ≤ t) :
    sr2MomMainQ Of Df Oo Do y xf vy vt rho - k ≤
      sr2MomScoreQ Of Df Oo Do rho xf vy vt .SN - srClassPenalty k y t z .SN := by
  unfold sr2MomMainQ sr2MomScoreQ srClassPenalty
  have h1 := min_le_right (Do + min Df (Of + y)) (vt + min Oo (rho + xf) + min (Df + vy) (Of + y))
  have h2 := min_le_right (Df + vy) (Of + y)
  linarith

theorem sr2Mom_main_le_DN :
    sr2MomMainQ Of Df Oo Do y xf vy vt rho - k ≤
      sr2MomScoreQ Of Df Oo Do rho xf vy vt .DN - srClassPenalty k y t z .DN := by
  unfold sr2MomMainQ sr2MomScoreQ srClassPenalty
  have h1 := min_le_left (Do + min Df (Of + y)) (vt + min Oo (rho + xf) + min (Df + vy) (Of + y))
  have h2 := min_le_right (Do + min Df (Of + y)) (vt + min Oo (rho + xf) + min (Df + vy) (Of + y))
  have h3 := min_le_right Df (Of + y)
  have h4 := min_le_right (Df + vy) (Of + y)
  have h5 : min (Do + min Df (Of + y)) (vt + min Oo (rho + xf) + min (Df + vy) (Of + y)) - Of - y ≤
      min Do (vt + min Oo (rho + xf)) := le_min (by linarith) (by linarith)
  linarith

theorem sr2Mom_main_le_DS (ht0 : 0 ≤ t) (ht : vt ≤ t) :
    sr2MomMainQ Of Df Oo Do y xf vy vt rho - k ≤
      sr2MomScoreQ Of Df Oo Do rho xf vy vt .DS - srClassPenalty k y t z .DS := by
  unfold sr2MomMainQ sr2MomScoreQ srClassPenalty
  have h1 := min_le_left (Do + min Df (Of + y)) (vt + min Oo (rho + xf) + min (Df + vy) (Of + y))
  have h2 := min_le_right (Do + min Df (Of + y)) (vt + min Oo (rho + xf) + min (Df + vy) (Of + y))
  have h3 := min_le_left Df (Of + y)
  have h4 := min_le_left (Df + vy) (Of + y)
  have h5 : min (Do + min Df (Of + y)) (vt + min Oo (rho + xf) + min (Df + vy) (Of + y)) - Df - t ≤
      min Do (vy + min Oo (rho + xf)) := le_min (by linarith) (by linarith)
  linarith

theorem sr2Mom_main_le_DD :
    sr2MomMainQ Of Df Oo Do y xf vy vt rho - k ≤
      sr2MomScoreQ Of Df Oo Do rho xf vy vt .DD - srClassPenalty k y t z .DD := by
  unfold sr2MomMainQ sr2MomScoreQ srClassPenalty
  have h1 := min_le_left (Do + min Df (Of + y)) (vt + min Oo (rho + xf) + min (Df + vy) (Of + y))
  have h2 := min_le_right (Do + min Df (Of + y)) (vt + min Oo (rho + xf) + min (Df + vy) (Of + y))
  have h3 := min_le_left Df (Of + y)
  have h4 := min_le_left (Df + vy) (Of + y)
  have h5 : min (Do + min Df (Of + y)) (vt + min Oo (rho + xf) + min (Df + vy) (Of + y)) - Df ≤
      min Do (vy + vt + min Oo (rho + xf)) := le_min (by linarith) (by linarith)
  linarith

end MainAlg

/-! ### Pure: gain `≤` both pure-class intercepts, and `=` their minimum -/

section PureAlg
variable (Of Df Oo Do y xf vy vt rho k t z : ℚ)

theorem sr2Mom_pure_le_SK (ht : vt ≤ t) :
    sr2MomPureQ Oo Do vt rho - z - t ≤
      sr2MomScoreQ Of Df Oo Do rho xf vy vt .SK - srClassPenalty k y t z .SK := by
  unfold sr2MomPureQ sr2MomScoreQ srClassPenalty
  have := min_le_right Do (vt + min Oo rho)
  linarith

theorem sr2Mom_pure_eq_DK :
    sr2MomPureQ Oo Do vt rho - z - t =
      sr2MomScoreQ Of Df Oo Do rho xf vy vt .DK - srClassPenalty k y t z .DK := by
  unfold sr2MomPureQ sr2MomScoreQ srClassPenalty; ring

end PureAlg

/-! ## 3. Gains and class intercepts at mask sections -/

def sr2MomGainMain (F O : SrMaskEval) (pw : ℚ × ℚ) (k y xf vy vt rho : ℚ) : ℚ :=
  sr2MomMainQ (srLookupQ F.jointVals pw.1) (srLookupQ F.sepVals pw.1)
    (srLookupQ O.jointVals pw.1) (srLookupQ O.sepVals pw.1) y xf vy vt rho - k

def sr2MomGainPure (O : SrMaskEval) (pw : ℚ × ℚ) (t z vt rho : ℚ) : ℚ :=
  sr2MomPureQ (srLookupQ O.jointVals pw.2) (srLookupQ O.sepVals pw.2) vt rho - z - t

/-- The gain of a moment. -/
def sr2MomGain (F O : SrMaskEval) (pw : ℚ × ℚ) (k y t z xf vy vt rho : ℚ) : Sr2Moment → ℚ
  | .main => sr2MomGainMain F O pw k y xf vy vt rho
  | .pure => sr2MomGainPure O pw t z vt rho

/-- Six-class score of class `c` read at its expanded power `sr2MomClassPow pw c`. -/
def sr2MomScoreAt (F O : SrMaskEval) (pw : ℚ × ℚ) (xf vy vt rho : ℚ) (c : SrTupleClass) : ℚ :=
  let a := sr2MomClassPow pw c
  sr2MomScoreQ (srLookupQ F.jointVals a) (srLookupQ F.sepVals a) (srLookupQ O.jointVals a)
    (srLookupQ O.sepVals a) rho xf vy vt c

/-- Class intercept `S_c − a_c` (the `srIntercepts` entry at scale 1). -/
def sr2MomIcQ (F O : SrMaskEval) (pw : ℚ × ℚ) (k y t z xf vy vt rho : ℚ) (c : SrTupleClass) : ℚ :=
  sr2MomScoreAt F O pw xf vy vt rho c - srClassPenalty k y t z c


/-- **Two moments cover six classes**: under the checker guards `0 ≤ t` and `vt ≤ t`, the gain of
the moment of `c` is at most the six-class intercept of `c` at the expanded power. -/
theorem sr2Mom_gain_le_intercept (F O : SrMaskEval) (pw : ℚ × ℚ) (k y t z xf vy vt rho : ℚ)
    (ht0 : 0 ≤ t) (ht : vt ≤ t) (c : SrTupleClass) :
    sr2MomGain F O pw k y t z xf vy vt rho (sr2MomOf c) ≤ sr2MomIcQ F O pw k y t z xf vy vt rho c := by
  cases c
  · exact sr2Mom_main_le_SN _ _ _ _ _ _ _ _ _ _ _ _ ht
  · exact sr2Mom_main_le_DN _ _ _ _ _ _ _ _ _ _ _ _
  · exact sr2Mom_pure_le_SK (srLookupQ F.jointVals pw.2) (srLookupQ F.sepVals pw.2) _ _ y xf vy vt rho k t z ht
  · exact (sr2Mom_pure_eq_DK (srLookupQ F.jointVals pw.2) (srLookupQ F.sepVals pw.2) _ _ y xf vy vt rho k t z).le
  · exact sr2Mom_main_le_DS _ _ _ _ _ _ _ _ _ _ _ _ ht0 ht
  · exact sr2Mom_main_le_DD _ _ _ _ _ _ _ _ _ _ _ _



/-! ## 4. `srIntercepts` at the expanded powers -/

/-- The six `srIntercepts` entries `(power, intercept)` in class order `SN, DN, SK, DK, DS, DD`. -/
def sr2MomInts (F O : SrMaskEval) (pw : ℚ × ℚ) (k y t z xf vy vt rho : ℚ) : List (ℚ × ℚ) :=
  [.SN, .DN, .SK, .DK, .DS, .DD].map fun c =>
    (sr2MomClassPow pw c, sr2MomIcQ F O pw k y t z xf vy vt rho c)

/-- `srIntercepts` at `(u, u, v, v, u, u)` (scale 1) is exactly `sr2MomInts`. -/
theorem sr2Mom_intercepts_eq (F O : SrMaskEval) (pw : ℚ × ℚ) (k y t z xf vy vt rho : ℚ)
    (hu : 0 < pw.1 ∧ pw.1 ≤ 1) (hv : 0 < pw.2 ∧ pw.2 ≤ 1) :
    srIntercepts F O (sr2MomList pw) k y t z xf vy vt rho = some (sr2MomInts F O pw k y t z xf vy vt rho) := by
  obtain ⟨u, v⟩ := pw
  have hu1 : (decide (0 < u) && decide (u ≤ 1)) = true := by simp [hu.1, hu.2]
  have hv1 : (decide (0 < v) && decide (v ≤ 1)) = true := by simp [hv.1, hv.2]
  simp only [srIntercepts, sr2MomList, List.length_cons, List.length_nil, List.all_cons,
    List.all_nil, hu1, hv1, Bool.and_true, Bool.not_true, bne_self_eq_false, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  simp only [sr2MomInts, sr2MomIcQ, sr2MomScoreAt, sr2MomClassPow, sr2MomPow, sr2MomOf,
    sr2MomScoreQ, srClassPenalty, List.map_cons, List.map_nil, List.zipWith_cons_cons,
    List.zipWith_nil_left, List.cons.injEq, Prod.mk.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring






/-! ## 5. Moment bounds and conditional-expectation selection for two moments -/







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
# Shared rows at 2.8532298: two moments at the ledger (W17, `ModSr2MomentsLedger`)

Definitional bridge from the checker of `ModSr2LedgerCheck` (W1) to `ModSr2Moments`:

* `sr2MomLedger_gains_eq` : `sr2LGains a pw = (sr2MomGainMain Fe Oe pw …, sr2MomGainPure Oe pw …)`
  with `Fe = sr2LEvalF a pw.1`, `Oe = sr2LEvalO a pw.1 pw.2` (`rfl`).
* `sr2MomLedger_guards` : an all-OK `sr2LAffineLog` gives `0 < a.t`, `a.vt < a.t` and
  `0 < u, v ≤ 1`.
* `sr2MomLedger_affine_sound` (statement shape for W3): an all-OK `sr2LAffineLog` gives, for every
  six-class tuple class `c`, `sr2MomSel (sr2LGains a pw) (sr2MomOf c) ≤ sr2MomIcQ Fe Oe pw … c`,
  and `srIntercepts Fe Oe (sr2MomList pw) … = some (sr2MomInts …)`.
-/

namespace APSPResearch.Modular.SharedRows

/-- Select a moment component of a `(main, pure)` pair. -/
def sr2MomSel (g : ℚ × ℚ) : Sr2Moment → ℚ
  | .main => g.1
  | .pure => g.2

/-- The F section of an affine layout at the main power (C4). -/
abbrev sr2MomFe (a : Sr2Affine) (pw : ℚ × ℚ) : SrMaskEval := sr2LEvalF a pw.1

/-- The O section of an affine layout at both powers. -/
abbrev sr2MomOe (a : Sr2Affine) (pw : ℚ × ℚ) : SrMaskEval := sr2LEvalO a pw.1 pw.2


theorem sr2MomLedger_sel_eq (a : Sr2Affine) (pw : ℚ × ℚ) (m : Sr2Moment) :
    sr2MomSel (sr2LGains a pw) m =
      sr2MomGain (sr2MomFe a pw) (sr2MomOe a pw) pw a.k a.y a.t a.z a.xf a.vy a.vt a.rho m := by
  cases m <;> rfl

/-- The guards of an affine log used by the two-moment proof. -/
theorem sr2MomLedger_guards {T : ℚ} {s : Sr2Lists} {parent w d : ℚ} {a : Sr2Affine}
    {pw : ℚ × ℚ} {price : Option ℚ}
    (h : (sr2LAffineLog s parent w d a pw price).all (sr2LEntryOk T) = true) :
    0 < a.t ∧ a.vt < a.t ∧ 0 < pw.1 ∧ pw.1 ≤ 1 ∧ 0 < pw.2 ∧ pw.2 ≤ 1 := by
  rw [List.all_eq_true] at h
  have h1 := h (.guard .affine a.t) (by simp [sr2LAffineLog])
  have h2 := h (.guard .columns (a.t - a.vt)) (by simp [sr2LAffineLog])
  have h3 := h (.req .tiltPower (decide (0 < pw.1) && decide (pw.1 ≤ 1) && decide (0 < pw.2) &&
      decide (pw.2 ≤ 1))) (by simp [sr2LAffineLog])
  simp only [sr2LEntryOk, decide_eq_true_eq, Bool.and_eq_true] at h1 h2 h3
  refine ⟨h1, by linarith, h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩

/-- **Ledger soundness input for the two moments (W3)**: every six-class intercept of an all-OK
affine layout dominates the checker's gain of its moment, and the six-class `srIntercepts` at
`(u, u, v, v, u, u)` is the explicit `sr2MomInts`. -/
theorem sr2MomLedger_affine_sound {T : ℚ} {s : Sr2Lists} {parent w d : ℚ} {a : Sr2Affine}
    {pw : ℚ × ℚ} {price : Option ℚ}
    (h : (sr2LAffineLog s parent w d a pw price).all (sr2LEntryOk T) = true) :
    (∀ c : SrTupleClass, sr2MomSel (sr2LGains a pw) (sr2MomOf c) ≤
      sr2MomIcQ (sr2MomFe a pw) (sr2MomOe a pw) pw a.k a.y a.t a.z a.xf a.vy a.vt a.rho c) ∧
    srIntercepts (sr2MomFe a pw) (sr2MomOe a pw) (sr2MomList pw) a.k a.y a.t a.z a.xf a.vy a.vt a.rho =
      some (sr2MomInts (sr2MomFe a pw) (sr2MomOe a pw) pw a.k a.y a.t a.z a.xf a.vy a.vt a.rho) := by
  obtain ⟨ht, hvt, hu0, hu1, hv0, hv1⟩ := sr2MomLedger_guards h
  refine ⟨fun c => ?_, sr2Mom_intercepts_eq _ _ pw _ _ _ _ _ _ _ _ ⟨hu0, hu1⟩ ⟨hv0, hv1⟩⟩
  rw [sr2MomLedger_sel_eq]
  exact sr2Mom_gain_le_intercept _ _ pw _ _ _ _ _ _ _ _ ht.le hvt.le c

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
# W16(d) nested layout: the hypergeometric score at block scale (`ModSr2LayNestedChi`)

In a universe of `M + F + S`
positions, a fixed set `T` of `M` targets meets a uniform forbidden `F`-set `Q` in `k` positions
with probability `C(M,k) C(F+S, F−k) / C(M+F+S, F)`. The score `χ_u(m, f; s)` (`srChi m f u s`)
bounds the mean of `2^{−u |T ∩ Q|}` at every block scale `B` (counts `M = Bm`, `F = Bf`,
`S = Bs`):

* `sr2ln_hyper_card`, `sr2ln_hyper_sum`: the exact hypergeometric count and generating sum;
* `sr2ln_chi_scaled`: `2^{B χ_u(m,f;s)} · Σ_k C(M,k) C(F+S,F−k) 2^{−uk} ≤ (M+S+F+1) C(M+S+F, F)`
  (the certified `srChi` is evaluated at the *rates*; the real formula of `srChi_sound` is
  homogeneous of degree one);
* `sr2ln_subset_mean_le`: the mean over uniform `F`-subsets is `≤ (M+S+F+1) 2^{−B χ}`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## 1. Hypergeometric counts -/

section Hyper
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of `F`-subsets meeting `T` in exactly `k` positions. -/
theorem sr2ln_hyper_card (T : Finset α) {F k : ℕ} (hk : k ≤ F) :
    (((univ : Finset α).powersetCard F).filter fun Q => (Q ∩ T).card = k).card =
      T.card.choose k * (Tᶜ.card).choose (F - k) := by
  rw [← Finset.card_powersetCard k T, ← Finset.card_powersetCard (F - k) Tᶜ, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_
  · rintro ⟨X, Y⟩ hp
    simp only [mem_product, mem_powersetCard] at hp
    obtain ⟨⟨hXT, hXc⟩, ⟨hYT, hYc⟩⟩ := hp
    have hdisj : Disjoint X Y := Finset.disjoint_left.mpr fun x hx hy =>
      (Finset.mem_compl.mp (hYT hy)) (hXT hx)
    have hint : (X ∪ Y) ∩ T = X := by
      ext x; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hx | hy, hxT⟩
        · exact hx
        · exact absurd hxT (Finset.mem_compl.mp (hYT hy))
      · intro hx; exact ⟨Or.inl hx, hXT hx⟩
    simp only [mem_filter, mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hXc, hYc]; omega
    · rw [hint, hXc]
  · rintro ⟨X₁, Y₁⟩ h₁ ⟨X₂, Y₂⟩ h₂ heq
    simp only [mem_product, mem_powersetCard] at h₁ h₂
    have key : ∀ (X Y : Finset α), X ⊆ T → Y ⊆ Tᶜ → (X ∪ Y) ∩ T = X ∧ (X ∪ Y) \ T = Y := by
      intro X Y hX hY
      constructor
      · ext x; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨h, hxT⟩ => h.elim id fun hy => absurd hxT (Finset.mem_compl.mp (hY hy)),
          fun hx => ⟨Or.inl hx, hX hx⟩⟩
      · ext x; simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨h, hxT⟩ => h.elim (fun hx => absurd (hX hx) hxT) id,
          fun hy => ⟨Or.inr hy, Finset.mem_compl.mp (hY hy)⟩⟩
    obtain ⟨a1, b1⟩ := key X₁ Y₁ h₁.1.1 h₁.2.1
    obtain ⟨a2, b2⟩ := key X₂ Y₂ h₂.1.1 h₂.2.1
    simp only at heq
    rw [Prod.mk.injEq]
    exact ⟨by rw [← a1, ← a2, heq], by rw [← b1, ← b2, heq]⟩
  · intro Q hQ
    simp only [mem_filter, mem_powersetCard] at hQ
    obtain ⟨⟨_, hQc⟩, hk'⟩ := hQ
    refine ⟨(Q ∩ T, Q \ T), ?_, by rw [Finset.union_comm]; exact Finset.sdiff_union_inter Q T⟩
    simp only [mem_product, mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, hk'⟩, ⟨fun x hx => ?_, ?_⟩⟩
    · exact Finset.mem_compl.mpr (mem_sdiff.mp hx).2
    · have := Finset.card_sdiff_add_card_inter Q T
      omega

/-- **Hypergeometric generating sum** over all `F`-subsets. -/
theorem sr2ln_hyper_sum (T : Finset α) (F : ℕ) (c : ℝ) :
    ∑ Q ∈ (univ : Finset α).powersetCard F, c ^ (Q ∩ T).card =
      ∑ k ∈ range (F + 1), (T.card.choose k : ℝ) * ((Tᶜ.card).choose (F - k) : ℝ) * c ^ k := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := range (F + 1)) (g := fun Q => (Q ∩ T).card)
    (fun Q hQ => by
      rw [mem_range]
      have h1 : (Q ∩ T).card ≤ Q.card := Finset.card_le_card Finset.inter_subset_left
      have h2 : Q.card = F := (Finset.mem_powersetCard.mp hQ).2
      omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ F := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Finset.sum_congr rfl (fun Q hQ => by rw [(mem_filter.mp hQ).2]), Finset.sum_const,
    nsmul_eq_mul, sr2ln_hyper_card T hk']
  push_cast; ring

end Hyper

/-! ## 2. The score at block scale -/

/-- The real formula of `srChi_sound` at a witness `z`. -/
noncomputable def sr2lnChiR (m f s : ℝ) (b z : ℝ) : ℝ :=
  srEntropyR (m + s) f - m * Real.logb 2 (1 + b * z) - (f + s) * Real.logb 2 (1 + z) +
    f * Real.logb 2 z

theorem sr2ln_entropyR_smul {B a b : ℝ} (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) :
    srEntropyR (B * a) (B * b) = B * srEntropyR a b := by
  unfold srEntropyR
  have h1 : (B * a + B * b) / (B * a) = (a + b) / a := by field_simp
  have h2 : (B * a + B * b) / (B * b) = (a + b) / b := by field_simp
  rw [h1, h2]; ring

theorem sr2ln_chiR_smul {B m f s b z : ℝ} (hB : 0 < B) (hms : 0 < m + s) (hf : 0 < f) :
    sr2lnChiR (B * m) (B * f) (B * s) b z = B * sr2lnChiR m f s b z := by
  unfold sr2lnChiR
  have : B * m + B * s = B * (m + s) := by ring
  rw [this, sr2ln_entropyR_smul hB hms hf]; ring

/-- **`χ` at block scale.** For rates `m, f > 0`, `s ≥ 0`, power `t > 0` with a positive witness
and counts `M = Bm`, `F = Bf`, `S = Bs`:
`2^{B χ_t(m,f;s)} Σ_k C(M,k) C(F+S,F−k) 2^{−tk} ≤ (M+S+F+1) C(M+S+F,F)`. -/
theorem sr2ln_chi_scaled {m f s t : ℚ} (hm : 0 < m) (hf : 0 < f) (hs : 0 ≤ s) (ht : 0 < t)
    (hz : 0 < srChiZ m f t s) {B M F S : ℕ} (hB : 0 < B) (hM : (M : ℚ) = B * m)
    (hF : (F : ℚ) = B * f) (hS : (S : ℚ) = B * s) :
    (2 : ℝ) ^ ((B : ℝ) * (srChi m f t s : ℝ)) *
      (∑ k ∈ range (F + 1), (M.choose k : ℝ) * ((F + S).choose (F - k) : ℝ) *
        ((2 : ℝ) ^ (-(t : ℝ))) ^ k) ≤
      ((M + S + F + 1 : ℕ) : ℝ) * (((M + S + F).choose F : ℕ) : ℝ) := by
  set z : ℝ := (srChiZ m f t s : ℝ)
  set b : ℝ := (2 : ℝ) ^ (-(t : ℝ))
  have hzR : 0 < z := Rat.cast_pos.mpr hz
  have hb_pos : 0 < b := by positivity
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hMR : (M : ℝ) = B * (m : ℝ) := by exact_mod_cast hM
  have hFR : (F : ℝ) = B * (f : ℝ) := by exact_mod_cast hF
  have hSR : (S : ℝ) = B * (s : ℝ) := by exact_mod_cast hS
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hfR : (0 : ℝ) < f := by exact_mod_cast hf
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := by rw [hMR]; positivity
    exact_mod_cast this
  have hFpos : 0 < F := by
    have : (0 : ℝ) < F := by rw [hFR]; positivity
    exact_mod_cast this
  -- the certified score is below the real formula, which scales
  have hchi := srChi_sound ht hm hf hs hz
  have hchiR : (srChi m f t s : ℝ) ≤ sr2lnChiR m f s b z := by
    unfold sr2lnChiR; push_cast at hchi ⊢; linarith
  have hscale : (B : ℝ) * sr2lnChiR m f s b z = sr2lnChiR M F S b z := by
    rw [hMR, hFR, hSR, sr2ln_chiR_smul hBR (by linarith) hfR]
  have hent_eq : srEntropyR ((M : ℝ) + S) F = entE (M + S) F := by
    have := srEntropyR_eq_entE (M + S) F (by omega) hFpos
    simpa [Nat.cast_add] using this
  have hlog2 : ∀ x : ℝ, 0 < x → ∀ n : ℕ, (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 x) = x ^ n := by
    intro x hx n
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx,
      Real.rpow_natCast]
  have h2pow : (2 : ℝ) ^ ((B : ℝ) * (srChi m f t s : ℝ)) ≤
      (2 : ℝ) ^ entE (M + S) F * z ^ F / ((1 + b * z) ^ M * (1 + z) ^ (F + S)) := by
    have hle : (B : ℝ) * (srChi m f t s : ℝ) ≤ sr2lnChiR M F S b z := by
      rw [← hscale]; exact mul_le_mul_of_nonneg_left hchiR hBR.le
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle).trans_eq ?_
    unfold sr2lnChiR
    rw [hent_eq, Real.rpow_add (by norm_num), Real.rpow_sub (by norm_num),
      Real.rpow_sub (by norm_num)]
    have e2 : ((F : ℝ) + S) = ((F + S : ℕ) : ℝ) := by push_cast; ring
    rw [e2, hlog2 _ (by positivity), hlog2 _ (by positivity), hlog2 _ (by positivity)]
    field_simp
  have hsum_nn : 0 ≤ ∑ k ∈ range (F + 1), (M.choose k : ℝ) * ((F + S).choose (F - k) : ℝ) * b ^ k :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hvand := vandermonde_chernoff_le M F S hb_pos.le hzR.le
  have hden_pos : 0 < (1 + b * z) ^ M * (1 + z) ^ (F + S) := by positivity
  have hbin := modA_binom_entropy_done (M + S) F
  calc (2 : ℝ) ^ ((B : ℝ) * (srChi m f t s : ℝ)) *
        (∑ k ∈ range (F + 1), (M.choose k : ℝ) * ((F + S).choose (F - k) : ℝ) * b ^ k)
      ≤ ((2 : ℝ) ^ entE (M + S) F * z ^ F / ((1 + b * z) ^ M * (1 + z) ^ (F + S))) *
        (∑ k ∈ range (F + 1), (M.choose k : ℝ) * ((F + S).choose (F - k) : ℝ) * b ^ k) :=
          mul_le_mul_of_nonneg_right h2pow hsum_nn
    _ = (2 : ℝ) ^ entE (M + S) F *
        (z ^ F * (∑ k ∈ range (F + 1), (M.choose k : ℝ) * ((F + S).choose (F - k) : ℝ) * b ^ k)) /
        ((1 + b * z) ^ M * (1 + z) ^ (F + S)) := by ring
    _ ≤ (2 : ℝ) ^ entE (M + S) F * ((1 + b * z) ^ M * (1 + z) ^ (F + S)) /
        ((1 + b * z) ^ M * (1 + z) ^ (F + S)) := by gcongr
    _ = (2 : ℝ) ^ entE (M + S) F := by field_simp
    _ ≤ ((M + S + F + 1 : ℕ) : ℝ) * (((M + S + F).choose F : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hbin

/-- **Mean over uniform forbidden sets.** In a universe of `M + F + S` positions with a target
set `T` of `M` positions, the mean of `2^{−t |Q ∩ T|}` over the `F`-subsets `Q` is at most
`(M+S+F+1) 2^{−B χ_t(m,f;s)}`. -/
theorem sr2ln_subset_mean_le {α : Type*} [Fintype α] [DecidableEq α] {m f s t : ℚ} (hm : 0 < m)
    (hf : 0 < f) (hs : 0 ≤ s) (ht : 0 < t) (hz : 0 < srChiZ m f t s) {B M F S : ℕ} (hB : 0 < B)
    (hM : (M : ℚ) = B * m) (hF : (F : ℚ) = B * f) (hS : (S : ℚ) = B * s)
    (hα : Fintype.card α = M + F + S) (T : Finset α) (hT : T.card = M) :
    (∑ Q ∈ (univ : Finset α).powersetCard F, (2 : ℝ) ^ (-(t : ℝ) * ((Q ∩ T).card : ℝ))) /
        ((Fintype.card α).choose F : ℝ) ≤
      ((M + S + F + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((B : ℝ) * (srChi m f t s : ℝ))) := by
  have hTc : Tᶜ.card = F + S := by rw [Finset.card_compl, hα, hT]; omega
  have hrw : ∀ Q ∈ (univ : Finset α).powersetCard F,
      (2 : ℝ) ^ (-(t : ℝ) * ((Q ∩ T).card : ℝ)) = ((2 : ℝ) ^ (-(t : ℝ))) ^ (Q ∩ T).card := by
    intro Q _; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [Finset.sum_congr rfl hrw, sr2ln_hyper_sum, hT, hTc]
  have hmain := sr2ln_chi_scaled hm hf hs ht hz hB hM hF hS
  have hcard : Fintype.card α = M + S + F := by omega
  rw [hcard]
  have hC : (0 : ℝ) < ((M + S + F).choose F : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ((B : ℝ) * (srChi m f t s : ℝ)) := by positivity
  have hneg : (2 : ℝ) ^ (-((B : ℝ) * (srChi m f t s : ℝ))) =
      ((2 : ℝ) ^ ((B : ℝ) * (srChi m f t s : ℝ)))⁻¹ := Real.rpow_neg (by norm_num) _
  rw [div_le_iff₀ hC, hneg]
  calc _ = ((2 : ℝ) ^ ((B : ℝ) * (srChi m f t s : ℝ)))⁻¹ *
        ((2 : ℝ) ^ ((B : ℝ) * (srChi m f t s : ℝ)) *
          ∑ k ∈ range (F + 1), (M.choose k : ℝ) * ((F + S).choose (F - k) : ℝ) *
            ((2 : ℝ) ^ (-(t : ℝ))) ^ k) := by field_simp
    _ ≤ ((2 : ℝ) ^ ((B : ℝ) * (srChi m f t s : ℝ)))⁻¹ *
        (((M + S + F + 1 : ℕ) : ℝ) * (((M + S + F).choose F : ℕ) : ℝ)) := by gcongr
    _ = _ := by push_cast; ring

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
# W16(d) nested layout: the two nested permutations of one block (`ModSr2LayNestedPerm`)

One block of one word has
`m` target positions, `b` individual source positions and `f` further family source positions
(counts at block scale). A full tag acts by an **individual** permutation `ι` of the `m + b`
individual positions, then a **family** permutation `φ` of all `m + b + f` positions:

* the tag's target set is `φ(ι(T₀))` (`sr2lnTgt`, `T₀` = the first `m` positions);
* a family's **envelope** is `φ(individual positions)` (`sr2lnEnv`), of size `m + b`.

Crossing counts: within a family the receiver's exact target set, across families the
receiver family's envelope.

* `sr2ln_inside_cancel`: within a family the common outer permutation cancels;
* `sr2ln_outside_eq`: across families the crossing is the meet with the image of the `f` family
  positions under the receiver's family permutation;
* `sr2ln_perm_sum_map`: averaging over a uniform permutation is averaging over uniform subsets
  of the same size;
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

/-! ## 1. Uniform permutations and uniform subsets -/

section PermAvg
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A permutation maps any finset onto any finset of the same size. -/
theorem sr2ln_exists_perm_map {A T : Finset α} (h : A.card = T.card) :
    ∃ τ : Equiv.Perm α, A.map τ.toEmbedding = T := by
  let e : {x // x ∈ A} ≃ {x // x ∈ T} := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact e.extendSubtype_mem x hx
  · simp [h]

omit [Fintype α] [DecidableEq α] in
theorem sr2ln_map_mul [DecidableEq α] (A : Finset α) (ρ σ : Equiv.Perm α) :
    A.map (ρ * σ).toEmbedding = (A.map σ.toEmbedding).map ρ.toEmbedding := by
  rw [Finset.map_map]; rfl

/-- The fiber of `σ ↦ σ(A)` over `T` has the size of the stabilizer of `A`. -/
theorem sr2ln_fiber_card {A T : Finset α} (h : A.card = T.card) :
    ((univ : Finset (Equiv.Perm α)).filter fun σ => A.map σ.toEmbedding = T).card =
      ((univ : Finset (Equiv.Perm α)).filter fun σ => A.map σ.toEmbedding = A).card := by
  obtain ⟨τ, hτ⟩ := sr2ln_exists_perm_map h
  symm
  refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    rw [sr2ln_map_mul, hσ, hτ]
  · intro σ₁ _ σ₂ _ heq; exact mul_left_cancel heq
  · intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ
    refine ⟨τ⁻¹ * ρ, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [sr2ln_map_mul, hρ, ← hτ, ← sr2ln_map_mul, inv_mul_cancel]
    ext x; simp [Equiv.Perm.one_def]

/-- **Averaging over a uniform permutation is averaging over uniform subsets:**
`Σ_σ g(σ A) = |Stab A| · Σ_{|T| = |A|} g(T)`. -/
theorem sr2ln_perm_sum_stab (A : Finset α) (g : Finset α → ℝ) :
    ∑ σ : Equiv.Perm α, g (A.map σ.toEmbedding) =
      (((univ : Finset (Equiv.Perm α)).filter fun σ => A.map σ.toEmbedding = A).card : ℝ) *
        ∑ T ∈ (univ : Finset α).powersetCard A.card, g T := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset α).powersetCard A.card)
    (g := fun σ : Equiv.Perm α => A.map σ.toEmbedding)
    (fun σ _ => by simp [Finset.mem_powersetCard])]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hc : A.card = T.card := ((Finset.mem_powersetCard.mp hT).2).symm
  rw [Finset.sum_congr rfl (fun σ hσ => by rw [(mem_filter.mp hσ).2]), Finset.sum_const,
    nsmul_eq_mul, sr2ln_fiber_card hc]

/-- The stabilizer size times the number of subsets is the number of permutations. -/
theorem sr2ln_stab_mul (A : Finset α) :
    (((univ : Finset (Equiv.Perm α)).filter fun σ => A.map σ.toEmbedding = A).card : ℝ) *
      ((Fintype.card α).choose A.card : ℝ) = (Fintype.card (Equiv.Perm α) : ℝ) := by
  have := sr2ln_perm_sum_stab A (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Finset.card_powersetCard] at this
  rw [this]

/-- Normalized form: the mean over permutations is the mean over subsets. -/
theorem sr2ln_perm_mean (A : Finset α) (g : Finset α → ℝ) :
    (∑ σ : Equiv.Perm α, g (A.map σ.toEmbedding)) / (Fintype.card (Equiv.Perm α) : ℝ) =
      (∑ T ∈ (univ : Finset α).powersetCard A.card, g T) /
        ((Fintype.card α).choose A.card : ℝ) := by
  have hst := sr2ln_stab_mul A
  have hC : (0 : ℝ) < ((Fintype.card α).choose A.card : ℝ) := by
    exact_mod_cast Nat.choose_pos (by
      calc A.card ≤ (univ : Finset α).card := Finset.card_le_univ A
        _ = Fintype.card α := Finset.card_univ)
  have hP : (0 : ℝ) < (Fintype.card (Equiv.Perm α) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hs : (0 : ℝ) < (((univ : Finset (Equiv.Perm α)).filter
      fun σ => A.map σ.toEmbedding = A).card : ℝ) := by
    by_contra hneg
    have h0 : (((univ : Finset (Equiv.Perm α)).filter
        fun σ => A.map σ.toEmbedding = A).card : ℝ) = 0 := le_antisymm (not_lt.mp hneg) (by positivity)
    rw [h0, zero_mul] at hst; linarith
  rw [sr2ln_perm_sum_stab, ← hst, mul_div_mul_left _ _ hs.ne']

/-- **The `χ` bound for a uniform permutation.** With a fixed target set `X` of `M` positions
and a set `A` of `F` positions moved by a uniform permutation, in a universe of `M + F + S`
positions: the mean of `2^{−t |X ∩ σ(A)|}` is at most `(M+S+F+1) 2^{−B χ_t(m,f;s)}`. -/
theorem sr2ln_perm_chi_mean_le {m f s t : ℚ} (hm : 0 < m) (hf : 0 < f) (hs : 0 ≤ s)
    (ht : 0 < t) (hz : 0 < srChiZ m f t s) {B M F S : ℕ} (hB : 0 < B) (hM : (M : ℚ) = B * m)
    (hF : (F : ℚ) = B * f) (hS : (S : ℚ) = B * s) (hα : Fintype.card α = M + F + S)
    (X A : Finset α) (hX : X.card = M) (hA : A.card = F) :
    (∑ σ : Equiv.Perm α, (2 : ℝ) ^ (-(t : ℝ) * ((X ∩ A.map σ.toEmbedding).card : ℝ))) /
        (Fintype.card (Equiv.Perm α) : ℝ) ≤
      ((M + S + F + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((B : ℝ) * (srChi m f t s : ℝ))) := by
  rw [sr2ln_perm_mean A (fun Q => (2 : ℝ) ^ (-(t : ℝ) * ((X ∩ Q).card : ℝ))), hA]
  have := sr2ln_subset_mean_le hm hf hs ht hz hB hM hF hS hα X hX
  simpa only [Finset.inter_comm X] using this

end PermAvg

/-! ## 2. One block of nested permutations -/

/-- The base target positions: the first `m` of the `m + b` individual positions. -/
def sr2lnT0 (m b : ℕ) : Finset (Fin (m + b)) := univ.map (Fin.castAddEmb b)

/-- The individual positions inside all `m + b + f` positions. -/
def sr2lnInd (m b f : ℕ) : Finset (Fin (m + b + f)) := univ.map (Fin.castAddEmb f)

/-- Target set of a tag: individual permutation `ι`, then family permutation `φ`. -/
def sr2lnTgt {m b f : ℕ} (ι : Equiv.Perm (Fin (m + b))) (φ : Equiv.Perm (Fin (m + b + f))) :
    Finset (Fin (m + b + f)) :=
  (((sr2lnT0 m b).map ι.toEmbedding).map (Fin.castAddEmb f)).map φ.toEmbedding

/-- Envelope of a family: the image of the individual positions. -/
def sr2lnEnv {m b f : ℕ} (φ : Equiv.Perm (Fin (m + b + f))) : Finset (Fin (m + b + f)) :=
  (sr2lnInd m b f).map φ.toEmbedding

theorem sr2lnT0_card (m b : ℕ) : (sr2lnT0 m b).card = m := by simp [sr2lnT0]

theorem sr2lnT0_compl_card (m b : ℕ) : (sr2lnT0 m b)ᶜ.card = b := by
  rw [Finset.card_compl, sr2lnT0_card]; simp

theorem sr2lnInd_card (m b f : ℕ) : (sr2lnInd m b f).card = m + b := by simp [sr2lnInd]

theorem sr2lnInd_compl_card (m b f : ℕ) : (sr2lnInd m b f)ᶜ.card = f := by
  rw [Finset.card_compl, sr2lnInd_card]; simp

theorem sr2lnTgt_card {m b f : ℕ} (ι : Equiv.Perm (Fin (m + b)))
    (φ : Equiv.Perm (Fin (m + b + f))) : (sr2lnTgt ι φ).card = m := by
  simp [sr2lnTgt, sr2lnT0_card]

/-- Every target set of a family lies in its envelope. -/
theorem sr2lnTgt_subset_env {m b f : ℕ} (ι : Equiv.Perm (Fin (m + b)))
    (φ : Equiv.Perm (Fin (m + b + f))) : sr2lnTgt ι φ ⊆ sr2lnEnv φ := by
  unfold sr2lnTgt sr2lnEnv sr2lnInd
  exact Finset.map_subset_map.mpr (Finset.map_subset_map.mpr (Finset.subset_univ _))

/-- **Within a family the outer permutation cancels.** -/
theorem sr2ln_inside_cancel {m b f : ℕ} (ι₁ ι₂ : Equiv.Perm (Fin (m + b)))
    (φ : Equiv.Perm (Fin (m + b + f))) :
    (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card =
      ((sr2lnT0 m b).map ι₁.toEmbedding \ (sr2lnT0 m b).map ι₂.toEmbedding).card := by
  unfold sr2lnTgt
  rw [← Finset.map_sdiff, ← Finset.map_sdiff, Finset.card_map, Finset.card_map]

/-- The complement of the image is the image of the complement. -/
theorem sr2ln_map_compl {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (A : Finset α) : (A.map σ.toEmbedding)ᶜ = Aᶜ.map σ.toEmbedding := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_map_equiv]

/-- Crossing count against a set `Q`: the meet with its complement. -/
theorem sr2ln_sdiff_card {α : Type*} [Fintype α] [DecidableEq α] (P Q : Finset α) :
    (P \ Q).card = (P ∩ Qᶜ).card := by
  rw [Finset.sdiff_eq_inter_compl]

/-- **Across families** the crossing is the meet with the receiver's family positions. -/
theorem sr2ln_outside_eq {m b f : ℕ} (ι₁ : Equiv.Perm (Fin (m + b)))
    (φ₁ φ₂ : Equiv.Perm (Fin (m + b + f))) :
    (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card =
      (sr2lnTgt ι₁ φ₁ ∩ (sr2lnInd m b f)ᶜ.map φ₂.toEmbedding).card := by
  rw [sr2ln_sdiff_card, sr2lnEnv, sr2ln_map_compl]

/-- **Inside mean** (`χ_u(m, b)`): for any donor individual permutation and any common family
permutation, the mean over the receiver's individual permutation of `2^{−t σ}` is at most
`(M + B' + 1) 2^{−B χ_t(m_r, b_r)}` (counts `M = B m_r`, `B' = B b_r`). -/
theorem sr2ln_inside_mean_le {mr br t : ℚ} (hm : 0 < mr) (hb : 0 < br) (ht : 0 < t)
    (hz : 0 < srChiZ mr br t 0) {B m b f : ℕ} (hB : 0 < B) (hM : (m : ℚ) = B * mr)
    (hb' : (b : ℚ) = B * br) (ι₁ : Equiv.Perm (Fin (m + b))) (φ : Equiv.Perm (Fin (m + b + f))) :
    (∑ ι₂ : Equiv.Perm (Fin (m + b)),
        (2 : ℝ) ^ (-(t : ℝ) * ((sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card : ℝ))) /
        (Fintype.card (Equiv.Perm (Fin (m + b))) : ℝ) ≤
      ((m + 0 + b + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((B : ℝ) * (srChi mr br t 0 : ℝ))) := by
  have hrw : ∀ ι₂ : Equiv.Perm (Fin (m + b)),
      (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card =
        ((sr2lnT0 m b).map ι₁.toEmbedding ∩ (sr2lnT0 m b)ᶜ.map ι₂.toEmbedding).card := by
    intro ι₂
    rw [sr2ln_inside_cancel, sr2ln_sdiff_card, sr2ln_map_compl]
  simp only [hrw]
  have h := sr2ln_perm_chi_mean_le (α := Fin (m + b)) (S := 0) hm hb le_rfl ht hz hB hM hb'
    (by simp) (by simp) ((sr2lnT0 m b).map ι₁.toEmbedding) (sr2lnT0 m b)ᶜ
    (by simp [sr2lnT0_card]) (sr2lnT0_compl_card m b)
  simpa using h

/-- **Outside mean** (`χ_u(m, f; b)`): for any donor (individual and family permutations), the
mean over the receiver family's permutation of `2^{−t σ}`, `σ` the donor targets outside the
receiver's envelope, is at most `(M + B' + F + 1) 2^{−B χ_t(m_r, f_r; b_r)}`. -/
theorem sr2ln_outside_mean_le {mr fr br t : ℚ} (hm : 0 < mr) (hf : 0 < fr) (hb : 0 ≤ br)
    (ht : 0 < t) (hz : 0 < srChiZ mr fr t br) {B m b f : ℕ} (hB : 0 < B) (hM : (m : ℚ) = B * mr)
    (hF : (f : ℚ) = B * fr) (hb' : (b : ℚ) = B * br) (ι₁ : Equiv.Perm (Fin (m + b)))
    (φ₁ : Equiv.Perm (Fin (m + b + f))) :
    (∑ φ₂ : Equiv.Perm (Fin (m + b + f)),
        (2 : ℝ) ^ (-(t : ℝ) * ((sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card : ℝ))) /
        (Fintype.card (Equiv.Perm (Fin (m + b + f))) : ℝ) ≤
      ((m + b + f + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((B : ℝ) * (srChi mr fr t br : ℝ))) := by
  simp only [sr2ln_outside_eq]
  exact sr2ln_perm_chi_mean_le (α := Fin (m + b + f)) hm hf hb ht hz hB hM hF hb'
    (by simp; omega) _ _ (sr2lnTgt_card ι₁ φ₁) (sr2lnInd_compl_card m b f)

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
# W16(d) nested kind: the two-level omitted tables (`ModSr2LayNestedKindZbTwo`)

Prefix `sr2lnkzw`.

* `sr2lnkzw_rows`: `sr2lnkzo_rows` for several objectives `i : ι` with their own mean bounds
  `Mi i`, by normalizing each objective by `max 1 (K Mi i)` (summing normalized tests).
* **`sr2lnkzw_two`**: for one block type with omitted widths `(n_o, o_i, o_f)` and chunk widths
  `(y_i, y_f)`, and objectives `j : J` (the moments, each with its own `θ_j ∈ [0, 1]` and
  hypergeometric mean bounds `MI j`, `MO j`), there are an inner table
  `κ : Fin 2^{y_i} → Perm(n_o + o_i)` and an outer table `ψ : Fin 2^{y_f} → Perm(n_o + o_i + o_f)`
  with every row bounded:
  - inside: `Σ_{a' ≠ a} θ_j^{|κ a (T₀) ∖ κ a' (T₀)|} ≤ max 1 (2^{y_i} MI j) (log₂(2^{y_i}|J|) + 2)`;
  - outside, for every inner chunk `i`:
    `Σ_{F' ≠ F} θ_j^{|Tgt(κ i, ψ F) ∖ Env(ψ F')|} ≤ max 1 (2^{y_f} MO j) (log₂(2^{y_f}|J|2^{y_i}) + 2)`.
* `sr2lnkzw_tgt1_card`: `|Tgt(ι₁, 1) ∖ Tgt(ι₂, 1)| = |ι₁(T₀) ∖ ι₂(T₀)|` (the inside mean bound
  `sr2lnklb_in_M` at `f = 0`, `φ = 1`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **Row-bounded tables for several objectives.** -/
theorem sr2lnkzw_rows {P ι : Type*} [Fintype P] [Nonempty P] [DecidableEq P] [Fintype ι] {K : ℕ}
    (x : ι → P → P → ℝ) (Mi : ι → ℝ) (hx0 : ∀ i π π', 0 ≤ x i π π')
    (hx1 : ∀ i π π', x i π π' ≤ 1)
    (hM : ∀ i π, ∑ π', x i π π' ≤ Fintype.card P * Mi i) :
    ∃ om : Fin K → P, ∀ a i, ∑ a' ∈ univ.erase a, x i (om a) (om a') ≤
      max 1 (K * Mi i) * (Real.logb 2 (K * Fintype.card ι) + 2) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; exact ⟨fun a => a.elim0, fun a => a.elim0⟩
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set c : ι → ℝ := fun i => max 1 (K * Mi i)
  have hc1 : ∀ i, 1 ≤ c i := fun i => le_max_left _ _
  have hc0 : ∀ i, 0 < c i := fun i => lt_of_lt_of_le one_pos (hc1 i)
  obtain ⟨om, hom⟩ := sr2lnkzo_rows (K := K) (fun i π π' => x i π π' / c i) (M := 1 / K)
    (s := 1) one_pos (fun i π π' => div_nonneg (hx0 i π π') (hc0 i).le)
    (fun i π π' => (div_le_one (hc0 i)).2 ((hx1 i π π').trans (hc1 i)))
    (fun i π => by
      rw [← sum_div, div_le_iff₀ (hc0 i)]
      refine (hM i π).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hKr, mul_comm]
      exact le_max_right _ _)
    (by rw [mul_one_div_cancel hKr.ne'])
  refine ⟨om, fun a i => ?_⟩
  have h := hom a i
  rw [← sum_div, one_mul, div_le_iff₀ (hc0 i)] at h
  rw [mul_comm]; exact h

/-- The inside crossing at `f = 0`, `φ = 1` is the crossing of the base target images. -/
theorem sr2lnkzw_tgt1_card {m b : ℕ} (ι₁ ι₂ : Equiv.Perm (Fin (m + b))) :
    (sr2lnTgt ι₁ (1 : Equiv.Perm (Fin (m + b + 0))) \ sr2lnTgt ι₂ 1).card =
      ((sr2lnT0 m b).map ι₁.toEmbedding \ (sr2lnT0 m b).map ι₂.toEmbedding).card := by
  unfold sr2lnTgt
  rw [← Finset.map_sdiff, card_map, ← Finset.map_sdiff, card_map]

theorem sr2lnkzw_pow_mem {θ : ℚ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (n : ℕ) :
    0 ≤ ((θ ^ n : ℚ) : ℝ) ∧ ((θ ^ n : ℚ) : ℝ) ≤ 1 := by
  constructor
  · exact_mod_cast pow_nonneg h0 n
  · exact_mod_cast pow_le_one₀ h0 h1

/-- **The two-level tables of one block type.** -/
theorem sr2lnkzw_two {J : Type*} [Fintype J] (no oi of yi yf : ℕ) (θ : J → ℚ)
    (hθ0 : ∀ j, 0 ≤ θ j) (hθ1 : ∀ j, θ j ≤ 1) (MI MO : J → ℝ)
    (hMI : ∀ j (ι₁ : Equiv.Perm (Fin (no + oi))),
      ∑ ι₂ : Equiv.Perm (Fin (no + oi)), ((θ j ^ ((sr2lnT0 no oi).map ι₁.toEmbedding \
        (sr2lnT0 no oi).map ι₂.toEmbedding).card : ℚ) : ℝ) ≤ (no + oi).factorial * MI j)
    (hMO : ∀ j (ι₁ : Equiv.Perm (Fin (no + oi))) (φ₁ : Equiv.Perm (Fin (no + oi + of))),
      ∑ φ₂ : Equiv.Perm (Fin (no + oi + of)),
        ((θ j ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card : ℚ) : ℝ) ≤ (no + oi + of).factorial * MO j) :
    ∃ (κ : Fin (2 ^ yi) → Equiv.Perm (Fin (no + oi)))
      (ψ : Fin (2 ^ yf) → Equiv.Perm (Fin (no + oi + of))),
      (∀ j a, ∑ a' ∈ univ.erase a, ((θ j ^ ((sr2lnT0 no oi).map (κ a).toEmbedding \
          (sr2lnT0 no oi).map (κ a').toEmbedding).card : ℚ) : ℝ) ≤
        max 1 (2 ^ yi * MI j) * (Real.logb 2 (2 ^ yi * Fintype.card J) + 2)) ∧
      (∀ j i F, ∑ F' ∈ univ.erase F,
          ((θ j ^ (sr2lnTgt (κ i) (ψ F) \ sr2lnEnv (ψ F')).card : ℚ) : ℝ) ≤
        max 1 (2 ^ yf * MO j) *
          (Real.logb 2 (2 ^ yf * (Fintype.card J * 2 ^ yi)) + 2)) := by
  classical
  obtain ⟨κ, hκ⟩ := sr2lnkzw_rows (K := 2 ^ yi)
    (fun j (π π' : Equiv.Perm (Fin (no + oi))) => ((θ j ^ ((sr2lnT0 no oi).map π.toEmbedding \
      (sr2lnT0 no oi).map π'.toEmbedding).card : ℚ) : ℝ)) MI
    (fun j _ _ => (sr2lnkzw_pow_mem (hθ0 j) (hθ1 j) _).1)
    (fun j _ _ => (sr2lnkzw_pow_mem (hθ0 j) (hθ1 j) _).2)
    (fun j π => by rw [Fintype.card_perm, Fintype.card_fin]; exact hMI j π)
  obtain ⟨ψ, hψ⟩ := sr2lnkzw_rows (K := 2 ^ yf) (ι := J × Fin (2 ^ yi))
    (fun ji (φ φ' : Equiv.Perm (Fin (no + oi + of))) =>
      ((θ ji.1 ^ (sr2lnTgt (κ ji.2) φ \ sr2lnEnv φ').card : ℚ) : ℝ)) (fun ji => MO ji.1)
    (fun ji _ _ => (sr2lnkzw_pow_mem (hθ0 ji.1) (hθ1 ji.1) _).1)
    (fun ji _ _ => (sr2lnkzw_pow_mem (hθ0 ji.1) (hθ1 ji.1) _).2)
    (fun ji φ => by rw [Fintype.card_perm, Fintype.card_fin]; exact hMO ji.1 (κ ji.2) φ)
  refine ⟨κ, ψ, fun j a => ?_, fun j i F => ?_⟩
  · have h := hκ a j
    push_cast at h ⊢
    exact h
  · have h := hψ F (j, i)
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    push_cast at h ⊢
    exact h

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
# Shared-rows 2.8532298: run-sum of the cyclic product from frame facts (`ModSr2LayCoreRunMath`)

A copy of `srCyclicRawAnswer_eq_runSum_masked` (`ModSrCyclicThreeKeyMath`) in which the route
hypothesis `hroute_lm` / `hΦ_route` is replaced by the per-donor frame facts:
* `Φ` is `1` at the donor's own `(bin, mid, row)` (`phi_on`);
* if `Φ ≠ 0` at `(bin(D), mid(D), row)` and `row` has the donor's AC-prefix, then `row` is the
  donor's row (`phi_fun`).
No route `(bin, mid) ↦ row` is assumed.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

set_option maxHeartbeats 1200000 in
/-- Exact evaluation of `incProdCoeff` of `srCyclicMenuIncInstMasked` at any lift `e < 2 * 2^w - 1`. -/
lemma sr2lcr_coeff_eq {nB numI nJ w nP nBin nRow nMid : ℕ}
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
    (inst : SrListInst nB numI nJ w)
    (eyMask : Fin numI → Fin nJ → Bool)
    (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (decodeMid : Fin nMid → Option (Fin nJ))
    (hdec_lm : ∀ b j, (inst.L b j).Nonempty → decodeMid (leftMiddle b j) = some j)
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ)
    (hnI : numI ≤ (incMixDims s.1 s.2).BC ^ t)
    (hnBin : nBin ≤ (incMixDims s.1 s.2).ACU ^ t)
    (hnMid : nMid ≤ (incMixDims s.1 s.2).AB ^ t * (incMixDims s.1 s.2).ABU ^ t)
    (hnRow : nRow ≤ (incMixDims s.1 s.2).AC ^ t * (incMixDims s.1 s.2).CU ^ t)
    (hnABU_pos : 0 < (incMixDims s.1 s.2).ABU ^ t)
    (hnCU_pos : 0 < (incMixDims s.1 s.2).CU ^ t)
    (hΦ_fun :
      let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
      let nABU := (incMixDims s.1 s.2).ABU ^ t; let nCU := (incMixDims s.1 s.2).CU ^ t
      ∀ b j, (inst.L b j).Nonempty →
        incPhi x (pointBin (b, pool j)).val ((leftMiddle b j).val % nABU)
            ((pointFullRow (b, pool j)).val % nCU) = 1 ∧
        ∀ row : Fin nRow, incPhi x (pointBin (b, pool j)).val ((leftMiddle b j).val % nABU)
            (row.val % nCU) ≠ 0 →
          (pointFullRow (b, pool j)).val / nCU = row.val / nCU → pointFullRow (b, pool j) = row)
    (i : Fin numI) (bin : Fin nBin) (row : Fin nRow) (e : ℕ) (he : e < 2 * 2 ^ w - 1) :
    let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
      leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
    let ac := row.val / x.nCU; let cu := row.val % x.nCU
    (incProdCoeff x i.val ac bin.val cu (2 * e),
     incProdCoeff x i.val ac bin.val cu (2 * e + 1)) =
      ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
          eyMask i bj.2 = true ∧
          (inst.L bj.1 bj.2).Nonempty ∧
          pointBin (bj.1, pool bj.2) = bin ∧ pointFullRow (bj.1, pool bj.2) = row),
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
            (-l + pointPhase (bj.1, pool bj.2)).val + (inst.T i bj.2).val = e),
          ((1 : ℤ), (bj.2.val : ℤ)) := by
  dsimp only
  set x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
    leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
  let Q := 2 ^ w
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hxABU_pos : 0 < x.nABU := hnABU_pos
  have hxCU_pos : 0 < x.nCU := hnCU_pos
  have hL_eq : x.L = 2 * Q := rfl
  set ac := row.val / x.nCU; set cu := row.val % x.nCU
  have hi_lt : i.val < x.nBC := lt_of_lt_of_le i.isLt hnI
  have hbin_lt : bin.val < x.nACU := lt_of_lt_of_le bin.isLt hnBin
  have hac_lt : ac < x.nAC := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le row.isLt hnRow)
  have hcu_lt : cu < x.nCU := Nat.mod_lt _ hxCU_pos
  have hX_eq : ∀ ab < x.nAB, ∀ abu < x.nABU, ∀ e' < 2 * Q,
      x.X.getD ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * (2 * Q) + e') 0 =
        if h : ab * x.nABU + abu < nMid then
          let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
            x.nCU ac bin ⟨ab * x.nABU + abu, h⟩ (e' / 2)
          if e' % 2 = 0 then val.1 else val.2
        else 0 := by
    intro ab hab abu habu e' he'
    have h1 : ab * x.nAC + ac < x.nAB * x.nAC := by have := Nat.mul_le_mul_right x.nAC hab; rw [Nat.succ_mul] at this; omega
    have h2 : (ab * x.nAC + ac) * x.nACU + bin.val < x.nAB * x.nAC * x.nACU := by have := Nat.mul_le_mul_right x.nACU h1; rw [Nat.succ_mul] at this; omega
    have h3 : ((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu < x.nAB * x.nAC * x.nACU * x.nABU := by
      have := Nat.mul_le_mul_right x.nABU h2; rw [Nat.succ_mul] at this; omega
    have hidx : ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * (2 * Q) + e') <
        x.nAB * x.nAC * x.nACU * x.nABU * (2 * Q) := by
      have := Nat.mul_le_mul_right (2 * Q) h3; rw [Nat.succ_mul] at this; omega
    have hmL : ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * (2 * Q) + e') % (2 * Q) = e' := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he']
    have hdL : ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * (2 * Q) + e') / (2 * Q) =
        ((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he', add_zero]
    have hmABU : (((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) % x.nABU = abu := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt habu]
    have hdABU : (((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) / x.nABU = (ab * x.nAC + ac) * x.nACU + bin.val := by
      rw [mul_comm, Nat.mul_add_div hxABU_pos, Nat.div_eq_of_lt habu, add_zero]
    have hmACU : ((ab * x.nAC + ac) * x.nACU + bin.val) % x.nACU = bin.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbin_lt]
    have hdACU : ((ab * x.nAC + ac) * x.nACU + bin.val) / x.nACU = ab * x.nAC + ac := by
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nACU), Nat.div_eq_of_lt hbin_lt, add_zero]
    have hmAC : (ab * x.nAC + ac) % x.nAC = ac := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hac_lt]
    have hdAC : (ab * x.nAC + ac) / x.nAC = ab := by
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAC), Nat.div_eq_of_lt hac_lt, add_zero]
    have hX_def : x.X = (List.range (x.nAB * x.nAC * x.nACU * x.nABU * (2 * Q))).map fun k =>
        let e := k % (2 * Q); let r := k / (2 * Q); let e₁ := e / 2; let ch := e % 2
        let abu := r % x.nABU; let r1 := r / x.nABU; let acu := r1 % x.nACU; let r2 := r1 / x.nACU
        let ac := r2 % x.nAC; let ab := r2 / x.nAC; let mid := ab * x.nABU + abu
        if h : acu < nBin ∧ mid < nMid then
          let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
            x.nCU ac ⟨acu, h.1⟩ ⟨mid, h.2⟩ e₁
          if ch = 0 then val.1 else val.2
        else 0 := rfl
    rw [hX_def, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
    simp only [Option.map_some, Option.getD_some, hmL, hdL, hmABU, hdABU, hmACU, hdACU, hmAC, hdAC,
      bin.isLt, true_and, Fin.eta]
  have hY_eq : ∀ ab < x.nAB, ∀ abu < x.nABU, ∀ e' < 2 * Q,
      x.Y.getD (((i.val * x.nAB + ab) * x.nABU + abu) * (2 * Q) + e') 0 =
        if h : ab * x.nABU + abu < nMid then
          match decodeMid ⟨ab * x.nABU + abu, h⟩ with
          | some j => if eyMask i j = true ∧ e' = 2 * (inst.T i j).val then 1 else 0
          | none => 0
        else 0 := by
    intro ab hab abu habu e' he'
    have h1 : i.val * x.nAB + ab < x.nBC * x.nAB := by have := Nat.mul_le_mul_right x.nAB hi_lt; rw [Nat.succ_mul] at this; omega
    have h2 : (i.val * x.nAB + ab) * x.nABU + abu < x.nBC * x.nAB * x.nABU := by
      have := Nat.mul_le_mul_right x.nABU h1; rw [Nat.succ_mul] at this; omega
    have hidx : ((i.val * x.nAB + ab) * x.nABU + abu) * (2 * Q) + e' < x.nBC * x.nAB * x.nABU * (2 * Q) := by
      have := Nat.mul_le_mul_right (2 * Q) h2; rw [Nat.succ_mul] at this; omega
    have hmL : (((i.val * x.nAB + ab) * x.nABU + abu) * (2 * Q) + e') % (2 * Q) = e' := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he']
    have hdL : (((i.val * x.nAB + ab) * x.nABU + abu) * (2 * Q) + e') / (2 * Q) = (i.val * x.nAB + ab) * x.nABU + abu := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he', add_zero]
    have hmABU : ((i.val * x.nAB + ab) * x.nABU + abu) % x.nABU = abu := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt habu]
    have hdABU : ((i.val * x.nAB + ab) * x.nABU + abu) / x.nABU = i.val * x.nAB + ab := by
      rw [mul_comm, Nat.mul_add_div hxABU_pos, Nat.div_eq_of_lt habu, add_zero]
    have hmAB : (i.val * x.nAB + ab) % x.nAB = ab := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hab]
    have hdAB : (i.val * x.nAB + ab) / x.nAB = i.val := by
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAB), Nat.div_eq_of_lt hab, add_zero]
    have hY_def : x.Y = (List.range (x.nBC * x.nAB * x.nABU * (2 * Q))).map fun k =>
        let e := k % (2 * Q); let r := k / (2 * Q); let abu := r % x.nABU; let r1 := r / x.nABU
        let ab := r1 % x.nAB; let bc := r1 / x.nAB; let mid := ab * x.nABU + abu
        if h : bc < numI ∧ mid < nMid then
          match decodeMid ⟨mid, h.2⟩ with
          | some j => if eyMask ⟨bc, h.1⟩ j = true ∧ e = 2 * (inst.T ⟨bc, h.1⟩ j).val then 1 else 0
          | none => 0
        else 0 := rfl
    rw [hY_def, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
    simp only [Option.map_some, Option.getD_some, hmL, hdL, hmABU, hdABU, hmAB, hdAB, i.isLt, true_and, Fin.eta]
  have hconv : ∀ ab < x.nAB, ∀ abu < x.nABU,
      (∑ e₁ ∈ Finset.range x.L,
        (if e₁ ≤ 2 * e ∧ 2 * e - e₁ < x.L then
          x.X.getD ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * x.L + e₁) 0 *
            x.Y.getD (((i.val * x.nAB + ab) * x.nABU + abu) * x.L + (2 * e - e₁)) 0 else 0),
       ∑ e₁ ∈ Finset.range x.L,
        (if e₁ ≤ 2 * e + 1 ∧ 2 * e + 1 - e₁ < x.L then
          x.X.getD ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * x.L + e₁) 0 *
            x.Y.getD (((i.val * x.nAB + ab) * x.nABU + abu) * x.L + (2 * e + 1 - e₁)) 0 else 0)) =
      if h : ab * x.nABU + abu < nMid then
        match decodeMid ⟨ab * x.nABU + abu, h⟩ with
        | some j =>
          if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
            srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
              x.nCU ac bin ⟨ab * x.nABU + abu, h⟩ (e - (inst.T i j).val)
          else (0, 0)
        | none => (0, 0)
      else (0, 0) := by
    intro ab hab abu habu
    rw [hL_eq]
    by_cases hm : ab * x.nABU + abu < nMid
    · simp only [hm, ↓reduceDIte]
      cases hdec : decodeMid ⟨ab * x.nABU + abu, hm⟩ with
      | none =>
        ext <;> dsimp only <;>
        · refine Finset.sum_eq_zero fun e₁ _ => ?_
          split_ifs with hc
          · rw [hY_eq ab hab abu habu _ hc.2]; simp [hm, hdec]
          · rfl
      | some j =>
        let tj := (inst.T i j).val
        have htj : tj < Q := ZMod.val_lt _
        by_cases hmask : eyMask i j = true
        · by_cases hrange : (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q
          · simp only [hmask, hrange, and_self, ↓reduceIte]
            ext <;> dsimp only
            · rw [Finset.sum_eq_single (2 * (e - tj))]
              · have hlt1 : 2 * (e - tj) < 2 * Q := by dsimp only [tj]; omega
                have hsub : 2 * e - 2 * (e - tj) = 2 * tj := by dsimp only [tj]; omega
                simp only [show 2 * (e - tj) ≤ 2 * e by dsimp only [tj]; omega, hsub, show 2 * tj < 2 * Q by omega, and_self, ↓reduceIte]
                rw [hX_eq ab hab abu habu _ hlt1, hY_eq ab hab abu habu _ (by omega)]
                simp [hm, hdec, hmask, Nat.mul_div_right _ (by omega : 0 < 2), tj]
              · intro e₁ he₁ hne; rw [Finset.mem_range] at he₁
                split_ifs with hc
                · rw [hY_eq ab hab abu habu _ hc.2]; simp only [hm, ↓reduceDIte, hdec]
                  simp [hmask, show 2 * e - e₁ ≠ 2 * tj by dsimp only [tj] at *; omega, tj]
                · rfl
              · intro hnot; exact absurd (Finset.mem_range.mpr (by dsimp only [tj]; omega)) hnot
            · rw [Finset.sum_eq_single (2 * (e - tj) + 1)]
              · have hlt1 : 2 * (e - tj) + 1 < 2 * Q := by dsimp only [tj]; omega
                have hsub : 2 * e + 1 - (2 * (e - tj) + 1) = 2 * tj := by dsimp only [tj]; omega
                simp only [show 2 * (e - tj) + 1 ≤ 2 * e + 1 by dsimp only [tj]; omega, hsub, show 2 * tj < 2 * Q by omega, and_self, ↓reduceIte]
                rw [hX_eq ab hab abu habu _ hlt1, hY_eq ab hab abu habu _ (by omega)]
                simp [hm, hdec, hmask, show (2 * (e - tj) + 1) / 2 = e - tj by omega, show (2 * (e - tj) + 1) % 2 = 1 by omega, tj]
              · intro e₁ he₁ hne; rw [Finset.mem_range] at he₁
                split_ifs with hc
                · rw [hY_eq ab hab abu habu _ hc.2]; simp only [hm, ↓reduceDIte, hdec]
                  simp [hmask, show 2 * e + 1 - e₁ ≠ 2 * tj by dsimp only [tj] at *; omega, tj]
                · rfl
              · intro hnot; exact absurd (Finset.mem_range.mpr (by dsimp only [tj]; omega)) hnot
          · simp only [hmask, hrange, true_and, ↓reduceIte]
            ext <;> dsimp only <;>
            · refine Finset.sum_eq_zero fun e₁ he₁ => ?_
              rw [Finset.mem_range] at he₁
              split_ifs with hc
              · rw [hY_eq ab hab abu habu _ hc.2]; simp only [hm, ↓reduceDIte, hdec]
                split_ifs with hteq
                · dsimp only [tj] at htj; omega
                · simp
              · rfl
        · simp only [hmask, false_and, ↓reduceIte]
          ext <;> dsimp only <;>
          · refine Finset.sum_eq_zero fun e₁ _ => ?_
            split_ifs with hc
            · rw [hY_eq ab hab abu habu _ hc.2]; simp [hm, hdec, hmask]
            · rfl
    · simp only [hm, ↓reduceDIte]
      ext <;> dsimp only <;>
      · refine Finset.sum_eq_zero fun e₁ _ => ?_
        split_ifs with hc
        · rw [hY_eq ab hab abu habu _ hc.2]; simp [hm]
        · rfl
  unfold incProdCoeff
  have hpair : ∀ (f : ℕ → ℕ → ℤ × ℤ),
      (∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU, (f ab abu).1,
       ∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU, (f ab abu).2) =
      ∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU, f ab abu := fun f => by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hstep1 :
      (∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU,
        incPhi x bin.val abu cu * ∑ e₁ ∈ Finset.range x.L,
          (if e₁ ≤ 2 * e ∧ 2 * e - e₁ < x.L then
            x.X.getD ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * x.L + e₁) 0 *
              x.Y.getD (((i.val * x.nAB + ab) * x.nABU + abu) * x.L + (2 * e - e₁)) 0 else 0),
       ∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU,
        incPhi x bin.val abu cu * ∑ e₁ ∈ Finset.range x.L,
          (if e₁ ≤ 2 * e + 1 ∧ 2 * e + 1 - e₁ < x.L then
            x.X.getD ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * x.L + e₁) 0 *
              x.Y.getD (((i.val * x.nAB + ab) * x.nABU + abu) * x.L + (2 * e + 1 - e₁)) 0 else 0)) =
      ∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU,
        (if h : ab * x.nABU + abu < nMid then
          match decodeMid ⟨ab * x.nABU + abu, h⟩ with
          | some j =>
            if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
              let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                x.nCU ac bin ⟨ab * x.nABU + abu, h⟩ (e - (inst.T i j).val)
              (incPhi x bin.val abu cu * val.1, incPhi x bin.val abu cu * val.2)
            else (0, 0)
          | none => (0, 0)
        else (0, 0)) := by
    rw [← hpair]; ext <;> dsimp only <;>
      refine Finset.sum_congr rfl fun ab hab => Finset.sum_congr rfl fun abu habu => ?_
    · rw [Finset.mem_range] at hab habu
      have hc := congrArg Prod.fst (hconv ab hab abu habu); dsimp only at hc; rw [hc]
      by_cases hm : ab * x.nABU + abu < nMid
      · simp only [hm, ↓reduceDIte]; cases decodeMid ⟨ab * x.nABU + abu, hm⟩ <;> simp; split_ifs <;> simp
      · simp [hm]
    · rw [Finset.mem_range] at hab habu
      have hc := congrArg Prod.snd (hconv ab hab abu habu); dsimp only at hc; rw [hc]
      by_cases hm : ab * x.nABU + abu < nMid
      · simp only [hm, ↓reduceDIte]; cases decodeMid ⟨ab * x.nABU + abu, hm⟩ <;> simp; split_ifs <;> simp
      · simp [hm]
  rw [hstep1]
  have hflat : ∀ g : ℕ → ℤ × ℤ,
      ∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU, g (ab * x.nABU + abu) =
      ∑ m ∈ Finset.range (x.nAB * x.nABU), g m := fun g => by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => p.1 * x.nABU + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp; rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rw [Finset.mem_range] at h1 h2 ⊢; have := Nat.mul_le_mul_right x.nABU h1; rw [Nat.succ_mul] at this; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨_, h1b⟩; rcases Finset.mem_product.mp hp₂ with ⟨_, h2b⟩
      rw [Finset.mem_range] at h1b h2b
      exact Prod.ext
        (by have := congrArg (· / x.nABU) heq; simpa [mul_comm _ x.nABU, Nat.mul_add_div hxABU_pos, Nat.div_eq_of_lt h1b, Nat.div_eq_of_lt h2b] using this)
        (by have := congrArg (· % x.nABU) heq; simpa [mul_comm _ x.nABU, Nat.mul_add_mod, Nat.mod_eq_of_lt h1b, Nat.mod_eq_of_lt h2b] using this)
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨(m / x.nABU, m % x.nABU), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm)),
        Finset.mem_range.mpr (Nat.mod_lt _ hxABU_pos)⟩, by rw [mul_comm, Nat.div_add_mod]⟩
  have hrew : (∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU,
        if h : ab * x.nABU + abu < nMid then
          match decodeMid ⟨ab * x.nABU + abu, h⟩ with
          | some j =>
            if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
              let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                x.nCU ac bin ⟨ab * x.nABU + abu, h⟩ (e - (inst.T i j).val)
              (incPhi x bin.val abu cu * val.1, incPhi x bin.val abu cu * val.2)
            else (0, 0)
          | none => (0, 0)
        else (0, 0)) =
      ∑ m : Fin nMid,
        match decodeMid m with
        | some j =>
          if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
            let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
              x.nCU ac bin m (e - (inst.T i j).val)
            (incPhi x bin.val (m.val % x.nABU) cu * val.1, incPhi x bin.val (m.val % x.nABU) cu * val.2)
          else (0, 0)
        | none => (0, 0) := by
    have h1 : (∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU,
        if h : ab * x.nABU + abu < nMid then
          match decodeMid ⟨ab * x.nABU + abu, h⟩ with
          | some j =>
            if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
              let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                x.nCU ac bin ⟨ab * x.nABU + abu, h⟩ (e - (inst.T i j).val)
              (incPhi x bin.val abu cu * val.1, incPhi x bin.val abu cu * val.2)
            else (0, 0)
          | none => (0, 0)
        else (0, 0)) =
      ∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU,
        (fun m => if h : m < nMid then
          match decodeMid ⟨m, h⟩ with
          | some j =>
            if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
              let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                x.nCU ac bin ⟨m, h⟩ (e - (inst.T i j).val)
              (incPhi x bin.val (m % x.nABU) cu * val.1, incPhi x bin.val (m % x.nABU) cu * val.2)
            else (0, 0)
          | none => (0, 0)
        else (0, 0)) (ab * x.nABU + abu) := by
      refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun abu habu => ?_
      rw [Finset.mem_range] at habu
      simp only [show (ab * x.nABU + abu) % x.nABU = abu by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt habu]]
    rw [h1]
    rw [hflat (fun m => if h : m < nMid then
          match decodeMid ⟨m, h⟩ with
          | some j =>
            if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
              let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                x.nCU ac bin ⟨m, h⟩ (e - (inst.T i j).val)
              (incPhi x bin.val (m % x.nABU) cu * val.1, incPhi x bin.val (m % x.nABU) cu * val.2)
            else (0, 0)
          | none => (0, 0)
        else (0, 0))]
    have hnMid' : nMid ≤ x.nAB * x.nABU := hnMid
    rw [← Finset.sum_subset (Finset.range_mono hnMid')
      (fun m _ hm => by rw [Finset.mem_range] at hm; simp [hm])]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ => by simp [m.isLt]
  rw [hrew]
  have hmid_fiber : ∀ mid : Fin nMid,
      (match decodeMid mid with
      | some j =>
        if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
          let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
            x.nCU ac bin mid (e - (inst.T i j).val)
          (incPhi x bin.val (mid.val % x.nABU) cu * val.1, incPhi x bin.val (mid.val % x.nABU) cu * val.2)
        else (0, 0)
      | none => (0, 0)) =
      ∑ bj ∈ (Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
          eyMask i bj.2 = true ∧
          (inst.L bj.1 bj.2).Nonempty ∧
          pointBin (bj.1, pool bj.2) = bin ∧ pointFullRow (bj.1, pool bj.2) = row)).filter
          (fun bj : Fin nB × Fin nJ => leftMiddle bj.1 bj.2 = mid),
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
            (-l + pointPhase (bj.1, pool bj.2)).val + (inst.T i bj.2).val = e),
          ((1 : ℤ), (bj.2.val : ℤ)) := by
    intro mid
    have hΦ' : ∀ b j, (inst.L b j).Nonempty →
        incPhi x (pointBin (b, pool j)).val ((leftMiddle b j).val % x.nABU)
            ((pointFullRow (b, pool j)).val % x.nCU) = 1 ∧
        ∀ row : Fin nRow, incPhi x (pointBin (b, pool j)).val ((leftMiddle b j).val % x.nABU)
            (row.val % x.nCU) ≠ 0 →
          (pointFullRow (b, pool j)).val / x.nCU = row.val / x.nCU → pointFullRow (b, pool j) = row :=
      hΦ_fun
    have hRHS_phi : ∀ bj ∈ (Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
          eyMask i bj.2 = true ∧ (inst.L bj.1 bj.2).Nonempty ∧
          pointBin (bj.1, pool bj.2) = bin ∧ pointFullRow (bj.1, pool bj.2) = row)).filter
          (fun bj : Fin nB × Fin nJ => leftMiddle bj.1 bj.2 = mid),
        incPhi x bin.val (mid.val % x.nABU) cu = 1 := by
      intro bj hbj
      have h1 := Finset.mem_filter.mp hbj; have h2 := (Finset.mem_filter.mp h1.1).2
      have h3 := (hΦ' bj.1 bj.2 h2.2.1).1
      rw [h2.2.2.1, h1.2, h2.2.2.2] at h3; exact h3
    cases hdec : decodeMid mid with
    | none =>
      symm; refine Finset.sum_eq_zero fun bj hbj => ?_
      have h1 := Finset.mem_filter.mp hbj; have h2 := (Finset.mem_filter.mp h1.1).2
      have hd := hdec_lm bj.1 bj.2 h2.2.1; rw [h1.2, hdec] at hd; exact absurd hd (by simp)
    | some j =>
      by_cases hmask : eyMask i j = true
      · by_cases hphi0 : incPhi x bin.val (mid.val % x.nABU) cu = 0
        · have hR0 : ∑ bj ∈ (Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
                eyMask i bj.2 = true ∧
                (inst.L bj.1 bj.2).Nonempty ∧
                pointBin (bj.1, pool bj.2) = bin ∧ pointFullRow (bj.1, pool bj.2) = row)).filter
                (fun bj : Fin nB × Fin nJ => leftMiddle bj.1 bj.2 = mid),
              ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
                  (-l + pointPhase (bj.1, pool bj.2)).val + (inst.T i bj.2).val = e),
                ((1 : ℤ), (bj.2.val : ℤ)) = (0, 0) := by
            refine Finset.sum_eq_zero fun bj hbj => ?_
            have h3 := hRHS_phi bj hbj; rw [hphi0] at h3; exact absurd h3 (by norm_num)
          rw [hR0]; dsimp only; split_ifs <;> simp [hphi0]
        · have hS_eq : Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
                (inst.L bj.1 bj.2).Nonempty ∧ pointBin (bj.1, pool bj.2) = bin ∧
                (pointFullRow (bj.1, pool bj.2)).val / x.nCU = ac ∧ leftMiddle bj.1 bj.2 = mid) =
              (Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
                eyMask i bj.2 = true ∧ (inst.L bj.1 bj.2).Nonempty ∧ pointBin (bj.1, pool bj.2) = bin ∧
                pointFullRow (bj.1, pool bj.2) = row)).filter (fun bj => leftMiddle bj.1 bj.2 = mid) := by
            rw [Finset.filter_filter]; ext bj; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hen, hpb, hac', hlm⟩
              have hjeq : bj.2 = j := by
                have hd := hdec_lm bj.1 bj.2 hen; rw [hlm, hdec] at hd; exact (Option.some.inj hd).symm
              have hrow : pointFullRow (bj.1, pool bj.2) = row := by
                refine (hΦ' bj.1 bj.2 hen).2 row ?_ hac'
                rw [hpb, hlm]; exact hphi0
              exact ⟨⟨hjeq ▸ hmask, hen, hpb, hrow⟩, hlm⟩
            · rintro ⟨⟨_, hen, hpb, hpr⟩, hlm⟩; exact ⟨hen, hpb, by rw [hpr], hlm⟩
          by_cases hrange : (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q
          · by_cases hne : ((Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
                eyMask i bj.2 = true ∧ (inst.L bj.1 bj.2).Nonempty ∧ pointBin (bj.1, pool bj.2) = bin ∧
                pointFullRow (bj.1, pool bj.2) = row)).filter (fun bj => leftMiddle bj.1 bj.2 = mid)).Nonempty
            · have hphi1 : incPhi x bin.val (mid.val % x.nABU) cu = 1 :=
                hRHS_phi _ hne.choose_spec
              simp only [hmask, hrange, and_self, ↓reduceIte, hphi1, one_mul]
              unfold srCyclicLeftEntry; rw [hS_eq]
              refine Finset.sum_congr rfl fun bj hbj => ?_
              have h1 := Finset.mem_filter.mp hbj; have h2 := (Finset.mem_filter.mp h1.1).2
              have hjeq : bj.2 = j := by have hd := hdec_lm bj.1 bj.2 h2.2.1; rw [h1.2, hdec] at hd; exact (Option.some.inj hd).symm
              rw [hjeq]; refine Finset.sum_congr ?_ fun _ _ => rfl
              ext l; simp only [Finset.mem_filter]
              exact ⟨fun ⟨hl, heq⟩ => ⟨hl, by omega⟩, fun ⟨hl, heq⟩ => ⟨hl, by omega⟩⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hne
              simp only [hmask, hrange, and_self, ↓reduceIte]
              unfold srCyclicLeftEntry; rw [hS_eq, hne]; simp
          · simp only [hmask, hrange, true_and, ↓reduceIte]
            symm; refine Finset.sum_eq_zero fun bj hbj => ?_
            have h1 := Finset.mem_filter.mp hbj; have h2 := (Finset.mem_filter.mp h1.1).2
            have hjeq : bj.2 = j := by have hd := hdec_lm bj.1 bj.2 h2.2.1; rw [h1.2, hdec] at hd; exact (Option.some.inj hd).symm
            rw [hjeq]; refine Finset.sum_eq_zero fun l hl => ?_
            have hle := (Finset.mem_filter.mp hl).2; have hlt := ZMod.val_lt (-l + pointPhase (bj.1, pool j)); omega
      · simp only [hmask, false_and, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun bj hbj => ?_
        have h1 := Finset.mem_filter.mp hbj; have h2 := (Finset.mem_filter.mp h1.1).2
        have hjeq : bj.2 = j := by have hd := hdec_lm bj.1 bj.2 h2.2.1; rw [h1.2, hdec] at hd; exact (Option.some.inj hd).symm
        exact absurd (hjeq ▸ h2.1) hmask
  refine (Finset.sum_congr rfl fun mid _ => hmid_fiber mid).trans ?_
  exact Finset.sum_fiberwise_of_maps_to
    (f := fun bj : Fin nB × Fin nJ => ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
      (-l + pointPhase (bj.1, pool bj.2)).val + (inst.T i bj.2).val = e), ((1 : ℤ), (bj.2.val : ℤ)))
    (g := fun bj : Fin nB × Fin nJ => leftMiddle bj.1 bj.2) (fun _ _ => Finset.mem_univ _)

set_option maxHeartbeats 1200000 in
/-- **Exact Masked Run-Sum Theorem (`srCyclicRawAnswer_eq_runSum_masked`)**:
summing the two lifts `target` and `target + Q` of `srCyclicMenuIncInstMasked` equals the exact sum
over all enabled `(b, j)` with `eyMask (readI r) j = true` in the same `(bin, row)` run and
`l ∈ L(b, j)` satisfying `d + (l - ξ_D + ξ_P) = T[i, j]` in `ZMod (2 ^ w)`. -/
theorem sr2lcr_runSum_masked {nB numI nJ w nP nBin nRow nMid nR : ℕ}
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
    (inst : SrListInst nB numI nJ w)
    (eyMask : Fin numI → Fin nJ → Bool)
    (pool : Fin nJ → Fin nP)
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
    (hnABU_pos : 0 < (incMixDims s.1 s.2).ABU ^ t)
    (hnCU_pos : 0 < (incMixDims s.1 s.2).CU ^ t)
    (hΦ_fun :
      let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
      let nABU := (incMixDims s.1 s.2).ABU ^ t; let nCU := (incMixDims s.1 s.2).CU ^ t
      ∀ b j, (inst.L b j).Nonempty →
        incPhi x (pointBin (b, pool j)).val ((leftMiddle b j).val % nABU)
            ((pointFullRow (b, pool j)).val % nCU) = 1 ∧
        ∀ row : Fin nRow, incPhi x (pointBin (b, pool j)).val ((leftMiddle b j).val % nABU)
            (row.val % nCU) ≠ 0 →
          (pointFullRow (b, pool j)).val / nCU = row.val / nCU → pointFullRow (b, pool j) = row)
    (r : Fin nR) (a : Fin nP) :
    let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
      leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
    srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD r a =
      ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
          eyMask (readI r) bj.2 = true ∧
          (inst.L bj.1 bj.2).Nonempty ∧
          pointBin (bj.1, pool bj.2) = pointBin (readBlock r, a) ∧
          pointFullRow (bj.1, pool bj.2) = pointFullRow (readBlock r, a)),
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
            readD r + (l - pointPhase (bj.1, pool bj.2) + pointPhase (readBlock r, a)) =
              inst.T (readI r) bj.2),
          ((1 : ℤ), (bj.2.val : ℤ)) := by
  dsimp only
  set x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
    leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
  let Q := 2 ^ w
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hxCU_pos : 0 < x.nCU := hnCU_pos
  set pR := (readBlock r, a)
  set bin := pointBin pR; set row := pointFullRow pR
  set ac := row.val / x.nCU; set cu := row.val % x.nCU
  set pos := ((((readI r).val * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu) * (4 * Q - 1)
  set target := (readD r + pointPhase pR).val
  have htarget_lt : target < Q := ZMod.val_lt _
  have hi_lt : (readI r).val < x.nBC := lt_of_lt_of_le (readI r).isLt hnI
  have hbin_lt : bin.val < x.nACU := lt_of_lt_of_le bin.isLt hnBin
  have hac_lt : ac < x.nAC := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le row.isLt hnRow)
  have hcu_lt : cu < x.nCU := Nat.mod_lt _ hxCU_pos
  have hflat_lt : (((readI r).val * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu <
      x.nBC * x.nAC * x.nACU * x.nCU := by
    have h1 : (readI r).val * x.nAC + ac < x.nBC * x.nAC := by have := Nat.mul_le_mul_right x.nAC hi_lt; rw [Nat.succ_mul] at this; omega
    have h2 : ((readI r).val * x.nAC + ac) * x.nACU + bin.val < x.nBC * x.nAC * x.nACU := by
      have := Nat.mul_le_mul_right x.nACU h1; rw [Nat.succ_mul] at this; omega
    have h3 := Nat.mul_le_mul_right x.nCU h2; rw [Nat.succ_mul] at h3; omega
  have h2L : 2 * x.L - 1 = 4 * Q - 1 := by simp [x, srCyclicMenuIncInstMasked, Q]; omega
  have hgetZ : ∀ e' < 4 * Q - 1,
      (incProdList x).getD (pos + e') 0 = incProdCoeff x (readI r).val ac bin.val cu e' := by
    intro e' he'
    have hlenZ : x.lenZ = x.nBC * x.nAC * x.nACU * x.nCU * (4 * Q - 1) := by simp [IncProdInst.lenZ, h2L]
    have hk_lt : pos + e' < x.lenZ := by
      rw [hlenZ]; have := Nat.mul_le_mul_right (4 * Q - 1) hflat_lt; rw [Nat.succ_mul] at this; omega
    have hm : (pos + e') % (4 * Q - 1) = e' := by dsimp only [pos]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he']
    have hd : (pos + e') / (4 * Q - 1) = (((readI r).val * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu := by
      dsimp only [pos]; rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he', add_zero]
    have hmCU : ((((readI r).val * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu) % x.nCU = cu := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcu_lt]
    have hdCU : ((((readI r).val * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu) / x.nCU =
        ((readI r).val * x.nAC + ac) * x.nACU + bin.val := by
      rw [mul_comm, Nat.mul_add_div hxCU_pos, Nat.div_eq_of_lt hcu_lt, add_zero]
    have hmACU : (((readI r).val * x.nAC + ac) * x.nACU + bin.val) % x.nACU = bin.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbin_lt]
    have hdACU : (((readI r).val * x.nAC + ac) * x.nACU + bin.val) / x.nACU = (readI r).val * x.nAC + ac := by
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nACU), Nat.div_eq_of_lt hbin_lt, add_zero]
    have hmAC : ((readI r).val * x.nAC + ac) % x.nAC = ac := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hac_lt]
    have hdAC : ((readI r).val * x.nAC + ac) / x.nAC = (readI r).val := by
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAC), Nat.div_eq_of_lt hac_lt, add_zero]
    simp only [incProdList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk_lt,
      Option.map_some, Option.getD_some, h2L, hm, hd, hmCU, hdCU, hmACU, hdACU, hmAC, hdAC]
  unfold srCyclicRawAnswer
  dsimp only [Q, pR, bin, row, ac, cu, pos, target]
  have hL1 : ((incProdList x).getD (pos + 2 * target) 0,
              (incProdList x).getD (pos + 2 * target + 1) 0) =
      ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
          eyMask (readI r) bj.2 = true ∧
          (inst.L bj.1 bj.2).Nonempty ∧
          pointBin (bj.1, pool bj.2) = bin ∧ pointFullRow (bj.1, pool bj.2) = row),
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
            (-l + pointPhase (bj.1, pool bj.2)).val + (inst.T (readI r) bj.2).val = target),
          ((1 : ℤ), (bj.2.val : ℤ)) := by
    rw [hgetZ (2 * target) (by omega), show pos + 2 * target + 1 = pos + (2 * target + 1) by omega,
        hgetZ (2 * target + 1) (by omega)]
    exact sr2lcr_coeff_eq s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
      leftMiddle decodeMid hdec_lm Bd PHI X_OUT Y_OUT Z_OUT
      hnI hnBin hnMid hnRow hnABU_pos hnCU_pos hΦ_fun (readI r) bin row target (by omega)
  have hL2 : (if target + 1 < Q then
                ((incProdList x).getD (pos + 2 * (target + Q)) 0,
                 (incProdList x).getD (pos + 2 * (target + Q) + 1) 0)
              else (0, 0)) =
      ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
          eyMask (readI r) bj.2 = true ∧
          (inst.L bj.1 bj.2).Nonempty ∧
          pointBin (bj.1, pool bj.2) = bin ∧ pointFullRow (bj.1, pool bj.2) = row),
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
            target + 1 < Q ∧
            (-l + pointPhase (bj.1, pool bj.2)).val + (inst.T (readI r) bj.2).val = target + Q),
          ((1 : ℤ), (bj.2.val : ℤ)) := by
    split_ifs with ht2
    · rw [hgetZ (2 * (target + Q)) (by omega),
          show pos + 2 * (target + Q) + 1 = pos + (2 * (target + Q) + 1) by omega,
          hgetZ (2 * (target + Q) + 1) (by omega)]
      have hc := sr2lcr_coeff_eq s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid hdec_lm Bd PHI X_OUT Y_OUT Z_OUT
        hnI hnBin hnMid hnRow hnABU_pos hnCU_pos hΦ_fun (readI r) bin row (target + Q) (by omega)
      rw [hc]
      refine Finset.sum_congr rfl fun bj _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext l; simp [ht2]
    · symm; refine Finset.sum_eq_zero fun bj _ => Finset.sum_eq_zero fun l hl => ?_
      exact absurd (Finset.mem_filter.mp hl).2.1 ht2
  rw [hL1, hL2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun bj _ => ?_
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l; simp only [Finset.mem_union, Finset.mem_filter]
    have hiff : (-l + pointPhase (bj.1, pool bj.2)) + inst.T (readI r) bj.2 = readD r + pointPhase pR ↔
        readD r + (l - pointPhase (bj.1, pool bj.2) + pointPhase pR) = inst.T (readI r) bj.2 := by
      constructor <;> intro h
      · calc readD r + (l - pointPhase (bj.1, pool bj.2) + pointPhase pR)
            = (readD r + pointPhase pR) - (-l + pointPhase (bj.1, pool bj.2)) := by abel
          _ = inst.T (readI r) bj.2 := by rw [← h]; abel
      · calc (-l + pointPhase (bj.1, pool bj.2)) + inst.T (readI r) bj.2
            = (-l + pointPhase (bj.1, pool bj.2)) + (readD r + (l - pointPhase (bj.1, pool bj.2) + pointPhase pR)) := by rw [h]
          _ = readD r + pointPhase pR := by abel
    have hlift := zmod_add_val_eq_lift (-l + pointPhase (bj.1, pool bj.2)) (inst.T (readI r) bj.2)
      (readD r + pointPhase pR)
    tauto
  · rw [Finset.disjoint_filter]; intro l _ h1 h2; omega


/-- Unmasked run-sum from the frame facts (`eyMask := fun _ _ => true`). -/
theorem sr2lcr_runSum {nB numI nJ w nP nBin nRow nMid nR : ℕ}
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
    (inst : SrListInst nB numI nJ w)
    (pool : Fin nJ → Fin nP)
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
    (hnABU_pos : 0 < (incMixDims s.1 s.2).ABU ^ t)
    (hnCU_pos : 0 < (incMixDims s.1 s.2).CU ^ t)
    (hΦ_fun :
      let x := srCyclicMenuIncInst s t Φ_block inst pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
      let nABU := (incMixDims s.1 s.2).ABU ^ t; let nCU := (incMixDims s.1 s.2).CU ^ t
      ∀ b j, (inst.L b j).Nonempty →
        incPhi x (pointBin (b, pool j)).val ((leftMiddle b j).val % nABU)
            ((pointFullRow (b, pool j)).val % nCU) = 1 ∧
        ∀ row : Fin nRow, incPhi x (pointBin (b, pool j)).val ((leftMiddle b j).val % nABU)
            (row.val % nCU) ≠ 0 →
          (pointFullRow (b, pool j)).val / nCU = row.val / nCU → pointFullRow (b, pool j) = row)
    (r : Fin nR) (a : Fin nP) :
    let x := srCyclicMenuIncInst s t Φ_block inst pool pointBin pointFullRow pointPhase
      leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
    srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD r a =
      ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
          (inst.L bj.1 bj.2).Nonempty ∧
          pointBin (bj.1, pool bj.2) = pointBin (readBlock r, a) ∧
          pointFullRow (bj.1, pool bj.2) = pointFullRow (readBlock r, a)),
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
            readD r + (l - pointPhase (bj.1, pool bj.2) + pointPhase (readBlock r, a)) =
              inst.T (readI r) bj.2),
          ((1 : ℤ), (bj.2.val : ℤ)) := by
  simpa [srCyclicMenuIncInst] using
    sr2lcr_runSum_masked s t Φ_block inst (fun _ _ => true) pool pointBin pointFullRow pointPhase
      leftMiddle decodeMid hdec_lm readBlock readI readD Bd PHI X_OUT Y_OUT Z_OUT
      hnI hnBin hnMid hnRow hnABU_pos hnCU_pos hΦ_fun r a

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
# Shared-rows 2.8532298, outer-bin loop: generic kernels (`ModSr2LayCoreRamBinsKer`)

Small Light procedures used by `sr2lcmD_bins` (`ModSr2LayCoreRamBins*`), each with a `Meets` spec
on abstract tables:
* `sr2lbGather` `[n, SRC, A, D, s]`: `D[s·q] := A[SRC[q]]` for `q < n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## Gather with stride -/

/-- `for q < n: D[s·q] := A[SRC[q]]`. Args `0 n, 1 SRC, 2 A, 3 D, 4 s`; counter `5`. -/
def sr2lbGather : Stmt :=
  Stmt.for 5 (v 0) (.store (v 3 +' v 4 *' v 5) (M (v 2 +' M (v 1 +' v 5))))

def sr2lbGatherTime (n : ℕ) : ℕ := 21 * n + 6

/-- **Gather.** The sources (`SRC[q]`, `A[src q]`) are not destination cells. -/
theorem sr2lbGather_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {n SRC A D s : ℕ} (src : ℕ → ℕ)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hn : n ≤ lim.space) (hs : 0 < s)
    (hsrc : ∀ q < n, μ (SRC + q) = (src q : ℤ))
    (hsp : ∀ q < n, SRC + q < lim.space ∧ A + src q < lim.space ∧ D + s * q < lim.space)
    (hdis : ∀ q < n, ∀ q' < n, SRC + q ≠ D + s * q' ∧ A + src q ≠ D + s * q') :
    Ends lim P d sr2lbGather ⟨frame [(n : ℤ), SRC, A, D, s], μ⟩ (sr2lbGatherTime n) fun σ =>
      (∀ q < n, σ.mem (D + s * q) = μ (A + src q)) ∧
      (∀ a, (∀ q < n, a ≠ D + s * q) → σ.mem a = μ a) := by
  have hsp0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hn) hsw
  unfold sr2lbGather sr2lbGatherTime
  refine Ends.forMem (fun j μ' => (∀ q < j, μ' (D + s * q) = μ (A + src q)) ∧
      (∀ a, (∀ q < j, a ≠ D + s * q) → μ' a = μ a)) n 13
    ⟨fun q hq => absurd hq (Nat.not_lt_zero _), fun a _ => rfl⟩ ?_ ?_ ?_ hnw (by simp; omega)
  · intro j μ' hj ⟨hdone, hrest⟩
    obtain ⟨h1, h2, h3⟩ := hsp j hj
    have hS : μ' (SRC + j) = (src j : ℤ) := by
      rw [hrest _ (fun q hq => (hdis j hj q (by omega)).1)]; exact hsrc j hj
    have hA : μ' (A + src j) = μ (A + src j) :=
      hrest _ (fun q hq => (hdis j hj q (by omega)).2)
    have eD : ((D : ℤ) + (s : ℤ) * (j : ℤ)) = ((D + s * j : ℕ) : ℤ) := by push_cast; ring
    have hsj : s * j ≤ D + s * j := Nat.le_add_left _ _
    refine Ends.store ?_ ?_ ?_ (by simp) ?_
    · light_norm [frame]
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      refine ⟨?_, ?_⟩
      · rw [abs_le]; constructor <;> push_cast <;> nlinarith
      · rw [eD, abs_le]; constructor <;> push_cast <;> omega
    · light_norm [frame]
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        toNat_natCast_add_natCast, Limits.Addr, hS, abs_le]
      constructorm* _ ∧ _ <;> omega
    · light_norm [frame]
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        Limits.Addr, eD]
      omega
    · light_norm [frame]
      simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        toNat_natCast_add_natCast, hS, eD, Int.toNat_natCast]
      refine ⟨fun q hq => ?_, fun a ha => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
        · have hne : D + s * q ≠ D + s * j := by
            intro h; have := Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel h); omega
          rw [if_neg hne]; exact hdone q hq
        · rw [if_pos rfl, hA]
      · rw [if_neg (ha j (by omega))]
        exact hrest a (fun q hq => ha q (by omega))
  · intro μ' ⟨hdone, hrest⟩
    exact ⟨hdone, hrest⟩
  · intro j μ' _ _
    light_norm [frame]
    simp

/-- Frame lookups and address normalization. -/
macro "lb_fr" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [List.getD, List.getElem?_cons_succ,
  List.getElem?_cons_zero, Option.getD_some, toNat_natCast_add_natCast, Int.toNat_natCast,
  Limits.Addr, abs_le, $ts,*])
macro "lb_fr" : tactic => `(tactic| lb_fr [])
macro "lb_close" : tactic =>
  `(tactic| (first | omega | (constructorm* _ ∧ _ <;> (push_cast; omega)) | (push_cast; omega)))

/-! ## Fill -/

/-- `for q < n: D[q] := c`. Args `0 n, 1 D, 2 c`; counter `3`. -/
def sr2lbFill : Stmt := Stmt.for 3 (v 0) (.store (v 1 +' v 3) (v 2))

def sr2lbFillTime (n : ℕ) : ℕ := 13 * n + 6

theorem sr2lbFill_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {n D : ℕ} (c : ℤ)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : D + n ≤ lim.space) :
    Ends lim P d sr2lbFill ⟨frame [(n : ℤ), D, c], μ⟩ (sr2lbFillTime n) fun σ =>
      (∀ q < n, σ.mem (D + q) = c) ∧ (∀ a, (a < D ∨ D + n ≤ a) → σ.mem a = μ a) := by
  have hsp0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show n ≤ lim.space by omega)) hsw
  unfold sr2lbFill sr2lbFillTime
  refine Ends.forMem (fun j μ' => (∀ q < j, μ' (D + q) = c) ∧
      (∀ a, (a < D ∨ D + j ≤ a) → μ' a = μ a)) n 5
    ⟨fun q hq => absurd hq (Nat.not_lt_zero _), fun a _ => rfl⟩ ?_ ?_ ?_ hnw (by simp; omega)
  · intro j μ' hj ⟨hdone, hrest⟩
    refine Ends.store ?_ ?_ ?_ (by simp) ?_
    · light_norm [frame]; lb_fr; constructor <;> push_cast <;> omega
    · light_norm [frame]
    · light_norm [frame]; lb_fr; omega
    · light_norm [frame]; lb_fr
      refine ⟨fun q hq => ?_, fun a ha => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
        · rw [if_neg (by omega)]; exact hdone q hq
        · rw [if_pos rfl]
      · rw [if_neg (by omega)]; exact hrest a (by omega)
  · intro μ' h; exact h
  · intro j μ' _ _; light_norm [frame]; simp

/-! ## Decode -/

/-- `for q < n: DEC[MIDT[SRC[q]]] := DJ[SRC[q]]`. Args `0 n, 1 SRC, 2 MIDT, 3 DJ, 4 DEC`;
counter `5`. -/
def sr2lbDecode : Stmt :=
  Stmt.for 5 (v 0) (.store (v 4 +' M (v 2 +' M (v 1 +' v 5))) (M (v 3 +' M (v 1 +' v 5))))

def sr2lbDecodeTime (n : ℕ) : ℕ := 26 * n + 6

/-- **Decode.** `mid q` is the target cell offset, `val q` the value; targets with equal offsets
carry equal values; reads lie outside `[DEC, DEC + nDec)`. -/
theorem sr2lbDecode_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {n SRC MIDT DJ DEC nDec : ℕ} (src mid : ℕ → ℕ)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hn : n ≤ lim.space)
    (hsrc : ∀ q < n, μ (SRC + q) = (src q : ℤ))
    (hmid : ∀ q < n, μ (MIDT + src q) = (mid q : ℤ) ∧ mid q < nDec)
    (hcons : ∀ q < n, ∀ q' < n, mid q = mid q' → μ (DJ + src q) = μ (DJ + src q'))
    (hsp : ∀ q < n, SRC + q < lim.space ∧ MIDT + src q < lim.space ∧ DJ + src q < lim.space)
    (hdec : DEC + nDec ≤ lim.space)
    (hdis : ∀ q < n, ∀ c ∈ [SRC + q, MIDT + src q, DJ + src q], c < DEC ∨ DEC + nDec ≤ c) :
    Ends lim P d sr2lbDecode ⟨frame [(n : ℤ), SRC, MIDT, DJ, DEC], μ⟩ (sr2lbDecodeTime n)
      fun σ =>
        (∀ q < n, σ.mem (DEC + mid q) = μ (DJ + src q)) ∧
        (∀ a, (∀ q < n, a ≠ DEC + mid q) → σ.mem a = μ a) := by
  have hsp0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hn) hsw
  unfold sr2lbDecode sr2lbDecodeTime
  refine Ends.forMem (fun j μ' => (∀ q < j, μ' (DEC + mid q) = μ (DJ + src q)) ∧
      (∀ a, (∀ q < j, a ≠ DEC + mid q) → μ' a = μ a)) n 18
    ⟨fun q hq => absurd hq (Nat.not_lt_zero _), fun a _ => rfl⟩ ?_ ?_ ?_ hnw (by simp; omega)
  · intro j μ' hj ⟨hdone, hrest⟩
    obtain ⟨h1, h2, h3⟩ := hsp j hj
    have hd := hdis j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hd
    obtain ⟨d1, d2, d3⟩ := hd
    have hm := hmid j hj
    have nout : ∀ c, (c < DEC ∨ DEC + nDec ≤ c) → ∀ q < j, c ≠ DEC + mid q := by
      intro c hc q hq; have := (hmid q (by omega)).2; omega
    have hS : μ' (SRC + j) = (src j : ℤ) := by rw [hrest _ (nout _ d1)]; exact hsrc j hj
    have hM : μ' (MIDT + src j) = (mid j : ℤ) := by rw [hrest _ (nout _ d2)]; exact hm.1
    have hJ : μ' (DJ + src j) = μ (DJ + src j) := hrest _ (nout _ d3)
    refine Ends.store ?_ ?_ ?_ (by simp) ?_
    · light_norm [frame]; lb_fr [hS, hM]; constructorm* _ ∧ _ <;> omega
    · light_norm [frame]; lb_fr [hS]; constructorm* _ ∧ _ <;> omega
    · light_norm [frame]; lb_fr [hS, hM]; omega
    · light_norm [frame]; lb_fr [hS, hM, hJ, Int.toNat_natCast]
      refine ⟨fun q hq => ?_, fun a ha => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
        · by_cases he : DEC + mid q = DEC + mid j
          · rw [if_pos he, hcons j hj q (by omega) (by omega)]
          · rw [if_neg he]; exact hdone q hq
        · rw [if_pos rfl]
      · rw [if_neg (ha j (by omega))]
        exact hrest a (fun q hq => ha q (by omega))
  · intro μ' h; exact h
  · intro j μ' _ _; light_norm [frame]; simp

/-! ## Scatter of answers into buckets -/

/-- `for q < n: x := SRC[q]; BK[3x] := QRA[x]; BK[3x+1] := RAW[2q]; BK[3x+2] := RAW[2q+1]`.
Args `0 n, 1 SRC, 2 QRA, 3 RAW, 4 BK`; counter `5`. -/
def sr2lbScatter : Stmt :=
  Stmt.for 5 (v 0)
    (.store (v 4 +' k 3 *' M (v 1 +' v 5)) (M (v 2 +' M (v 1 +' v 5))) ;;
     .store (v 4 +' k 3 *' M (v 1 +' v 5) +' k 1) (M (v 3 +' k 2 *' v 5)) ;;
     .store (v 4 +' k 3 *' M (v 1 +' v 5) +' k 2) (M (v 3 +' k 2 *' v 5 +' k 1)))

def sr2lbScatterTime (n : ℕ) : ℕ := 81 * n + 6

/-- **Scatter.** The targets `src q` are distinct and below `nB`; the reads lie outside the bucket
block `[BK, BK + 3 nB)`. -/
theorem sr2lbScatter_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {n SRC QRA RAW BK nB : ℕ} (src : ℕ → ℕ)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw3 : (3 : ℤ) ≤ lim.word) (hn : n ≤ lim.space)
    (hsrc : ∀ q < n, μ (SRC + q) = (src q : ℤ) ∧ src q < nB)
    (hinj : ∀ q < n, ∀ q' < n, src q = src q' → q = q')
    (hsp : ∀ q < n, SRC + q < lim.space ∧ QRA + src q < lim.space ∧ RAW + 2 * q + 1 < lim.space)
    (hbk : BK + 3 * nB ≤ lim.space)
    (hdis : ∀ q < n, ∀ c ∈ [SRC + q, QRA + src q, RAW + 2 * q, RAW + 2 * q + 1],
      c < BK ∨ BK + 3 * nB ≤ c) :
    Ends lim P d sr2lbScatter ⟨frame [(n : ℤ), SRC, QRA, RAW, BK], μ⟩ (sr2lbScatterTime n)
      fun σ =>
        (∀ q < n, σ.mem (BK + 3 * src q) = μ (QRA + src q) ∧
          σ.mem (BK + 3 * src q + 1) = μ (RAW + 2 * q) ∧
          σ.mem (BK + 3 * src q + 2) = μ (RAW + 2 * q + 1)) ∧
        (∀ a, (∀ q < n, a ≠ BK + 3 * src q ∧ a ≠ BK + 3 * src q + 1 ∧ a ≠ BK + 3 * src q + 2) →
          σ.mem a = μ a) := by
  have hsp0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hn) hsw
  unfold sr2lbScatter sr2lbScatterTime
  let W : ℕ → ℕ → Prop := fun j a => ∃ q < j, a = BK + 3 * src q ∨ a = BK + 3 * src q + 1 ∨
    a = BK + 3 * src q + 2
  refine Ends.forMem (fun j μ' => (∀ q < j, μ' (BK + 3 * src q) = μ (QRA + src q) ∧
        μ' (BK + 3 * src q + 1) = μ (RAW + 2 * q) ∧
        μ' (BK + 3 * src q + 2) = μ (RAW + 2 * q + 1)) ∧
      (∀ a, ¬ W j a → μ' a = μ a)) n 73
    ⟨fun q hq => absurd hq (Nat.not_lt_zero _), fun a _ => rfl⟩ ?_ ?_ ?_ hnw (by simp; omega)
  · intro j μ' hj ⟨hdone, hrest⟩
    obtain ⟨h1, h2, h3⟩ := hsp j hj
    have hd := hdis j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hd
    obtain ⟨d1, d2, d3, d4⟩ := hd
    obtain ⟨hs, hsl⟩ := hsrc j hj
    have nout : ∀ c, (c < BK ∨ BK + 3 * nB ≤ c) → ¬ W j c := by
      rintro c hc ⟨q, hq, hq'⟩; have := (hsrc q (by omega)).2; omega
    have hS : μ' (SRC + j) = (src j : ℤ) := by rw [hrest _ (nout _ d1)]; exact hs
    have hQ : μ' (QRA + src j) = μ (QRA + src j) := hrest _ (nout _ d2)
    have hR1 : μ' (RAW + 2 * j) = μ (RAW + 2 * j) := hrest _ (nout _ d3)
    have hR2 : μ' (RAW + 2 * j + 1) = μ (RAW + 2 * j + 1) := hrest _ (nout _ d4)
    have e0 : ((BK : ℤ) + 3 * (src j : ℤ)) = ((BK + 3 * src j : ℕ) : ℤ) := by push_cast; ring
    have e1 : ((BK : ℤ) + 3 * (src j : ℤ) + 1) = ((BK + 3 * src j + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have e2 : ((BK : ℤ) + 3 * (src j : ℤ) + 2) = ((BK + 3 * src j + 2 : ℕ) : ℤ) := by
      push_cast; ring
    have f0 : ((RAW : ℤ) + 2 * (j : ℤ)) = ((RAW + 2 * j : ℕ) : ℤ) := by push_cast; ring
    have f1 : ((RAW : ℤ) + 2 * (j : ℤ) + 1) = ((RAW + 2 * j + 1 : ℕ) : ℤ) := by push_cast; ring
    have nW1 : ¬ W j (RAW + 2 * j) := nout _ d3
    have nW2 : ¬ W j (RAW + 2 * j + 1) := nout _ d4
    have nS : ∀ c, (c < BK ∨ BK + 3 * nB ≤ c) → c ≠ BK + 3 * src j ∧ c ≠ BK + 3 * src j + 1 ∧
        c ≠ BK + 3 * src j + 2 := by intro c hc; omega
    refine Ends.seq 25 48 ?_ (by omega)
    refine Ends.store ?_ ?_ ?_ (by simp) ?_
    · light_norm [frame]; lb_fr [hS]; constructorm* _ ∧ _ <;> omega
    · light_norm [frame]; lb_fr [hS]; constructorm* _ ∧ _ <;> omega
    · light_norm [frame]; lb_fr [hS]; omega
    light_norm [frame]; lb_fr [hS, e0, Int.toNat_natCast, hQ]
    refine Ends.seq 24 24 ?_ (by omega)
    refine Ends.store ?_ ?_ ?_ (by simp) ?_
    · light_norm [frame]; lb_fr [Function.update_apply, if_neg (nS _ d1).1, hS]
      constructorm* _ ∧ _ <;> omega
    · light_norm [frame]; lb_fr [f0]; constructorm* _ ∧ _ <;> omega
    · light_norm [frame]; lb_fr [Function.update_apply, if_neg (nS _ d1).1, hS]; omega
    light_norm [frame]; lb_fr [Function.update_apply, if_neg (nS _ d1).1, hS, e1, f0, Int.toNat_natCast,
      if_neg (nS _ d3).1, hR1]
    refine Ends.store ?_ ?_ ?_ (by simp) ?_
    · light_norm [frame]; lb_fr [Function.update_apply, if_neg (nS _ d1).1, if_neg (nS _ d1).2.1, hS]
      constructorm* _ ∧ _ <;> omega
    · light_norm [frame]; lb_fr [f1]; constructorm* _ ∧ _ <;> omega
    · light_norm [frame]; lb_fr [Function.update_apply, if_neg (nS _ d1).1, if_neg (nS _ d1).2.1, hS]; omega
    light_norm [frame]; lb_fr [Function.update_apply, if_neg (nS _ d1).1, if_neg (nS _ d1).2.1, hS, e2, f1,
      Int.toNat_natCast, if_neg (nS _ d4).1, if_neg (nS _ d4).2.1, hR2]
    refine ⟨fun q hq => ?_, fun a ha => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
      · have hne : src q ≠ src j := fun h => by have := hinj q (by omega) j hj h; omega
        have := hdone q hq
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        exact this
      · simp
    · have ha' : ¬ W j a := fun ⟨q, hq, h⟩ => ha ⟨q, by omega, h⟩
      have h0 : a ≠ BK + 3 * src j := fun h => ha ⟨j, by omega, Or.inl h⟩
      have h1 : a ≠ BK + 3 * src j + 1 := fun h => ha ⟨j, by omega, Or.inr (Or.inl h)⟩
      have h2 : a ≠ BK + 3 * src j + 2 := fun h => ha ⟨j, by omega, Or.inr (Or.inr h)⟩
      rw [if_neg h2, if_neg h1, if_neg h0]
      exact hrest a ha'
  · intro μ' ⟨hdone, hrest⟩
    refine ⟨hdone, fun a ha => hrest a ?_⟩
    rintro ⟨q, hq, h⟩
    have := ha q hq
    omega
  · intro j μ' _ _; light_norm [frame]; simp

/-! ## Query keys -/

/-- `for x < n: KQ[x] := PQ[RB[QD[x]] · nP + QR[x]]`. Args `0 n, 1 KQ, 2 PQ, 3 RB, 4 QD, 5 QR,
6 nP`; counter `7`. -/
def sr2lbKeyQ : Stmt :=
  Stmt.for 7 (v 0)
    (.store (v 1 +' v 7) (M (v 2 +' M (v 3 +' M (v 4 +' v 7)) *' v 6 +' M (v 5 +' v 7))))

def sr2lbKeyQTime (n : ℕ) : ℕ := 31 * n + 6

theorem sr2lbKeyQ_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {n KQ PQ RB QD QR nP : ℕ} (qd qr rb : ℕ → ℕ)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hn : n ≤ lim.space)
    (hval : ∀ x < n, μ (QD + x) = (qd x : ℤ) ∧ μ (QR + x) = (qr x : ℤ) ∧
      μ (RB + qd x) = (rb (qd x) : ℤ))
    (hsp : ∀ x < n, QD + x < lim.space ∧ QR + x < lim.space ∧ RB + qd x < lim.space ∧
      PQ + rb (qd x) * nP + qr x < lim.space)
    (hkq : KQ + n ≤ lim.space)
    (hdis : ∀ x < n, ∀ c ∈ [QD + x, QR + x, RB + qd x, PQ + rb (qd x) * nP + qr x],
      c < KQ ∨ KQ + n ≤ c) :
    Ends lim P d sr2lbKeyQ ⟨frame [(n : ℤ), KQ, PQ, RB, QD, QR, nP], μ⟩ (sr2lbKeyQTime n)
      fun σ =>
        (∀ x < n, σ.mem (KQ + x) = μ (PQ + rb (qd x) * nP + qr x)) ∧
        (∀ a, (a < KQ ∨ KQ + n ≤ a) → σ.mem a = μ a) := by
  have hsp0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hn) hsw
  unfold sr2lbKeyQ sr2lbKeyQTime
  refine Ends.forMem (fun j μ' => (∀ x < j, μ' (KQ + x) = μ (PQ + rb (qd x) * nP + qr x)) ∧
      (∀ a, (a < KQ ∨ KQ + j ≤ a) → μ' a = μ a)) n 23
    ⟨fun q hq => absurd hq (Nat.not_lt_zero _), fun a _ => rfl⟩ ?_ ?_ ?_ hnw (by simp; omega)
  · intro j μ' hj ⟨hdone, hrest⟩
    obtain ⟨h1, h2, h3, h4⟩ := hsp j hj
    have hd := hdis j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hd
    obtain ⟨d1, d2, d3, d4⟩ := hd
    obtain ⟨v1, v2, v3⟩ := hval j hj
    have hQD : μ' (QD + j) = (qd j : ℤ) := by rw [hrest _ (by omega)]; exact v1
    have hQR : μ' (QR + j) = (qr j : ℤ) := by rw [hrest _ (by omega)]; exact v2
    have hRB : μ' (RB + qd j) = (rb (qd j) : ℤ) := by rw [hrest _ (by omega)]; exact v3
    have hPQ : μ' (PQ + rb (qd j) * nP + qr j) = μ (PQ + rb (qd j) * nP + qr j) :=
      hrest _ (by omega)
    have e1 : ((PQ : ℤ) + (rb (qd j) : ℤ) * (nP : ℤ) + (qr j : ℤ)) =
        ((PQ + rb (qd j) * nP + qr j : ℕ) : ℤ) := by push_cast; ring
    have hle : rb (qd j) * nP ≤ PQ + rb (qd j) * nP + qr j := by omega
    refine Ends.store ?_ ?_ ?_ (by simp) ?_
    · light_norm [frame]; lb_fr; constructor <;> omega
    · have hpr : (rb (qd j) : ℤ) * (nP : ℤ) + PQ + qr j < lim.space := by exact_mod_cast (by omega : rb (qd j) * nP + PQ + qr j < lim.space)
      have hpr0 : (0 : ℤ) ≤ (rb (qd j) : ℤ) * (nP : ℤ) := by positivity
      light_norm [frame]; lb_fr [hQD, hRB, hQR, e1]
      constructorm* _ ∧ _ <;> first | omega | linarith
    · light_norm [frame]; lb_fr; omega
    · light_norm [frame]; lb_fr [hQD, hRB, hQR, e1, hPQ]
      refine ⟨fun q hq => ?_, fun a ha => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
        · rw [if_neg (by omega)]; exact hdone q hq
        · rw [if_pos rfl]
      · rw [if_neg (by omega)]; exact hrest a (by omega)
  · intro μ' h; exact h
  · intro j μ' _ _; light_norm [frame]; simp

/-! ## Donor keys -/

/-- `for x < n: KD[x] := (LO[x] < LO[x+1]) ? PQ[DD[x] · nP + POOL[DM[x]]] : nOut`. Args `0 n,
1 KD, 2 LO, 3 PQ, 4 DD, 5 DM, 6 POOL, 7 nP, 8 nOut`; counter `9`. -/
def sr2lbKeyD : Stmt :=
  Stmt.for 9 (v 0)
    (.ite (M (v 2 +' v 9) <' M (v 2 +' v 9 +' k 1))
      (.store (v 1 +' v 9) (M (v 3 +' M (v 4 +' v 9) *' v 7 +' M (v 6 +' M (v 5 +' v 9)))))
      (.store (v 1 +' v 9) (v 8)))

def sr2lbKeyDTime (n : ℕ) : ℕ := 50 * n + 6

theorem sr2lbKeyD_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {n KD LO PQ DD DM POOL nP nOut : ℕ} (lo dd dm pl : ℕ → ℕ)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hn : n ≤ lim.space)
    (hval : ∀ x < n, μ (LO + x) = (lo x : ℤ) ∧ μ (LO + x + 1) = (lo (x + 1) : ℤ) ∧
      μ (DD + x) = (dd x : ℤ) ∧ μ (DM + x) = (dm x : ℤ) ∧ μ (POOL + dm x) = (pl (dm x) : ℤ))
    (hsp : ∀ x < n, LO + x + 1 < lim.space ∧ DD + x < lim.space ∧ DM + x < lim.space ∧
      POOL + dm x < lim.space ∧ PQ + dd x * nP + pl (dm x) < lim.space)
    (hkd : KD + n ≤ lim.space)
    (hdis : ∀ x < n, ∀ c ∈ [LO + x, LO + x + 1, DD + x, DM + x, POOL + dm x,
      PQ + dd x * nP + pl (dm x)], c < KD ∨ KD + n ≤ c) :
    Ends lim P d sr2lbKeyD ⟨frame [(n : ℤ), KD, LO, PQ, DD, DM, POOL, nP, nOut], μ⟩
      (sr2lbKeyDTime n) fun σ =>
        (∀ x < n, σ.mem (KD + x) =
          if lo x < lo (x + 1) then μ (PQ + dd x * nP + pl (dm x)) else (nOut : ℤ)) ∧
        (∀ a, (a < KD ∨ KD + n ≤ a) → σ.mem a = μ a) := by
  have hsp0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hn) hsw
  unfold sr2lbKeyD sr2lbKeyDTime
  refine Ends.forMem (fun j μ' => (∀ x < j, μ' (KD + x) =
        if lo x < lo (x + 1) then μ (PQ + dd x * nP + pl (dm x)) else (nOut : ℤ)) ∧
      (∀ a, (a < KD ∨ KD + j ≤ a) → μ' a = μ a)) n 42
    ⟨fun q hq => absurd hq (Nat.not_lt_zero _), fun a _ => rfl⟩ ?_ ?_ ?_ hnw (by simp; omega)
  · intro j μ' hj ⟨hdone, hrest⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hsp j hj
    have hd := hdis j hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hd
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
    obtain ⟨v1, v2, v3, v4, v5⟩ := hval j hj
    have hL1 : μ' (LO + j) = (lo j : ℤ) := by rw [hrest _ (by omega)]; exact v1
    have hL2 : μ' (LO + j + 1) = (lo (j + 1) : ℤ) := by rw [hrest _ (by omega)]; exact v2
    have hDD : μ' (DD + j) = (dd j : ℤ) := by rw [hrest _ (by omega)]; exact v3
    have hDM : μ' (DM + j) = (dm j : ℤ) := by rw [hrest _ (by omega)]; exact v4
    have hPL : μ' (POOL + dm j) = (pl (dm j) : ℤ) := by rw [hrest _ (by omega)]; exact v5
    have hPQ : μ' (PQ + dd j * nP + pl (dm j)) = μ (PQ + dd j * nP + pl (dm j)) :=
      hrest _ (by omega)
    have e1 : ((PQ : ℤ) + (dd j : ℤ) * (nP : ℤ) + (pl (dm j) : ℤ)) =
        ((PQ + dd j * nP + pl (dm j) : ℕ) : ℤ) := by push_cast; ring
    have e2 : ((LO : ℤ) + (j : ℤ) + 1) = ((LO + j + 1 : ℕ) : ℤ) := by push_cast; ring
    have hle : dd j * nP ≤ PQ + dd j * nP + pl (dm j) := by omega
    refine Ends.ite 30 ?_ ?_ ?_ (by simp)
    · light_norm [frame]; lb_fr [e2]; constructorm* _ ∧ _ <;> omega
    · intro hc
      have hlt : lo j < lo (j + 1) := by
        have hc2 : (lo j : ℤ) < lo (j + 1) := by
          simp only [Cond.Holds, Expr.val, Op.eval, frame, Function.update_apply, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, reduceIte,
            Nat.reduceEqDiff, Nat.cast_ofNat, Nat.cast_one, toNat_natCast_add_natCast] at hc
          rw [e2, Int.toNat_natCast, hL1, hL2] at hc
          exact hc
        exact_mod_cast hc2
      refine Ends.store ?_ ?_ ?_ (by simp) ?_
      · light_norm [frame]; lb_fr; constructor <;> omega
      · have hpr : (dd j : ℤ) * (nP : ℤ) + PQ + pl (dm j) < lim.space := by exact_mod_cast (by omega : dd j * nP + PQ + pl (dm j) < lim.space)
        have hpr0 : (0 : ℤ) ≤ (dd j : ℤ) * (nP : ℤ) := by positivity
        light_norm [frame]; lb_fr [hDD, hDM, hPL, e1]
        constructorm* _ ∧ _ <;> first | omega | linarith
      · light_norm [frame]; lb_fr; omega
      · light_norm [frame]; lb_fr [hDD, hDM, hPL, e1, hPQ]
        refine ⟨fun q hq => ?_, fun a ha => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
          · rw [if_neg (by omega)]; exact hdone q hq
          · rw [if_pos rfl, if_pos hlt]
        · rw [if_neg (by omega)]; exact hrest a (by omega)
    · intro hc
      have hlt : ¬ lo j < lo (j + 1) := by
        have hc2 : ¬ (lo j : ℤ) < lo (j + 1) := by
          simp only [Cond.Holds, Expr.val, Op.eval, frame, Function.update_apply, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, reduceIte,
            Nat.reduceEqDiff, Nat.cast_ofNat, Nat.cast_one, toNat_natCast_add_natCast] at hc
          rw [e2, Int.toNat_natCast, hL1, hL2] at hc
          exact hc
        exact_mod_cast hc2
      refine Ends.store ?_ ?_ ?_ (by simp) ?_
      · light_norm [frame]; lb_fr; constructor <;> omega
      · light_norm [frame]
      · light_norm [frame]; lb_fr; omega
      · light_norm [frame]; lb_fr
        refine ⟨fun q hq => ?_, fun a ha => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
          · rw [if_neg (by omega)]; exact hdone q hq
          · rw [if_pos rfl, if_neg hlt]
        · rw [if_neg (by omega)]; exact hrest a (by omega)
  · intro μ' h; exact h
  · intro j μ' _ _; light_norm [frame]; simp

/-! ## Read blocks -/

/-- `for v < numR: for p ∈ [EO[v], EO[v+1]): RB[p] := v`. Args `0 numR, 1 EO, 2 RB`; locals
`3 v`, `4 p`. -/
def sr2lbReadBlkInner : Stmt :=
  .while (v 4 <' M (v 1 +' v 3 +' k 1)) (.store (v 2 +' v 4) (v 3) ;; .set 4 (v 4 +' k 1))

def sr2lbReadBlkRound : Stmt :=
  .set 4 (M (v 1 +' v 3)) ;; sr2lbReadBlkInner ;; .set 3 (v 3 +' k 1)

def sr2lbReadBlk : Stmt :=
  .set 3 (k 0) ;; .while (v 3 <' v 0) sr2lbReadBlkRound

def sr2lbReadBlkTime (numR nE : ℕ) : ℕ := 40 * numR + 18 * nE + 20

/-- The state of the read-block loop. -/
def Sr2lbRBInv (μ : ℕ → ℤ) (numR EO RB : ℕ) (eOff : ℕ → ℕ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 0 = numR ∧ σ.loc 1 = EO ∧ σ.loc 2 = RB ∧ σ.loc 3 = j ∧
    (∀ v < j, ∀ p, eOff v ≤ p → p < eOff (v + 1) → σ.mem (RB + p) = v) ∧
    (∀ a, (a < RB ∨ RB + eOff j ≤ a) → σ.mem a = μ a)

theorem sr2lbReadBlk_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {numR EO RB : ℕ} (eOff : ℕ → ℕ)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : (1 : ℤ) ≤ lim.word)
    (h0 : eOff 0 = 0) (hmono : ∀ v < numR, eOff v ≤ eOff (v + 1))
    (hEO : ∀ v ≤ numR, μ (EO + v) = (eOff v : ℤ))
    (hsp : EO + numR < lim.space) (hrb : RB + eOff numR ≤ lim.space)
    (hdis : EO + numR < RB ∨ RB + eOff numR ≤ EO) :
    Ends lim P d sr2lbReadBlk ⟨frame [(numR : ℤ), EO, RB], μ⟩ (sr2lbReadBlkTime numR (eOff numR))
      fun σ =>
        (∀ v < numR, ∀ p, eOff v ≤ p → p < eOff (v + 1) → σ.mem (RB + p) = v) ∧
        (∀ a, (a < RB ∨ RB + eOff numR ≤ a) → σ.mem a = μ a) := by
  have hsp0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  have hmono' : ∀ u v, u ≤ v → v ≤ numR → eOff u ≤ eOff v := by
    intro u v huv hv
    induction v with
    | zero => have : u = 0 := by omega
              subst this; exact le_rfl
    | succ v ih =>
      rcases Nat.eq_or_lt_of_le huv with h | h
      · rw [h]
      · exact (ih (by omega) (by omega)).trans (hmono v (by omega))
  have hnw : (numR : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : numR ≤ lim.space)) hsw
  unfold sr2lbReadBlk sr2lbReadBlkTime
  refine Ends.seq 2 (40 * numR + 18 * eOff numR + 18) ?_ (by omega)
  refine Ends.set (by light_norm; omega) (by simp) ?_
  have hT := Ends.while (lim := lim) (P := P) (d := d) (c := v 3 <' v 0) (s := sr2lbReadBlkRound)
    (σ := ⟨Function.update (frame [(numR : ℤ), EO, RB]) 3 ((k 0).val ⟨frame [(numR : ℤ), EO, RB], μ⟩),
      μ⟩)
    (Q := fun σ => (∀ v < numR, ∀ p, eOff v ≤ p → p < eOff (v + 1) → σ.mem (RB + p) = v) ∧
        (∀ a, (a < RB ∨ RB + eOff numR ≤ a) → σ.mem a = μ a))
    (fun j σ => Sr2lbRBInv μ numR EO RB eOff j σ) numR
    (fun j => 18 * (eOff (j + 1) - eOff j) + 25) ?_ ?_ ?_
  · refine hT.mono ?_ (fun _ h => h)
    simp only [Cond.cost, Expr.cost]
    have hsum : ∑ i ∈ Finset.range numR, (3 + 1 + (18 * (eOff (i + 1) - eOff i) + 25)) =
        29 * numR + 18 * eOff numR := by
      have : ∀ m ≤ numR, ∑ i ∈ Finset.range m, (3 + 1 + (18 * (eOff (i + 1) - eOff i) + 25)) =
          29 * m + 18 * eOff m := by
        intro m hm
        induction m with
        | zero => simp [h0]
        | succ m ih =>
          rw [Finset.sum_range_succ, ih (by omega)]
          have := hmono m (by omega)
          omega
      exact this numR le_rfl
    rw [hsum]; omega
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp, fun v hv => absurd hv
      (Nat.not_lt_zero _), fun a _ => rfl⟩
  · rintro j ⟨l, m⟩ hj ⟨i0, i1, i2, i3, idone, irest⟩
    simp only at i0 i1 i2 i3 idone irest
    refine ⟨by light_norm, by light_norm [i3, i0]; exact_mod_cast hj, ?_⟩
    have hjN0 := hmono' j numR (by omega) le_rfl
    have hEj : m (EO + j) = (eOff j : ℤ) := by
      rw [irest _ (by omega)]; exact hEO j (by omega)
    have hEj1 : m (EO + j + 1) = (eOff (j + 1) : ℤ) := by
      rw [irest _ (by have := hmono' j numR (by omega) le_rfl; omega)]
      exact hEO (j + 1) (by omega)
    have hj1 := hmono j hj
    have hjN := hmono' (j + 1) numR (by omega) le_rfl
    unfold sr2lbReadBlkRound
    refine Ends.seq 5 (18 * (eOff (j + 1) - eOff j) + 20) ?_ (by omega)
    refine Ends.set (by light_norm [i1, i3, Limits.Addr, abs_le]; lb_close) (by simp) ?_
    simp only [Expr.val, Op.eval, i1, i3, toNat_natCast_add_natCast, hEj]
    refine Ends.seq (18 * (eOff (j + 1) - eOff j) + 9) 11 ?_ (by omega)
    · -- the inner loop
      unfold sr2lbReadBlkInner
      have hW := Ends.while (lim := lim) (P := P) (d := d)
        (c := v 4 <' M (v 1 +' v 3 +' k 1)) (s := .store (v 2 +' v 4) (v 3) ;; .set 4 (v 4 +' k 1))
        (σ := ⟨Function.update l 4 (eOff j : ℤ), m⟩)
        (Q := fun σ => Ends lim P d (.set 3 (v 3 +' k 1)) σ 11
          fun σ' => Sr2lbRBInv μ numR EO RB eOff (j + 1) σ')
        (fun i σ => σ.loc = Function.update l 4 ((eOff j + i : ℕ) : ℤ) ∧
          (∀ v < j, ∀ p, eOff v ≤ p → p < eOff (v + 1) → σ.mem (RB + p) = v) ∧
          (∀ p, eOff j ≤ p → p < eOff j + i → σ.mem (RB + p) = j) ∧
          (∀ a, (a < RB ∨ RB + (eOff j + i) ≤ a) → σ.mem a = μ a))
        (eOff (j + 1) - eOff j) (fun _ => 9) ?_ ?_ ?_
      · refine hW.mono ?_ (fun _ h => h)
        simp only [Cond.cost, Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
        omega
      · refine ⟨by simp, idone, fun p h1 h2 => absurd h2 (by omega), fun a ha => irest a ?_⟩
        simpa using ha
      · rintro i ⟨l', m'⟩ hi ⟨hl, hdone, hcur, hrest⟩
        simp only at hl hdone hcur hrest
        subst hl
        have hE1 : m' (EO + j + 1) = (eOff (j + 1) : ℤ) := by
          rw [hrest _ (by omega)]; exact hEO (j + 1) (by omega)
        have e1 : ((EO : ℤ) + (j : ℤ) + 1) = ((EO + j + 1 : ℕ) : ℤ) := by push_cast; ring
        have e2 : ((RB : ℤ) + ((eOff j + i : ℕ) : ℤ)) = ((RB + (eOff j + i) : ℕ) : ℤ) := by
          push_cast; ring
        refine ⟨?_, ?_, ?_⟩
        · light_norm [i1, i3, e1, Int.toNat_natCast, Limits.Addr, abs_le]; lb_close
        · light_norm [i1, i3, e1, Int.toNat_natCast, hE1]; push_cast; omega
        · refine Ends.seq 5 4 ?_ (by omega)
          refine Ends.store (by light_norm [i2, abs_le]; lb_close)
            (by light_norm) (by light_norm [i2, e2, Limits.Addr]; lb_close) (by simp) ?_
          refine Ends.set (by light_norm [abs_le]; lb_close) (by simp) ?_
          light_norm [i2, e2, Int.toNat_natCast, i3]
          refine ⟨?_, fun v hv p h1 h2 => ?_, fun p h1 h2 => ?_, fun a ha => ?_⟩
          · funext y; simp only [Function.update_apply]; split_ifs <;> first | rfl | (push_cast; ring)
          · have := hmono' (v + 1) j (by omega) (by omega)
            rw [if_neg (by omega)]; exact hdone v hv p h1 h2
          · by_cases hp : p = eOff j + i
            · rw [if_pos (by omega)]
            · rw [if_neg (by omega)]; exact hcur p h1 (by omega)
          · rw [if_neg (by omega)]; exact hrest a (by omega)
      · rintro ⟨l', m'⟩ ⟨hl, hdone, hcur, hrest⟩
        simp only at hl hdone hcur hrest
        subst hl
        have hE1 : m' (EO + j + 1) = (eOff (j + 1) : ℤ) := by
          rw [hrest _ (by omega)]; exact hEO (j + 1) (by omega)
        have e1 : ((EO : ℤ) + (j : ℤ) + 1) = ((EO + j + 1 : ℕ) : ℤ) := by push_cast; ring
        refine ⟨?_, ?_, ?_⟩
        · light_norm [i1, i3, e1, Int.toNat_natCast, Limits.Addr, abs_le]; lb_close
        · light_norm [i1, i3, e1, Int.toNat_natCast, hE1]; push_cast; omega
        · refine Ends.set (by light_norm [i3, abs_le]; lb_close) (by simp) ?_
          refine ⟨by light_norm [i0], by light_norm [i1], by light_norm [i2], by light_norm [i3]; push_cast; ring,
            fun v hv p h1 h2 => ?_, fun a ha => ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
            · exact hdone v hv p h1 h2
            · exact hcur p h1 (by omega)
          · exact hrest a (by omega)
  · rintro ⟨l, m⟩ ⟨i0, i1, i2, i3, idone, irest⟩
    simp only at i0 i1 i2 i3 idone irest
    exact ⟨by light_norm, by light_norm [i3, i0]; exact lt_irrefl _, idone, irest⟩

/-! ## Copy -/

/-- `for q < n: D[q] := A[q]`. Args `0 n, 1 A, 2 D`; counter `3`. -/
def sr2lbCopy : Stmt := Stmt.for 3 (v 0) (.store (v 2 +' v 3) (M (v 1 +' v 3)))

def sr2lbCopyTime (n : ℕ) : ℕ := 16 * n + 6

theorem sr2lbCopy_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {n A D : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hA : n = 0 ∨ A + n ≤ lim.space) (hD : D + n ≤ lim.space)
    (hdis : n = 0 ∨ A + n ≤ D ∨ D + n ≤ A) :
    Ends lim P d sr2lbCopy ⟨frame [(n : ℤ), A, D], μ⟩ (sr2lbCopyTime n) fun σ =>
      (∀ q < n, σ.mem (D + q) = μ (A + q)) ∧ (∀ a, (a < D ∨ D + n ≤ a) → σ.mem a = μ a) := by
  have hsp0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show n ≤ lim.space by omega)) hsw
  unfold sr2lbCopy sr2lbCopyTime
  refine Ends.forMem (fun j μ' => (∀ q < j, μ' (D + q) = μ (A + q)) ∧
      (∀ a, (a < D ∨ D + j ≤ a) → μ' a = μ a)) n 8
    ⟨fun q hq => absurd hq (Nat.not_lt_zero _), fun a _ => rfl⟩ ?_ ?_ ?_ hnw (by simp; omega)
  · intro j μ' hj ⟨hdone, hrest⟩
    have hAj : μ' (A + j) = μ (A + j) := hrest _ (by omega)
    refine Ends.store ?_ ?_ ?_ (by simp) ?_
    · light_norm [frame]; lb_fr; lb_close
    · light_norm [frame]; lb_fr; lb_close
    · light_norm [frame]; lb_fr; omega
    · light_norm [frame]; lb_fr [hAj]
      refine ⟨fun q hq => ?_, fun a ha => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
        · rw [if_neg (by omega)]; exact hdone q hq
        · rw [if_pos rfl]
      · rw [if_neg (by omega)]; exact hrest a (by omega)
  · intro μ' h; exact h
  · intro j μ' _ _; light_norm [frame]; simp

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
# Hub planner core, stage G RAM, pass Q: the body (`ModSr2Hub2PlanQCoreGRQB`)

Prefix `sr2h2qcgrq`. Args `0 TC, 1 nPools, 2 POOL_IN, 3 BASE, 4 RA, 5 RB, 6 RC, 7 RD, 8 RE, 9 RF,
10 R1, 11 R2`. With `N = R·nSub` (`R = TC[0]`, `nSub = BASE[5]`, `nOut = FRM[11]`, `FRM = RB[0]`)
the layout from `S = R2` is

`CNT = S` (`nOut + 1`), `QR = S + nOut + 1`, `QP = QR + N`, `XR, XS, ID, KEY, SQ` (`N` each),
and the result `R3 = SQ + N`.

Code: `XR, XS := x / nSub, x % nSub` and `ID := x / 1` (`srDivModTabBody`), the keys
`KEY[x] = OUTER[READ_BLK[XR x]·nSub + XS x]` (`sr2lbKeyQ`), a stable counting sort of `ID` into `SQ`
with the bucket starts at `CNT` (`countSortBody`), then `QR[i] := XR[SQ[i]]`, `QP[i] := XS[SQ[i]]`
(`sr2lbGather`). `sr2h2qcgrq_body_ends` states the run on abstract tables.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-- The body of pass Q (callees: div/mod table `iDM`, keys `iKQ`, count sort `iCS`, gather `iG`). -/
def sr2h2qcgrqBody (iDM iKQ iCS iG : ℕ) : Stmt :=
  .set 12 (M (v 0) *' M (v 3 +' k 5)) ;;
  .set 13 (M (v 3 +' k 5)) ;;
  .set 14 (M (M (v 5) +' k 11)) ;;
  .set 15 (M (v 0 +' k 20)) ;;
  .set 16 (v 11 +' v 14 +' k 1) ;;
  .set 17 (v 16 +' v 12) ;;
  .set 18 (v 17 +' v 12) ;;
  .set 19 (v 18 +' v 12) ;;
  .set 20 (v 19 +' v 12) ;;
  .set 21 (v 20 +' v 12) ;;
  .set 22 (v 21 +' v 12) ;;
  .call iDM [v 12, v 13, v 18, v 19] 23 ;;
  .call iDM [v 12, k 1, v 20, v 22] 23 ;;
  .call iKQ [v 12, v 21, v 9, v 15, v 18, v 19, v 13] 23 ;;
  .call iCS [v 12, v 20, v 22, v 21, k 1, k 0, v 14, v 11] 23 ;;
  .call iG [v 12, v 22, v 18, v 16, k 1] 23 ;;
  .call iG [v 12, v 22, v 19, v 17, k 1] 23 ;;
  .set 0 (v 22 +' v 12)

/-- Time of pass Q. -/
def sr2h2qcgrqT (N nOut : ℕ) : ℕ := 300 * N + 60 * nOut + 1000

/-- `Meets.of_body` with the post kept as a state predicate. -/
theorem sr2h2qcgrq_ofEnds {lim : Limits} {P : Program} {p d : ℕ} {args : List ℤ} {μ : ℕ → ℤ}
    {T : ℕ} {body : Stmt} {Q' : State → Prop} (hp : P[p]? = some body)
    (h : Ends lim P d body ⟨frame args, μ⟩ T Q') :
    Meets lim P p d args μ T (fun _ m => ∃ σ : State, Q' σ ∧ σ.mem = m) :=
  Meets.of_body hp (h.mono le_rfl fun σ hσ => ⟨σ, hσ, rfl⟩)


set_option maxHeartbeats 4000000 in
/-- **The run of pass Q** on abstract tables. -/
theorem sr2h2qcgrq_body_ends {lim : Limits} {Prog : Program} {d iDM iKQ iCS iG : ℕ}
    (hDM : Prog[iDM]? = some srDivModTabBody) (hKQ : Prog[iKQ]? = some sr2lbKeyQ)
    (hCS : Prog[iCS]? = some countSortBody) (hG : Prog[iG]? = some sr2lbGather)
    (hd : d < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw : (100 : ℤ) ≤ lim.word)
    {μ : ℕ → ℤ} {a1 a2 a4 a6 a7 a8 a10 : ℤ} {TC BASE RB RF R2 R nSub nOut FRM RBK N : ℕ}
    (rb kf : ℕ → ℕ) (eN : R * nSub = N)
    (eR : μ TC = (R : ℤ)) (eS : μ (BASE + 5) = (nSub : ℤ)) (eF : μ RB = (FRM : ℤ))
    (eO : μ (FRM + 11) = (nOut : ℤ)) (eK : μ (TC + 20) = (RBK : ℤ))
    (hrb : ∀ r < R, μ (RBK + r) = (rb r : ℤ))
    (hkf : ∀ x < N, μ (RF + rb (x / nSub) * nSub + x % nSub) = (kf x : ℤ) ∧ kf x < nOut)
    (hS : 0 < nSub) (hSN : nSub ≤ N)
    (l1 : TC + 20 < lim.space) (l2 : BASE + 5 < lim.space) (l3 : RB < lim.space)
    (l4 : FRM + 11 < lim.space)
    (l5 : RBK + R ≤ R2) (l6 : ∀ x < N, RF + rb (x / nSub) * nSub + x % nSub < R2)
    (l7 : R2 + nOut + 1 + 7 * N ≤ lim.space) {T : ℕ} (hT : sr2h2qcgrqT N nOut ≤ T) :
    Ends lim Prog d (sr2h2qcgrqBody iDM iKQ iCS iG)
      ⟨frame [(TC : ℤ), a1, a2, (BASE : ℤ), a4, (RB : ℤ), a6, a7, a8, (RF : ℤ), a10, (R2 : ℤ)], μ⟩
      T fun σ =>
        σ.loc 0 = ((R2 + nOut + 1 + 7 * N : ℕ) : ℤ) ∧ (∀ a < R2, σ.mem a = μ a) ∧
        (∀ t ≤ nOut, σ.mem (R2 + t) = (cntLt kf t N : ℤ)) ∧
        ∀ x < N, σ.mem (R2 + nOut + 1 + sortPos kf N x) = ((x / nSub : ℕ) : ℤ) ∧
          σ.mem (R2 + nOut + 1 + N + sortPos kf N x) = ((x % nSub : ℕ) : ℤ) := by
  have eR' : μ ((TC : ℤ)).toNat = (R : ℤ) := by simpa using eR
  have eS' : μ ((BASE : ℤ) + 5).toNat = (nSub : ℤ) := by
    rw [show ((BASE : ℤ) + 5).toNat = BASE + 5 by omega]; exact eS
  have eF' : μ ((RB : ℤ)).toNat = (FRM : ℤ) := by simpa using eF
  have eO' : μ ((FRM : ℤ) + 11).toNat = (nOut : ℤ) := by
    rw [show ((FRM : ℤ) + 11).toNat = FRM + 11 by omega]; exact eO
  have eK' : μ ((TC : ℤ) + 20).toNat = (RBK : ℤ) := by
    rw [show ((TC : ℤ) + 20).toNat = TC + 20 by omega]; exact eK
  have eNz : (R : ℤ) * (nSub : ℤ) = (N : ℤ) := by rw [← eN]; push_cast; ring
  have hNs : N ≤ lim.space := by omega
  unfold sr2h2qcgrqT at hT
  have tDM : srDivModTabSteps N = 50 * N + 40 := rfl
  have tKQ : sr2lbKeyQTime N = 31 * N + 6 := rfl
  have tG : sr2lbGatherTime N = 21 * N + 6 := rfl
  have tCS : countSortTime N nOut = 68 * N + 58 * nOut + 52 := rfl
  light_set (N : ℤ) using eR, eR', eS, eS', eNz
  light_set (nSub : ℤ) using eS'
  light_set (nOut : ℤ) using eF, eF', eO, eO'
  light_set (RBK : ℤ) using eK, eK'
  light_set ((R2 + nOut + 1 : ℕ) : ℤ)
  light_set ((R2 + nOut + 1 + N : ℕ) : ℤ)
  light_set ((R2 + nOut + 1 + N + N : ℕ) : ℤ)
  light_set ((R2 + nOut + 1 + N + N + N : ℕ) : ℤ)
  light_set ((R2 + nOut + 1 + N + N + N + N : ℕ) : ℤ)
  light_set ((R2 + nOut + 1 + N + N + N + N + N : ℕ) : ℤ)
  light_set ((R2 + nOut + 1 + N + N + N + N + N + N : ℕ) : ℤ)
  -- names
  generalize hQR : R2 + nOut + 1 = QR at *
  generalize hQP : QR + N = QP at *
  generalize hXR : QP + N = XR at *
  generalize hXS : XR + N = XS at *
  generalize hID : XS + N = ID at *
  generalize hKY : ID + N = KY at *
  generalize hSQ : KY + N = SQ at *
  have hNw : (N : ℤ) ≤ lim.word := by omega
  have hSw : (nSub : ℤ) ≤ lim.word := by omega
  -- XR, XS
  have hD1 := sr2h2qcgrq_ofEnds (d := d + 1) (μ := μ) hDM (srDivModTab_ends (lim := lim)
    (Prog := Prog) (n := N) (d := nSub) (QUOT := XR) (REM := XS) hS hsw hSw (by omega)
    (by omega) (Or.inl (by omega)))
  light_call hD1 using srDivModTabSteps with _ μ1 ⟨σ1, ⟨-, h1a, h1b⟩, rfl⟩
  -- ID
  have hD2 := sr2h2qcgrq_ofEnds (d := d + 1) (μ := σ1.mem) hDM (srDivModTab_ends (lim := lim)
    (Prog := Prog) (n := N) (d := 1) (QUOT := ID) (REM := SQ) one_pos hsw (by omega) (by omega)
    (by omega) (Or.inl (by omega)))
  light_call hD2 using srDivModTabSteps with _ μ2 ⟨σ2, ⟨-, h2a, h2b⟩, rfl⟩
  -- the keys
  have hdiv : ∀ x < N, x / nSub < R := fun x hx => by
    rw [Nat.div_lt_iff_lt_mul hS]; rw [← eN] at hx; exact hx
  have k2 : ∀ a, a < XR → σ2.mem a = μ a := fun a ha => by
    rw [h2b a (Or.inl (by omega)) (Or.inl (by omega))]
    exact h1b a (by omega) (by omega)
  have hval : ∀ x < N, σ2.mem (XR + x) = ((x / nSub : ℕ) : ℤ) ∧
      σ2.mem (XS + x) = ((x % nSub : ℕ) : ℤ) ∧ σ2.mem (RBK + x / nSub) = (rb (x / nSub) : ℤ) := by
    intro x hx
    obtain ⟨e1, e2⟩ := h1a x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [h2b _ (Or.inl (by omega)) (Or.inl (by omega))]; exact e1
    · rw [h2b _ (Or.inl (by omega)) (Or.inl (by omega))]; exact e2
    · have := hdiv x hx
      rw [k2 _ (by omega)]; exact hrb _ this
  have hK := sr2h2qcgrq_ofEnds (d := d + 1) hKQ (sr2lbKeyQ_ends (lim := lim) (P := Prog)
    (μ := σ2.mem) (n := N) (KQ := KY) (PQ := RF) (RB := RBK) (QD := XR) (QR := XS) (nP := nSub)
    (fun x => x / nSub) (fun x => x % nSub) rb hsw hNs hval
    (fun x hx => ⟨by omega, by omega, by have := hdiv x hx; omega, by have := l6 x hx; omega⟩)
    (by omega)
    (fun x hx c hc => by
      have := hdiv x hx
      have := l6 x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> omega))
  light_call hK using sr2lbKeyQTime with _ μ3 ⟨σ3, ⟨h3a, h3b⟩, rfl⟩
  have hkey : ∀ x < N, σ3.mem (KY + x * 1 + 0) = (kf x : ℤ) := fun x hx => by
    rw [show KY + x * 1 + 0 = KY + x by omega, h3a x hx, k2 _ (by have := l6 x hx; omega)]
    exact (hkf x hx).1
  -- the count sort
  have hpre : CountSort.Pre lim σ3.mem ⟨N, ID, SQ, KY, 1, 0, nOut, R2⟩ (fun i => i) kf :=
    { hw := hsw
      srcB := by show ID + N ≤ lim.space; omega
      dstB := by show SQ + N ≤ lim.space; omega
      cntB := by show R2 + (nOut + 1) ≤ lim.space; omega
      items := fun i hi => by
        have hi' : i < N := hi
        show σ3.mem (ID + i) = ((i : ℕ) : ℤ)
        rw [h3b _ (Or.inl (by omega))]
        simpa using (h2a i hi).1
      keyB := fun i hi => by
        show KY + i * 1 + 0 < lim.space
        have hi' : i < N := hi; omega
      keys := fun i hi => hkey i hi
      keyLt := fun i hi => (hkf i hi).2
      srcDst := by show ID + N ≤ SQ ∨ SQ + N ≤ ID; omega
      srcCnt := by show ID + N ≤ R2 ∨ R2 + (nOut + 1) ≤ ID; omega
      dstCnt := by show SQ + N ≤ R2 ∨ R2 + (nOut + 1) ≤ SQ; omega
      keyDst := fun i hi => by
        show KY + i * 1 + 0 < SQ ∨ SQ + N ≤ KY + i * 1 + 0
        have hi' : i < N := hi; omega
      keyCnt := fun i hi => by
        show KY + i * 1 + 0 < R2 ∨ R2 + (nOut + 1) ≤ KY + i * 1 + 0
        have hi' : i < N := hi; omega }
  have hC := countSort_meets (d := d + 1) hCS hpre
  light_call hC using countSortTime with _ μ4 ⟨h4a, h4b, h4c⟩
  have hP : ∀ j < N, μ4 (SQ + sortPos kf N j) = (j : ℤ) := fun j hj => by simpa using h4a j hj
  have k4 : ∀ a, (a < SQ ∨ SQ + N ≤ a) → (a < R2 ∨ R2 + (nOut + 1) ≤ a) → μ4 a = σ3.mem a :=
    fun a h1 h2 => h4c a ⟨h1, h2⟩
  have hsq : ∀ q < N, ∃ j < N, sortPos kf N j = q ∧ μ4 (SQ + q) = (j : ℤ) := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := exists_sortPos_eq kf hq; exact ⟨j, hj, rfl, hP j hj⟩
  have hsrc : ∀ q < N, μ4 (SQ + q) = (((μ4 (SQ + q)).toNat : ℕ) : ℤ) ∧
      (μ4 (SQ + q)).toNat < N := fun q hq => by
    obtain ⟨j, hj, -, e⟩ := hsq q hq; rw [e]; simp [hj]
  -- QR, QP
  have hG1 := sr2h2qcgrq_ofEnds (d := d + 1) hG (sr2lbGather_ends (lim := lim) (P := Prog)
    (μ := μ4) (n := N) (SRC := SQ) (A := XR) (D := QR) (s := 1) (fun q => (μ4 (SQ + q)).toNat)
    hsw hNs one_pos (fun q hq => (hsrc q hq).1)
    (fun q hq => ⟨by omega, by have := (hsrc q hq).2; omega, by omega⟩)
    (fun q hq q' hq' => ⟨by omega, by have := (hsrc q hq).2; omega⟩))
  light_call hG1 using sr2lbGatherTime with _ μ5 ⟨σ5, ⟨h5a, h5b⟩, rfl⟩
  have hsrc5 : ∀ q < N, σ5.mem (SQ + q) = (((μ4 (SQ + q)).toNat : ℕ) : ℤ) := fun q hq => by
    rw [h5b _ (fun q' hq' => by omega)]; exact (hsrc q hq).1
  have hG2 := sr2h2qcgrq_ofEnds (d := d + 1) hG (sr2lbGather_ends (lim := lim) (P := Prog)
    (μ := σ5.mem) (n := N) (SRC := SQ) (A := XS) (D := QP) (s := 1)
    (fun q => (μ4 (SQ + q)).toNat) hsw hNs one_pos hsrc5
    (fun q hq => ⟨by omega, by have := (hsrc q hq).2; omega, by omega⟩)
    (fun q hq q' hq' => ⟨by omega, by have := (hsrc q hq).2; omega⟩))
  light_call hG2 using sr2lbGatherTime with _ μ6 ⟨σ6, ⟨h6a, h6b⟩, rfl⟩
  light_set ((SQ + N : ℕ) : ℤ)
  have k56 : ∀ a, (a < QR ∨ QR + N + N ≤ a) → σ6.mem a = μ4 a := fun a ha => by
    rw [h6b a (fun q hq => by omega), h5b a (fun q hq => by omega)]
  refine ⟨by simp; omega, fun a ha => ?_, fun t ht => ?_, fun x hx => ?_⟩
  · rw [k56 a (Or.inl (by omega)), k4 a (Or.inl (by omega)) (Or.inl ha),
      h3b a (Or.inl (by omega)), k2 a (by omega)]
  · rw [k56 _ (Or.inl (by omega))]; simpa using h4b t ht
  · have hpx := sortPos_lt kf hx
    have hsx : (μ4 (SQ + sortPos kf N x)).toNat = x := by rw [hP x hx]; simp
    have hX : μ4 (XR + x) = ((x / nSub : ℕ) : ℤ) ∧ μ4 (XS + x) = ((x % nSub : ℕ) : ℤ) := by
      rw [k4 _ (Or.inl (by omega)) (Or.inr (by omega)), k4 _ (Or.inl (by omega)) (Or.inr (by omega)),
        h3b _ (Or.inl (by omega)), h3b _ (Or.inl (by omega))]
      exact ⟨(hval x hx).1, (hval x hx).2.1⟩
    constructor
    · rw [h6b _ (fun q hq => by omega)]
      have := h5a _ hpx
      rw [hsx, one_mul] at this
      rw [this, hX.1]
    · have := h6a _ hpx
      rw [hsx, one_mul, h5b _ (fun q hq => by omega)] at this
      rw [this, hX.2]

end APSPResearch.Modular.SharedRows

end
end

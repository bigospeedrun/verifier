module

public import Submission.M110
public import Submission.M116
public import Submission.M117
public import Submission.M118
public import Submission.M119
public import Submission.M120
public import Submission.M125
public import Submission.M13
public import Submission.M139
public import Submission.M149
public import Submission.M150
public meta import Submission.M3
public import Submission.M34
public import Submission.M39
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Planner hub split at 2.8532298: record formats (`ModSr2HubDefs`)

**Tally slots and values.** A tally slot is `q = r·nPools + a` (`sr2hbSlot`).
* own incidences `(r, j)` (read, right name) are charged at slot `(r, p j)` with `(1, j)`
  (`sr2hbRawVal`, `sr2hbOwn`): their value is the bucket;
* foreign incidences carry their slot: `(q, j)` charges `(1, j)` at `q` (`sr2hbSlotVal`), because a
  foreign donor name `j` lands at the *receiver's* slot `(r, a)`, and `p j ≠ a` in general;
* debit convention (pieces): `(1, j + 1)` per slot incidence (`sr2hbDebVal`), so `sum − cnt` is
  the name sum, as `srAccumPosDebitsBody` stores it.

**Sub-pools (`Sr2HubSub`).** The pools are sliced into sub-pools (`sub j`, original pool
`orig s`, `p j = orig (sub j)`, `SrSubPoolSlice`); the incidence products run on sub-pools and each
bin is restricted to the cells `(v, j)` with `outerOf (v, sub j) = ob` (`srBinRestrictInst`), so
one bin decodes only `≤ n^{w}` names per row. A bin query `(r, s)` is added at the tally slot
`(r, orig s)`; the sub-pool queries of all bins partition `Fin R × Fin nSub`.

**Bin record `Sr2HubBin E nPools S`** (one outer bin and trial, one primary product): the data
of `srCyclicMenuCall_ends_pres_masked` with the instance the bin restriction
`srBinRestrictInst root S.sub outerOf ob`, mask `srRootEyMask E.x`, the tally's reads
`E.readBlk/readI/readD` and pools `pool j = S.sub j` (sub-pools). Query `q` is `(qRead q, qPool q)`
(a read and a sub-pool); its answer `ans q` is `srCyclicRawAnswer`. The 56-word descriptor `desc`
holds the 49 frame words of `srCyclicMenuCallBody`, then `0`s. **Target convention** of the bin
wrapper: cell `ar.ROW_QUOT − 1` holds the tally `RAW_OUT` base, `ar.ROW_QUOT − 2` holds `nPools`,
`ar.ROW_QUOT − 3` holds `S.ORIG_POOL`; the wrapper adds query `q`'s answer at
`RAW_OUT + 2·(qRead q·nPools + ORIG_POOL[qPool q])`.

**Piece record `Sr2HubPiece E nPools p`** (one foreign debit piece): the descriptor
(`srRootDebitFixedDescStride = 96` words, mode word `0` = child, `≠ 0` = direct tail), the
extractor geometry of `srExtractRootTransposedCsr_ends` on the root CSR, the child-call data
(`N`, `f`, `e`, reduced order `wRed`, adapter shift `s ≥ 1`) and the receiver pool `aOf r'` of
each child row. Its debits `deb` are **defined**: every masked solution `s` of the transposed child
`srRootTransposedChildInst` at the full order and every read `r` with
`readBlk r = vRMap s.v`, `readI r = iMap s.j` give the slot incidence
`(slot (r, aOf s.v), jMap s.i)` (the rule of `srRootAccumToQBody`: `READ_IDX`, `A_MAP`, donor
name `J_MAP`).

**Frozen planner image.** The planner writes an image `img` on `[NPIECES_CELL, AUX_END)`; bins
and pieces read their inputs from cells that are either below the tally output or in that
region (`sr2hbFrozen`). Bin and piece scratch lies at or above `AUX_END`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

/-! ## 1. Slots and values -/

section Vals
variable (E : Sr2PlanEnv) (nPools : ℕ) (p : ℕ → Fin nPools)

lemma sr2hbSlot_lt (r : Fin E.R) (a : Fin nPools) : r.val * nPools + a.val < E.R * nPools := by
  have := Nat.mul_le_mul_right nPools r.isLt; rw [Nat.succ_mul] at this; omega

/-- Tally slot of read `r` and pool `a`. -/
def sr2hbSlot (r : Fin E.R) (a : Fin nPools) : Fin (E.R * nPools) :=
  ⟨r.val * nPools + a.val, sr2hbSlot_lt E nPools r a⟩

/-- Raw-convention value of a multiset of incidences `(r, j)`: `(1, j)` at slot `(r, p j)`. -/
def sr2hbRawVal (m : Multiset (Fin E.R × ℕ)) : Fin (E.R * nPools) → ℤ × ℤ :=
  (m.map fun rj => Pi.single (sr2hbSlot E nPools rj.1 (p rj.2)) ((1 : ℤ), (rj.2 : ℤ))).sum

/-- Value of a multiset of slot incidences `(q, j)`: `(1, j)` at slot `q`. -/
def sr2hbSlotVal (m : Multiset (Fin (E.R * nPools) × ℕ)) : Fin (E.R * nPools) → ℤ × ℤ :=
  (m.map fun qj => Pi.single (M := fun _ : Fin (E.R * nPools) => ℤ × ℤ) qj.1 ((1 : ℤ), (qj.2 : ℤ))).sum

/-- Debit-convention value of slot incidences: `(1, j + 1)` per incidence (`sum − cnt` = name
sum). -/
def sr2hbDebVal (m : Multiset (Fin (E.R * nPools) × ℕ)) : Fin (E.R * nPools) → ℤ × ℤ :=
  fun q => ((sr2hbSlotVal E nPools m q).1,
    (sr2hbSlotVal E nPools m q).2 + (sr2hbSlotVal E nPools m q).1)

/-- The own incidences: every masked root solution `j ∈ sr2plSols E r` at read `r`. -/
def sr2hbOwn : Multiset (Fin E.R × ℕ) :=
  (Finset.univ : Finset (Fin E.R)).val.bind fun r => (sr2plSols E r).val.map fun j => (r, j)

/-- Frozen cells: below `AUX_END`, either below the tally output or in the planner region
`[NPIECES_CELL, AUX_END)`; there `μ` agrees with the planner image `img`. -/
def sr2hbFrozen (AUX_END : ℕ) (img μ : ℕ → ℤ) : Prop :=
  ∀ a, a < AUX_END → (a < E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B) ∨ E.ctx.NPIECES_CELL ≤ a) →
    μ a = img a

/-- The planner aux predicate: the planner region `[NPIECES_CELL, AUX_END)` holds `img`. -/
def sr2hbAux (AUX_END : ℕ) (img : ℕ → ℤ) : (ℕ → ℤ) → Prop :=
  fun μ => ∀ a, E.ctx.NPIECES_CELL ≤ a → a < AUX_END → μ a = img a

end Vals

/-! ## 2. Sub-pools and bin records -/

/-- Sub-pool slicing (layout-wide): `sub j` the sub-pool of name `j`, `orig s` its original pool,
`ORIG_POOL` the address of the frozen table `ORIG_POOL[s] = orig s`. -/
structure Sr2HubSub (E : Sr2PlanEnv) (nPools : ℕ) where
  nSub : ℕ
  sub : Fin E.x.n → Fin nSub
  orig : Fin nSub → Fin nPools
  ORIG_POOL : ℕ

/-- One outer bin and trial of the root primary product (bin-restricted root instance, root mask,
tally reads, sub-pools `S.sub`). Fields are the data of `srCyclicMenuCall_ends_pres_masked`, plus
the restriction `outerOf`/`ob` (`srBinRestrictInst`). -/
structure Sr2HubBin (E : Sr2PlanEnv) (nPools : ℕ) (S : Sr2HubSub E nPools) where
  nOuter : ℕ
  outerOf : Fin E.x.n × Fin S.nSub → Fin nOuter
  ob : Fin nOuter
  nBin : ℕ
  nRow : ℕ
  nMid : ℕ
  nQueries : ℕ
  Bd : ℕ
  totalL : ℕ
  s : List IncFactor × ℕ
  t : ℕ
  Φ_block : List ℤ
  pointBin : Fin E.x.n × Fin S.nSub → Fin nBin
  pointFullRow : Fin E.x.n × Fin S.nSub → Fin nRow
  pointPhase : Fin E.x.n × Fin S.nSub → ZMod (2 ^ E.w)
  leftMiddle : Fin E.x.n → Fin E.x.n → Fin nMid
  decodeMid : Fin nMid → Option (Fin E.x.n)
  qRead : Fin nQueries → Fin E.R
  qPool : Fin nQueries → Fin S.nSub
  donors : List (Fin E.x.n × Fin E.x.n)
  ar : SrCyclicPackArena E.x.n E.x.n E.x.n E.w S.nSub nBin nRow nMid E.R nQueries donors.length
    totalL (incMixDims s.1 s.2) t E.lim.space

namespace Sr2HubBin

variable {E : Sr2PlanEnv} {nPools : ℕ} {S : Sr2HubSub E nPools} (b : Sr2HubBin E nPools S)

/-- The bin's list instance: the root restricted to the cells `(v, j)` with
`outerOf (v, sub j) = ob`. -/
def inst : SrListInst E.x.n E.x.n E.x.n E.w :=
  srBinRestrictInst (rootInstOfListInst E.x E.w) S.sub b.outerOf b.ob

/-- The incidence-product instance of the bin. -/
def inc : IncProdInst :=
  srCyclicMenuIncInstMasked b.s b.t b.Φ_block b.inst (srRootEyMask E.x)
    S.sub b.pointBin b.pointFullRow b.pointPhase b.leftMiddle b.decodeMid b.Bd
    b.ar.PHI_OUT b.ar.X_OUT b.ar.Y_OUT b.ar.Z_OUT

/-- Raw answer of query `q`. -/
def ans (q : Fin b.nQueries) : ℤ × ℤ :=
  srCyclicRawAnswer b.inc b.pointBin b.pointFullRow b.pointPhase E.readBlk E.readI E.readD
    (b.qRead q) (b.qPool q)

/-- What the bin call adds to `RAW_OUT`: query `(r, s)` at the tally slot `(r, orig s)`. -/
def val : Fin (E.R * nPools) → ℤ × ℤ :=
  ∑ q, Pi.single (sr2hbSlot E nPools (b.qRead q) (S.orig (b.qPool q))) (b.ans q)

/-- The 49 frame words of `srCyclicMenuCallBody`. -/
def frameWords : List ℤ :=
  let d := incMixDims b.s.1 b.s.2
  [(b.nRow : ℤ), b.nMid, E.x.n, S.nSub, E.x.n, 2 ^ E.w, b.donors.length,
    d.BC ^ b.t, d.AB ^ b.t, d.AC ^ b.t, d.ACU ^ b.t, d.ABU ^ b.t, d.CU ^ b.t,
    d.ACU * d.ABU * d.CU,
    b.ar.POOL, b.ar.POINT_BIN, b.ar.POINT_ROW, b.ar.POINT_PHASE,
    b.ar.L_VAL, b.ar.L_OFF, b.ar.LEFT_MID, b.ar.DONORS, b.ar.DECODE, b.ar.T_TAB, b.ar.PHI_IN,
    b.ar.ROW_QUOT, b.ar.ROW_REM, b.ar.MID_QUOT, b.ar.MID_REM, b.ar.PHI_OUT, b.ar.X_OUT, b.ar.Y_OUT,
    d.BC, d.AB, d.AC, d.ACU, d.ABU, d.CU, b.t, b.Bd, b.ar.Z_OUT, b.ar.ipFr, b.ar.RAW_OUT,
    b.nQueries, b.ar.Q_READ, b.ar.Q_POOL, b.ar.READ_BLK, b.ar.READ_I, b.ar.READ_D]

/-- The 56-word bin descriptor (`srRootBinDescStride`): the frame, then zeros. -/
def desc : Fin srRootBinDescStride → ℤ := fun j => b.frameWords.getD j.val 0

/-- Step budget of one bin call: the menu call plus the wrapper's accumulation pass. -/
def steps (T_IP : List ℕ → ℕ) : ℕ :=
  srCyclicMenuCallSteps (incMixDims b.s.1 b.s.2) b.t E.w b.nRow b.nMid E.x.n b.donors.length
    b.totalL b.nQueries (T_IP (incProdTask.pars b.inc)) + 60 * b.nQueries + 600

/-- Pure side conditions of `srCyclicMenuCall_ends_pres_masked` (everything not about memory
or the program), plus the wrapper's word and depth needs. -/
structure Ok (need_IP : List ℕ → Need) (d : ℕ) : Prop where
  hdp : d + 3 < E.lim.depth
  hw4 : (4 : ℤ) ≤ E.lim.word
  hQ4_w : ((4 * 2 ^ E.w : ℕ) : ℤ) ≤ E.lim.word
  hBd_ge1 : 1 ≤ b.Bd
  hBd_w : (b.Bd : ℤ) ≤ E.lim.word
  hd_pos : 0 < (incMixDims b.s.1 b.s.2).BC ^ b.t ∧ 0 < (incMixDims b.s.1 b.s.2).AB ^ b.t ∧
    0 < (incMixDims b.s.1 b.s.2).AC ^ b.t ∧ 0 < (incMixDims b.s.1 b.s.2).ACU ^ b.t ∧
    0 < (incMixDims b.s.1 b.s.2).ABU ^ b.t ∧ 0 < (incMixDims b.s.1 b.s.2).CU ^ b.t
  hnI : E.x.n ≤ (incMixDims b.s.1 b.s.2).BC ^ b.t
  hnBin : b.nBin ≤ (incMixDims b.s.1 b.s.2).ACU ^ b.t
  hnMid : b.nMid ≤ (incMixDims b.s.1 b.s.2).AB ^ b.t * (incMixDims b.s.1 b.s.2).ABU ^ b.t
  hnRow : b.nRow ≤ (incMixDims b.s.1 b.s.2).AC ^ b.t * (incMixDims b.s.1 b.s.2).CU ^ b.t
  hsplit : IncPhiSplit (incMixUs b.s.1 b.s.2) (incMixDims b.s.1 b.s.2) b.Φ_block
  hlenΦ : b.Φ_block.length = (incMixDims b.s.1 b.s.2).ACU * (incMixDims b.s.1 b.s.2).ABU *
    (incMixDims b.s.1 b.s.2).CU
  hbinΦ : ∀ v ∈ b.Φ_block, v = 0 ∨ v = 1
  hnd : b.donors.Nodup
  hen : ∀ bj : Fin E.x.n × Fin E.x.n, bj ∈ b.donors ↔ (b.inst.L bj.1 bj.2).Nonempty
  hCU_w : ((incMixDims b.s.1 b.s.2).CU ^ b.t : ℤ) ≤ E.lim.word
  hABU_w : ((incMixDims b.s.1 b.s.2).ABU ^ b.t : ℤ) ≤ E.lim.word
  hbdX : ∀ ac (bin : Fin b.nBin) (mid : Fin b.nMid) (e₁ : ℕ),
    (srCyclicLeftEntry b.inst S.sub b.pointBin b.pointFullRow
      b.pointPhase b.leftMiddle ((incMixDims b.s.1 b.s.2).CU ^ b.t) ac bin mid e₁).1 ≤ b.Bd ∧
    (srCyclicLeftEntry b.inst S.sub b.pointBin b.pointFullRow
      b.pointPhase b.leftMiddle ((incMixDims b.s.1 b.s.2).CU ^ b.t) ac bin mid e₁).2 ≤ b.Bd
  hwb_ans : ∀ q, |(b.ans q).1| ≤ E.lim.word ∧ |(b.ans q).2| ≤ E.lim.word
  hneed : (need_IP (incProdTask.pars b.inc)).Ok E.lim b.ar.ipFr (d + 3)
  /-- Raw answers are nonnegative (bucket plus foreign tuple sums, `sr2hbBS_ans_nonneg`); the
  wrapper's scatter loop needs this (several queries of a bin may hit one tally slot). -/
  hans_nn : ∀ q, 0 ≤ (b.ans q).1 ∧ 0 ≤ (b.ans q).2

/-- The bin's inputs in memory `μ` (the memory hypotheses of
`srCyclicMenuCall_ends_pres_masked` on the bin-restricted instance, plus the target cells below
`ar.ROW_QUOT` and the `ORIG_POOL` table). -/
def InMem (μ : ℕ → ℤ) : Prop :=
  (∃ csr : SrListCsr b.inst μ,
    csr.L_VAL = b.ar.L_VAL ∧ csr.L_OFF = b.ar.L_OFF ∧ csr.lOff (E.x.n * E.x.n) = b.totalL ∧
    ∀ q < csr.lOff (E.x.n * E.x.n),
      0 ≤ μ (csr.L_VAL + q) ∧ μ (csr.L_VAL + q) < ((2 ^ E.w : ℕ) : ℤ)) ∧
  (∀ (i j : Fin E.x.n), μ (b.ar.T_TAB + i.val * E.x.n + j.val) =
    if srRootEyMask E.x i j then (((rootInstOfListInst E.x E.w).T i j).val : ℤ) else -1) ∧
  (∀ j : Fin E.x.n, μ (b.ar.POOL + j.val) = ((S.sub j).val : ℤ)) ∧
  (∀ (v : Fin E.x.n) (a : Fin S.nSub),
    μ (b.ar.POINT_BIN + v.val * S.nSub + a.val) = ((b.pointBin (v, a)).val : ℤ) ∧
    μ (b.ar.POINT_ROW + v.val * S.nSub + a.val) = ((b.pointFullRow (v, a)).val : ℤ) ∧
    μ (b.ar.POINT_PHASE + v.val * S.nSub + a.val) = ((b.pointPhase (v, a)).val : ℤ)) ∧
  (∀ (v j : Fin E.x.n), μ (b.ar.LEFT_MID + v.val * E.x.n + j.val) = ((b.leftMiddle v j).val : ℤ)) ∧
  (∀ k (hk : k < b.donors.length),
    μ (b.ar.DONORS + 2 * k) = ((b.donors[k]'hk).1.val : ℤ) ∧
    μ (b.ar.DONORS + 2 * k + 1) = ((b.donors[k]'hk).2.val : ℤ)) ∧
  (∀ mid : Fin b.nMid, μ (b.ar.DECODE + mid.val) =
    match b.decodeMid mid with | some j => (j.val : ℤ) | none => -1) ∧
  (∀ q : Fin b.nQueries, μ (b.ar.Q_READ + q.val) = ((b.qRead q).val : ℤ) ∧
    μ (b.ar.Q_POOL + q.val) = ((b.qPool q).val : ℤ)) ∧
  (∀ r : Fin E.R, μ (b.ar.READ_BLK + r.val) = ((E.readBlk r).val : ℤ) ∧
    μ (b.ar.READ_I + r.val) = ((E.readI r).val : ℤ) ∧ μ (b.ar.READ_D + r.val) = ((E.readD r).val : ℤ)) ∧
  Seg μ b.ar.PHI_IN b.Φ_block ∧
  3 ≤ b.ar.ROW_QUOT ∧ μ (b.ar.ROW_QUOT - 1) = (E.ctx.RAW_OUT : ℤ) ∧
  μ (b.ar.ROW_QUOT - 2) = (nPools : ℤ) ∧ μ (b.ar.ROW_QUOT - 3) = (S.ORIG_POOL : ℤ) ∧
  (∀ s : Fin S.nSub, μ (S.ORIG_POOL + s.val) = ((S.orig s).val : ℤ))

end Sr2HubBin


/-! ## 3. Piece records -/

/-- One foreign debit piece: extractor geometry on the root CSR, child-call data, charge map,
and the addresses of its input tables (all frozen) and of its scratch base `SCR`. -/
structure Sr2HubPiece (E : Sr2PlanEnv) (nPools : ℕ) (p : ℕ → Fin nPools) where
  tail : Bool
  R_rect : ℕ
  I_slab : ℕ
  J_rect : ℕ
  capA_child : ℕ
  vRMap : Fin R_rect → Fin E.x.n
  iMap : Fin I_slab → Fin E.x.n
  hiMap : Function.Injective iMap
  iInv : Fin E.x.n → Option (Fin I_slab)
  jMap : Fin J_rect → Fin E.x.n
  vDMap : Fin R_rect → Fin J_rect → Fin E.x.n
  pred : Fin R_rect → Fin J_rect → Bool
  delta : Fin R_rect → Fin J_rect → ZMod (2 ^ E.w)
  hcapA : ∀ r' : Fin R_rect, (∑ j' : Fin J_rect,
    if pred r' j' then ((rootInstOfListInst E.x E.w).L (vDMap r' j') (jMap j')).card else 0) ≤
      capA_child
  /-- Child `L` cap (transposed child): the largest receiver `E` count of a row over the slab.
  (The root instance's own `capA = n` can exceed `4·N^{1+J}`, e.g. `n = 2^338 + 1`.) -/
  capB_child : ℕ
  hcapB : ∀ r' : Fin R_rect,
    (∑ i' : Fin I_slab, ((rootInstOfListInst E.x E.w).E (vRMap r') (iMap i')).card) ≤ capB_child
  /-- Child mask (enabled cells of the transposed child). -/
  childMask : Fin J_rect → Fin I_slab → Bool
  /-- Receiver pool of each child row (the slot of a debit is `(read, aOf r')`). -/
  aOf : Fin R_rect → Fin nPools
  /-- Child call (mode child): base `N`, family `f`, exchange bits `e`, reduced order
  `wRed ≤ w`, adapter shift `s ≥ 1` (`h = 2^s`, child order `wRed + s`). -/
  N : ℕ
  f : Fin 6
  e : ℕ
  wRed : ℕ
  s : ℕ
  hwRed : wRed ≤ E.w
  /-- Sizes for the step formula: root `E` entries read, child `E`/`L` totals. -/
  eIn : ℕ
  eOut : ℕ
  lOut : ℕ
  /-- Table addresses (frozen) and scratch base. -/
  VR_MAP : ℕ
  I_MAP : ℕ
  I_INV : ℕ
  J_MAP : ℕ
  VD_MAP : ℕ
  PRED : ℕ
  DELTA : ℕ
  MASK_C : ℕ
  A_MAP : ℕ
  /-- Root CSR addresses (`SrListCsr (rootInstOfListInst E.x E.w)`), frozen. -/
  RT_TAB : ℕ
  RE_OFF : ℕ
  RE_I : ℕ
  RE_D : ℕ
  RL_OFF : ℕ
  RL_VAL : ℕ
  /-- Table `x ↦ x mod 2^wRed` for `x < 2^w` (one per distinct `wRed`), frozen. -/
  MOD_TAB : ℕ
  SCR : ℕ

namespace Sr2HubPiece

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece E nPools p)

/-- The transposed child instance at the full order (`srRootTransposedChildInst`). -/
def child : SrListInst pc.R_rect pc.J_rect pc.I_slab E.w :=
  { srRootTransposedChildInst (rootInstOfListInst E.x E.w) pc.vRMap pc.iMap pc.hiMap pc.jMap
      pc.vDMap pc.pred pc.delta pc.capA_child pc.hcapA with
    capB := pc.capB_child
    hcapB := pc.hcapB }

/-- A CSR of the transposed child with the extractor's caps is a CSR of `pc.child` (the CSR
does not read the caps). -/
def childCsr {μ : ℕ → ℤ}
    (c : SrListCsr (srRootTransposedChildInst (rootInstOfListInst E.x E.w) pc.vRMap pc.iMap
      pc.hiMap pc.jMap pc.vDMap pc.pred pc.delta pc.capA_child pc.hcapA) μ) :
    SrListCsr pc.child μ where
  T_TAB := c.T_TAB
  E_OFF := c.E_OFF
  E_I := c.E_I
  E_D := c.E_D
  L_OFF := c.L_OFF
  L_VAL := c.L_VAL
  eOff := c.eOff
  eI := c.eI
  eD := c.eD
  lOff := c.lOff
  hT := c.hT
  heOff_zero := c.heOff_zero
  heOff_mono := c.heOff_mono
  heOff_mem := c.heOff_mem
  he_mem := c.he_mem
  he_sound := c.he_sound
  he_nodup := c.he_nodup
  he_complete := c.he_complete
  hlOff_zero := c.hlOff_zero
  hlOff_mono := c.hlOff_mono
  hlOff_mem := c.hlOff_mem
  hl_len := c.hl_len
  hl_sorted := c.hl_sorted
  hl_mem_iff := c.hl_mem_iff


@[simp] theorem childCsr_fields {μ : ℕ → ℤ}
    (c : SrListCsr (srRootTransposedChildInst (rootInstOfListInst E.x E.w) pc.vRMap pc.iMap
      pc.hiMap pc.jMap pc.vDMap pc.pred pc.delta pc.capA_child pc.hcapA) μ) :
    (pc.childCsr c).T_TAB = c.T_TAB ∧ (pc.childCsr c).E_OFF = c.E_OFF ∧
      (pc.childCsr c).E_I = c.E_I ∧ (pc.childCsr c).E_D = c.E_D ∧
      (pc.childCsr c).L_OFF = c.L_OFF ∧ (pc.childCsr c).L_VAL = c.L_VAL ∧
      (pc.childCsr c).eOff = c.eOff ∧ (pc.childCsr c).lOff = c.lOff :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The piece's debits: every masked full-order child solution `s` and every read `r` at its
receiver cell (`readBlk r = vRMap s.v`, `readI r = iMap s.j`) give the slot incidence
`(slot (r, aOf s.v), jMap s.i)` (donor name). Solutions at non-read cells give nothing. -/
def deb : Multiset (Fin (E.R * nPools) × ℕ) :=
  (((srListSolsMasked pc.child pc.childMask) ×ˢ (Finset.univ : Finset (Fin E.R))).filter
      fun sr => E.readBlk sr.2 = pc.vRMap sr.1.v ∧ E.readI sr.2 = pc.iMap sr.1.j).val.map
    fun sr => (sr2hbSlot E nPools sr.2 (pc.aOf sr.1.v), (pc.jMap sr.1.i).val)

/-- What the piece call adds to `ACC_*`. -/
def val : Fin (E.R * nPools) → ℤ × ℤ := sr2hbDebVal E nPools pc.deb

/-- Unmerged incidence count of the reduced child (bounds the lift). -/
def Iw : ℕ := reducedSolCountMasked pc.child pc.childMask pc.hwRed

/-- Merged incidence count handed to the child solver: masked solutions of the reduced child (by
`sr2ma_card_eq`, the count of the adapted instance at `wRed + s`). -/
def IwM : ℕ := (srListSolsMasked (pc.child.reduce pc.hwRed) pc.childMask).card

/-- Local (non-child) steps of a piece: extractor, reduction, mask adapter (`sr2maEncodeSteps`,
`sr2maDownSteps`), lifts and accumulation, all linear in the sizes and in `Iw`. -/
def locSteps : ℕ :=
  1000 * (pc.R_rect * pc.J_rect + pc.R_rect * pc.I_slab + pc.J_rect * pc.I_slab + pc.eIn +
    pc.eOut + pc.lOut + 2 ^ (pc.wRed + pc.s) + pc.R_rect + pc.I_slab + pc.J_rect + pc.Iw +
    (srListSolsMasked pc.child pc.childMask).card + E.x.n + 1)


/-- **Compact piece descriptor** (96 words; the piece callee unpacks it):
`0` mode (`0` child, `1` tail), `1..3` `R_rect, I_slab, J_rect`, `4..8` `N, f, e, wRed, s`,
`9..18` table addresses `VR_MAP, I_MAP, I_INV, J_MAP, VD_MAP, PRED, DELTA, MASK_C, A_MAP,
READ_IDX` (the tally's read index, static), `19` `SCR`, `20..22` `eIn, eOut, lOut`, `23..28` root CSR
`RT_TAB, RE_OFF, RE_I, RE_D, RL_OFF, RL_VAL`, `29` `n`, `30` `q = 2^w`, `31` `nPools`,
`32` `ACC_CNT`, `33` `ACC_SUM`, `34` `POOL_IN`, `35` `MOD_TAB`; the rest `0`. -/
def descWords (POOL_IN : ℕ) : List ℤ :=
  [if pc.tail then 1 else 0, pc.R_rect, pc.I_slab, pc.J_rect, pc.N, (pc.f.val : ℕ), pc.e, pc.wRed,
    pc.s, pc.VR_MAP, pc.I_MAP, pc.I_INV, pc.J_MAP, pc.VD_MAP, pc.PRED, pc.DELTA, pc.MASK_C,
    pc.A_MAP, E.READ_IDX, pc.SCR, pc.eIn, pc.eOut, pc.lOut, pc.RT_TAB, pc.RE_OFF, pc.RE_I,
    pc.RE_D, pc.RL_OFF, pc.RL_VAL, E.x.n, E.x.q, nPools, E.ctx.ACC_CNT, E.ctx.ACC_SUM,
    POOL_IN, pc.MOD_TAB]

/-- The descriptor as a 96-word table. -/
def desc (POOL_IN : ℕ) : Fin srRootDebitFixedDescStride → ℤ :=
  fun j => (pc.descWords POOL_IN).getD j.val 0

/-- The piece's input tables in memory `μ` (the table hypotheses of
`srExtractRootTransposedCsr_ends`, the child mask row-major as in `SrChildSolves2`, and the
charge maps, and the root CSR at the record's own addresses). -/
def InMem (μ : ℕ → ℤ) : Prop :=
  (∀ r' : Fin pc.R_rect, μ (pc.VR_MAP + r'.val) = ((pc.vRMap r').val : ℤ) ∧
    μ (pc.A_MAP + r'.val) = ((pc.aOf r').val : ℤ)) ∧
  (∀ i' : Fin pc.I_slab, μ (pc.I_MAP + i'.val) = ((pc.iMap i').val : ℤ)) ∧
  (∀ i : Fin E.x.n, μ (pc.I_INV + i.val) = match pc.iInv i with | some i' => (i'.val : ℤ) | none => -1) ∧
  (∀ j' : Fin pc.J_rect, μ (pc.J_MAP + j'.val) = ((pc.jMap j').val : ℤ)) ∧
  (∀ (r' : Fin pc.R_rect) (j' : Fin pc.J_rect),
    μ (pc.VD_MAP + r'.val * pc.J_rect + j'.val) = ((pc.vDMap r' j').val : ℤ) ∧
    μ (pc.PRED + r'.val * pc.J_rect + j'.val) = (if pc.pred r' j' then 1 else 0) ∧
    μ (pc.DELTA + r'.val * pc.J_rect + j'.val) = ((pc.delta r' j').val : ℤ)) ∧
  (∀ (j' : Fin pc.J_rect) (i' : Fin pc.I_slab),
    μ (pc.MASK_C + j'.val * pc.I_slab + i'.val) = if pc.childMask j' i' then 1 else 0) ∧
  (∃ csr : SrListCsr (rootInstOfListInst E.x E.w) μ,
    csr.T_TAB = pc.RT_TAB ∧ csr.E_OFF = pc.RE_OFF ∧ csr.E_I = pc.RE_I ∧ csr.E_D = pc.RE_D ∧
    csr.L_OFF = pc.RL_OFF ∧ csr.L_VAL = pc.RL_VAL ∧
    (∀ q < csr.lOff (E.x.n * E.x.n),
      0 ≤ μ (csr.L_VAL + q) ∧ μ (csr.L_VAL + q) < ((2 ^ E.w : ℕ) : ℤ)) ∧
    csr.T_TAB + E.x.n * E.x.n ≤ pc.SCR ∧ csr.E_OFF + E.x.n + 1 ≤ pc.SCR ∧
    csr.E_I + csr.eOff E.x.n ≤ pc.SCR ∧ csr.E_D + csr.eOff E.x.n ≤ pc.SCR ∧
    csr.L_OFF + E.x.n * E.x.n + 1 ≤ pc.SCR ∧ csr.L_VAL + csr.lOff (E.x.n * E.x.n) ≤ pc.SCR ∧
    (∑ r' : Fin pc.R_rect, (csr.eOff ((pc.vRMap r').val + 1) - csr.eOff (pc.vRMap r').val)) ≤
      pc.eIn ∧
    srExtractedLOff pc.jMap pc.vDMap pc.pred csr.lOff (pc.R_rect * pc.J_rect) ≤ pc.eOut) ∧
  (∀ x < 2 ^ E.w, μ (pc.MOD_TAB + x) = ((x % 2 ^ pc.wRed : ℕ) : ℤ))

/-- Pure side conditions: the inverse map, sizes, child-call admissibility of the **adapted**
instance (`sr2maInst` of the reduced child at `wRed + s`, `SrChildCallPre2`), the need of the
piece at its scratch base, and the table/scratch placement below/above `SCR`. -/
structure Ok (N0 : ℕ) (needC : List ℕ → Need) (d : ℕ) : Prop where
  hdp : d + 6 < E.lim.depth
  hs : 1 ≤ pc.s
  hiInv : ∀ (i : Fin E.x.n) (i' : Fin pc.I_slab), pc.iInv i = some i' ↔ pc.iMap i' = i
  hJ_pos : 0 < pc.J_rect
  hmask : ∀ j' i', pc.childMask j' i' = true → srRootEyMask E.x (pc.iMap i') (pc.jMap j') = true
  hchild : pc.tail = false → N0 ≤ pc.N ∧
    SrChildCallPre2 pc.N pc.f pc.e pc.R_rect pc.J_rect pc.I_slab (pc.wRed + pc.s)
      (sr2maInst (pc.child.reduce pc.hwRed) pc.childMask pc.s)
  hneed : (needC [pc.N, pc.R_rect, pc.J_rect, pc.I_slab, 2 ^ (pc.wRed + pc.s)]).Ok E.lim
    (pc.SCR + 64 * (pc.R_rect * pc.J_rect + pc.R_rect * pc.I_slab + pc.J_rect * pc.I_slab +
      pc.eOut + pc.lOut + 2 ^ (pc.wRed + pc.s + 1) + pc.R_rect * pc.J_rect * pc.I_slab + 1))
      (d + 6)
  hword : ((2 ^ (E.w + pc.s + 2) + E.x.n * E.x.n * E.x.n + 1 : ℕ) : ℤ) ≤ E.lim.word
  htab : pc.VR_MAP + pc.R_rect ≤ pc.SCR ∧ pc.A_MAP + pc.R_rect ≤ pc.SCR ∧
    pc.I_MAP + pc.I_slab ≤ pc.SCR ∧ pc.I_INV + E.x.n ≤ pc.SCR ∧
    pc.J_MAP + pc.J_rect ≤ pc.SCR ∧ pc.VD_MAP + pc.R_rect * pc.J_rect ≤ pc.SCR ∧
    pc.PRED + pc.R_rect * pc.J_rect ≤ pc.SCR ∧ pc.DELTA + pc.R_rect * pc.J_rect ≤ pc.SCR ∧
    pc.MASK_C + pc.J_rect * pc.I_slab ≤ pc.SCR ∧ pc.MOD_TAB + 2 ^ E.w ≤ pc.SCR
  /-- Tail pieces have one donor-name column (the direct tail probes a residue dictionary of
  the row's single `E` list per slab `i`). -/
  hTailJ : pc.tail = true → pc.J_rect = 1
  hlOut : srRootTransposedLOff (rootInstOfListInst E.x E.w) pc.vRMap pc.iMap
    (pc.R_rect * pc.I_slab) ≤ pc.lOut
  /-- At most `n` columns (they are distinct names; the mask encoder needs `J_rect ≤` word). -/
  hJn : pc.J_rect ≤ E.x.n

end Sr2HubPiece

/-! ## 4. The layout -/

/-- What the planner materializes: the sub-pool slicing, bins, pieces, the frozen image and its
end, and the ghost multiset of foreign slot incidences. -/
structure Sr2HubLayout (E : Sr2PlanEnv) (nPools : ℕ) (p : ℕ → Fin nPools) where
  sp : Sr2HubSub E nPools
  nBin : ℕ
  nPieces : ℕ
  bins : Fin nBin → Sr2HubBin E nPools sp
  pieces : Fin nPieces → Sr2HubPiece E nPools p
  POOL_IN : ℕ
  AUX_END : ℕ
  img : ℕ → ℤ
  fgn : Multiset (Fin (E.R * nPools) × ℕ)

namespace Sr2HubLayout

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (L : Sr2HubLayout E nPools p)

/-- Memory/layout facts the planner establishes (R2): counts, descriptors in the tables, the
piece count cell, every record's inputs frozen, scratch at or above `AUX_END`, word bounds. -/
structure Placed : Prop where
  nBin_le : L.nBin ≤ E.x.n * E.x.n
  nPieces_le : L.nPieces ≤ E.x.n * E.x.n
  aux_end : E.PLAN_SCR ≤ L.AUX_END
  bdesc : ∀ (b : Fin L.nBin) (j : Fin srRootBinDescStride),
    L.img (E.ctx.BDESC_BASE + b.val * srRootBinDescStride + j.val) = (L.bins b).desc j
  rdesc : ∀ (pc : Fin L.nPieces) (j : Fin srRootDebitFixedDescStride),
    L.img (E.ctx.RDESC_BASE + pc.val * srRootDebitFixedDescStride + j.val) =
      (L.pieces pc).desc L.POOL_IN j
  npieces : L.img E.ctx.NPIECES_CELL = (L.nPieces : ℤ)
  binScratch : ∀ b, (L.bins b).ar.ROW_QUOT = L.AUX_END
  pieceScratch : ∀ pc, L.AUX_END ≤ (L.pieces pc).SCR
  binMem : ∀ b μ, sr2hbFrozen E L.AUX_END L.img μ → (L.bins b).InMem μ
  pieceMem : ∀ pc μ, sr2hbFrozen E L.AUX_END L.img μ → (L.pieces pc).InMem μ
  ownWord : ∀ q, |(sr2hbRawVal E nPools p (sr2hbOwn E) q).1| ≤ E.lim.word ∧
    |(sr2hbRawVal E nPools p (sr2hbOwn E) q).2| ≤ E.lim.word
  fgnWord : ∀ q, |(sr2hbSlotVal E nPools L.fgn q).2| ≤ E.lim.word
  /-- The bins' raw total (own + foreign) and the pieces' debit total fit in a word. -/
  totWord : ∀ q, (sr2hbRawVal E nPools p (sr2hbOwn E) q + sr2hbSlotVal E nPools L.fgn q).1 ≤
      E.lim.word ∧
    (sr2hbRawVal E nPools p (sr2hbOwn E) q + sr2hbSlotVal E nPools L.fgn q).2 ≤ E.lim.word
  debWord : ∀ q, (sr2hbDebVal E nPools L.fgn q).2 ≤ E.lim.word

/-- **Bin geometry** (what R1 consumes): the sub-pools refine the pools (`p j = orig (sub j)`);
the queries of all bins enumerate every pair `(read, sub-pool)` exactly once, each in a bin that
keeps it (`outerOf (readBlk r, s) = ob`, so the restricted bucket is the full one,
`srBinRestrictInst_buckets_eq`); and there is one transporter frame (types, action `A b`, physical
map `toPhys b` per bin) satisfying the hypotheses of
`srCyclicRawAnswer_eq_own_add_foreign_of_suffix` for every bin's restricted instance, whose
foreign tuple sums, added at the tally slots `(r, orig s)`, are the value of the ghost `fgn`. -/
def BinGeom : Prop :=
  (∀ j : Fin E.x.n, p j.val = L.sp.orig (L.sp.sub j)) ∧
  (∀ (r : Fin E.R) (s : Fin L.sp.nSub), ∃! bq : (Σ b : Fin L.nBin, Fin (L.bins b).nQueries),
    (L.bins bq.1).qRead bq.2 = r ∧ (L.bins bq.1).qPool bq.2 = s) ∧
  (∀ (b : Fin L.nBin) (q : Fin (L.bins b).nQueries),
    (L.bins b).outerOf (E.readBlk ((L.bins b).qRead q), (L.bins b).qPool q) = (L.bins b).ob) ∧
  ∃ (X K U V Inv Lbl : Type)
    (_ : AddCommGroup X) (_ : Fintype X) (_ : DecidableEq X) (_ : LinearOrder X)
    (_ : AddCommGroup K) (_ : Fintype K) (_ : DecidableEq K) (_ : LinearOrder K)
    (_ : DecidableEq U) (_ : LinearOrder U) (_ : DecidableEq V) (_ : LinearOrder V)
    (_ : DecidableEq Inv) (_ : DecidableEq Lbl) (_ : Fintype Lbl)
    (A : Fin L.nBin → TransporterAction X K U V)
    (toPhys : Fin L.nBin → Fin E.x.n × Fin L.sp.nSub → PhysPoint Inv Lbl U V),
    (∀ b : Fin L.nBin,
      let B := L.bins b
      let d := incMixDims B.s.1 B.s.2
      E.x.n ≤ d.BC ^ B.t ∧ B.nBin ≤ d.ACU ^ B.t ∧ B.nMid ≤ d.AB ^ B.t * d.ABU ^ B.t ∧
      B.nRow ≤ d.AC ^ B.t * d.CU ^ B.t ∧ 0 < d.ACU ∧ 0 < d.ABU ∧ 0 < d.CU ∧
      (∀ v j, (B.inst.L v j).Nonempty → B.decodeMid (B.leftMiddle v j) = some j) ∧
      (∀ v j, (B.inst.L v j).Nonempty →
        incPhi B.inc (B.pointBin (v, L.sp.sub j)).val ((B.leftMiddle v j).val % d.ABU ^ B.t)
          ((B.pointFullRow (v, L.sp.sub j)).val % d.CU ^ B.t) = 1) ∧
      (∀ acu < d.ACU, ∀ abu < d.ABU, ∀ cu₁ < d.CU, ∀ cu₂ < d.CU,
        B.Φ_block.getD ((acu * d.ABU + abu) * d.CU + cu₁) 0 ≠ 0 →
        B.Φ_block.getD ((acu * d.ABU + abu) * d.CU + cu₂) 0 ≠ 0 → cu₁ = cu₂) ∧
      Function.Injective (toPhys b) ∧
      (∀ p₁ p₂, (B.pointBin p₁ = B.pointBin p₂ ∧ B.pointFullRow p₁ = B.pointFullRow p₂) ↔
        sameKey (A b) (toPhys b p₁) (toPhys b p₂))) ∧
    sr2hbSlotVal E nPools L.fgn = ∑ b : Fin L.nBin, ∑ q : Fin (L.bins b).nQueries,
      Pi.single (sr2hbSlot E nPools ((L.bins b).qRead q) (L.sp.orig ((L.bins b).qPool q)))
        (∑ τ : TransporterTuple Lbl X K,
          srCyclicForeignTupleSumMasked (L.bins b).inst (srRootEyMask E.x)
            L.sp.sub (L.bins b).pointPhase E.readBlk E.readI E.readD (A b) (toPhys b) τ
            ((L.bins b).qRead q) ((L.bins b).qPool q))

/-- **R1 semantics** (own + foreign): the bins' raw values are the bucket plus the foreign
incidences. -/
def BinsSem : Prop :=
  ∑ b, (L.bins b).val = sr2hbRawVal E nPools p (sr2hbOwn E) + sr2hbSlotVal E nPools L.fgn

/-- **R4 semantics** (foreign partition): the pieces' debits are exactly the foreign
incidences, with multiplicity. -/
def PiecesSem : Prop :=
  ∑ pc, (L.pieces pc).deb = L.fgn

end Sr2HubLayout

def sr2hbPrimaryMenu (M : ℕ) : List IncFactor × ℕ :=
  ((sr2LPriceCalls (sr2LRootLog srCert2)).filterMap fun af =>
    match af.2 with
    | .capPrimary => some (IncFactor.sparse af.1 1)
    | _ => none, M)

/-- Multiplicity scaling of a factor (the same map as `sr2itScale`). -/
def sr2hbScale (k : ℕ) : IncFactor → IncFactor
  | .sparse a m => .sparse a (k * m)
  | .dense l w c m => .dense l w c (k * m)

/-- **Root menu entry** with group multiplicities `ks` (refined affine types: one factor per
group present, the primary factor scaled by the group's copy count), block size `M`. -/
def sr2hbRootEnt (M : ℕ) (ks : List ℕ) : List IncFactor × ℕ :=
  (ks.flatMap fun k => (sr2hbPrimaryMenu M).1.map (sr2hbScale k), M)

/-- Bound on the number of refined groups at block size `M` (dominates the seed count
`(nO!·272^nO)^(2^(ap+tp))` of a root type with `nO, ap + tp ≤ M`). -/
def sr2hbMenuG (M : ℕ) : ℕ := 2 ^ 2 ^ (2 * M)

/-- Bound on one group's copy count at block size `M`. -/
def sr2hbMenuK (M : ℕ) : ℕ := 10 ^ 93 * sr2hbMenuG M

/-- All multiplicity lists of length `≤ g` with entries in `[1, K]`. -/
def sr2hbMults : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | g + 1, K => [] :: ((List.range K).map (· + 1)).flatMap fun k => (sr2hbMults g K).map (k :: ·)

/-- **The root menu** at block size `M` (finite, independent of `n`). -/
def sr2hbRootMenu (M : ℕ) : List (List IncFactor × ℕ) :=
  (sr2hbMults (sr2hbMenuG M) (sr2hbMenuK M)).map (sr2hbRootEnt M)

theorem sr2hb_mults_mem : ∀ (g K : ℕ) (ks : List ℕ), ks.length ≤ g →
    (∀ k ∈ ks, 1 ≤ k ∧ k ≤ K) → ks ∈ sr2hbMults g K
  | 0, K, ks, hl, _ => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hl; subst hl; simp [sr2hbMults]
  | g + 1, K, [], _, _ => by simp [sr2hbMults]
  | g + 1, K, k :: ks, hl, hk => by
    simp only [sr2hbMults, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
    right
    obtain ⟨h1, h2⟩ := hk k (List.mem_cons_self ..)
    refine ⟨k, ⟨k - 1, by omega, by omega⟩, ks, sr2hb_mults_mem g K ks
      (by simp at hl; omega) (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')), rfl⟩

theorem sr2hb_rootMenu_mem (M : ℕ) (ks : List ℕ) (hl : ks.length ≤ sr2hbMenuG M)
    (hk : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ sr2hbMenuK M) : sr2hbRootEnt M ks ∈ sr2hbRootMenu M :=
  List.mem_map.2 ⟨ks, sr2hb_mults_mem _ _ ks hl hk, rfl⟩

namespace Sr2HubLayout

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (L : Sr2HubLayout E nPools p)

/-- **Bin scale** (R1/R2 output for the bins rate): every bin runs a root menu entry
`sr2hbRootEnt M ks` (refined groups: `|ks| ≤ G M`, copies `1 ≤ k ≤ K M`) at tensor power `t` with
`log₂ n < M·t·Σks ≤ (1 + 10⁻⁹)(log₂ n + 1) + M` (the grouping slack); at most `(log₂ n + 1)^k·n^{B*+δ'}` bins
with `δ' = 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000` (main-approved 2026-12-22, A': the root pools are only bounded by `16K ≤ 16·n^{68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001/10^98}`,
which exceeds `n^{1−p}` by `n^{8.8·10⁻⁹}`, and each pool word is an outer-bin coordinate; `δ'` also absorbs
the per-block floors and the `O(log M)` width shrink of the root type)
(`B* = sr2LSPrimaryRec.b`); per-bin sizes `nQueries, nRow, nMid, totalL, donors` at most
`(log₂ n + 1)^k·n^{bill − B*+δ}`, `δ = 10⁻⁹`. -/
def BinScale (M k : ℕ) : Prop :=
  L.nBin ≤ (Nat.log2 E.x.n + 1) ^ k * srExpSizeExact E.x.n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) ∧
  ∀ b, (∃ ks : List ℕ, (L.bins b).s = sr2hbRootEnt M ks ∧ ks.length ≤ sr2hbMenuG M ∧
      (∀ k ∈ ks, 1 ≤ k ∧ k ≤ sr2hbMenuK M) ∧
      Nat.log2 E.x.n + 1 ≤ M * ((L.bins b).t * ks.sum) ∧
      10 ^ 92 * (M * ((L.bins b).t * ks.sum)) ≤ (10 ^ 92 + 1) * (Nat.log2 E.x.n + 1) + 10 ^ 92 * M) ∧
    2 ^ E.w ≤ 16 * srQWinLo2 E.x.n ∧ (L.bins b).Bd ≤ 2 ^ (k * (Nat.log2 E.x.n + 1)) ∧
    (L.bins b).nMid ≤ (incMixDims (L.bins b).s.1 (L.bins b).s.2).AB ^ (L.bins b).t *
      (incMixDims (L.bins b).s.1 (L.bins b).s.2).ABU ^ (L.bins b).t ∧
    (L.bins b).nQueries + (L.bins b).nRow + (L.bins b).nMid + (L.bins b).totalL +
      (L.bins b).donors.length ≤
      (Nat.log2 E.x.n + 1) ^ k *
        srExpSizeExact E.x.n (srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92)

/-- Exponent slack `δ = 10⁻⁹` of the debit certificate: the affine per-tuple means lose
`n^{O(|κ| log₂ M / M)}` (multinomial and conditioning losses per block of length `M`), which is
`< 10⁻⁹` at `M ≥ 10¹²`. -/
def _root_.APSPResearch.Modular.SharedRows.sr2hbDelta : ℚ := 1 / 10 ^ 92

/-- Child cost proxy of a piece (base `N`, exchange `x = e / log₂ N`, family `f`):
`N^{H−x−d_f(x)}·(1 + IwM / N^{H−x−w_f(x)})`, the shape of `srChildCost2` without constants. -/
noncomputable def _root_.APSPResearch.Modular.SharedRows.sr2hbPieceProxy (pc : Sr2HubPiece E nPools p) : ℝ :=
  let x := srExchRate pc.N pc.e
  (1 + (pc.IwM : ℝ) / (pc.N : ℝ) ^ (((srH2 - x - srFamOrder2 pc.f x : ℚ) : ℝ))) *
    (pc.N : ℝ) ^ (((srH2 - x - srFamSaving2 pc.f x : ℚ) : ℝ))

/-- **Debit certificate** (R4/R8 output for the debits rate). Child pieces use the family of the
first stop `≥ x` and the root base `N = 2^⌊c⌊log₂ n⌋⌋`; tail pieces have `79/250 < x ≤ 1 + 10⁻⁷`. The
pieces split into the two moment classes (`cls pc`: `0` main, `1` pure, `sr2plMoments`); in class
`m = (u, gain)` the **padded** child mass is bounded by the moment sum: the child proxies
times the base-`n` padding `n^{(1−c−t)+(1−c+cν−y)}` (`sr2Root_padding_exponent`) sum to at most
`(log₂ n + 1)^k · Σ_f (n^{3 − gain − c·(d_f(x) − u·x) + δ} at x = chargedL f + at x = stop f)` (the
12 charged endpoints; tail pieces are excluded from the moment sums), and the
local steps of all pieces are at most `(log₂ n + 1)^k · n^{srPrimaryBill2 + δ}` (`δ = sr2hbDelta`). -/
def DebCert (k : ℕ) : Prop :=
  ∃ (cls : Fin L.nPieces → Fin 2) (xs : Fin L.nPieces → ℚ),
    (∀ pc, (L.pieces pc).tail = false →
      (L.pieces pc).N = 2 ^ ((Nat.log2 E.x.n * 199401) / 200000) ∧
      xs pc = srExchRate (L.pieces pc).N (L.pieces pc).e ∧
      srFamChargedL2 (L.pieces pc).f ≤ xs pc ∧ xs pc ≤ srFamStop2 (L.pieces pc).f ∧
      srInFamInterval2 (L.pieces pc).f (xs pc)) ∧
    (∀ pc, (L.pieces pc).tail = true → srTail2 < xs pc ∧ xs pc ≤ 1 + 1 / 10 ^ 7) ∧
    (∀ m : Fin 2, ∀ ug ∈ sr2plMoments, ug = sr2plMoments.getD m.val (0, 0) →
      (∑ pc ∈ Finset.univ.filter (fun pc => cls pc = m ∧ (L.pieces pc).tail = false),
          sr2hbPieceProxy (L.pieces pc) *
            (E.x.n : ℝ) ^ ((2 : ℝ) - 2 * ((srC2 : ℚ) : ℝ) + ((srC2 : ℚ) : ℝ) * ((srNu2 : ℚ) : ℝ) -
              ((srCert2.primary.s : ℚ) : ℝ) - ((srCert2.primary.v : ℚ) : ℝ))) ≤
        ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k *
          ∑ f : Fin 6,
            ((E.x.n : ℝ) ^ (((3 - ug.2 - srC2 * (srFamSaving2 f (srFamChargedL2 f) -
                ug.1 * srFamChargedL2 f) + sr2hbDelta : ℚ) : ℝ)) +
              (E.x.n : ℝ) ^ (((3 - ug.2 - srC2 * (srFamSaving2 f (srFamStop2 f) -
                ug.1 * srFamStop2 f) + sr2hbDelta : ℚ) : ℝ)))) ∧
    ((L.nPieces : ℝ) + ∑ pc, ((L.pieces pc).locSteps : ℝ) +
        ∑ pc ∈ Finset.univ.filter (fun pc => (L.pieces pc).tail = true),
          (1000 * ((L.pieces pc).R_rect + 1) * (E.x.n + E.x.q + 1) : ℝ)) ≤
      ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k * (E.x.n : ℝ) ^ ((srPrimaryBill2 + sr2hbDelta : ℚ) : ℝ)

end Sr2HubLayout

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
```
sr2pl_planner_done                               (ModSr2HubParts, proved glue)
├ sr2hb_plan        R2 (+R4 PiecesSem, R8 choice)  planner program: writes the layout, links
│                                                  the IP/child solvers and the two libraries
├ sr2hb_binsSem     R1                             own + foreign (suffix identity, partition)
├ sr2hb_ownVal      R1                             raw value of the own incidences = bucket
├ sr2hb_binLib      R3 call                        bin wrapper: menu call, add into RAW_OUT
├ sr2hb_pieceLib    R5                             piece callee: extract → encode → child →
│                                                  down → lift → accumulate / direct tail
├ sr2hb_binsRate    R8 (bins)                      bins loop ≤ budget at ≤ srCeilExp2
└ sr2hb_debitsRate  R8 (debits)                    debits loop ≤ budget at ≤ srCeilExp2 + ε/2
```
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

/-- `code` is placed in `Prog` from index `o` on. -/
def sr2hbAt (Prog : Program) (o : ℕ) (code : List Stmt) : Prop :=
  ∀ k (hk : k < code.length), Prog[o + k]? = some (code[k]'hk)

/-- Lower end of the tally output region. -/
def sr2hbTallyLo (E : Sr2PlanEnv) : ℕ := E.ctx.RAW_OUT - 3 * (E.x.n * E.x.n * 2 ^ E.B)



set_option linter.unusedVariables false in
/-- **R1 own values.** The raw value of the own incidences at slot `(r, a)` is the bucket. -/
def sr2hb_ownVal.stmt (_ :
    ∀ (E : Sr2PlanEnv) (nPools : ℕ) (p : ℕ → Fin nPools) (r : Fin E.R) (a : Fin nPools),
      sr2hbRawVal E nPools p (sr2hbOwn E) (sr2hbSlot E nPools r a) =
        ((bucketCount (sr2plSols E) p r a : ℤ), (bucketSum (sr2plSols E) p r a : ℤ))) :
    Prop := True

set_option linter.unusedVariables false in
/-- **R1 own + foreign.** From the bin geometry (suffix identity
`srCyclicRawAnswer_eq_own_add_foreign_of_suffix` per bin, queries partition the slots), the bins'
raw values are the bucket plus the foreign incidences. -/
def sr2hb_binsSem.stmt (_ :
    ∀ (E : Sr2PlanEnv) (nPools : ℕ) (p : ℕ → Fin nPools) (L : Sr2HubLayout E nPools p),
      L.BinGeom → L.BinsSem) :
    Prop := True

set_option linter.unusedVariables false in
/-- **R8 bins rate.** For each `ε`, an incidence-product solver for the primary menu at some
block size `M` (from `Sr2IncProdOK` on `sr2hbPrimaryMenu M`, rank-certified by
`Sr2PrimaryPriceOK`) whose bins loop over any layout at bin scale fits a budget at exponent
`≤ srCeilExp2` (bill `B* + p + price ≤ srPrimaryBill2 < srCeilExp2`, `sr2LS_root_primary`). -/
def sr2hb_binsRate.stmt (_ :
    Sr2IncProdOK → Sr2PrimaryPriceOK → ∀ ε : ℝ, 0 < ε →
      ∃ (M : ℕ) (P_IP : Program) (iIP : ℕ) (T_IP : List ℕ → ℕ) (need_IP : List ℕ → Need),
        10 ^ 98 ≤ M ∧ SolvesN incProdTask P_IP iIP T_IP need_IP ∧ PolyNeedN need_IP ∧
        ∀ k : ℕ, ∃ (CB kB : ℕ) (eB : ℚ), 0 ≤ eB ∧ (eB : ℝ) ≤ srCeilExp2 ∧
          ∀ (E : Sr2PlanEnv) (nPools : ℕ) (p : ℕ → Fin nPools) (L : Sr2HubLayout E nPools p),
            L.BinScale M k →
            (∑ b, ((L.bins b).steps T_IP + 240)) + 40 ≤ sr2plBudget CB kB eB E.x.n) :
    Prop := True


structure Sr2HubPlanOut (binCode pieceCode : ℕ → ℕ → List Stmt) (binEntry pieceEntry M : ℕ)
    (T_IP : List ℕ → ℕ) (need_IP : List ℕ → Need) (N0c : ℕ)
    (stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ) (needC : List ℕ → Need) where
  N0 : ℕ
  kThreshNum : ℕ
  P_plan : Program
  iPlan : ℕ
  iBins : ℕ
  iDebits : ℕ
  oBin : ℕ
  oPiece : ℕ
  iIP : ℕ
  ic : ℕ
  planNeed : List ℕ → Need
  CP : ℕ
  kP : ℕ
  eP : ℚ
  kS : ℕ
  hN0 : 16 ≤ N0
  hkThresh_lo : 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < kThreshNum
  hkThresh_hi : kThreshNum < 90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  hPoly : PolyNeedN planNeed
  heP : 0 ≤ eP ∧ (eP : ℝ) ≤ srCeilExp2
  hBinsBody : ∀ Rext : Program,
    (P_plan ++ Rext)[iBins]? = some (srRootPrimaryBinsBody (oBin + binEntry))
  hDebitsBody : ∀ Rext : Program,
    (P_plan ++ Rext)[iDebits]? = some (srRootAllDebitsLoopFixedBody (oPiece + pieceEntry))
  hBinAt : sr2hbAt P_plan oBin (binCode oBin iIP)
  hPieceAt : sr2hbAt P_plan oPiece (pieceCode oPiece ic)
  hIP : SolvesN incProdTask P_plan iIP T_IP need_IP
  hChild : SrChildSolves2 (fun _ => True) N0c P_plan ic stepsC needC
  hPlan : ∀ (Rext : Program) (E : Sr2PlanEnv), Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (d nPools POOL_IN : ℕ) (p : ℕ → Fin nPools) (μ : ℕ → ℤ),
      Sr2PlanCallPre E d nPools POOL_IN p μ → d ≤ E.dp →
      Meets E.lim (P_plan ++ Rext) iPlan (d + 1)
        [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ)] μ (sr2plBudget CP kP eP E.x.n)
        (fun rB μ1 => ∃ L : Sr2HubLayout E nPools p,
          L.POOL_IN = POOL_IN ∧ rB = (L.nBin : ℤ) ∧ L.Placed ∧ L.BinGeom ∧ L.PiecesSem ∧
          L.BinScale M kS ∧ L.DebCert kS ∧
          (∀ b, (L.bins b).Ok need_IP d) ∧ (∀ pc, (L.pieces pc).Ok N0c needC d) ∧
          (∀ a, a < sr2hbTallyLo E → L.img a = μ a) ∧
          Sr2PlanMem E nPools (sr2hbAux E L.AUX_END L.img) μ 0 0 μ1)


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
# Hub split: the own values (`ModSr2HubOwn`)

`sr2hb_ownVal_done : type_of% @sr2hb_ownVal`: the raw value of the own incidences at slot
`(r, a)` is `(bucketCount, bucketSum)`.
-/

namespace APSPResearch.Modular.SharedRows

lemma sr2hbOwn_slot_eq {E : Sr2PlanEnv} {nPools : ℕ} {r r' : Fin E.R} {a a' : Fin nPools} :
    sr2hbSlot E nPools r' a' = sr2hbSlot E nPools r a ↔ r' = r ∧ a' = a := by
  constructor
  · intro h
    have h' : r'.val * nPools + a'.val = r.val * nPools + a.val := congrArg Fin.val h
    have ha := a.isLt; have ha' := a'.isLt
    have hr : r'.val = r.val := by
      have e1 := Nat.add_mul_div_right a'.val r'.val (show 0 < nPools by omega)
      have e2 := Nat.add_mul_div_right a.val r.val (show 0 < nPools by omega)
      rw [Nat.div_eq_of_lt ha'] at e1; rw [Nat.div_eq_of_lt ha] at e2
      rw [add_comm, h', add_comm] at e1; omega
    refine ⟨Fin.ext hr, Fin.ext ?_⟩
    rw [hr] at h'; omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem sr2hb_ownVal_done : stub_pi% @sr2hb_ownVal.stmt := by
  intro E nPools p r a
  classical
  set g : Fin E.R × ℕ → Fin (E.R * nPools) → ℤ × ℤ :=
    fun rj => Pi.single (sr2hbSlot E nPools rj.1 (p rj.2)) ((1 : ℤ), (rj.2 : ℤ)) with hg
  have key : ((sr2hbOwn E).map g).sum = ∑ r', ∑ j ∈ sr2plSols E r', g (r', j) := by
    rw [sr2hbOwn, Multiset.map_bind, Multiset.sum_bind]
    simp only [Multiset.map_map]
    rfl
  have h1 : ∀ r' (j : ℕ), g (r', j) (sr2hbSlot E nPools r a) =
      if r' = r then (if p j = a then ((1 : ℤ), (j : ℤ)) else 0) else 0 := by
    intro r' j
    simp only [hg, Pi.single_apply]
    by_cases hr : r' = r
    · by_cases ha : p j = a
      · simp [hr, ha]
      · rw [if_neg (fun h => ha (sr2hbOwn_slot_eq.mp h).2.symm), if_pos hr, if_neg ha]
    · rw [if_neg (fun h => hr (sr2hbOwn_slot_eq.mp h).1.symm), if_neg hr]
  show ((sr2hbOwn E).map g).sum (sr2hbSlot E nPools r a) = _
  rw [key, Finset.sum_apply]
  simp_rw [Finset.sum_apply, h1]
  rw [Finset.sum_eq_single r (fun r' _ hr' => by simp [hr']) (by simp)]
  simp only [if_true]
  rw [← Finset.sum_filter]
  ext
  · simp [Prod.fst_sum, bucketCount]
  · simp [Prod.snd_sum, bucketSum]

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
# Hub split: own + foreign of the bins (`ModSr2HubBinsSem`)

`sr2hb_binsSem_done : type_of% @sr2hb_binsSem` (sub-pool bins). For a bin query `(r, s)` (read,
sub-pool) the suffix identity `srCyclicRawAnswer_eq_own_add_foreign_of_suffix` on the
bin-restricted instance splits the raw answer into the sub-pool bucket plus the foreign tuple sums.
`srBinRestrictInst_buckets_eq` (the query lies in the bin's outer bin) replaces the restricted
bucket by the root bucket. The queries of all bins enumerate `Fin R × Fin nSub` exactly once, so
the sub-pool buckets, added at slots `(r, orig s)`, sum (fiberwise over `sub`, with
`p j = orig (sub j)`) to the raw value of the own incidences; the foreign parts are
`sr2hbSlotVal fgn` by `BinGeom`.

Also: `sr2hbBS_ans_nonneg`, `sr2hbBS_val_nonneg` (bin answers and values are nonnegative under
`BinGeom`; the planner uses the first for `Sr2HubBin.Ok.hans_nn`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Sub-pool of a name as a function on `ℕ` (default `s0` outside `[0, n)`). -/
def sr2hbBSPoolFn {E : Sr2PlanEnv} {nPools : ℕ} (S : Sr2HubSub E nPools) (s0 : Fin S.nSub) :
    ℕ → Fin S.nSub :=
  fun u => if h : u < E.x.n then S.sub ⟨u, h⟩ else s0

lemma sr2hbBSPoolFn_val {E : Sr2PlanEnv} {nPools : ℕ} (S : Sr2HubSub E nPools) (s0 : Fin S.nSub)
    (j : Fin E.x.n) : sr2hbBSPoolFn S s0 j.val = S.sub j := by
  simp [sr2hbBSPoolFn]

lemma sr2hbBS_sols_lt {E : Sr2PlanEnv} {r : Fin E.R} {u : ℕ} (hu : u ∈ sr2plSols E r) :
    u < E.x.n := by
  simp only [sr2plSols, srInstSolSetMasked, Finset.mem_image] at hu
  rcases hu with ⟨j', _, rfl⟩; exact j'.isLt

/-- A bucket pair as a sum of `(1, u)`. -/
lemma sr2hbBS_bucket_pair {R : ℕ} {Pool : Type*} [DecidableEq Pool] (Sol : Fin R → Finset ℕ)
    (p : ℕ → Pool) (r : Fin R) (a : Pool) :
    (((bucketCount Sol p r a : ℕ) : ℤ), ((bucketSum Sol p r a : ℕ) : ℤ)) =
      ∑ u ∈ (Sol r).filter (fun u => p u = a), ((1 : ℤ), (u : ℤ)) := by
  ext
  · simp [bucketCount, Prod.fst_sum]
  · simp [bucketSum, Prod.snd_sum]

/-- `Pi.single` commutes with finite sums. -/
lemma sr2hbBS_single_sum {κ ι : Type*} [DecidableEq κ] (s : Finset ι) (x : κ)
    (g : ι → ℤ × ℤ) :
    (Pi.single x (∑ i ∈ s, g i) : κ → ℤ × ℤ) = ∑ i ∈ s, Pi.single x (g i) :=
  map_sum (AddMonoidHom.single (fun _ : κ => ℤ × ℤ) x) g s

/-- Raw value of the own incidences, as a double sum. -/
lemma sr2hbBS_own_eq (E : Sr2PlanEnv) (nPools : ℕ) (p : ℕ → Fin nPools) :
    sr2hbRawVal E nPools p (sr2hbOwn E) =
      ∑ r : Fin E.R, ∑ u ∈ sr2plSols E r,
        Pi.single (sr2hbSlot E nPools r (p u)) ((1 : ℤ), (u : ℤ)) := by
  rw [sr2hbRawVal, sr2hbOwn, Multiset.map_bind, Multiset.sum_bind]
  simp only [Multiset.map_map]
  rfl

/-- Under the bin geometry every raw answer is the sub-pool bucket of the root plus the foreign
tuple sums; in particular it is componentwise nonnegative. -/
lemma sr2hbBS_ans_nonneg {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}
    (L : Sr2HubLayout E nPools p) (hG : L.BinGeom) (b : Fin L.nBin)
    (q : Fin (L.bins b).nQueries) : 0 ≤ ((L.bins b).ans q).1 ∧ 0 ≤ ((L.bins b).ans q).2 := by
  classical
  obtain ⟨_, _, _, X, K, U, V, Inv, Lbl, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13,
    i14, i15, A, toPhys, hb, _⟩ := hG
  obtain ⟨hnI, hnBin, hnMid, hnRow, hACU, hABU, hCU, hdec, hhit, huniq, hinj, hkey⟩ := hb b
  have h := srCyclicRawAnswer_eq_own_add_foreign_of_suffix (L.bins b).s (L.bins b).t
    (L.bins b).Φ_block (L.bins b).inst (srRootEyMask E.x) L.sp.sub
    (sr2hbBSPoolFn L.sp ((L.bins b).qPool q)) (sr2hbBSPoolFn_val L.sp _)
    (L.bins b).pointBin (L.bins b).pointFullRow (L.bins b).pointPhase
    (L.bins b).leftMiddle (L.bins b).decodeMid hdec E.readBlk E.readI E.readD (L.bins b).Bd
    (L.bins b).ar.PHI_OUT (L.bins b).ar.X_OUT (L.bins b).ar.Y_OUT (L.bins b).ar.Z_OUT
    hnI hnBin hnMid hnRow hACU hABU hCU hhit huniq (A b) (toPhys b) hinj hkey
    ((L.bins b).qRead q) ((L.bins b).qPool q)
  have hans : (L.bins b).ans q = _ := h
  rw [hans]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
    srCyclicForeignTupleSumMasked]
  refine ⟨add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by simp),
    add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => by simp)⟩

/-- Under the bin geometry every bin value is componentwise nonnegative. -/
lemma sr2hbBS_val_nonneg {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}
    (L : Sr2HubLayout E nPools p) (hG : L.BinGeom) (b : Fin L.nBin)
    (q : Fin (E.R * nPools)) : 0 ≤ ((L.bins b).val q).1 ∧ 0 ≤ ((L.bins b).val q).2 := by
  classical
  simp only [Sr2HubBin.val, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
  refine ⟨Finset.sum_nonneg fun q' _ => ?_, Finset.sum_nonneg fun q' _ => ?_⟩ <;>
  · rw [Pi.single_apply]
    split_ifs
    · have := sr2hbBS_ans_nonneg L hG b q'
      first | exact this.1 | exact this.2
    · simp

theorem sr2hb_binsSem_done : stub_pi% @sr2hb_binsSem.stmt := by
  intro E nPools p L hG
  classical
  obtain ⟨hpo, hpart, hob, X, K, U, V, Inv, Lbl, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11,
    i12, i13, i14, i15, A, toPhys, hb, hfgn⟩ := hG
  unfold Sr2HubLayout.BinsSem
  rw [hfgn]
  -- sub-pool buckets of the root
  let Bk : Fin E.R → Fin L.sp.nSub → ℤ × ℤ := fun r s =>
    ∑ u ∈ (sr2plSols E r).filter (fun u => sr2hbBSPoolFn L.sp s u = s), ((1 : ℤ), (u : ℤ))
  let Fg : (b : Fin L.nBin) → Fin (L.bins b).nQueries → ℤ × ℤ := fun b q =>
    ∑ τ : TransporterTuple Lbl X K,
      srCyclicForeignTupleSumMasked (L.bins b).inst (srRootEyMask E.x)
        L.sp.sub (L.bins b).pointPhase E.readBlk E.readI E.readD (A b) (toPhys b) τ
        ((L.bins b).qRead q) ((L.bins b).qPool q)
  have hans : ∀ (b : Fin L.nBin) (q : Fin (L.bins b).nQueries),
      (L.bins b).ans q = Bk ((L.bins b).qRead q) ((L.bins b).qPool q) + Fg b q := by
    intro b q
    obtain ⟨hnI, hnBin, hnMid, hnRow, hACU, hABU, hCU, hdec, hhit, huniq, hinj, hkey⟩ := hb b
    have h := srCyclicRawAnswer_eq_own_add_foreign_of_suffix (L.bins b).s (L.bins b).t
      (L.bins b).Φ_block (L.bins b).inst (srRootEyMask E.x) L.sp.sub
      (sr2hbBSPoolFn L.sp ((L.bins b).qPool q)) (sr2hbBSPoolFn_val L.sp _)
      (L.bins b).pointBin (L.bins b).pointFullRow (L.bins b).pointPhase
      (L.bins b).leftMiddle (L.bins b).decodeMid hdec E.readBlk E.readI E.readD (L.bins b).Bd
      (L.bins b).ar.PHI_OUT (L.bins b).ar.X_OUT (L.bins b).ar.Y_OUT (L.bins b).ar.Z_OUT
      hnI hnBin hnMid hnRow hACU hABU hCU hhit huniq (A b) (toPhys b) hinj hkey
      ((L.bins b).qRead q) ((L.bins b).qPool q)
    have hbk := srBinRestrictInst_buckets_eq (rootInstOfListInst E.x E.w) (srRootEyMask E.x)
      L.sp.sub (sr2hbBSPoolFn L.sp ((L.bins b).qPool q)) (sr2hbBSPoolFn_val L.sp _)
      (L.bins b).outerOf E.readBlk E.readI E.readD (L.bins b).ob ((L.bins b).qRead q)
      ((L.bins b).qPool q) (hob b q)
    have h' : (L.bins b).ans q = _ := h
    rw [h']
    congr 1
    have e1 : (L.bins b).inst = srBinRestrictInst (rootInstOfListInst E.x E.w) L.sp.sub
        (L.bins b).outerOf (L.bins b).ob := rfl
    rw [e1, hbk.1, hbk.2, sr2hbBS_bucket_pair]
    rfl
  -- split the bin values
  have hsplit : ∑ b, (L.bins b).val =
      (∑ b : Fin L.nBin, ∑ q : Fin (L.bins b).nQueries,
        Pi.single (sr2hbSlot E nPools ((L.bins b).qRead q) (L.sp.orig ((L.bins b).qPool q)))
          (Bk ((L.bins b).qRead q) ((L.bins b).qPool q))) +
      ∑ b : Fin L.nBin, ∑ q : Fin (L.bins b).nQueries,
        Pi.single (sr2hbSlot E nPools ((L.bins b).qRead q) (L.sp.orig ((L.bins b).qPool q)))
          (Fg b q) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    unfold Sr2HubBin.val
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hans b q, Pi.single_add]
  rw [hsplit]
  congr 1
  -- reindex the queries by `(r, s)`
  let g : (Σ b : Fin L.nBin, Fin (L.bins b).nQueries) → Fin E.R × Fin L.sp.nSub :=
    fun bq => ((L.bins bq.1).qRead bq.2, (L.bins bq.1).qPool bq.2)
  have hg : Function.Bijective g := by
    refine ⟨fun x y hxy => ?_, fun rs => ?_⟩
    · obtain ⟨z, _, hz⟩ := hpart (g x).1 (g x).2
      exact (hz x ⟨rfl, rfl⟩).trans (hz y ⟨(congrArg Prod.fst hxy).symm,
        (congrArg Prod.snd hxy).symm⟩).symm
    · obtain ⟨z, hz, _⟩ := hpart rs.1 rs.2
      exact ⟨z, Prod.ext hz.1 hz.2⟩
  let H : Fin E.R × Fin L.sp.nSub → Fin (E.R * nPools) → ℤ × ℤ := fun rs =>
    Pi.single (sr2hbSlot E nPools rs.1 (L.sp.orig rs.2)) (Bk rs.1 rs.2)
  have hsig := Finset.sum_sigma' (Finset.univ : Finset (Fin L.nBin))
    (fun b => (Finset.univ : Finset (Fin (L.bins b).nQueries))) (fun b q => H (g ⟨b, q⟩))
  have hreidx : ∑ x, H (g x) = ∑ rs, H rs := hg.sum_comp H
  rw [Finset.univ_sigma_univ] at hsig
  refine (hsig.trans (hreidx.trans ?_))
  rw [Fintype.sum_prod_type, sr2hbBS_own_eq]
  refine Finset.sum_congr rfl fun r _ => ?_
  -- per read: fiberwise over sub-pools
  simp only [H, Bk, sr2hbBS_single_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hlt := sr2hbBS_sols_lt hu
  have hpf : ∀ s, sr2hbBSPoolFn L.sp s u = L.sp.sub ⟨u, hlt⟩ := fun s => by
    simp [sr2hbBSPoolFn, hlt]
  simp only [hpf]
  have hite : ∀ x : Fin L.sp.nSub, (Pi.single (sr2hbSlot E nPools r (L.sp.orig x))
      (if L.sp.sub ⟨u, hlt⟩ = x then ((1 : ℤ), (u : ℤ)) else 0) : Fin (E.R * nPools) → ℤ × ℤ) =
      if L.sp.sub ⟨u, hlt⟩ = x then Pi.single (sr2hbSlot E nPools r (L.sp.orig x)) ((1 : ℤ), (u : ℤ))
      else 0 := fun x => by split_ifs <;> simp
  simp only [hite]
  rw [Finset.sum_ite_eq Finset.univ (L.sp.sub ⟨u, hlt⟩), if_pos (Finset.mem_univ _)]
  have := hpo ⟨u, hlt⟩
  simp only at this
  rw [this]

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
# Planner hub split: glue `sr2pl_planner_done` (`ModSr2HubParts`)
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

lemma sr2hb_meets_mono {lim : Limits} {P : Program} {i d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
    {T T' : ℕ} {Q Q' : ℤ → (ℕ → ℤ) → Prop} (h : Meets lim P i d vals μ T Q) (hT : T ≤ T')
    (hQ : ∀ r μ', Q r μ' → Q' r μ') : Meets lim P i d vals μ T' Q' := by
  obtain ⟨b, hb, he⟩ := h
  exact ⟨b, hb, he.mono hT (fun σ h => hQ _ _ h)⟩

section Vals
variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}




lemma sr2hbSlotVal_zero : sr2hbSlotVal E nPools 0 = 0 := by
  simp [sr2hbSlotVal]

lemma sr2hbSlotVal_add (m₁ m₂ : Multiset (Fin (E.R * nPools) × ℕ)) :
    sr2hbSlotVal E nPools (m₁ + m₂) = sr2hbSlotVal E nPools m₁ + sr2hbSlotVal E nPools m₂ := by
  simp [sr2hbSlotVal, Multiset.map_add, Multiset.sum_add]

lemma sr2hbSlotVal_sum {ι : Type*} (s : Finset ι) (g : ι → Multiset (Fin (E.R * nPools) × ℕ)) :
    sr2hbSlotVal E nPools (∑ i ∈ s, g i) = ∑ i ∈ s, sr2hbSlotVal E nPools (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sr2hbSlotVal_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sr2hbSlotVal_add, ih]

/-- Slot values are componentwise nonnegative. -/
lemma sr2hbSlotVal_nonneg (m : Multiset (Fin (E.R * nPools) × ℕ)) (q : Fin (E.R * nPools)) :
    0 ≤ (sr2hbSlotVal E nPools m q).1 ∧ 0 ≤ (sr2hbSlotVal E nPools m q).2 := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp [sr2hbSlotVal]
  | cons a m ih =>
    simp only [sr2hbSlotVal, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply,
      Prod.fst_add, Prod.snd_add] at ih ⊢
    rw [Pi.single_apply]
    split_ifs
    · exact ⟨by linarith [ih.1], by have := Int.natCast_nonneg a.2; linarith [ih.2]⟩
    · simpa using ih

/-- Debit values are componentwise nonnegative. -/
lemma sr2hbDebVal_nonneg (m : Multiset (Fin (E.R * nPools) × ℕ)) (q : Fin (E.R * nPools)) :
    0 ≤ (sr2hbDebVal E nPools m q).1 ∧ 0 ≤ (sr2hbDebVal E nPools m q).2 := by
  have h := sr2hbSlotVal_nonneg (E := E) m q
  simp only [sr2hbDebVal]
  exact ⟨h.1, by linarith [h.1, h.2]⟩


end Vals

/-- Region facts: descriptors and the piece-count cell lie in `[NPIECES_CELL, AUX_END)`. -/
lemma sr2hb_bdesc_range {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {AUX_END nBin : ℕ} (hA : E.PLAN_SCR ≤ AUX_END)
    (hnB : nBin ≤ E.x.n * E.x.n) (b : Fin nBin) (j : Fin srRootBinDescStride) :
    E.ctx.NPIECES_CELL ≤ E.ctx.BDESC_BASE + b.val * srRootBinDescStride + j.val ∧
      E.ctx.BDESC_BASE + b.val * srRootBinDescStride + j.val < AUX_END := by
  have h4 := hOk.hl4; have h5 := hOk.hl5; have h6 := hOk.hl6
  have hj := j.isLt
  have hb : (b.val + 1) * srRootBinDescStride ≤ (E.x.n * E.x.n) * srRootBinDescStride :=
    Nat.mul_le_mul_right _ (by have := b.isLt; omega)
  unfold srRootBinDescStride at hj hb ⊢
  constructor <;> nlinarith


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub rates at 2.8532298: the bins rate (`ModSr2HubRateBins`)

`sr2hb_binsRate_done : type_of% @sr2hb_binsRate`. One primary product per bin (the single
`capPrimary` axes `a` of the root log, `sr2hr_calls`), block size `M = sr2hrM = 10^98` (any `M ≥ 1` works; the root planner needs `M ≥ 10^98`, fix F1), BinScale slack `10⁻⁹`, tensor power
`t = ⌊log₂ n / M⌋ + 1` (so `log₂ n < M t ≤ log₂ n + M`). Per bin: the IP time
`C·2^{Mt(price+ε₁)}(2q+1)^{1+ε₁}`, the leg tables `≤ 2^{Mt·price}·q` (`IncAxes.Valid`), and
`320·sizes`; summed over `≤ (log₂n+1)^k n^{B*+21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000}` bins this is `≤ n^{B*+21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000+p+price+ε₁(1+p)} ≤ n^{ceil}`
(`sr2LS_root_primary`: `B* + p + price ≤ srPrimaryBill2`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## Base-2 powers `X r = 2^{L·r}` -/

theorem sr2hr_X_mul (L : ℕ) (r s : ℝ) :
    (2 : ℝ) ^ ((L : ℝ) * r) * (2 : ℝ) ^ ((L : ℝ) * s) = (2 : ℝ) ^ ((L : ℝ) * (r + s)) := by
  rw [← Real.rpow_add (by norm_num), mul_add]

theorem sr2hr_X_one_le (L : ℕ) {r : ℝ} (hr : 0 ≤ r) : 1 ≤ (2 : ℝ) ^ ((L : ℝ) * r) :=
  Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hr)

theorem sr2hr_X_mono (L : ℕ) {r s : ℝ} (h : r ≤ s) :
    (2 : ℝ) ^ ((L : ℝ) * r) ≤ (2 : ℝ) ^ ((L : ℝ) * s) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))


/-- Block size of the primary menu used by the bins rate (any `M ≥ 1` works for the rate). -/
def sr2hrM : ℕ := 10 ^ 98

theorem sr2hr_menu_eq {a : IncAxes}
    (h : sr2LPriceCalls (sr2LRootLog srCert2) = [(a, Sr2Fan.capPrimary)]) (M : ℕ) :
    sr2hbPrimaryMenu M = ([IncFactor.sparse a 1], M) := by
  simp [sr2hbPrimaryMenu, h]

/-- The IP slack `ε₁ = 1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000`. -/
def sr2hrEps1 : ℚ := 1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

theorem sr2hr_bins_exp (a : IncAxes) (ha : a.price = srCert2.primary.price) :
    (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) +
        (a.price + srP2 + sr2hrEps1 * (1 + srP2)) * (1 + 1 / 10 ^ 92) ≤ srCeilExp2Q ∧
      srPrimaryBill2 + 500021 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ srCeilExp2Q ∧
      (a.price + srP2 + sr2hrEps1 * (1 + srP2)) * (1 + 1 / 10 ^ 92) ≤ 4 := by
  have h := sr2LS_root_primary.2.1
  have hw : sr2LSPrimaryRec.w = srP2 := srCert2_params.2.1
  rw [hw] at h
  rw [ha]
  have hpr : srCert2.primary.price = 88012202702242990861 / 40000000000000000000 := by decide +kernel
  rw [hpr] at h ⊢
  have : srPrimaryBill2 + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + sr2hrEps1 * (1 + srP2) +
      (88012202702242990861 / 40000000000000000000 + srP2 + sr2hrEps1 * (1 + srP2)) / 10 ^ 92 ≤
      srCeilExp2Q := by
    have h := srCeil_bins.1
    have e1 : srPrimaryPrice2 = 88012202702242990861 / 40000000000000000000 := by
      norm_num [srPrimaryPrice2]
    have e2 : sr2hrEps1 = 1 / 10 ^ 102 := by norm_num [sr2hrEps1]
    have hp : (0 : ℚ) ≤ srP2 := by norm_num [srP2]
    rw [e1] at h; rw [e2]; linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have h := srCeil_bins.2; linarith
  · norm_num [sr2hrEps1, srP2]

theorem sr2hr_mapDims (a : IncAxes) (M : ℕ) (ks : List ℕ) :
    incMixDims (ks.map fun k => IncFactor.sparse a k) M =
      incDimsPow (ShareDims.ofAxes a M) ks.sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, incMixDims, List.foldr_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [incDimsMul, incDimsPow, IncFactor.dims1, IncFactor.mult, pow_add]

theorem sr2hr_mapPrice (a : IncAxes) (ks : List ℕ) :
    incMixPrice (ks.map fun k => IncFactor.sparse a k) = (ks.sum : ℝ) * (a.price : ℝ) := by
  induction ks with
  | nil => simp [incMixPrice]
  | cons k ks ih =>
    simp only [incMixPrice, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; simp [IncFactor.price]; ring

theorem sr2hr_rootEnt_eq {a : IncAxes} {M : ℕ}
    (hmenu : sr2hbPrimaryMenu M = ([IncFactor.sparse a 1], M)) (ks : List ℕ) :
    (sr2hbRootEnt M ks).1 = ks.map fun k => IncFactor.sparse a k := by
  simp only [sr2hbRootEnt, hmenu, List.map_cons, List.map_nil, sr2hbScale, mul_one]
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [List.flatMap_cons, List.map_cons, ih]; rfl

/-- Dimensions and price of a root menu entry: the `Σ ks`-th power of the primary block. -/
theorem sr2hr_rootEnt_dims {a : IncAxes} {M : ℕ}
    (hmenu : sr2hbPrimaryMenu M = ([IncFactor.sparse a 1], M)) (ks : List ℕ) :
    incMixDims (sr2hbRootEnt M ks).1 (sr2hbRootEnt M ks).2 =
        incDimsPow (ShareDims.ofAxes a M) ks.sum ∧
      incMixPrice (sr2hbRootEnt M ks).1 = (ks.sum : ℝ) * (a.price : ℝ) ∧
      ∀ f ∈ (sr2hbRootEnt M ks).1, ∃ k, f = IncFactor.sparse a k := by
  have hE2 : (sr2hbRootEnt M ks).2 = M := rfl
  rw [hE2, sr2hr_rootEnt_eq hmenu]
  refine ⟨sr2hr_mapDims a M ks, sr2hr_mapPrice a ks, ?_⟩
  intro f hf
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hf
  exact ⟨_, rfl⟩

/-- `Σ ks ≤ |ks| · K` for entries `≤ K`. -/
theorem sr2hr_sum_le (ks : List ℕ) (K : ℕ) (h : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ K) :
    ks.sum ≤ ks.length * K := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.sum_cons, List.length_cons]
    have := (h k (List.mem_cons_self ..)).2
    have := ih (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    nlinarith

theorem sr2hr_Bstar_nonneg : 0 ≤ sr2LSPrimaryRec.b ∧ sr2LSPrimaryRec.b ≤ srPrimaryBill2 := by
  constructor <;> decide +kernel

/-- `(x^K)^t = x^(K t)` on the components of a power of share dimensions. -/
theorem sr2hr_powdims (d : ShareDims) (K t : ℕ) :
    (incDimsPow d K).BC ^ t = d.BC ^ (K * t) ∧ (incDimsPow d K).AB ^ t = d.AB ^ (K * t) ∧
    (incDimsPow d K).AC ^ t = d.AC ^ (K * t) ∧ (incDimsPow d K).ACU ^ t = d.ACU ^ (K * t) ∧
    (incDimsPow d K).ABU ^ t = d.ABU ^ (K * t) ∧ (incDimsPow d K).CU ^ t = d.CU ^ (K * t) := by
  simp only [incDimsPow, ← pow_mul, and_self]

set_option maxHeartbeats 1000000 in
/-- Per-bin step bound in `ℝ`, for a bin running an entry `s` whose dimensions are the `Kc`-th
power of the primary block (`Kc` factor copies per tensor slot), at effective power
`tt = Kc · t` with `log₂ n < M·tt ≤ Λ + M`. -/
theorem sr2hr_bin_real (a : IncAxes) (ha : a.Valid) (M : ℕ) (hM : 1 ≤ M)
    (T : List ℕ → ℕ) (ε1 C : ℝ) (hε1 : 0 < ε1) (hε1' : ε1 ≤ 1) (k κ Kc : ℕ) (hKc : 1 ≤ Kc)
    (hκ : k * Kc ≤ κ) (s : List IncFactor × ℕ) (hs2 : s.2 = M)
    (hsd : incMixDims s.1 s.2 = incDimsPow (ShareDims.ofAxes a M) Kc)
    (hsp : incMixPrice s.1 = (Kc : ℝ) * (a.price : ℝ))
    (hC : ∀ t L Bd : ℕ, Bd ≤ 2 ^ (s.2 * t * κ) →
      (T ([(incMixDims s.1 s.2).BC, (incMixDims s.1 s.2).AB, (incMixDims s.1 s.2).AC,
          (incMixDims s.1 s.2).ACU, (incMixDims s.1 s.2).ABU, (incMixDims s.1 s.2).CU, t, L, Bd,
          incSize (incMixDims s.1 s.2) t L] ++ incUsPars (incMixUs s.1 s.2)) : ℝ) ≤
        C * (2 : ℝ) ^ (((s.2 * t : ℕ) : ℝ) * (incMixPrice s.1 + ε1)) * ((L : ℝ) + 1) ^ (1 + ε1))
    {E : Sr2PlanEnv} {nPools : ℕ} {S : Sr2HubSub E nPools} (b : Sr2HubBin E nPools S)
    (hs : b.s = s) (Λ : ℝ) (hlo : Nat.log2 E.x.n + 1 ≤ M * (Kc * b.t))
    (hhi : ((M * (Kc * b.t) : ℕ) : ℝ) ≤ Λ + M) (hLΛ : (Nat.log2 E.x.n : ℝ) ≤ Λ)
    (hw : 2 ^ E.w ≤ 16 * srQWinLo2 E.x.n) (hBd : b.Bd ≤ 2 ^ (k * (Nat.log2 E.x.n + 1)))
    (hnMid : b.nMid ≤ (incMixDims b.s.1 b.s.2).AB ^ b.t * (incMixDims b.s.1 b.s.2).ABU ^ b.t) :
    ((b.steps T : ℕ) : ℝ) ≤
      320 * ((b.nQueries + b.nRow + b.nMid + b.totalL + b.donors.length : ℕ) : ℝ) +
        (26 * ((ShareDims.ofAxes a M).ACU ^ Kc * (ShareDims.ofAxes a M).ABU ^ Kc *
          (ShareDims.ofAxes a M).CU ^ Kc : ℕ) + 1500 + 260 * 16 * (2 : ℝ) ^ ((M : ℝ) * (a.price : ℝ)) +
          max C 0 * (2 : ℝ) ^ ((M : ℝ) * ((a.price : ℝ) + ε1)) * 48 ^ 2) *
        (2 : ℝ) ^ (Λ * ((a.price : ℝ) + ((srP2 : ℚ) : ℝ) + ε1 * (1 + ((srP2 : ℚ) : ℝ)))) := by
  set L := Nat.log2 E.x.n with hL
  set P : ℝ := (a.price : ℝ) with hP
  set pp : ℝ := ((srP2 : ℚ) : ℝ) with hpp
  set tt := Kc * b.t with htt
  have hP0 : (0 : ℚ) ≤ a.price := by
    obtain ⟨hd, hdrm, -, hmw, -, hp⟩ := ha
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp
    have := lt_of_lt_of_le hdrm (min_le_right _ _)
    linarith
  have hP0' : (0 : ℝ) ≤ P := by rw [hP]; exact_mod_cast hP0
  have hpp0 : (0 : ℝ) ≤ pp := by rw [hpp]; norm_num [srP2]
  set d := ShareDims.ofAxes a M with hdd
  have hd : incMixDims b.s.1 b.s.2 = incDimsPow d Kc := by rw [hs]; exact hsd
  obtain ⟨pBC, pAB, pAC, pACU, pABU, pCU⟩ := sr2hr_powdims d Kc b.t
  rw [← htt] at pBC pAB pAC pACU pABU pCU
  have hMt : ((M * tt : ℕ) : ℝ) ≤ Λ + M := hhi
  -- the IP call
  have hBd' : b.Bd ≤ 2 ^ (s.2 * b.t * κ) := by
    refine hBd.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hs2]
    calc k * (L + 1) ≤ k * (M * (Kc * b.t)) := Nat.mul_le_mul_left k hlo
      _ = M * b.t * (k * Kc) := by ring
      _ ≤ M * b.t * κ := Nat.mul_le_mul_left _ hκ
  have hIP := hC b.t (2 * 2 ^ E.w) b.Bd hBd'
  have hpars : incProdTask.pars b.inc =
      [(incMixDims b.s.1 b.s.2).BC, (incMixDims b.s.1 b.s.2).AB, (incMixDims b.s.1 b.s.2).AC,
        (incMixDims b.s.1 b.s.2).ACU, (incMixDims b.s.1 b.s.2).ABU, (incMixDims b.s.1 b.s.2).CU,
        b.t, 2 * 2 ^ E.w, b.Bd, incSize (incMixDims b.s.1 b.s.2) b.t (2 * 2 ^ E.w)] ++
        incUsPars (incMixUs b.s.1 b.s.2) := rfl
  rw [← hs, ← hpars] at hIP
  rw [hs, hsp, hs2] at hIP
  -- the ℕ step bound
  have hBC : d.BC ^ tt = 2 ^ (M * tt) := by rw [hdd]; simp only [ShareDims.ofAxes]; rw [← pow_mul]
  have hn2 : E.x.n < 2 ^ (M * tt) :=
    lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) hlo)
  have hnMid' : b.nMid ≤ d.AB ^ tt * d.ABU ^ tt := by
    rw [hd, pAB, pABU] at hnMid; exact hnMid
  have hAB1 : 1 ≤ d.AB ^ tt * d.ABU ^ tt := by
    simp only [hdd, ShareDims.ofAxes]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hn : E.x.n ≤ d.BC ^ tt * d.AB ^ tt * d.ABU ^ tt := by
    rw [mul_assoc, hBC]; nlinarith
  have hnm : E.x.n * b.nMid ≤ d.BC ^ tt * d.AB ^ tt * d.ABU ^ tt := by
    rw [mul_assoc, hBC]; exact Nat.mul_le_mul hn2.le hnMid'
  have hN := sr2hr_binSteps_le (incMixDims b.s.1 b.s.2) b.t E.w b.nRow b.nMid E.x.n
    b.donors.length b.totalL b.nQueries (T (incProdTask.pars b.inc))
    (by rw [hd, pBC, pAB, pABU]; exact hn) (by rw [hd, pBC, pAB, pABU]; exact hnm)
  rw [hd, pBC, pAB, pAC, pACU, pABU] at hN
  have hsteps : b.steps T = srCyclicMenuCallSteps (incMixDims b.s.1 b.s.2) b.t E.w b.nRow b.nMid
      E.x.n b.donors.length b.totalL b.nQueries (T (incProdTask.pars b.inc)) + 60 * b.nQueries +
      600 := rfl
  rw [hsteps, hd]
  refine le_trans (Nat.cast_le.mpr hN) ?_
  clear hN hsteps
  have hU : (incDimsPow d Kc).ACU * (incDimsPow d Kc).ABU * (incDimsPow d Kc).CU =
      d.ACU ^ Kc * d.ABU ^ Kc * d.CU ^ Kc := rfl
  rw [hU]
  -- leg tables
  have hlegA : (d.AB ^ tt * d.AC ^ tt * d.ACU ^ tt * d.ABU ^ tt : ℕ) =
      2 ^ (tt * (⌊(M : ℚ) * (a.w - a.m)⌋₊ + ⌊(M : ℚ) * (a.l - a.r)⌋₊ + ⌊(M : ℚ) * (a.r - a.d)⌋₊ +
        ⌊(M : ℚ) * a.m⌋₊)) := by
    simp only [hdd, ShareDims.ofAxes, ← pow_mul, ← pow_add]; ring_nf
  have hlegB : (d.BC ^ tt * d.AB ^ tt * d.ABU ^ tt : ℕ) =
      2 ^ (tt * (M + ⌊(M : ℚ) * (a.w - a.m)⌋₊ + ⌊(M : ℚ) * a.m⌋₊)) := by
    simp only [hdd, ShareDims.ofAxes, ← pow_mul, ← pow_add]; ring_nf
  have hY : ∀ F : ℕ, (F : ℚ) ≤ (M : ℚ) * a.price →
      ((2 ^ (tt * F) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * P) * (2 : ℝ) ^ (Λ * P) := by
    intro F hF
    rw [← Real.rpow_add (by norm_num), ← add_mul, add_comm]
    exact sr2hr_pow_le hF hP0 hMt
  have hA := hY _ (sr2hr_legA_exp a ha M)
  have hB := hY _ (sr2hr_legB_exp a ha M)
  rw [← hlegA] at hA
  rw [← hlegB] at hB
  have hQ0 := sr2hr_q_le hw
  rw [← hL, ← hpp] at hQ0
  have hQ : ((2 ^ E.w : ℕ) : ℝ) ≤ 16 * (2 : ℝ) ^ (Λ * pp) := by
    refine hQ0.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hLΛ hpp0)
  have hΛ0 : 0 ≤ Λ := le_trans (Nat.cast_nonneg _) hLΛ
  have hX1 : 1 ≤ (2 : ℝ) ^ (Λ * pp) := Real.one_le_rpow (by norm_num) (mul_nonneg hΛ0 hpp0)
  set Xp := (2 : ℝ) ^ (Λ * pp) with hXp
  set XP := (2 : ℝ) ^ (Λ * P) with hXP
  set e1 : ℝ := P + pp + ε1 * (1 + pp) with he1
  have hXe1 : 1 ≤ (2 : ℝ) ^ (Λ * e1) := Real.one_le_rpow (by norm_num) (mul_nonneg hΛ0 (by positivity))
  have hXPp : XP * Xp ≤ (2 : ℝ) ^ (Λ * e1) := by
    rw [hXP, hXp, ← Real.rpow_add (by norm_num)]
    have h0 := mul_nonneg hΛ0 (show 0 ≤ ε1 * (1 + pp) by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [he1]; nlinarith [h0])
  -- the IP time
  have hTIP : (T (incProdTask.pars b.inc) : ℝ) ≤
      max C 0 * (2 : ℝ) ^ ((M : ℝ) * (P + ε1)) * 48 ^ 2 * (2 : ℝ) ^ (Λ * e1) := by
    refine hIP.trans ?_
    have hKc1 : (1 : ℝ) ≤ Kc := by exact_mod_cast hKc
    have hpow : (2 : ℝ) ^ (((M * b.t : ℕ) : ℝ) * ((Kc : ℝ) * P + ε1)) ≤
        (2 : ℝ) ^ ((M : ℝ) * (P + ε1)) * (2 : ℝ) ^ (Λ * (P + ε1)) := by
      rw [← Real.rpow_add (by norm_num), ← add_mul]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hMt' : ((M * b.t : ℕ) : ℝ) * Kc ≤ Λ + M := by
        rw [htt] at hMt; push_cast at hMt ⊢; linarith
      have hmb : (0 : ℝ) ≤ ((M * b.t : ℕ) : ℝ) := Nat.cast_nonneg _
      calc ((M * b.t : ℕ) : ℝ) * ((Kc : ℝ) * P + ε1)
          ≤ ((M * b.t : ℕ) : ℝ) * ((Kc : ℝ) * (P + ε1)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hmb
        _ = (((M * b.t : ℕ) : ℝ) * Kc) * (P + ε1) := by ring
        _ ≤ ((M : ℝ) + Λ) * (P + ε1) := by
            rw [add_comm (M : ℝ)]; exact mul_le_mul_of_nonneg_right hMt' (by positivity)
    have hLq : (((2 * 2 ^ E.w : ℕ) : ℝ) + 1) ≤ 48 * Xp := by push_cast at hQ ⊢; linarith
    have hLq' : (((2 * 2 ^ E.w : ℕ) : ℝ) + 1) ^ (1 + ε1) ≤ 48 ^ 2 * (2 : ℝ) ^ (Λ * (pp * (1 + ε1))) := by
      calc (((2 * 2 ^ E.w : ℕ) : ℝ) + 1) ^ (1 + ε1) ≤ (48 * Xp) ^ (1 + ε1) :=
            Real.rpow_le_rpow (by positivity) hLq (by linarith)
        _ = (48 : ℝ) ^ (1 + ε1) * (2 : ℝ) ^ (Λ * (pp * (1 + ε1))) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), hXp, ← Real.rpow_mul (by norm_num)]
            ring_nf
        _ ≤ 48 ^ 2 * (2 : ℝ) ^ (Λ * (pp * (1 + ε1))) := by
            gcongr
            calc (48 : ℝ) ^ (1 + ε1) ≤ (48 : ℝ) ^ ((2 : ℕ) : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
              _ = 48 ^ 2 := by rw [Real.rpow_natCast]
    have hC0 : C ≤ max C 0 := le_max_left _ _
    have hT0 : (0 : ℝ) ≤ (2 : ℝ) ^ (((M * b.t : ℕ) : ℝ) * ((Kc : ℝ) * P + ε1)) *
        (((2 * 2 ^ E.w : ℕ) : ℝ) + 1) ^ (1 + ε1) := by positivity
    have hXX : (2 : ℝ) ^ (Λ * (P + ε1)) * (2 : ℝ) ^ (Λ * (pp * (1 + ε1))) =
        (2 : ℝ) ^ (Λ * e1) := by rw [← Real.rpow_add (by norm_num), he1]; ring_nf
    calc C * (2 : ℝ) ^ (((M * b.t : ℕ) : ℝ) * ((Kc : ℝ) * P + ε1)) *
          (((2 * 2 ^ E.w : ℕ) : ℝ) + 1) ^ (1 + ε1)
        ≤ max C 0 * ((2 : ℝ) ^ (((M * b.t : ℕ) : ℝ) * ((Kc : ℝ) * P + ε1)) *
          (((2 * 2 ^ E.w : ℕ) : ℝ) + 1) ^ (1 + ε1)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hC0 hT0
      _ ≤ max C 0 * (((2 : ℝ) ^ ((M : ℝ) * (P + ε1)) * (2 : ℝ) ^ (Λ * (P + ε1))) *
          (48 ^ 2 * (2 : ℝ) ^ (Λ * (pp * (1 + ε1))))) := by
            gcongr
      _ = max C 0 * (2 : ℝ) ^ ((M : ℝ) * (P + ε1)) * 48 ^ 2 *
          ((2 : ℝ) ^ (Λ * (P + ε1)) * (2 : ℝ) ^ (Λ * (pp * (1 + ε1)))) := by ring
      _ = _ := by rw [hXX]
  -- assemble
  push_cast
  have hAQ : ((d.AB ^ tt * d.AC ^ tt * d.ACU ^ tt * d.ABU ^ tt : ℕ) : ℝ) * ((2 ^ E.w : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((M : ℝ) * P) * (16 * (2 : ℝ) ^ (Λ * e1)) := by
    calc _ ≤ ((2 : ℝ) ^ ((M : ℝ) * P) * XP) * (16 * Xp) :=
          mul_le_mul hA hQ (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((M : ℝ) * P) * (16 * (XP * Xp)) := by ring
      _ ≤ _ := by gcongr
  have hBQ : ((d.BC ^ tt * d.AB ^ tt * d.ABU ^ tt : ℕ) : ℝ) * ((2 ^ E.w : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((M : ℝ) * P) * (16 * (2 : ℝ) ^ (Λ * e1)) := by
    calc _ ≤ ((2 : ℝ) ^ ((M : ℝ) * P) * XP) * (16 * Xp) :=
          mul_le_mul hB hQ (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((M : ℝ) * P) * (16 * (XP * Xp)) := by ring
      _ ≤ _ := by gcongr
  push_cast at hAQ hBQ
  have hK0 : (0 : ℝ) ≤ 26 * ((d.ACU ^ Kc * d.ABU ^ Kc * d.CU ^ Kc : ℕ) : ℝ) + 1500 := by positivity
  have hc1 : (26 * ((d.ACU ^ Kc * d.ABU ^ Kc * d.CU ^ Kc : ℕ) : ℝ) + 1500) ≤
      (26 * ((d.ACU ^ Kc * d.ABU ^ Kc * d.CU ^ Kc : ℕ) : ℝ) + 1500) * (2 : ℝ) ^ (Λ * e1) :=
    le_mul_of_one_le_right hK0 hXe1
  push_cast at hc1
  nlinarith [hTIP, hAQ, hBQ, hc1]

set_option maxHeartbeats 1000000 in
/-- **R8 bins rate.** -/
theorem sr2hb_binsRate_done : stub_pi% @sr2hb_binsRate.stmt := by
  intro hIP hPrice ε _hε
  obtain ⟨a, hcalls, hpr⟩ := sr2hr_calls
  have hPa : Sr2PriceOK a :=
    hPrice a .capPrimary (by rw [hcalls]; exact List.mem_singleton_self _) rfl
  have ha : a.Valid := hPa.1
  have hM10 : 10 ^ 98 ≤ sr2hrM := by unfold sr2hrM; norm_num
  have hM : 1 ≤ sr2hrM := by norm_num [sr2hrM]
  obtain ⟨M, hMdef⟩ : ∃ M, sr2hrM = M := ⟨_, rfl⟩
  rw [hMdef] at hM hM10
  clear hMdef
  -- hidden from `linarith` below as a set membership
  replace hM10 : M ∈ ({m | 10 ^ 98 ≤ m} : Set ℕ) := hM10
  have hmenu := sr2hr_menu_eq hcalls M
  set S := sr2hbRootMenu M with hSdef
  have hS : ∀ s ∈ S, ∀ f ∈ s.1, sr2FactorOK f := by
    intro s hs f hf
    obtain ⟨ks, -, rfl⟩ := List.mem_map.1 hs
    obtain ⟨k, rfl⟩ := (sr2hr_rootEnt_dims hmenu ks).2.2 f hf
    exact hPa
  have hε1 : (0 : ℝ) < ((sr2hrEps1 : ℚ) : ℝ) := by norm_num [sr2hrEps1]
  have hε1' : ((sr2hrEps1 : ℚ) : ℝ) ≤ 1 := by norm_num [sr2hrEps1]
  obtain ⟨P_IP, iIP, T, need, hsol, hpoly, hT⟩ := hIP _ hS _ hε1
  refine ⟨M, P_IP, iIP, T, need, hM10, hsol, hpoly, fun k => ?_⟩
  set KK := sr2hbMenuG M * sr2hbMenuK M with hKK
  set κ := k * KK with hκ
  choose! Cf hCf using fun s (hs : s ∈ S) => hT s hs κ
  set Cs : ℝ := (S.map fun s => max (Cf s) 0).sum with hCs
  have hCs_ge : ∀ s ∈ S, max (Cf s) 0 ≤ Cs := fun s hs =>
    List.single_le_sum (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact le_max_right _ _)
      _ (List.mem_map.2 ⟨s, hs, rfl⟩)
  have hCs0 : 0 ≤ Cs := List.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact le_max_right _ _
  set ε1 : ℝ := ((sr2hrEps1 : ℚ) : ℝ) with hε1d
  set d := ShareDims.ofAxes a M with hdd
  set K0 : ℝ := 26 * ((d.ACU * d.ABU * d.CU) ^ KK : ℕ) + 1500 +
    260 * 16 * (2 : ℝ) ^ ((M : ℝ) * (a.price : ℝ)) +
    Cs * (2 : ℝ) ^ ((M : ℝ) * ((a.price : ℝ) + ε1)) * 48 ^ 2 with hK0d
  set K : ℝ := 32 * K0 with hK
  have hK00 : 0 ≤ K0 := by rw [hK0d]; positivity
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨Nat.ceil (2 * (K + 600)), 2 * k, srCeilExp2Q, srCeil_nonneg,
    by rw [srCeilExp2_eq], ?_⟩
  intro E nPools p L hBS
  obtain ⟨hnB, hb⟩ := hBS
  set Lg := Nat.log2 E.x.n with hLg
  set e0 : ℝ := (a.price : ℝ) + ((srP2 : ℚ) : ℝ) + ε1 * (1 + ((srP2 : ℚ) : ℝ)) with he0
  set e1 : ℝ := e0 * (1 + 1 / 10 ^ 92) with he1
  set lk : ℝ := ((Lg + 1 : ℕ) : ℝ) ^ k with hlk
  have hlk1 : 1 ≤ lk := one_le_pow₀ (by norm_num)
  obtain ⟨hB0, hBb⟩ := sr2hr_Bstar_nonneg
  have hexp := sr2hr_bins_exp a hpr
  have hexpR : ((sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) + e1 ≤ ((srCeilExp2Q : ℚ) : ℝ) := by
    have h' : (((sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) +
        (a.price + srP2 + sr2hrEps1 * (1 + srP2)) * (1 + 1 / 10 ^ 92) : ℚ) : ℝ) ≤
        ((srCeilExp2Q : ℚ) : ℝ) := by exact_mod_cast hexp.1
    rw [he1, he0, hε1d]; push_cast at h' ⊢; linarith
  have he14 : e1 ≤ 4 := by
    have h' : (((a.price + srP2 + sr2hrEps1 * (1 + srP2)) * (1 + 1 / 10 ^ 92) : ℚ) : ℝ) ≤
        ((4 : ℚ) : ℝ) := by exact_mod_cast hexp.2.2
    rw [he1, he0, hε1d]; push_cast at h' ⊢; linarith
  have hP0 : (0 : ℝ) ≤ (a.price : ℝ) := by
    obtain ⟨hd, hdrm, -, hmw, -, hp⟩ := ha
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp
    have := lt_of_lt_of_le hdrm (min_le_right _ _)
    exact_mod_cast (by linarith : (0 : ℚ) ≤ a.price)
  have he00 : 0 ≤ e0 := by
    rw [he0]; have : (0 : ℝ) ≤ ((srP2 : ℚ) : ℝ) := by norm_num [srP2]
    positivity
  have he10 : 0 ≤ e1 := by rw [he1]; positivity
  have hbill : ((srPrimaryBill2 : ℚ) : ℝ) ≤ ((srCeilExp2Q : ℚ) : ℝ) := by
    exact_mod_cast srPrimaryBill2_lt_ceil.le
  set Xc := (2 : ℝ) ^ ((Lg : ℝ) * ((srCeilExp2Q : ℚ) : ℝ)) with hXc
  set Λ : ℝ := (1 + 1 / 10 ^ 92) * ((Lg : ℝ) + 1) with hΛ
  have hΛe : (2 : ℝ) ^ (Λ * e0) ≤ 32 * (2 : ℝ) ^ ((Lg : ℝ) * e1) := by
    have e : Λ * e0 = e1 + (Lg : ℝ) * e1 := by rw [hΛ, he1]; ring
    rw [e, Real.rpow_add (by norm_num)]
    gcongr
    calc (2 : ℝ) ^ e1 ≤ (2 : ℝ) ^ ((5 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = 32 := by rw [Real.rpow_natCast]; norm_num
  -- per bin
  have hbin : ∀ b, (((L.bins b).steps T : ℕ) : ℝ) + 240 ≤
      320 * (((L.bins b).nQueries + (L.bins b).nRow + (L.bins b).nMid + (L.bins b).totalL +
        (L.bins b).donors.length : ℕ) : ℝ) + (K + 240) * (2 : ℝ) ^ ((Lg : ℝ) * e1) := by
    intro b
    obtain ⟨⟨ks, hs, hlen, hks, hlo, hhi⟩, hw, hBd, hnMid, -⟩ := hb b
    set Kc := ks.sum with hKc
    have hsS : sr2hbRootEnt M ks ∈ S := sr2hb_rootMenu_mem M ks hlen hks
    have hKc1 : 1 ≤ Kc := by
      rcases Nat.eq_zero_or_pos Kc with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hlo; omega
      · exact h0
    have hKcK : Kc ≤ KK := (sr2hr_sum_le ks _ hks).trans (Nat.mul_le_mul_right _ hlen)
    obtain ⟨hd, hp, -⟩ := sr2hr_rootEnt_dims hmenu ks
    have hlo' : Lg + 1 ≤ M * (Kc * (L.bins b).t) := by rw [mul_comm Kc]; exact hlo
    have hhi' : ((M * (Kc * (L.bins b).t) : ℕ) : ℝ) ≤ Λ + M := by
      rw [mul_comm Kc]
      have h' : ((10 ^ 92 * (M * ((L.bins b).t * Kc)) : ℕ) : ℝ) ≤
          (((10 ^ 92 + 1) * (Lg + 1) + 10 ^ 92 * M : ℕ) : ℝ) := by exact_mod_cast hhi
      push_cast at h' ⊢
      rw [hΛ]; nlinarith
    have hLΛ : (Lg : ℝ) ≤ Λ := by rw [hΛ]; nlinarith [(Nat.cast_nonneg Lg : (0 : ℝ) ≤ Lg)]
    have h := sr2hr_bin_real a ha M hM T ε1 (Cf (sr2hbRootEnt M ks)) hε1 hε1' k κ Kc hKc1
      (Nat.mul_le_mul_left k hKcK) (sr2hbRootEnt M ks) rfl hd hp (hCf _ hsS) (L.bins b) hs Λ
      hlo' hhi' hLΛ hw hBd hnMid
    have hU : ((d.ACU ^ Kc * d.ABU ^ Kc * d.CU ^ Kc : ℕ) : ℝ) ≤ (((d.ACU * d.ABU * d.CU) ^ KK : ℕ) : ℝ) := by
      have hpos : 1 ≤ d.ACU * d.ABU * d.CU := by
        simp only [hdd, ShareDims.ofAxes]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
      have : d.ACU ^ Kc * d.ABU ^ Kc * d.CU ^ Kc ≤ (d.ACU * d.ABU * d.CU) ^ KK := by
        rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_right hpos hKcK
      exact_mod_cast this
    have hCC : max (Cf (sr2hbRootEnt M ks)) 0 ≤ Cs := hCs_ge _ hsS
    have hconst : (26 * ((d.ACU ^ Kc * d.ABU ^ Kc * d.CU ^ Kc : ℕ) : ℝ) + 1500 +
        260 * 16 * (2 : ℝ) ^ ((M : ℝ) * (a.price : ℝ)) +
        max (Cf (sr2hbRootEnt M ks)) 0 * (2 : ℝ) ^ ((M : ℝ) * ((a.price : ℝ) + ε1)) * 48 ^ 2) ≤
        K0 := by
      rw [hK0d]
      have : max (Cf (sr2hbRootEnt M ks)) 0 * (2 : ℝ) ^ ((M : ℝ) * ((a.price : ℝ) + ε1)) ≤
          Cs * (2 : ℝ) ^ ((M : ℝ) * ((a.price : ℝ) + ε1)) :=
        mul_le_mul_of_nonneg_right hCC (by positivity)
      nlinarith
    rw [← hdd, ← he0] at h
    have hX1 : 1 ≤ (2 : ℝ) ^ ((Lg : ℝ) * e1) := sr2hr_X_one_le Lg he10
    have hΛ0 : (0 : ℝ) ≤ (2 : ℝ) ^ (Λ * e0) := by positivity
    have hc0 : (0 : ℝ) ≤ 26 * ((d.ACU ^ Kc * d.ABU ^ Kc * d.CU ^ Kc : ℕ) : ℝ) + 1500 +
        260 * 16 * (2 : ℝ) ^ ((M : ℝ) * (a.price : ℝ)) +
        max (Cf (sr2hbRootEnt M ks)) 0 * (2 : ℝ) ^ ((M : ℝ) * ((a.price : ℝ) + ε1)) * 48 ^ 2 := by
      positivity
    have h2 := mul_le_mul hconst hΛe hΛ0 hK00
    rw [hK] at *
    nlinarith
  -- sizes
  have hsz : ∀ b, (((L.bins b).nQueries + (L.bins b).nRow + (L.bins b).nMid + (L.bins b).totalL +
      (L.bins b).donors.length : ℕ) : ℝ) ≤
      lk * (2 : ℝ) ^ ((Lg : ℝ) * ((srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92 : ℚ) : ℝ)) := by
    intro b
    obtain ⟨-, -, -, -, h⟩ := hb b
    have h' : (((L.bins b).nQueries + (L.bins b).nRow + (L.bins b).nMid + (L.bins b).totalL +
        (L.bins b).donors.length : ℕ) : ℝ) ≤
        lk * (srExpSizeExact E.x.n (srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92) : ℝ) := by
      rw [hlk]; exact_mod_cast h
    exact h'.trans (mul_le_mul_of_nonneg_left (sr2hr_size_le _ (by linarith)) (by positivity))
  have hnB' : (L.nBin : ℝ) ≤ lk * (2 : ℝ) ^ ((Lg : ℝ) * ((sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) := by
    have : (L.nBin : ℝ) ≤ lk * (srExpSizeExact E.x.n (sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) := by
      rw [hlk]; exact_mod_cast hnB
    exact this.trans (mul_le_mul_of_nonneg_left (sr2hr_size_le _ (by linarith)) (by positivity))
  -- the two products
  have hP1 : (2 : ℝ) ^ ((Lg : ℝ) * ((sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) *
      (2 : ℝ) ^ ((Lg : ℝ) * ((srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92 : ℚ) : ℝ)) ≤ Xc := by
    rw [sr2hr_X_mul, hXc]; apply sr2hr_X_mono
    have h2 : ((srPrimaryBill2 + 500021 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ) ≤ ((srCeilExp2Q : ℚ) : ℝ) := by
      exact_mod_cast hexp.2.1
    push_cast at h2 ⊢; linarith
  have hP2 : (2 : ℝ) ^ ((Lg : ℝ) * ((sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) *
      (2 : ℝ) ^ ((Lg : ℝ) * e1) ≤ Xc := by
    rw [sr2hr_X_mul, hXc]; exact sr2hr_X_mono _ hexpR
  have hXc1 : 1 ≤ Xc := sr2hr_X_one_le Lg (by exact_mod_cast srCeil_nonneg)
  have hSum : (∑ b, ((((L.bins b).steps T : ℕ) : ℝ) + 240)) ≤
      320 * (L.nBin * (lk * (2 : ℝ) ^ ((Lg : ℝ) * ((srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92 : ℚ) : ℝ)))) +
        (K + 240) * (L.nBin * (2 : ℝ) ^ ((Lg : ℝ) * e1)) := by
    calc (∑ b, ((((L.bins b).steps T : ℕ) : ℝ) + 240))
        ≤ ∑ b : Fin L.nBin, (320 * (lk * (2 : ℝ) ^ ((Lg : ℝ) *
            ((srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92 : ℚ) : ℝ))) + (K + 240) *
            (2 : ℝ) ^ ((Lg : ℝ) * e1)) :=
          Finset.sum_le_sum fun b _ => (hbin b).trans (by gcongr; exact hsz b)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hlk2 : lk * lk = ((Lg + 1 : ℕ) : ℝ) ^ (2 * k) := by rw [hlk, ← pow_add, two_mul]
  have hTot : (∑ b, ((((L.bins b).steps T : ℕ) : ℝ) + 240)) + 40 ≤
      (K + 600) * (((Lg + 1 : ℕ) : ℝ) ^ (2 * k) * Xc) := by
    rw [← hlk2]
    have hA : (L.nBin : ℝ) * (lk * (2 : ℝ) ^ ((Lg : ℝ) * ((srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92 : ℚ) : ℝ)))
        ≤ lk * lk * Xc := by
      calc _ ≤ (lk * (2 : ℝ) ^ ((Lg : ℝ) * ((sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ))) *
            (lk * (2 : ℝ) ^ ((Lg : ℝ) * ((srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92 : ℚ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hnB' (by positivity)
        _ = lk * lk * ((2 : ℝ) ^ ((Lg : ℝ) * ((sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) *
            (2 : ℝ) ^ ((Lg : ℝ) * ((srPrimaryBill2 - sr2LSPrimaryRec.b + 1 / 10 ^ 92 : ℚ) : ℝ))) := by ring
        _ ≤ lk * lk * Xc := by gcongr
    have hB : (L.nBin : ℝ) * (2 : ℝ) ^ ((Lg : ℝ) * e1) ≤ lk * lk * Xc := by
      calc _ ≤ (lk * (2 : ℝ) ^ ((Lg : ℝ) * ((sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ))) *
            (2 : ℝ) ^ ((Lg : ℝ) * e1) := mul_le_mul_of_nonneg_right hnB' (by positivity)
        _ = lk * ((2 : ℝ) ^ ((Lg : ℝ) * ((sr2LSPrimaryRec.b + 21 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ) : ℝ)) *
            (2 : ℝ) ^ ((Lg : ℝ) * e1)) := by ring
        _ ≤ lk * Xc := by gcongr
        _ ≤ lk * lk * Xc := by
            have : 0 ≤ lk * Xc := by positivity
            nlinarith
    have h40 : (40 : ℝ) ≤ 40 * (lk * lk * Xc) := by
      have : 1 ≤ lk * lk * Xc := by
        have := mul_le_mul hlk1 hlk1 zero_le_one (by positivity)
        nlinarith
      linarith
    nlinarith
  -- the budget
  have hBud := sr2hr_budget_ge (Nat.ceil (2 * (K + 600))) (2 * k) E.x.n
    (e := srCeilExp2Q) (by exact_mod_cast srCeil_nonneg)
  have hCB : 2 * (K + 600) ≤ (Nat.ceil (2 * (K + 600)) : ℝ) := Nat.le_ceil _
  rw [← hLg, ← hXc] at hBud
  have hfin : ((∑ b, ((L.bins b).steps T + 240) + 40 : ℕ) : ℝ) ≤
      (sr2plBudget (Nat.ceil (2 * (K + 600))) (2 * k) srCeilExp2Q E.x.n : ℝ) := by
    push_cast
    have h0 : (0 : ℝ) ≤ ((Lg + 1 : ℕ) : ℝ) ^ (2 * k) * Xc := by positivity
    have := mul_le_mul_of_nonneg_right hCB h0
    push_cast at hTot this hBud ⊢
    nlinarith
  exact_mod_cast hfin

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub rates at 2.8532298: the debits rate (`ModSr2HubRateDebits`)

`sr2hb_debitsRate_done : type_of% @sr2hb_debitsRate`. A child piece costs
`C (log N + 1)^K · proxy · N^{ε/4}` (`srChildCost2`, `N = 2^{⌊c log₂ n⌋} ≤ 2^{log₂ n}`); the
padded proxies of each moment class sum to `≤ (log₂n+1)^k Σ_f (n^{charge(lo f)} + n^{charge(stop f)})`
(`DebCert`), each charge `≤ srPrimaryBill2` (R7, `Sr2RootChargeOK`), the padding factor is `≥ 1`
(`2 − 2c + cν − s − v = 2.9·10⁻⁸ > 0`); local and tail steps are `≤ (log₂n+1)^k n^{bill}`.
Total `≤ C' (log₂n+1)^{k+K} 2^{log₂n (bill + ε/4)}` and `bill + ε/4 < eD ≤ ceil + ε/2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2hr_npow_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    (n : ℝ) ^ r ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ ((Nat.log2 n : ℝ) * r) := by
  have h2 : (n : ℝ) ≤ (2 : ℝ) ^ ((Nat.log2 n : ℝ) + 1) := by
    have : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have : (n : ℝ) ≤ ((2 ^ (Nat.log2 n + 1) : ℕ) : ℝ) := by exact_mod_cast this.le
    rw [Nat.cast_pow, Nat.cast_ofNat] at this
    rw [show ((Nat.log2 n : ℝ) + 1) = ((Nat.log2 n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]; exact this
  calc (n : ℝ) ^ r ≤ ((2 : ℝ) ^ ((Nat.log2 n : ℝ) + 1)) ^ r :=
        Real.rpow_le_rpow (by positivity) h2 hr
    _ = (2 : ℝ) ^ r * (2 : ℝ) ^ ((Nat.log2 n : ℝ) * r) := by
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf

theorem sr2hr_childCost_eq (C : ℝ) (K : ℕ) (ε' : ℝ) {N : ℕ} (hN : 0 < N) (f : Fin 6) (x : ℚ)
    (I : ℕ) :
    srChildCost2 C K ε' N f x I = C * (Real.log (N : ℝ) + 1) ^ K *
      ((1 + (I : ℝ) / (N : ℝ) ^ (((srH2 - x - srFamOrder2 f x : ℚ) : ℝ))) *
        (N : ℝ) ^ (((srH2 - x - srFamSaving2 f x : ℚ) : ℝ))) * (N : ℝ) ^ ε' := by
  unfold srChildCost2
  rw [Real.rpow_add (by exact_mod_cast hN)]; ring

/-- The root base `N = 2^j`, `j ≤ log₂ n`: `log N + 1 ≤ log₂ n + 1` and `N^r ≤ 2^{log₂ n · r}`. -/
theorem sr2hr_rootN (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Real.log ((2 ^ ((Nat.log2 n * 199401) / 200000) : ℕ) : ℝ) + 1 ≤ (Nat.log2 n : ℝ) + 1 ∧
      (((2 ^ ((Nat.log2 n * 199401) / 200000) : ℕ) : ℝ)) ^ r ≤ (2 : ℝ) ^ ((Nat.log2 n : ℝ) * r) := by
  have hj : (Nat.log2 n * 199401) / 200000 ≤ Nat.log2 n := Nat.div_le_of_le_mul (by omega)
  have hj' : (((Nat.log2 n * 199401) / 200000 : ℕ) : ℝ) ≤ (Nat.log2 n : ℝ) := by exact_mod_cast hj
  constructor
  · rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have := Real.log_two_lt_d9
    have h0 : (0 : ℝ) ≤ (((Nat.log2 n * 199401) / 200000 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hj' hr)


theorem sr2hr_charged_le (f : Fin 6) : srFamChargedL2 f ≤ srFamStop2 f := by
  fin_cases f <;> norm_num [srFamChargedL2, srFamStop2]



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
# Hub split: the R3 bin wrapper library (`ModSr2HubBinLib`)

`code o iIP` (`sr2hbBCode`) is the bin callee `sr2hbBWrapBody` at `o` followed by the six helper
procedures of `srCyclicMenuCallBody` (`srPackCyclicMenuBody`, `srDivModTabBody`, `srCopyArrBody`,
`srPackCyclicXBody`, `srPackCyclicYBody`, `srExtractCyclicZBody`); `entry = 0`.

`sr2hb_binLib_done` / `sr2hbB_binLib_core`: the bin call contract `Sr2BinCallOK` for one bin of a placed layout, given
the pool precondition `Sr2PlanCallPre` (it bounds `nPools ≤ 2^B`, so the tally slots stay inside
the tally `RAW` block). The menu call is `srCyclicMenuCall_ends_pres_masked` on the bin's
restricted instance; the wrapper's tail is `sr2hbB_wrap_ends`. Table cells read by the wrapper are
outside the tally block because `Placed.binMem` pins them for every frozen memory
(`sr2hbB_forced`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The bin wrapper library placed at `o`, calling the incidence-product solver at `iIP`. -/
def sr2hbBCode (o iIP : ℕ) : List Stmt :=
  [sr2hbBWrapBody (o + 1) iIP (o + 6), srPackCyclicMenuBody (o + 2) (o + 3) (o + 4) (o + 5),
    srDivModTabBody, srCopyArrBody, srPackCyclicXBody, srPackCyclicYBody, srExtractCyclicZBody]

/-- The arena with its `totalL` index replaced along an equality (all address fields unchanged). -/
def sr2hbBArCast {nB numI nJ w nP nBin nRow nMid nR nQ nD L1 L2 t sp : ℕ} {d : ShareDims}
    (ar : SrCyclicPackArena nB numI nJ w nP nBin nRow nMid nR nQ nD L1 d t sp) (h : L1 = L2) :
    SrCyclicPackArena nB numI nJ w nP nBin nRow nMid nR nQ nD L2 d t sp :=
  { ar with hin_LV := h ▸ ar.hin_LV }


/-- The 49 menu frame words, in the form of `srCyclicMenuCall_ends_pres_masked`. -/
def sr2hbBMenuWords {E : Sr2PlanEnv} {nPools : ℕ} {S : Sr2HubSub E nPools}
    (b : Sr2HubBin E nPools S) : List ℤ :=
  let d := incMixDims b.s.1 b.s.2
  let Q : ℕ := 2 ^ E.w
  [(b.nRow : ℤ), b.nMid, E.x.n, S.nSub, E.x.n, Q, b.donors.length,
    d.BC ^ b.t, d.AB ^ b.t, d.AC ^ b.t, d.ACU ^ b.t, d.ABU ^ b.t, d.CU ^ b.t,
    d.ACU * d.ABU * d.CU,
    b.ar.POOL, b.ar.POINT_BIN, b.ar.POINT_ROW, b.ar.POINT_PHASE,
    b.ar.L_VAL, b.ar.L_OFF, b.ar.LEFT_MID, b.ar.DONORS, b.ar.DECODE, b.ar.T_TAB, b.ar.PHI_IN,
    b.ar.ROW_QUOT, b.ar.ROW_REM, b.ar.MID_QUOT, b.ar.MID_REM, b.ar.PHI_OUT, b.ar.X_OUT, b.ar.Y_OUT,
    d.BC, d.AB, d.AC, d.ACU, d.ABU, d.CU, b.t, b.Bd, b.ar.Z_OUT, b.ar.ipFr, b.ar.RAW_OUT,
    b.nQueries, b.ar.Q_READ, b.ar.Q_POOL, b.ar.READ_BLK, b.ar.READ_I, b.ar.READ_D]

lemma sr2hbB_slice_eq {E : Sr2PlanEnv} {nPools : ℕ} {S : Sr2HubSub E nPools}
    (b : Sr2HubBin E nPools S) : srRootBinDescSlice b.desc = sr2hbBMenuWords b := by
  have h1 : srRootBinDescSlice b.desc = b.frameWords := by
    apply List.ext_getElem
    · simp [srRootBinDescSlice, Sr2HubBin.frameWords]
    · intro i h1 h2
      have hi : i < 49 := by simpa [srRootBinDescSlice] using h1
      simp only [srRootBinDescSlice, List.getElem_map, List.getElem_range, Sr2HubBin.desc,
        srRootBinDescStride, show i < 56 by omega, dite_true]
      rw [List.getD_eq_getElem]
  rw [h1]
  simp [Sr2HubBin.frameWords, sr2hbBMenuWords]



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
# Shared-rows 2.8532298, S1c: decoding the recovered pairs (`ModSr2CapRecDecode`)

After the recovery loop on the reads of the capped instance (`allSols r =
srInstSolSet inst (sr2crRowOf csr) eI eD r`), `srKnownToSubSolsBody` writes the 5-word solutions
to `SOLS_OUT`. `sr2crDecode_meets` states the result in the form of `sr2fsPost`.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-- The all-true mask changes nothing. -/
theorem sr2cr_masked_all {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) :
    srListSolsMasked inst sr2stAll = srListSols inst := by
  ext s; simp [srListSolsMasked, sr2stAll]

/-- The solution set of a read of the capped instance. -/
noncomputable def sr2crSols {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) : Fin (csr.eOff numR) → Finset ℕ :=
  srInstSolSet inst (sr2crRowOf csr) (fun r => csr.eI r.val) (fun r => csr.eD r.val)

/-- **Counting**: a duplicate-free list of all pairs `(read, name)` with the name in the read's
solution set has one entry per solution. -/
theorem sr2cr_known_card {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (known : List (Fin (csr.eOff numR) × ℕ))
    (hnd : known.Nodup) (hcov : ∀ r u, (r, u) ∈ known ↔ u ∈ sr2crSols csr r) :
    known.length = (srListSolsMasked inst sr2stAll).card := by
  rw [sr2cr_masked_all, ← List.toFinset_card_of_nodup hnd]
  symm
  have hkey : ∀ s ∈ srListSols inst, ∃ r : Fin (csr.eOff numR),
      sr2crRowOf csr r = s.v ∧ csr.eI r.val = s.i ∧ csr.eD r.val = s.d := fun s hs =>
    sr2cr_read_surj csr s.v s.i s.d ((mem_srListSols inst s).mp hs).1
  refine Finset.card_bij (fun s hs => ((hkey s hs).choose, s.j.val)) ?_ ?_ ?_
  · intro s hs
    obtain ⟨h1, h2, h3⟩ := (hkey s hs).choose_spec
    obtain ⟨_, hl, hsum⟩ := (mem_srListSols inst s).mp hs
    rw [List.mem_toFinset, hcov]
    simp only [sr2crSols, srInstSolSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨s.j, ?_, rfl⟩
    rw [h1, h2, h3, ← hsum, add_sub_cancel_left]; exact hl
  · intro s1 hs1 s2 hs2 heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hr, hj⟩ := heq
    obtain ⟨a1, a2, a3⟩ := (hkey s1 hs1).choose_spec
    obtain ⟨b1, b2, b3⟩ := (hkey s2 hs2).choose_spec
    obtain ⟨_, _, c1⟩ := (mem_srListSols inst s1).mp hs1
    obtain ⟨_, _, c2⟩ := (mem_srListSols inst s2).mp hs2
    rw [hr] at a1 a2 a3
    have ev : s1.v = s2.v := a1.symm.trans b1
    have ei : s1.i = s2.i := a2.symm.trans b2
    have ed : s1.d = s2.d := a3.symm.trans b3
    have ej : s1.j = s2.j := Fin.ext hj
    have el : s1.l = s2.l := by
      have h12 : s1.d + s1.l = s2.d + s2.l := by rw [c1, c2, ei, ej]
      rw [ed] at h12; exact add_left_cancel h12
    cases s1; cases s2; simp_all
  · intro q hq
    rw [List.mem_toFinset, hcov] at hq
    obtain ⟨r, u⟩ := q
    simp only [sr2crSols, srInstSolSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hq
    obtain ⟨j, hjL, rfl⟩ := hq
    let s : SrSol numR numI numJ w :=
      ⟨sr2crRowOf csr r, csr.eI r.val, csr.eD r.val, j, inst.T (csr.eI r.val) j - csr.eD r.val⟩
    have hs : s ∈ srListSols inst := by
      rw [mem_srListSols]
      exact ⟨sr2cr_read_mem csr r, hjL, add_sub_cancel _ _⟩
    refine ⟨s, hs, ?_⟩
    obtain ⟨a1, a2, a3⟩ := (hkey s hs).choose_spec
    have := sr2cr_read_inj csr (a₁ := (hkey s hs).choose) (a₂ := r)
      (by simp only [Prod.mk.injEq]; exact ⟨a1, a2, a3⟩)
    simp only [Prod.mk.injEq]
    exact ⟨this, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Decoder.** `μ` is the memory after the loop; `csr` describes the input memory `μ0`, and the
read arrays and the table still hold their values in `μ`. -/
theorem sr2crDecode_meets {lim : Limits} {P : Program} {p d : ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 μ : ℕ → ℤ}
    (csr : SrListCsr inst μ0) {KNOWN RB SOLS_OUT : ℕ}
    (hp : P[p]? = some srKnownToSubSolsBody)
    (known : List (Fin (csr.eOff numR) × ℕ)) (hnd : known.Nodup)
    (hcov : ∀ r u, (r, u) ∈ known ↔ u ∈ sr2crSols csr r)
    (hKNOWN : ∀ k (hk : k < known.length),
      μ (KNOWN + 2 * k) = ((known[k]'hk).1.val : ℤ) ∧ μ (KNOWN + 2 * k + 1) = ((known[k]'hk).2 : ℤ))
    (hRB : ∀ r : Fin (csr.eOff numR), μ (RB + r.val) = ((sr2crRowOf csr r).val : ℤ))
    (hE : ∀ q < csr.eOff numR, μ (csr.E_I + q) = μ0 (csr.E_I + q) ∧ μ (csr.E_D + q) = μ0 (csr.E_D + q))
    (hT : ∀ (i : Fin numI) (j : Fin numJ),
      μ (csr.T_TAB + i.val * numJ + j.val) = μ0 (csr.T_TAB + i.val * numJ + j.val))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw5 : (5 : ℤ) ≤ lim.word)
    (hQ2_w : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hK_sp : KNOWN + 2 * known.length ≤ lim.space) (hRB_sp : RB + csr.eOff numR ≤ lim.space)
    (hEI_sp : csr.E_I + csr.eOff numR ≤ lim.space) (hED_sp : csr.E_D + csr.eOff numR ≤ lim.space)
    (hT_sp : csr.T_TAB + numI * numJ ≤ lim.space) (hS_sp : SOLS_OUT + 5 * known.length ≤ lim.space)
    (hdisj : ∀ a, SOLS_OUT ≤ a → a < SOLS_OUT + 5 * known.length →
      (a < KNOWN ∨ KNOWN + 2 * known.length ≤ a) ∧
      (a < RB ∨ RB + csr.eOff numR ≤ a) ∧ (a < csr.E_I ∨ csr.E_I + csr.eOff numR ≤ a) ∧
      (a < csr.E_D ∨ csr.E_D + csr.eOff numR ≤ a) ∧
      (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a)) :
    Meets lim P p d [(known.length : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), (KNOWN : ℤ), (RB : ℤ),
        (csr.E_I : ℤ), (csr.E_D : ℤ), (csr.T_TAB : ℤ), (SOLS_OUT : ℤ)] μ
      (srKnownToSubSolsSteps known.length)
      (fun res μ' => ∃ outList : List (SrSol numR numI numJ w),
        outList.Nodup ∧ outList.toFinset = srListSolsMasked inst sr2stAll ∧
        res = (outList.length : ℤ) ∧ outList.length = known.length ∧
        outList.length = (srListSolsMasked inst sr2stAll).card ∧
        Seg μ' SOLS_OUT (outList.flatMap srSolWords) ∧
        ∀ a, (a < SOLS_OUT ∨ SOLS_OUT + 5 * known.length ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  have h := srKnownToSubSols_ends (lim := lim) (Prog := P) (dp := d) (inst := inst) (μ := μ)
    (KNOWN := KNOWN) (READ_BLK := RB) (READ_I := csr.E_I) (READ_D := csr.E_D)
    (T_TAB := csr.T_TAB) (SUB_SOLS := SOLS_OUT)
    (sr2crRowOf csr) (fun r => csr.eI r.val) (fun r => csr.eD r.val) (sr2cr_read_inj csr)
    (fun r _ => sr2cr_read_mem csr r) (fun v i d hd => sr2cr_read_surj csr v i d hd)
    known hnd hcov hKNOWN hRB
    (fun r => by rw [(hE r.val r.isLt).1]; exact ((csr.he_mem r.val r.isLt).1))
    (fun r => by rw [(hE r.val r.isLt).2]; exact ((csr.he_mem r.val r.isLt).2))
    (fun i j => by rw [hT]; exact csr.hT i j)
    hsw hw5 hQ2_w hK_sp hRB_sp hEI_sp hED_sp hT_sp hS_sp hdisj
  refine h.mono le_rfl ?_
  rintro σ ⟨subList, hndS, hcovS, hlenS, h0S, hsegS, hpresS⟩
  have hfin : subList.toFinset = srListSolsMasked inst sr2stAll := by
    rw [sr2cr_masked_all]; ext s; simp [hcovS]
  refine ⟨subList, hndS, hfin, h0S, hlenS, ?_, hsegS, hpresS⟩
  rw [← hfin, List.toFinset_card_of_nodup hndS]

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
# Shared-rows 2.8532298, S1c: recovery then output (`ModSr2CapRecCore`)

`sr2crCoreBody` calls the recovery loop (procedure `pLoop`, 16 arguments) and then the decoder
`srKnownToSubSolsBody` (procedure `pDec`). `sr2crCore_meets` proves `sr2fsPost` from a
specification of the loop call (`hloop`, discharged with `sr2crRecoveryLoop_ends` and
`Meets.of_body`) whose output is the list of pairs `(read, name)` with names in
`sr2crSols csr`.

Args: `0..15` the loop args `[nRounds, n, L, B, R, C, M, KNOWN, CANDS, POOL_OUT, CHOSEN,
COLL_ARR, BUCKETS, TALLY_CTX, AUX, COLL_OUT]` (`n = numJ`), `16: 2^w`, `17: READ_BLK`,
`18: E_I`, `19: E_D`, `20: T_TAB`, `21: SOLS_OUT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-- Recovery then output. -/
def sr2crCoreBody (pLoop pDec : ℕ) : Stmt :=
  .call pLoop [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14,
    v 15] 22 ;;
  .call pDec [v 22, v 1, v 16, v 7, v 17, v 18, v 19, v 20, v 21] 0

set_option maxHeartbeats 1600000 in
theorem sr2crCore_meets {lim : Limits} {P : Program} {p pLoop pDec d : ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {SOLS_OUT SCRATCH RB : ℕ} (la : List ℤ) (hla : la.length = 16)
    {KNOWN : ℕ} (hla1 : la[1]? = some (numJ : ℤ)) (hla7 : la[7]? = some (KNOWN : ℤ))
    (Tloop Kmax : ℕ)
    (hp : P[p]? = some (sr2crCoreBody pLoop pDec)) (hpd : P[pDec]? = some srKnownToSubSolsBody)
    (hd : d + 1 < lim.depth)
    (hloop : Meets lim P pLoop (d + 1) la μ Tloop (fun res μ' =>
      ∃ known : List (Fin (csr.eOff numR) × ℕ), known.Nodup ∧
        (∀ r u, (r, u) ∈ known ↔ u ∈ sr2crSols csr r) ∧ res = (known.length : ℤ) ∧
        known.length ≤ Kmax ∧
        (∀ k (hk : k < known.length), μ' (KNOWN + 2 * k) = ((known[k]'hk).1.val : ℤ) ∧
          μ' (KNOWN + 2 * k + 1) = ((known[k]'hk).2 : ℤ)) ∧
        ∀ a, (a < SCRATCH ∨ (RB ≤ a ∧ a < RB + csr.eOff numR)) → μ' a = μ a))
    (hRB : ∀ r : Fin (csr.eOff numR), μ (RB + r.val) = ((sr2crRowOf csr r).val : ℤ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw5 : (5 : ℤ) ≤ lim.word)
    (hQ2_w : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hSK : SCRATCH ≤ KNOWN) (hSR : SCRATCH ≤ RB)
    (hK_sp : KNOWN + 2 * Kmax ≤ lim.space) (hRB_sp : RB + csr.eOff numR ≤ lim.space)
    (hdKR : KNOWN + 2 * Kmax ≤ RB ∨ RB + csr.eOff numR ≤ KNOWN)
    (hroom : ∀ a, sr2stIn csr a → a < SCRATCH)
    (hEI_sp : csr.E_I + csr.eOff numR ≤ lim.space) (hED_sp : csr.E_D + csr.eOff numR ≤ lim.space)
    (hT_sp : csr.T_TAB + numI * numJ ≤ lim.space)
    (hS_sp : SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ SCRATCH)
    (hout : ∀ a, sr2stIn csr a →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ a)
    (hnumI : 0 < numI ∨ csr.eOff numR = 0) :
    Meets lim P p d (la ++ [((2 ^ w : ℕ) : ℤ), (RB : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ),
        (csr.T_TAB : ℤ), (SOLS_OUT : ℤ)]) μ (Tloop + srKnownToSubSolsSteps Kmax + 60)
      (sr2fsPost inst sr2stAll SOLS_OUT SCRATCH μ) := by
  refine Meets.of_body hp ?_
  unfold sr2crCoreBody
  set L0 := la ++ [((2 ^ w : ℕ) : ℤ), (RB : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (csr.T_TAB : ℤ),
    (SOLS_OUT : ℤ)] with hL0
  have hget : ∀ i (hi : i < 16), L0.getD i 0 = la[i]'(by omega) := by
    intro i hi
    rw [hL0, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left]
  have hargs : (List.map (fun e : Expr => e.val ⟨frame L0, μ⟩) [v 0, v 1, v 2, v 3, v 4, v 5, v 6,
      v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 15]) = la := by
    apply List.ext_getElem (by simp [hla])
    intro i h1 h2
    simp only [List.length_map, List.length_cons, List.length_nil] at h1
    rw [List.getElem_map]
    rw [← hget i (by omega)]
    interval_cases i <;> rfl
  refine Ends.callToThen hloop ?_ ⟨by simp [Expr.Safe], hargs⟩ (by omega) (by simp [Expr.cost]; omega)
  rintro r μ' ⟨known, hnd, hcov, rfl, hKm, hKN, hpres⟩
  -- facts after the loop
  have hE : ∀ q < csr.eOff numR, μ' (csr.E_I + q) = μ (csr.E_I + q) ∧
      μ' (csr.E_D + q) = μ (csr.E_D + q) := fun q hq =>
    ⟨hpres _ (Or.inl (hroom _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))),
      hpres _ (Or.inl (hroom _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))⟩
  have hT : ∀ (i : Fin numI) (j : Fin numJ), μ' (csr.T_TAB + i.val * numJ + j.val) =
      μ (csr.T_TAB + i.val * numJ + j.val) := by
    intro i j
    have : i.val * numJ + j.val < numI * numJ := by
      have := Nat.mul_le_mul_right numJ (show i.val + 1 ≤ numI by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; have := j.isLt; omega
    exact hpres _ (Or.inl (hroom _ (Or.inl ⟨by omega, by omega⟩)))
  have hRB' : ∀ r : Fin (csr.eOff numR), μ' (RB + r.val) = ((sr2crRowOf csr r).val : ℤ) :=
    fun r => by rw [hpres _ (Or.inr ⟨by omega, by have := r.isLt; omega⟩)]; exact hRB r
  -- the number of pairs is the number of solutions
  have hcard : known.length = (srListSolsMasked inst sr2stAll).card :=
    sr2cr_known_card csr known hnd hcov
  have hSsp : SCRATCH ≤ lim.space := by omega
  have hdec := sr2crDecode_meets (lim := lim) (P := P) (p := pDec) (d := d + 1) (μ0 := μ)
    (μ := μ') csr (KNOWN := KNOWN) (RB := RB) (SOLS_OUT := SOLS_OUT) hpd known hnd hcov hKN hRB'
    hE hT hsw hw5 hQ2_w (by omega) hRB_sp hEI_sp hED_sp hT_sp (by omega) (by
      intro a h1 h2
      have hns : ¬ sr2stIn csr a := fun hin => by have := hout a hin; omega
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · by_contra hc; exact hns (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · by_contra hc; exact hns (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      · by_contra hc; exact hns (Or.inl ⟨by omega, by omega⟩))
  have hf : ∀ i (hi : i < 16), frame L0 i = la[i]'(by omega) := fun i hi => hget i hi
  have hf1 : frame L0 1 = (numJ : ℤ) := by
    rw [hf 1 (by omega)]; rw [List.getElem?_eq_some_iff] at hla1; exact hla1.2
  have hf7 : frame L0 7 = (KNOWN : ℤ) := by
    rw [hf 7 (by omega)]; rw [List.getElem?_eq_some_iff] at hla7; exact hla7.2
  have hfx : ∀ i (hi : i < 6), frame L0 (16 + i) = [((2 ^ w : ℕ) : ℤ), (RB : ℤ), (csr.E_I : ℤ),
      (csr.E_D : ℤ), (csr.T_TAB : ℤ), (SOLS_OUT : ℤ)][i] := by
    intro i hi
    show L0.getD (16 + i) 0 = _
    rw [hL0, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
    simp only [hla, Nat.add_sub_cancel_left]
  have h16 := hfx 0 (by omega); have h17 := hfx 1 (by omega); have h18 := hfx 2 (by omega)
  have h19 := hfx 3 (by omega); have h20 := hfx 4 (by omega); have h21 := hfx 5 (by omega)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h16 h17 h18 h19 h20 h21
  refine Ends.callTo hdec ?_ ⟨by simp [Expr.Safe], ?_⟩ (by omega)
    (by simp [Expr.cost, srKnownToSubSolsSteps]; omega)
  · rintro res μ'' ⟨outList, hndO, hfinO, hres, hlenO, hcardO, hseg, hpresO⟩
    refine ⟨outList, hndO, hfinO, ?_, hseg, ?_⟩
    · show frame (setLocal _ 0 _) 0 = _
      rw [frame_setLocal]; simp [hres]
    · intro a ha1 ha2
      show μ'' a = μ a
      rw [hpresO a (by omega)]
      exact hpres a (Or.inl ha1)
  · simp only [List.map_cons, List.map_nil, Expr.val, frame_setLocal]
    simp only [h16, h17, h18, h19, h20, h21, hf1, hf7, reduceIte, List.cons.injEq, and_true]
    norm_num

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298, S1c: `sr2st_cap_of_tally` (`ModSr2CapRecTop`)
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

/-- Size of a read's solution set. -/
theorem sr2cr_sols_card {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (r : Fin (csr.eOff numR)) :
    (sr2crSols csr r).card = sr2stDeg inst (sr2crRowOf csr r) (csr.eI r.val) (csr.eD r.val) := by
  unfold sr2crSols srInstSolSet sr2stDeg
  exact Finset.card_image_of_injective _ Fin.val_injective

/-- The loop's `hcap` from the capped degree bound. -/
theorem sr2cr_sols_cap {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {Kc : ℕ} (hdeg : ∀ v i e, e ∈ inst.E v i → sr2stDeg inst v i e ≤ Kc)
    (r : Fin (csr.eOff numR)) : (sr2crSols csr r).card ≤ Kc := by
  rw [sr2cr_sols_card]; exact hdeg _ _ _ (sr2cr_read_mem csr r)

/-- Names of the solution sets are `< numJ`. -/
theorem sr2cr_sols_lt {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (r : Fin (csr.eOff numR)) (u : ℕ) (hu : u ∈ sr2crSols csr r) :
    u < numJ := by
  simp only [sr2crSols, srInstSolSet, Finset.mem_image] at hu
  obtain ⟨j, _, rfl⟩ := hu; exact j.isLt

/-- With no reads there are no solutions. -/
theorem sr2cr_noReads {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (h0 : csr.eOff numR = 0) : srListSolsMasked inst sr2stAll = ∅ := by
  rw [sr2cr_masked_all, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨r, _, _, _⟩ := sr2cr_read_surj csr s.v s.i s.d ((mem_srListSols inst s).mp hs).1
  have := r.isLt; omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298, S1c top: the recovery loop as a procedure spec (`ModSr2CapRecMainLoop`)

`sr2crLoop_meets` packages `sr2crRecoveryLoop_ends` (allSols `sr2crSols csr`, `R = eOff numR`,
`n = numJ`, `K = Kc`) as the `hloop` premise of `sr2crCore_meets`: the preservation of the loop is
turned into `a < SCRATCH ∨ a ∈ READ_BLK → μ' a = μ a` by a region hypothesis `hreg`, the rounds
and word bounds come from `R·Kc`.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

theorem sr2crm_totalMissing_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {Kc : ℕ}
    (hcap : ∀ r : Fin (csr.eOff numR), (sr2crSols csr r).card ≤ Kc) :
    totalMissing (sr2crSols csr) ≤ csr.eOff numR * Kc := by
  unfold totalMissing
  calc ∑ r : Fin (csr.eOff numR), (sr2crSols csr r).card
      ≤ ∑ _r : Fin (csr.eOff numR), Kc := Finset.sum_le_sum fun r _ => hcap r
    _ = csr.eOff numR * Kc := by simp

theorem sr2crm_sum_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {Kc : ℕ}
    (hcap : ∀ r : Fin (csr.eOff numR), (sr2crSols csr r).card ≤ Kc)
    (r : Fin (csr.eOff numR)) : ∑ u ∈ sr2crSols csr r, u ≤ Kc * numJ := by
  calc ∑ u ∈ sr2crSols csr r, u ≤ ∑ _u ∈ sr2crSols csr r, numJ :=
        Finset.sum_le_sum fun u hu => le_of_lt (sr2cr_sols_lt csr r u hu)
    _ = (sr2crSols csr r).card * numJ := by simp
    _ ≤ Kc * numJ := Nat.mul_le_mul_right _ (hcap r)

/-- **The recovery loop procedure meets `hloop`.** -/
theorem sr2crLoop_meets {lim : Limits} {P : Program}
    {pLoop pHash pBitSuf pTryPool iTally iSubKnown iColl pSelect pBitSelect pPeel : ℕ}
    {tallyBody : Stmt}
    {d nRounds L B C M T_tally depthSlack : ℕ}
    {KNOWN CANDS POOL_OUT CHOSEN COLL_ARR BUCKETS TALLY_CTX AUX COLL_OUT : ℕ}
    {tallyStatic tallyOut : ℕ → Prop}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {Kc SCRATCH RB : ℕ}
    (hpLoop : P[pLoop]? = some (srOracleFreeRecoveryLoopBody pBitSelect iTally iSubKnown pPeel))
    (hpHash : P[pHash]? = some srPrimeParityHashBody)
    (hpBitSuf : P[pBitSuf]? = some srBitSufArrBody)
    (hpTryPool : P[pTryPool]? = some (srBuildTryPoolBody pHash))
    (hiTally : P[iTally]? = some tallyBody)
    (hiSubKnown : P[iSubKnown]? = some srSubtractKnownBody)
    (hiColl : P[iColl]? = some srOracleFreeCollBody)
    (hpSelect : P[pSelect]? = some srGreedyBitSelectBody)
    (hpBitSelect : P[pBitSelect]? =
      some (srOracleFreeBitSelectBody pBitSuf pTryPool iTally iSubKnown iColl pSelect))
    (hpPeel : P[pPeel]? = some srTwoMarkPeelBody)
    (hd : d + 3 + depthSlack < lim.depth)
    (hL : 2 ≤ L) (hBL : B ≤ L) (hnL : numJ ≤ 2 ^ L) (h8K : 8 * Kc ≤ 2 ^ B)
    (Pset : Finset ℕ)
    (hprime : ∀ r ∈ Pset, Nat.Prime r)
    (hbound : ∀ r ∈ Pset, r < 2 ^ M)
    (hcard : L ^ 3 ≤ Pset.card)
    (cands : Fin C → ℕ × ℕ)
    (hcands_mem : ∀ c : Fin C, (cands c).1 ∈ Pset ∧ (cands c).2 < 2 ^ M)
    (hcands_inj : Function.Injective cands)
    (hcands_surj : ∀ r ∈ Pset, ∀ aMask < 2 ^ M, ∃ c : Fin C, cands c = (r, aMask))
    (layB : SrOracleFreeBitLayout lim numJ L B (csr.eOff numR) C M
      (csr.eOff numR * Kc + csr.eOff numR * 2 ^ B)
      KNOWN CANDS POOL_OUT CHOSEN COLL_ARR BUCKETS TALLY_CTX AUX tallyStatic tallyOut)
    (hsp_co : COLL_OUT < lim.space)
    (hdisj_co_static : ¬ tallyStatic COLL_OUT)
    (hdisj_k_static : ∀ a, KNOWN ≤ a ∧ a < KNOWN + 2 * (csr.eOff numR * Kc +
      csr.eOff numR * 2 ^ B) → ¬ tallyStatic a)
    (hdisj_k_cands : KNOWN + 2 * (csr.eOff numR * Kc + csr.eOff numR * 2 ^ B) ≤ CANDS ∨
      CANDS + 2 * C ≤ KNOWN)
    (hdisj_co_k : COLL_OUT < KNOWN ∨
      KNOWN + 2 * (csr.eOff numR * Kc + csr.eOff numR * 2 ^ B) ≤ COLL_OUT)
    (hdisj_co_ca : COLL_OUT < CANDS ∨ CANDS + 2 * C ≤ COLL_OUT)
    (hdisj_pb : POOL_OUT + numJ ≤ BUCKETS ∨ BUCKETS + 3 * (csr.eOff numR * 2 ^ B) ≤ POOL_OUT)
    (hcap : ∀ r : Fin (csr.eOff numR), (sr2crSols csr r).card ≤ Kc)
    (hrounds : Nat.log 4 (csr.eOff numR * Kc) + 1 ≤ nRounds)
    (hw_rounds : (nRounds : ℤ) ≤ lim.word)
    (htally : Sr2crTallySpec lim P tallyBody numJ B (sr2crSols csr) TALLY_CTX BUCKETS T_tally
      tallyStatic tallyOut μ depthSlack)
    (hw_K0 : (Kc : ℤ) ≤ lim.word) (hw_K : ((Kc * numJ : ℕ) : ℤ) ≤ lim.word)
    (hw_coll : ((csr.eOff numR * Kc * (csr.eOff numR * Kc) : ℕ) : ℤ) ≤ lim.word)
    (hcands_m : ∀ c : Fin C, μ (CANDS + 2 * c.val) = ((cands c).1 : ℤ) ∧
      μ (CANDS + 2 * c.val + 1) = ((cands c).2 : ℤ))
    (hreg : ∀ a, (a < SCRATCH ∨ (RB ≤ a ∧ a < RB + csr.eOff numR)) →
      (a < KNOWN ∨ KNOWN + 2 * (csr.eOff numR * Kc + csr.eOff numR * 2 ^ B) ≤ a) ∧
      (a < POOL_OUT ∨ POOL_OUT + numJ ≤ a) ∧ (a < CHOSEN ∨ CHOSEN + 2 * B ≤ a) ∧
      (a < COLL_ARR ∨ COLL_ARR + C ≤ a) ∧ (a < AUX ∨ AUX + (L + 3 * numJ + max L M) ≤ a) ∧
      ¬ tallyOut a ∧ a ≠ COLL_OUT) :
    Meets lim P pLoop (d + 1)
      [(nRounds : ℤ), (numJ : ℤ), (L : ℤ), (B : ℤ), ((csr.eOff numR : ℕ) : ℤ), (C : ℤ), (M : ℤ),
        (KNOWN : ℤ), (CANDS : ℤ), (POOL_OUT : ℤ), (CHOSEN : ℤ), (COLL_ARR : ℤ),
        (BUCKETS : ℤ), (TALLY_CTX : ℤ), (AUX : ℤ), (COLL_OUT : ℤ)] μ
      (srOracleFreeRecoverySteps nRounds T_tally numJ L B C M Kc (csr.eOff numR))
      (fun res μ' =>
        ∃ known : List (Fin (csr.eOff numR) × ℕ), known.Nodup ∧
          (∀ r u, (r, u) ∈ known ↔ u ∈ sr2crSols csr r) ∧ res = (known.length : ℤ) ∧
          known.length ≤ csr.eOff numR * Kc ∧
          (∀ k (hk : k < known.length), μ' (KNOWN + 2 * k) = ((known[k]'hk).1.val : ℤ) ∧
            μ' (KNOWN + 2 * k + 1) = ((known[k]'hk).2 : ℤ)) ∧
          ∀ a, (a < SCRATCH ∨ (RB ≤ a ∧ a < RB + csr.eOff numR)) → μ' a = μ a) := by
  have htot := sr2crm_totalMissing_le csr hcap
  refine Meets.of_body hpLoop ?_
  refine (sr2crRecoveryLoop_ends (d := d + 1) (n := numJ) (K := Kc) (R := csr.eOff numR)
    hpHash hpBitSuf hpTryPool hiTally hiSubKnown hiColl hpSelect hpBitSelect hpPeel (by omega)
    hL hBL hnL h8K Pset hprime hbound hcard cands hcands_mem hcands_inj hcands_surj layB hsp_co
    hdisj_co_static hdisj_k_static hdisj_k_cands hdisj_co_k hdisj_co_ca hdisj_pb
    (sr2crSols csr) hcap (fun r u hu => sr2cr_sols_lt csr r u hu)
    (le_trans (Nat.succ_le_succ (Nat.log_mono_right htot)) hrounds) hw_rounds htally
    (fun r => le_trans (by exact_mod_cast hcap r) hw_K0)
    (fun r => le_trans (by exact_mod_cast sr2crm_sum_le csr hcap r) hw_K)
    (le_trans (by exact_mod_cast Nat.mul_le_mul htot htot) hw_coll) hcands_m).mono le_rfl ?_
  rintro σ ⟨known, hnd, hcov, hlen, hres, hK, hpres⟩
  refine ⟨known, hnd, hcov, hres, by omega, hK, fun a ha => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hreg a ha
  exact hpres a h1 h2 h3 h4 h5 h6 h7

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
# Shared-rows 2.8532298, S1c top: the parameters of the capped solver (`ModSr2CapRecSetupMath`)

The program computes from the data (`numR`, `numJ`, `2^w`, `Kc`, `R = eOff numR`,
`Ltot = lOff (numR·numJ)`) and the spec exponents (`eA`, `eB`, `ew`):
* `K = min Kc numJ` (a read has at most `numJ` solutions);
* `m = min (eB − ew − 1) (log2 numJ)`, `Mx = 2^m` tally pools, `SLOTS = numJ / Mx + 1`;
* `Bb = max m (log2 (8K) + 1)` pool bits of the loop, `P2B = 2^Bb = Hmax·Mx`,
  `Hmax = 2^(Bb − m)` groups;
* `L = max (max Bb (log2 numJ + 1)) 2`;
* `C0 = max (2^w) (2^eB)` chunk mass, `NRmax = numR·Hmax + 2·(Ltot / C0 + 1)` chunk rows;
* `Amax = 2^(eA + n/Q + 1)` (`≥ capA`), `EMAX = NRmax·Amax`.
This file: the pure facts used by the loop, the planner and the tally wrapper.
-/

namespace APSPResearch.Modular.SharedRows

def sr2cpK (Kc numJ : ℕ) : ℕ := min Kc numJ
def sr2cpM (eB ew numJ : ℕ) : ℕ := min (eB - ew - 1) (Nat.log2 (numJ + 1))
def sr2cpBb (m K : ℕ) : ℕ := max m (Nat.log2 (8 * K + 1) + 1)
def sr2cpL (Bb numJ : ℕ) : ℕ := max (max Bb (Nat.log2 (numJ + 1) + 1)) 2
def sr2cpC0 (W2 eB : ℕ) : ℕ := max W2 (2 ^ eB)
def sr2cpNR (numR H Ltot C0 : ℕ) : ℕ := numR * H + 2 * (Ltot / C0 + 1)
def sr2cpSlots (numJ m : ℕ) : ℕ := numJ / 2 ^ m + 1

theorem sr2cp_lt_pow_log2 (x : ℕ) : x < 2 ^ (Nat.log2 x + 1) := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; simp
  · exact Nat.lt_log2_self

theorem sr2cp_8K (m K : ℕ) : 8 * K ≤ 2 ^ sr2cpBb m K :=
  le_trans (by have := sr2cp_lt_pow_log2 (8 * K + 1); omega)
    (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

theorem sr2cp_m_le_Bb (m K : ℕ) : m ≤ sr2cpBb m K := le_max_left _ _

theorem sr2cp_Bb_le_L (Bb numJ : ℕ) : Bb ≤ sr2cpL Bb numJ :=
  le_trans (le_max_left _ _) (le_max_left _ _)

theorem sr2cp_two_le_L (Bb numJ : ℕ) : 2 ≤ sr2cpL Bb numJ := le_max_right _ _

theorem sr2cp_numJ_le_L (Bb numJ : ℕ) : numJ ≤ 2 ^ sr2cpL Bb numJ :=
  le_trans (by have := sr2cp_lt_pow_log2 (numJ + 1); omega) (Nat.pow_le_pow_right (by norm_num)
    (le_trans (le_max_right _ _) (le_max_left _ _)))

theorem sr2cp_P2B_eq {m Bb : ℕ} (h : m ≤ Bb) : 2 ^ Bb = 2 ^ (Bb - m) * 2 ^ m := by
  rw [← pow_add, Nat.sub_add_cancel h]

theorem sr2cp_slots (numJ m : ℕ) : numJ ≤ 2 ^ m * sr2cpSlots numJ m := by
  unfold sr2cpSlots
  have := Nat.lt_div_mul_add (a := numJ) (Nat.two_pow_pos m)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ m)]
  generalize numJ / 2 ^ m * 2 ^ m = q at this ⊢; omega

theorem sr2cp_slots_pos (numJ m : ℕ) : 0 < sr2cpSlots numJ m := Nat.succ_pos _

theorem sr2cp_Mx_le {eB ew numJ : ℕ} : 2 ^ sr2cpM eB ew numJ ≤ numJ + 1 :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)) (Nat.log2_self_le (by omega))

theorem sr2cp_W2_le_C0 (W2 eB : ℕ) : W2 ≤ sr2cpC0 W2 eB := le_max_left _ _

theorem sr2cp_C0_pos {W2 eB : ℕ} : 0 < sr2cpC0 W2 eB :=
  lt_of_lt_of_le (Nat.two_pow_pos eB) (le_max_right _ _)

theorem sr2cp_NR {numR H Ltot C0 : ℕ} (hC : 0 < C0) :
    numR * H * C0 + 2 * Ltot ≤ sr2cpNR numR H Ltot C0 * C0 := by
  unfold sr2cpNR
  have := Nat.lt_div_mul_add (a := Ltot) hC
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
# Shared-rows 2.8532298, S1c top: sizes of the tally sub-instances (`ModSr2CapRecSetupSize`)

The exact-size bounds (`srExpSizeExact`, base `n = log2 N`) of the parameters of
`ModSr2CapRecSetupMath`, from the spec exponents `eX = srDyadicExpExact n X`, at the cap
inflation `ηc` and the tally inflation `ηt` (`n(ηt − 2ηc) ≥ 9`).
-/

namespace APSPResearch.Modular.SharedRows

/-- `2^k` is below the exact size once `k ≤ n r`. -/
theorem sr2cp_pow_le_size {N k : ℕ} {r : ℚ} (hr : 0 ≤ r)
    (hk : (k : ℝ) ≤ (Nat.log2 N : ℝ) * (r : ℝ)) : 2 ^ k ≤ srExpSizeExact N r :=
  Nat.pow_le_pow_right (by norm_num) ((srDyadicExpExact_ge_iff _ _ hr).mpr hk)

/-- The exponent of an exact size, as a real bound. -/
theorem sr2cp_dexp_le (N : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    ((srDyadicExpExact (Nat.log2 N) r : ℕ) : ℝ) ≤ (Nat.log2 N : ℝ) * (r : ℝ) :=
  srDyadicExpExact_le_mul _ hr

theorem sr2cp_dexp_gt (N : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    (Nat.log2 N : ℝ) * (r : ℝ) < ((srDyadicExpExact (Nat.log2 N) r : ℕ) : ℝ) + 1 :=
  srDyadicExpExact_lt_succ _ hr

/-- The number of tally pools. -/
theorem sr2cp_Mx_size {N eB ew numJ : ℕ} {B w η : ℚ} (hw0 : 0 ≤ w) (hBw : w ≤ B) (hη : 0 ≤ η)
    (heB : eB = srDyadicExpExact (Nat.log2 N) B) (hew : ew = srDyadicExpExact (Nat.log2 N) w) :
    2 ^ sr2cpM eB ew numJ ≤ srExpSizeExact N (B - w + η) := by
  have hr : (0 : ℚ) ≤ B - w + η := by linarith
  apply sr2cp_pow_le_size hr
  have h1 := sr2cp_dexp_le N (le_trans hw0 hBw); rw [← heB] at h1
  have h2 := sr2cp_dexp_gt N hw0; rw [← hew] at h2
  have hn : (0 : ℝ) ≤ Nat.log2 N := Nat.cast_nonneg _
  have hm : sr2cpM eB ew numJ ≤ eB - ew - 1 := min_le_left _ _
  push_cast
  rcases Nat.lt_or_ge eB (ew + 1) with h | h
  · have : sr2cpM eB ew numJ = 0 := by omega
    rw [this]; push_cast
    have : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη
    have : (w : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBw
    nlinarith
  · have hm' : (sr2cpM eB ew numJ : ℝ) ≤ (eB : ℝ) - ew - 1 := by
      have : ((eB - ew - 1 : ℕ) : ℝ) = (eB : ℝ) - ew - 1 := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast hm
    have : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη
    nlinarith

/-- `numJ / 2^m + 1 ≤ 2^k` once `numJ < 2^(m+k)`, `1 ≤ k`. -/
theorem sr2cp_slots_le {numJ m k : ℕ} (hk : 1 ≤ k) (h : numJ < 2 ^ (m + k)) :
    sr2cpSlots numJ m ≤ 2 ^ k := by
  unfold sr2cpSlots
  have h1 : numJ / 2 ^ m < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m), ← pow_add, Nat.add_comm]; exact h
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h3 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  omega

/-- Truncated subtraction as a real lower bound. -/
theorem sr2cp_cast_sub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases Nat.le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; push_cast; linarith [(Nat.cast_le (α := ℝ)).mpr h]

/-- `m ≥ eB − ew − 1` unless `m = log2 numJ`. -/
theorem sr2cp_m_cases (eB ew numJ : ℕ) :
    sr2cpM eB ew numJ = Nat.log2 (numJ + 1) ∨
      ((eB : ℝ) - ew - 1 ≤ (sr2cpM eB ew numJ : ℝ)) := by
  unfold sr2cpM
  rcases le_total (eB - ew - 1) (Nat.log2 (numJ + 1)) with h | h
  · right; rw [min_eq_left h]
    have := sr2cp_cast_sub_ge eB (ew + 1); rw [Nat.sub_sub]; push_cast at this ⊢; linarith
  · left; exact min_eq_right h

/-- The pool slots of the tally. -/
theorem sr2cp_slots_size {N eB ew numJ : ℕ} {B w G ηc ηt : ℚ} (hG0 : 0 ≤ G) (hGw : G ≤ w)
    (hBw : w ≤ B) (hηc : 0 ≤ ηc) (hηt : ηc ≤ ηt) (hgap : 3 ≤ (Nat.log2 N : ℝ) * ((ηt : ℝ) - ηc))
    (heB : eB = srDyadicExpExact (Nat.log2 N) B) (hew : ew = srDyadicExpExact (Nat.log2 N) w)
    (hJ : numJ ≤ srExpSizeExact N (B - G + ηc)) :
    sr2cpSlots numJ (sr2cpM eB ew numJ) ≤ srExpSizeExact N (w - G + ηt) := by
  have hn : (0 : ℝ) ≤ Nat.log2 N := Nat.cast_nonneg _
  have hr : (0 : ℚ) ≤ w - G + ηt := by linarith
  have hrR : (3 : ℝ) ≤ (Nat.log2 N : ℝ) * ((w - G + ηt : ℚ) : ℝ) := by
    push_cast
    have : (G : ℝ) ≤ w := by exact_mod_cast hGw
    have : (0 : ℝ) ≤ ηc := by exact_mod_cast hηc
    nlinarith
  push_cast at hrR
  set m := sr2cpM eB ew numJ with hm
  rcases sr2cp_m_cases eB ew numJ with h | h
  · refine le_trans (sr2cp_slots_le (k := 1) le_rfl ?_) (sr2cp_pow_le_size hr ?_)
    · rw [← hm] at h; rw [h]; have := sr2cp_lt_pow_log2 (numJ + 1); omega
    · push_cast; linarith
  · have hrB : (0 : ℚ) ≤ B - G + ηc := by linarith
    set jB := srDyadicExpExact (Nat.log2 N) (B - G + ηc) with hjB
    have hJ' : numJ ≤ 2 ^ jB := hJ
    have hjBr := sr2cp_dexp_le N hrB; rw [← hjB] at hjBr
    have h1 := sr2cp_dexp_gt N (le_trans hG0 (le_trans hGw hBw)); rw [← heB] at h1
    have h2 := sr2cp_dexp_le N (le_trans hG0 hGw); rw [← hew] at h2
    refine le_trans (sr2cp_slots_le (k := max 1 (jB + 1 - m)) (le_max_left _ _) ?_)
      (sr2cp_pow_le_size hr ?_)
    · refine lt_of_le_of_lt hJ' (Nat.pow_lt_pow_right (by norm_num) ?_); omega
    · rcases le_total 1 (jB + 1 - m) with h3 | h3
      · rw [max_eq_right h3]
        have h4 : ((jB + 1 - m : ℕ) : ℝ) = (jB : ℝ) + 1 - m := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [h4]; push_cast at hjBr ⊢
        nlinarith
      · rw [max_eq_left h3]; push_cast; linarith

/-- `log2 (8K + 1) ≤ j + 3` from `K ≤ 2^j`. -/
theorem sr2cp_log2_8K {K j : ℕ} (h : K ≤ 2 ^ j) : Nat.log2 (8 * K + 1) ≤ j + 3 := by
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have := (Nat.log2_lt (n := 8 * K + 1) (k := j + 4) (by omega)).mpr (by
    rw [show j + 4 = 3 + j + 1 by omega, pow_succ, pow_add]; omega)
  omega

/-- The group exponent `Bb − m` of the loop pools over the tally pools. -/
theorem sr2cp_H_exp {Kc numJ eB ew jK : ℕ} {Y : ℝ} (hK : Kc ≤ 2 ^ jK)
    (hY : (jK : ℝ) + ew + 1 - eB ≤ Y) (hY0 : 0 ≤ Y) :
    ((sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) - sr2cpM eB ew numJ : ℕ) : ℝ) ≤ Y + 5 := by
  set m := sr2cpM eB ew numJ with hm
  set K := sr2cpK Kc numJ with hKd
  have hKK : K ≤ Kc := min_le_left _ _
  have hKJ : K ≤ numJ := min_le_right _ _
  have hl1 := sr2cp_log2_8K (le_trans hKK hK)
  have hl2 : Nat.log2 (8 * K + 1) ≤ Nat.log2 (numJ + 1) + 1 + 3 :=
    sr2cp_log2_8K (le_trans hKJ (by have := sr2cp_lt_pow_log2 (numJ + 1); omega))
  unfold sr2cpBb
  rcases le_total m (Nat.log2 (8 * K + 1) + 1) with h | h
  · rw [max_eq_right h, Nat.cast_sub h]
    rcases sr2cp_m_cases eB ew numJ with h' | h'
    · rw [← hm] at h'; rw [h']; push_cast
      have : (Nat.log2 (8 * K + 1) : ℝ) ≤ Nat.log2 (numJ + 1) + 4 := by exact_mod_cast hl2
      linarith
    · rw [← hm] at h'; push_cast
      have : (Nat.log2 (8 * K + 1) : ℝ) ≤ jK + 3 := by exact_mod_cast hl1
      linarith
  · rw [max_eq_left h, Nat.sub_self]; push_cast; linarith

/-- The number of chunk rows. -/
theorem sr2cp_NR_size {N numR h Ltot W2 eB jR jL : ℕ} {R ηt : ℚ} {Z : ℝ}
    (hR : numR ≤ 2 ^ jR) (hL : Ltot ≤ 2 ^ jL) (h1 : ((jR + h : ℕ) : ℝ) ≤ Z)
    (h2 : (jL : ℝ) - eB ≤ Z) (hr : 0 ≤ R + ηt) (hZ : Z + 3 ≤ (Nat.log2 N : ℝ) * ((R + ηt : ℚ) : ℝ)) :
    sr2cpNR numR (2 ^ h) Ltot (sr2cpC0 W2 eB) ≤ srExpSizeExact N (R + ηt) := by
  set z := max (jR + h) (jL - eB) with hz
  have hzZ : (z : ℝ) ≤ Z := by
    rcases le_total (jR + h) (jL - eB) with h3 | h3
    · rw [hz, max_eq_right h3]
      have := sr2cp_cast_sub_ge jL eB
      rcases le_total eB jL with h4 | h4
      · rw [Nat.cast_sub h4]; exact h2
      · rw [Nat.sub_eq_zero_of_le h4]; push_cast
        exact le_trans (by exact_mod_cast Nat.zero_le _) h1
    · rw [hz, max_eq_left h3]; exact h1
  push_cast at hZ
  refine le_trans ?_ (sr2cp_pow_le_size (k := z + 3) hr (by push_cast; linarith))
  unfold sr2cpNR
  have hA : numR * 2 ^ h ≤ 2 ^ z := by
    calc numR * 2 ^ h ≤ 2 ^ jR * 2 ^ h := Nat.mul_le_mul_right _ hR
      _ = 2 ^ (jR + h) := by rw [pow_add]
      _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have hB : Ltot / sr2cpC0 W2 eB ≤ 2 ^ z := by
    have hC : 2 ^ eB ≤ sr2cpC0 W2 eB := le_max_right _ _
    calc Ltot / sr2cpC0 W2 eB ≤ Ltot / 2 ^ eB := Nat.div_le_div_left hC (Nat.two_pow_pos _)
      _ ≤ 2 ^ z := by
        apply Nat.div_le_of_le_mul
        calc Ltot ≤ 2 ^ jL := hL
          _ ≤ 2 ^ (eB + z) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 ^ eB * 2 ^ z := by rw [pow_add]
  have h1z : 1 ≤ 2 ^ z := Nat.one_le_two_pow
  rw [pow_add]; omega

/-- The chunk mass is a tally row mass. -/
theorem sr2cp_C0_size {N W2 eB ew : ℕ} {B w ηt : ℚ} (hw0 : 0 ≤ w) (hBt : 0 ≤ B + ηt)
    (hB : 0 ≤ B) (hηt : 0 ≤ ηt)
    (heB : eB = srDyadicExpExact (Nat.log2 N) B) (hew : ew = srDyadicExpExact (Nat.log2 N) w)
    (hW2 : W2 ≤ 32 * 2 ^ ew) (h5 : (Nat.log2 N : ℝ) * w + 5 ≤ (Nat.log2 N : ℝ) * (B + ηt)) :
    sr2cpC0 W2 eB ≤ srExpSizeExact N (B + ηt) := by
  have hn : (0 : ℝ) ≤ Nat.log2 N := Nat.cast_nonneg _
  have h1 := sr2cp_dexp_le N hB; rw [← heB] at h1
  have h2 := sr2cp_dexp_le N hw0; rw [← hew] at h2
  unfold sr2cpC0
  refine max_le ?_ (sr2cp_pow_le_size hBt ?_)
  · refine le_trans hW2 (le_trans (le_of_eq (by rw [pow_add]; ring) : 32 * 2 ^ ew ≤ 2 ^ (ew + 5))
      (sr2cp_pow_le_size hBt ?_))
    push_cast; linarith
  · push_cast
    have : (0 : ℝ) ≤ ηt := by exact_mod_cast hηt
    nlinarith

/-- The exact size at `A + 1/Q` is at most `Amax = 2^(eA + n/Q + 1)`. -/
theorem sr2cp_Amax {N Q : ℕ} (hQ : 1 ≤ Q) {A : ℚ} (hA : 0 ≤ A) :
    srExpSizeExact N (A + 1 / (Q : ℚ)) ≤
      2 ^ (srDyadicExpExact (Nat.log2 N) A + Nat.log2 N / Q + 1) := by
  have hq : (0 : ℚ) ≤ 1 / (Q : ℚ) := by positivity
  have h1 := srDyadicExpExact_add_le_succ (Nat.log2 N) hA hq
  have h2 : srDyadicExpExact (Nat.log2 N) (1 / (Q : ℚ)) ≤ Nat.log2 N / Q := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have := sr2cp_dexp_le N hq
    have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
    have : ((srDyadicExpExact (Nat.log2 N) (1 / (Q : ℚ)) * Q : ℕ) : ℝ) ≤ (Nat.log2 N : ℝ) := by
      push_cast at this ⊢
      calc _ ≤ (Nat.log2 N : ℝ) * (1 / Q) * Q := by gcongr
        _ = _ := by field_simp
    exact_mod_cast this
  unfold srExpSizeExact
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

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
# Shared-rows 2.8532298, S1c top: the parameter procedures (`ModSr2CapRecSetupRam`)

`sr2cmMinBody`, `sr2cmMaxBody`: `min`/`max` of two words (no branching in the callers).
`sr2cmParABody`: from `[numJ, Kc, eB, ew, PAR]` stores at `PAR + 0..7` the values
`K, m, Mx, SLOTS, Bb, P2B, L, H` of `ModSr2CapRecSetupMath`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `min a b`. -/
def sr2cmMinBody : Stmt := .ite (v 1 <' v 0) (.set 0 (v 1)) .skip

/-- `max a b`. -/
def sr2cmMaxBody : Stmt := .ite (v 0 <' v 1) (.set 0 (v 1)) .skip

theorem sr2cmMin_meets {lim : Limits} {P : Program} {p d : ℕ} {μ : ℕ → ℤ} {a b : ℤ}
    (hp : P[p]? = some sr2cmMinBody) :
    Meets lim P p d [a, b] μ 10 fun r μ' => μ' = μ ∧ r = min a b := by
  refine Meets.of_body hp ?_
  unfold sr2cmMinBody
  light_if h1 h2 : b < a
  · light_set b
    exact ⟨rfl, by simp [setLocal, frame]; omega⟩
  · light_skip
    exact ⟨rfl, by simp [frame]; omega⟩

theorem sr2cmMax_meets {lim : Limits} {P : Program} {p d : ℕ} {μ : ℕ → ℤ} {a b : ℤ}
    (hp : P[p]? = some sr2cmMaxBody) :
    Meets lim P p d [a, b] μ 10 fun r μ' => μ' = μ ∧ r = max a b := by
  refine Meets.of_body hp ?_
  unfold sr2cmMaxBody
  light_if h1 h2 : a < b
  · light_set b
    exact ⟨rfl, by simp [setLocal, frame]; omega⟩
  · light_skip
    exact ⟨rfl, by simp [frame]; omega⟩

/-- Parameters, part A. Args `[numJ, Kc, eB, ew, PAR]`; stores `K, m, Mx, SLOTS, Bb, P2B, L, H`
at `PAR + 0..7`. -/
def sr2cmParABody (iMin iMax iLog2 iPow2 iDiv : ℕ) : Stmt :=
  .call iMin [v 1, v 0] 5 ;;
  .call iMax [v 2 -' v 3 -' k 1, k 0] 6 ;;
  .call iLog2 [v 0 +' k 1] 7 ;;
  .call iMin [v 6, v 7] 6 ;;
  .call iPow2 [v 6] 8 ;;
  .call iDiv [v 0, v 8] 9 ;;
  .call iLog2 [k 8 *' v 5 +' k 1] 10 ;;
  .call iMax [v 6, v 10 +' k 1] 10 ;;
  .call iPow2 [v 10] 11 ;;
  .call iMax [v 10, v 7 +' k 1] 12 ;;
  .call iMax [v 12, k 2] 12 ;;
  .call iPow2 [v 10 -' v 6] 13 ;;
  .store (v 4) (v 5) ;; .store (v 4 +' k 1) (v 6) ;; .store (v 4 +' k 2) (v 8) ;;
  .store (v 4 +' k 3) (v 9 +' k 1) ;; .store (v 4 +' k 4) (v 10) ;; .store (v 4 +' k 5) (v 11) ;;
  .store (v 4 +' k 6) (v 12) ;; .store (v 4 +' k 7) (v 13) ;;
  .set 0 (k 0)

/-- Steps of part A. -/
def sr2cmParASteps (numJ Kc eB ew : ℕ) : ℕ :=
  30 * (2 * Nat.log2 (numJ + 1) + Nat.log2 (8 * sr2cpK Kc numJ + 1) + sr2cpM eB ew numJ +
    numJ / 2 ^ sr2cpM eB ew numJ + 2 * sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ)) + 1000

set_option maxHeartbeats 1600000 in
theorem sr2cmParA_meets {lim : Limits} {P : Program} {p d iMin iMax iLog2 iPow2 iDiv : ℕ}
    {μ : ℕ → ℤ} {numJ Kc eB ew PAR : ℕ}
    (hp : P[p]? = some (sr2cmParABody iMin iMax iLog2 iPow2 iDiv))
    (hpMin : P[iMin]? = some sr2cmMinBody) (hpMax : P[iMax]? = some sr2cmMaxBody)
    (hpLog2 : P[iLog2]? = some srLog2Body) (hpPow2 : P[iPow2]? = some srPow2ScalarBody)
    (hpDiv : P[iDiv]? = some srDivNatBody) (hd : d + 1 < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : PAR + 8 ≤ lim.space)
    (hwJ : ((16 * numJ + 4 : ℕ) : ℤ) ≤ lim.word) (hwe : ((eB + ew + 2 : ℕ) : ℤ) ≤ lim.word)
    (hwB : ((2 ^ sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(numJ : ℤ), (Kc : ℤ), (eB : ℤ), (ew : ℤ), (PAR : ℤ)] μ
      (sr2cmParASteps numJ Kc eB ew)
      (fun r μ' => r = 0 ∧
        μ' PAR = (sr2cpK Kc numJ : ℤ) ∧ μ' (PAR + 1) = (sr2cpM eB ew numJ : ℤ) ∧
        μ' (PAR + 2) = ((2 ^ sr2cpM eB ew numJ : ℕ) : ℤ) ∧
        μ' (PAR + 3) = (sr2cpSlots numJ (sr2cpM eB ew numJ) : ℤ) ∧
        μ' (PAR + 4) = (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) : ℤ) ∧
        μ' (PAR + 5) = ((2 ^ sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) : ℕ) : ℤ) ∧
        μ' (PAR + 6) = (sr2cpL (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ)) numJ : ℤ) ∧
        μ' (PAR + 7) = ((2 ^ (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) -
          sr2cpM eB ew numJ) : ℕ) : ℤ) ∧
        ∀ a, (a < PAR ∨ PAR + 8 ≤ a) → μ' a = μ a) := by
  obtain ⟨K, hK⟩ : ∃ K, K = sr2cpK Kc numJ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = sr2cpM eB ew numJ := ⟨_, rfl⟩
  obtain ⟨Bb, hBb⟩ : ∃ Bb, Bb = sr2cpBb m K := ⟨_, rfl⟩
  rw [← hK, ← hm] at hwB ⊢; rw [← hBb] at hwB ⊢
  have hKJ : K ≤ numJ := by rw [hK]; exact min_le_right _ _
  have hmB : m ≤ Bb := by rw [hBb]; exact sr2cp_m_le_Bb _ _
  have hMx : 2 ^ m ≤ numJ + 1 := by rw [hm]; exact sr2cp_Mx_le
  have hpm : 2 ^ m ≤ 2 ^ Bb := Nat.pow_le_pow_right (by norm_num) hmB
  have hpd : 2 ^ (Bb - m) ≤ 2 ^ Bb := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hlJ : Nat.log2 (numJ + 1) < numJ + 1 :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le (by omega))
  have hlK : Nat.log2 (8 * K + 1) < 8 * K + 1 :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le (by omega))
  have hwDiv : ((numJ + 2 ^ m + 1 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show numJ + 2 ^ m + 1 ≤ 16 * numJ + 4 by omega)) hwJ
  refine Meets.of_body hp ?_
  unfold sr2cmParABody sr2cmParASteps
  rw [← hK, ← hm, ← hBb]
  light_call (sr2cmMin_meets (lim := lim) (μ := μ) (a := (Kc : ℤ)) (b := (numJ : ℤ)) hpMin)
    with r1 μ1 ⟨rfl, rfl⟩
  have e1 : min (Kc : ℤ) (numJ : ℤ) = (K : ℤ) := by rw [hK, sr2cpK]; push_cast; rfl
  rw [e1]
  light_call (sr2cmMax_meets (lim := lim) (a := (eB : ℤ) - ew - 1) (b := 0) hpMax)
    with r2 μ2 ⟨rfl, rfl⟩
  have e2 : max ((eB : ℤ) - ew - 1) 0 = ((eB - ew - 1 : ℕ) : ℤ) := by omega
  rw [e2]
  light_call (srLog2_meets (lim := lim) (n := numJ + 1) hpLog2 (by omega) (by push_cast; omega))
    using srLog2Steps, srPow2ScalarSteps, srDivNatSteps with r3 μ3 ⟨rfl, rfl⟩
  light_call (sr2cmMin_meets (lim := lim) (a := ((eB - ew - 1 : ℕ) : ℤ))
    (b := ((Nat.log2 (numJ + 1) : ℕ) : ℤ)) hpMin) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps with r4 μ4 ⟨rfl, rfl⟩
  have e4 : min ((eB - ew - 1 : ℕ) : ℤ) ((Nat.log2 (numJ + 1) : ℕ) : ℤ) = (m : ℤ) := by
    rw [hm, sr2cpM]; push_cast; rfl
  rw [e4]
  light_call (srPow2Scalar_meets (lim := lim) (e := m) hpPow2 (by omega))
    using srLog2Steps, srPow2ScalarSteps, srDivNatSteps with r5 μ5 ⟨rfl, rfl⟩
  light_call (srDivNat_meets (lim := lim) (a := numJ) (b := 2 ^ m) hpDiv hm1 hwDiv)
    using srLog2Steps, srPow2ScalarSteps, srDivNatSteps with r6 μ6 ⟨rfl, rfl⟩
  light_call (srLog2_meets (lim := lim) (n := 8 * K + 1) hpLog2 (by omega) (by push_cast; omega))
    using srLog2Steps, srPow2ScalarSteps, srDivNatSteps with r7 μ7 ⟨rfl, rfl⟩
  light_call (sr2cmMax_meets (lim := lim) (a := (m : ℤ))
    (b := ((Nat.log2 (8 * K + 1) : ℕ) : ℤ) + 1) hpMax) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps with r8 μ8 ⟨rfl, rfl⟩
  have e8 : max (m : ℤ) (((Nat.log2 (8 * K + 1) : ℕ) : ℤ) + 1) = (Bb : ℤ) := by
    rw [hBb, sr2cpBb]; push_cast; rfl
  rw [e8]
  light_call (srPow2Scalar_meets (lim := lim) (e := Bb) hpPow2 hwB)
    using srLog2Steps, srPow2ScalarSteps, srDivNatSteps with r9 μ9 ⟨rfl, rfl⟩
  light_call (sr2cmMax_meets (lim := lim) (a := (Bb : ℤ))
    (b := ((Nat.log2 (numJ + 1) : ℕ) : ℤ) + 1) hpMax) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps with r10 μ10 ⟨rfl, rfl⟩
  light_call (sr2cmMax_meets (lim := lim) (a := max (Bb : ℤ) (((Nat.log2 (numJ + 1) : ℕ) : ℤ) + 1))
    (b := 2) hpMax) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps with r11 μ11 ⟨rfl, rfl⟩
  have e11 : max (max (Bb : ℤ) (((Nat.log2 (numJ + 1) : ℕ) : ℤ) + 1)) 2 =
      (sr2cpL Bb numJ : ℤ) := by rw [sr2cpL]; push_cast; rfl
  rw [e11]
  light_call (srPow2Scalar_meets (lim := lim) (e := Bb - m) hpPow2 (by omega))
    using srLog2Steps, srPow2ScalarSteps, srDivNatSteps with r12 μ12 ⟨rfl, rfl⟩
  have hq' : numJ / 2 ^ m ≤ numJ := Nat.div_le_self _ _
  generalize hq : numJ / 2 ^ m = q at hq' ⊢
  light_store PAR (K : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps
  light_store (PAR + 1) (m : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps
  light_store (PAR + 2) ((2 ^ m : ℕ) : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps
  light_store (PAR + 3) ((q : ℕ) + 1 : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps
  light_store (PAR + 4) (Bb : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps
  light_store (PAR + 5) ((2 ^ Bb : ℕ) : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps
  light_store (PAR + 6) (sr2cpL Bb numJ : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps
  light_store (PAR + 7) ((2 ^ (Bb - m) : ℕ) : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps
  light_set (0 : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps
  refine ⟨by simp [setLocal, frame], ?_⟩
  simp only [Function.update_apply]
  refine ⟨by simp, by simp, by simp, ?_, by simp, by simp, by simp, by simp, ?_⟩
  · simp [sr2cpSlots, hq]
  · intro a ha
    have h0 : a ≠ PAR := by omega
    have h1 : a ≠ PAR + 1 := by omega
    have h2 : a ≠ PAR + 2 := by omega
    have h3 : a ≠ PAR + 3 := by omega
    have h4 : a ≠ PAR + 4 := by omega
    have h5 : a ≠ PAR + 5 := by omega
    have h6 : a ≠ PAR + 6 := by omega
    have h7 : a ≠ PAR + 7 := by omega
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

def sr2cpAmax (eA n Q : ℕ) : ℕ := 2 ^ (eA + n / Q + 1)
def sr2cpMexp (Cp L : ℕ) : ℕ := Nat.log2 (Cp * L * L * L * (Nat.log2 L + 2))
def sr2cpRounds (R K : ℕ) : ℕ := Nat.log 4 (R * K + 1) + 1

/-- Parameters, part B. Args `[n, numR, W2, R, Ltot, eA, eB, PAR]` (reads `K = PAR[0]`,
`L = PAR[6]`, `H = PAR[7]`); stores `C0, NRmax, Amax, EMAX, Mexp, nRounds, R·K` at
`PAR + 8..14`. -/
def sr2cmParBBody (Q Cp iMax iLog2 iPow2 iDiv iLog4 : ℕ) : Stmt :=
  .call iPow2 [v 6] 8 ;;
  .call iMax [v 2, v 8] 8 ;;
  .call iDiv [v 4, v 8] 9 ;;
  .set 9 (v 1 *' M (v 7 +' k 7) +' k 2 *' (v 9 +' k 1)) ;;
  .call iDiv [v 0, k Q] 10 ;;
  .call iPow2 [v 5 +' v 10 +' k 1] 10 ;;
  .set 11 (v 9 *' v 10) ;;
  .set 14 (M (v 7 +' k 6)) ;;
  .call iLog2 [v 14] 12 ;;
  .call iLog2 [k Cp *' v 14 *' v 14 *' v 14 *' (v 12 +' k 2)] 13 ;;
  .set 15 (v 3 *' M (v 7)) ;;
  .call iLog4 [v 15 +' k 1] 16 ;;
  .store (v 7 +' k 8) (v 8) ;; .store (v 7 +' k 9) (v 9) ;; .store (v 7 +' k 10) (v 10) ;;
  .store (v 7 +' k 11) (v 11) ;; .store (v 7 +' k 12) (v 13) ;; .store (v 7 +' k 13) (v 16) ;;
  .store (v 7 +' k 14) (v 15) ;;
  .set 0 (k 0)

def sr2cmParBSteps (n numR W2 R Ltot eA eB Q Cp K L H : ℕ) : ℕ :=
  30 * (eB + Ltot / sr2cpC0 W2 eB + n / Q + (eA + n / Q + 1) + Nat.log2 L +
    Nat.log2 (Cp * L * L * L * (Nat.log2 L + 2)) + Nat.log 4 (R * K + 1)) + 1000

set_option maxHeartbeats 1600000 in
theorem sr2cmParB_meets {lim : Limits} {P : Program} {p d Q Cp iMax iLog2 iPow2 iDiv iLog4 : ℕ}
    {μ : ℕ → ℤ} {n numR W2 R Ltot eA eB PAR K L H : ℕ}
    (hp : P[p]? = some (sr2cmParBBody Q Cp iMax iLog2 iPow2 iDiv iLog4))
    (hpMax : P[iMax]? = some sr2cmMaxBody)
    (hpLog2 : P[iLog2]? = some srLog2Body) (hpPow2 : P[iPow2]? = some srPow2ScalarBody)
    (hpDiv : P[iDiv]? = some srDivNatBody) (hpLog4 : P[iLog4]? = some srLog4Plus1Body)
    (hd : d + 1 < lim.depth) (hQ : 1 ≤ Q) (hL : 2 ≤ L) (hCp : 1 ≤ Cp)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : PAR + 15 ≤ lim.space)
    (hK : μ PAR = (K : ℤ)) (hLm : μ (PAR + 6) = (L : ℤ)) (hH : μ (PAR + 7) = (H : ℤ))
    (hw1 : ((2 ^ eB + W2 + Ltot + n + Q + 4 : ℕ) : ℤ) ≤ lim.word)
    (hw2 : ((sr2cpNR numR H Ltot (sr2cpC0 W2 eB) * sr2cpAmax eA n Q : ℕ) : ℤ) ≤ lim.word)
    (hw3 : ((sr2cpAmax eA n Q + eA + n + 2 : ℕ) : ℤ) ≤ lim.word)
    (hw4 : ((2 * (Cp * L * L * L * (Nat.log2 L + 2)) + 2 : ℕ) : ℤ) ≤ lim.word)
    (hw5 : ((4 * (R * K + 1) + 4 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (numR : ℤ), (W2 : ℤ), (R : ℤ), (Ltot : ℤ), (eA : ℤ), (eB : ℤ),
        (PAR : ℤ)] μ (sr2cmParBSteps n numR W2 R Ltot eA eB Q Cp K L H)
      (fun r μ' => r = 0 ∧
        μ' (PAR + 8) = (sr2cpC0 W2 eB : ℤ) ∧
        μ' (PAR + 9) = (sr2cpNR numR H Ltot (sr2cpC0 W2 eB) : ℤ) ∧
        μ' (PAR + 10) = (sr2cpAmax eA n Q : ℤ) ∧
        μ' (PAR + 11) = ((sr2cpNR numR H Ltot (sr2cpC0 W2 eB) * sr2cpAmax eA n Q : ℕ) : ℤ) ∧
        μ' (PAR + 12) = (sr2cpMexp Cp L : ℤ) ∧
        μ' (PAR + 13) = (sr2cpRounds R K : ℤ) ∧
        μ' (PAR + 14) = ((R * K : ℕ) : ℤ) ∧
        ∀ a, (a < PAR + 8 ∨ PAR + 15 ≤ a) → μ' a = μ a) := by
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = sr2cpC0 W2 eB := ⟨_, rfl⟩
  obtain ⟨NR, hNR⟩ : ∃ NR, NR = sr2cpNR numR H Ltot C0 := ⟨_, rfl⟩
  obtain ⟨Am, hAm⟩ : ∃ Am, Am = sr2cpAmax eA n Q := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = Cp * L * L * L * (Nat.log2 L + 2) := ⟨_, rfl⟩
  rw [← hC0, ← hNR, ← hAm] at hw2 ⊢; rw [← hAm] at hw3; rw [← hX] at hw4
  have hC0p : 1 ≤ C0 := by rw [hC0]; exact sr2cp_C0_pos
  have hC0le : C0 ≤ W2 + 2 ^ eB := by
    rw [hC0, sr2cpC0]; exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hAm1 : 1 ≤ Am := by rw [hAm, sr2cpAmax]; exact Nat.one_le_two_pow
  have hNRA : NR ≤ NR * Am := Nat.le_mul_of_pos_right _ hAm1
  have hNR1 : numR * H + 2 * (Ltot / C0 + 1) = NR := by rw [hNR, sr2cpNR]
  have hq1 : Ltot / C0 ≤ Ltot := Nat.div_le_self _ _
  have hnQ : n / Q ≤ n := Nat.div_le_self _ _
  have hX1 : Cp * L ≤ Cp * L * L := Nat.le_mul_of_pos_right _ (by omega)
  have hX2 : Cp * L * L ≤ Cp * L * L * L := Nat.le_mul_of_pos_right _ (by omega)
  have hX3 : Cp * L * L * L ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hX4 : L ≤ Cp * L := Nat.le_mul_of_pos_left _ hCp
  have hX5 : Nat.log2 L + 2 ≤ X := by
    rw [hX]; exact Nat.le_mul_of_pos_left _
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hCp (by omega)) (by omega)) (by omega))
  have hRK : R * K ≤ R * K + 1 := by omega
  have hH' : μ ((PAR : ℤ) + 7).toNat = (H : ℤ) := by
    rw [show ((PAR : ℤ) + 7).toNat = PAR + 7 by omega]; exact hH
  have hL' : μ ((PAR : ℤ) + 6).toNat = (L : ℤ) := by
    rw [show ((PAR : ℤ) + 6).toNat = PAR + 6 by omega]; exact hLm
  have hK' : μ (PAR : ℤ).toNat = (K : ℤ) := by simpa using hK
  refine Meets.of_body hp ?_
  unfold sr2cmParBBody sr2cmParBSteps
  rw [← hC0, ← hX]
  light_call (srPow2Scalar_meets (lim := lim) (e := eB) hpPow2
    (le_trans (by exact_mod_cast (show 2 ^ eB ≤ 2 ^ eB + W2 + Ltot + n + Q + 4 by omega)) hw1))
    using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps with r1 μ1 ⟨rfl, rfl⟩
  light_call (sr2cmMax_meets (lim := lim) (a := (W2 : ℤ)) (b := ((2 ^ eB : ℕ) : ℤ)) hpMax)
    using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps with r2 μ2 ⟨rfl, rfl⟩
  have e2 : max (W2 : ℤ) ((2 ^ eB : ℕ) : ℤ) = (C0 : ℤ) := by rw [hC0, sr2cpC0]; push_cast; rfl
  rw [e2]
  light_call (srDivNat_meets (lim := lim) (a := Ltot) (b := C0) hpDiv hC0p
    (le_trans (by exact_mod_cast (show Ltot + C0 + 1 ≤ 2 ^ eB + W2 + Ltot + n + Q + 4 by omega)) hw1))
    using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps with r3 μ3 ⟨rfl, rfl⟩
  generalize hq : Ltot / C0 = q at hq1 hNR1 ⊢
  have hNRz : (numR : ℤ) * H + 2 * ((q : ℤ) + 1) = NR := by exact_mod_cast hNR1
  have hNRw : (NR : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hNRA) hw2
  have hmulnn : (0 : ℤ) ≤ (numR : ℤ) * H := by positivity
  light_head
  refine Ends.setToThen (NR : ℤ) ?_ ?_ ?_
  on_goal 3 => light_time [srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps]
  on_goal 2 => light_side [hH']
  light_call (srDivNat_meets (lim := lim) (a := n) (b := Q) hpDiv hQ
    (le_trans (by exact_mod_cast (show n + Q + 1 ≤ 2 ^ eB + W2 + Ltot + n + Q + 4 by omega)) hw1))
    using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps with r4 μ4 ⟨rfl, rfl⟩
  have hAm2 : Am = 2 ^ (eA + n / Q + 1) := by rw [hAm, sr2cpAmax]
  generalize hnq : n / Q = nq at hnQ hAm2 ⊢
  light_call (srPow2Scalar_meets (lim := lim) (e := eA + nq + 1) hpPow2
    (le_trans (by rw [← hAm2]; exact_mod_cast (show Am ≤ Am + eA + n + 2 by omega)) hw3))
    using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps with r5 μ5 ⟨rfl, rfl⟩
  rw [← hAm2]
  have hNRAz : ((NR * Am : ℕ) : ℤ) = (NR : ℤ) * Am := by push_cast; ring
  light_set ((NR * Am : ℕ) : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps
  light_set (L : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps, hL'
  have hlL : Nat.log2 L < L := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le (by omega))
  light_call (srLog2_meets (lim := lim) (n := L) hpLog2 (by omega)
    (le_trans (by exact_mod_cast (show 2 * L + 2 ≤ 2 * X + 2 by omega)) hw4))
    using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps with r6 μ6 ⟨rfl, rfl⟩
  have i1 : (Cp : ℤ) * L ≤ (X : ℤ) := by exact_mod_cast le_trans hX1 (le_trans hX2 hX3)
  have i2 : (Cp : ℤ) * L * L ≤ (X : ℤ) := by exact_mod_cast le_trans hX2 hX3
  have i3 : (Cp : ℤ) * L * L * L ≤ (X : ℤ) := by exact_mod_cast hX3
  have i4 : (Cp : ℤ) * L * L * L * ((Nat.log2 L : ℤ) + 2) = (X : ℤ) := by
    rw [hX]; push_cast; ring
  have i5 : ((Nat.log2 L : ℤ) + 2) ≤ (X : ℤ) := by exact_mod_cast hX5
  have hX0 : 1 ≤ X := by omega
  have i6 : (Cp : ℤ) * L * L * L * ((Nat.log2 L : ℤ) + 2) ≤ lim.word := by
    rw [i4]; have := hw4; push_cast at this; omega
  have i7 : (Cp : ℤ) ≤ (X : ℤ) := by
    exact_mod_cast le_trans (Nat.le_mul_of_pos_right Cp (by omega : 0 < L)) (le_trans hX1 (le_trans hX2 hX3))
  have i8 : (L : ℤ) ≤ (X : ℤ) := by exact_mod_cast le_trans hX4 (le_trans hX1 (le_trans hX2 hX3))
  light_head
  refine Ends.callToThen (srLog2_meets (lim := lim) (n := X) hpLog2 hX0 hw4) ?_ ?_ ?_ ?_
  on_goal -1 => light_time [srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps]
  on_goal -1 => omega
  on_goal -1 =>
    simp [abs_le, -abs_mul]
    have n1 : (0 : ℤ) ≤ (Cp : ℤ) * L := by positivity
    have n2 : (0 : ℤ) ≤ (Cp : ℤ) * L * L := by positivity
    have n3 : (0 : ℤ) ≤ (Cp : ℤ) * L * L * L := by positivity
    have n4 : (0 : ℤ) ≤ (Cp : ℤ) * L * L * L * ((Nat.log2 L : ℤ) + 2) := by positivity
    have hw4' := hw4; push_cast at hw4'
    refine ⟨?_, i4⟩
    refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> omega
  rintro r7 μ7 ⟨rfl, rfl⟩
  light_set ((R * K : ℕ) : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps, hK', hK
  light_call (srLog4Plus1_meets (lim := lim) (m := R * K + 1) hpLog4 (by omega) hw5)
    using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps with r8 μ8 ⟨rfl, rfl⟩
  light_store (PAR + 8) (C0 : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps
  light_store (PAR + 9) (NR : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps
  light_store (PAR + 10) (Am : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps
  light_store (PAR + 11) ((NR * Am : ℕ) : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps
  light_store (PAR + 12) ((Nat.log2 X : ℕ) : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps
  light_store (PAR + 13) ((Nat.log 4 (R * K + 1) + 1 : ℕ) : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps
  light_store (PAR + 14) ((R * K : ℕ) : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps
  light_set (0 : ℤ) using srLog2Steps, srPow2ScalarSteps, srDivNatSteps, srLog4Plus1Steps
  refine ⟨by simp [setLocal, frame], ?_⟩
  simp only [Function.update_apply]
  refine ⟨by simp, by simp, by simp, by simp, by simp [sr2cpMexp, hX], by simp [sr2cpRounds],
    by simp, ?_⟩
  intro a ha
  have h8 : a ≠ PAR + 8 := by omega
  have h9 : a ≠ PAR + 9 := by omega
  have h10 : a ≠ PAR + 10 := by omega
  have h11 : a ≠ PAR + 11 := by omega
  have h12 : a ≠ PAR + 12 := by omega
  have h13 : a ≠ PAR + 13 := by omega
  have h14 : a ≠ PAR + 14 := by omega
  simp [h8, h9, h10, h11, h12, h13, h14]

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
# Shared-rows 2.8532298, S1c top: copying the parameters `es` (`ModSr2CapRecSetupEs`)

`sr2cmEsCopy X Y q` stores the locals `Y, …, Y + q − 1` (the `es` arguments of the top body) at
`CTX + 20, …` (`CTX` in local `X`), the layout of the tally context. `sr2cmEsArgs Y ne` passes
them on to a call.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Store `es[i]` (local `Y + i`) at `CTX + 20 + i`, for `i < q`. -/
def sr2cmEsCopy (X Y : ℕ) : ℕ → Stmt
  | 0 => .skip
  | q + 1 => sr2cmEsCopy X Y q ;; .store (v X +' k (20 + q)) (v (Y + q))

/-- The `es` locals as call arguments. -/
def sr2cmEsArgs (Y ne : ℕ) : List Expr := (List.range ne).map fun q => v (Y + q)

theorem sr2cmEsCopy_ends {lim : Limits} {P : Program} {d X Y CTX : ℕ} {loc : ℕ → ℤ}
    (es : List ℕ) (hX : loc X = (CTX : ℤ)) (hY : ∀ i (hi : i < es.length), loc (Y + i) = (es[i] : ℤ))
    (hsp : CTX + 20 + es.length ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw : ∀ e ∈ es, (e : ℤ) ≤ lim.word) :
    ∀ q (hq : q ≤ es.length) (μ : ℕ → ℤ), Ends lim P d (sr2cmEsCopy X Y q) ⟨loc, μ⟩ (10 * q + 1)
      (fun σ => σ.loc = loc ∧
        (∀ i (hi : i < q), σ.mem (CTX + 20 + i) = (es[i]'(lt_of_lt_of_le hi hq) : ℤ)) ∧
        ∀ a, (a < CTX + 20 ∨ CTX + 20 + q ≤ a) → σ.mem a = μ a) := by
  intro q
  induction q with
  | zero =>
    intro _ μ
    exact Ends.skip ⟨rfl, fun i hi => absurd hi (by omega), fun _ _ => rfl⟩
  | succ q ih =>
    intro hq μ
    unfold sr2cmEsCopy
    refine Ends.seq (10 * q + 1) 9 ((ih (by omega) μ).mono le_rfl ?_) (by omega)
    rintro ⟨loc', μ'⟩ ⟨hl, h1, h2⟩
    simp only at hl; subst hl
    have hyq := hY q (by omega)
    have hwq := hw _ (List.getElem_mem (by omega : q < es.length))
    refine Ends.store ?_ ?_ ?_ (by simp [Expr.cost]) ?_
    · simp [Expr.Safe, Expr.val, Op.eval, hX, abs_le]; omega
    · simp [Expr.Safe]
    · simp [Expr.val, Op.eval, hX, Limits.Addr, abs_le]; omega
    · refine ⟨rfl, fun i hi => ?_, fun a ha => ?_⟩
      · simp only [Expr.val, Op.eval, hX, hyq]
        rcases Nat.lt_or_ge i q with h | h
        · rw [Function.update_of_ne (by omega)]; exact h1 i h
        · have : i = q := by omega
          subst this
          rw [show ((CTX : ℤ) + ((20 + i : ℕ) : ℤ)).toNat = CTX + 20 + i by omega]
          simp
      · simp only [Expr.val, Op.eval, hX, hyq]
        rw [Function.update_of_ne (by omega)]; exact h2 a (by omega)

theorem sr2cmEsArgs_val {lim : Limits} {loc μ : ℕ → ℤ} {Y : ℕ} (es : List ℕ)
    (hY : ∀ i (hi : i < es.length), loc (Y + i) = (es[i] : ℤ)) :
    (∀ e ∈ sr2cmEsArgs Y es.length, e.Safe lim ⟨loc, μ⟩) ∧
      (sr2cmEsArgs Y es.length).map (·.val ⟨loc, μ⟩) = es.map (fun e : ℕ => (e : ℤ)) := by
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [sr2cmEsArgs, List.mem_map, List.mem_range] at he
    obtain ⟨q, _, rfl⟩ := he
    simp [Expr.Safe]
  · apply List.ext_getElem (by simp [sr2cmEsArgs])
    intro q h1 h2
    simp only [sr2cmEsArgs, List.getElem_map, List.getElem_range, Expr.val]
    exact hY q (by simpa using h2)

theorem sr2cmEsArgs_cost (Y ne : ℕ) : ((sr2cmEsArgs Y ne).map Expr.cost).sum = ne := by
  induction ne with
  | zero => simp [sr2cmEsArgs]
  | succ n ih =>
    simp only [sr2cmEsArgs, List.range_succ, List.map_append, List.sum_append] at ih ⊢
    rw [ih]; simp [Expr.cost]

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
# Shared-rows 2.8532298, S1c top: the prime exponent (`ModSr2CapRecSetupPrime`)

With the constant `Cp` of `sr_exists_prime_exp`, the computed exponent
`Mexp = log2 (Cp·L³·(log2 L + 2))` has at least `L³` primes below `2^Mexp` and
`2^Mexp ≤ Cp·L³·(log2 L + 2)`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2cp_Mexp_spec {Cp : ℕ}
    (hCp : ∀ L : ℕ, 2 ≤ L → ∃ M : ℕ, 2 ≤ M ∧ 2 ^ M ≤ Cp * L ^ 3 * (Nat.log 2 L + 2) ∧
      L ^ 3 ≤ (Nat.primesLE (2 ^ M - 1)).card)
    {L : ℕ} (hL : 2 ≤ L) :
    2 ≤ sr2cpMexp Cp L ∧ 2 ^ sr2cpMexp Cp L ≤ Cp * L * L * L * (Nat.log2 L + 2) ∧
      L ^ 3 ≤ (Nat.primesLE (2 ^ sr2cpMexp Cp L - 1)).card := by
  obtain ⟨M, hM2, hMX, hMc⟩ := hCp L hL
  have hX : Cp * L ^ 3 * (Nat.log 2 L + 2) = Cp * L * L * L * (Nat.log2 L + 2) := by
    rw [Nat.log2_eq_log_two]; ring
  rw [hX] at hMX
  have hX0 : Cp * L * L * L * (Nat.log2 L + 2) ≠ 0 := by
    have : 0 < 2 ^ M := Nat.two_pow_pos M; omega
  have hle : M ≤ sr2cpMexp Cp L := by
    unfold sr2cpMexp; exact (Nat.le_log2 hX0).mpr hMX
  refine ⟨le_trans hM2 hle, ?_, le_trans hMc (Finset.card_le_card ?_)⟩
  · unfold sr2cpMexp; exact Nat.log2_self_le hX0
  · intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    refine ⟨le_trans hp.1 ?_, hp.2⟩
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hle
    omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298, S1c top: `sr2st_cap_of_tally_done` (`ModSr2CapRecMain`)
-/

namespace APSPResearch.Modular.SharedRows

/-- The loop's cap `K = min Kc numJ`. -/
theorem sr2crm_sols_capK {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {Kc : ℕ}
    (hdeg : ∀ v i e, e ∈ inst.E v i → sr2stDeg inst v i e ≤ Kc) (r : Fin (csr.eOff numR)) :
    (sr2crSols csr r).card ≤ sr2cpK Kc numJ := by
  refine le_min (sr2cr_sols_cap csr hdeg r) ?_
  rw [sr2cr_sols_card]
  unfold sr2stDeg
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- `L` total: `lOff k ≤ k · 2^w`. -/
theorem sr2crm_lOff_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) : ∀ x ≤ numR * numJ, csr.lOff x ≤ x * 2 ^ w := by
  intro x
  induction x with
  | zero => intro _; rw [csr.hlOff_zero]; simp
  | succ x ih =>
    intro hx
    have hv : x / numJ < numR := by
      rcases Nat.eq_zero_or_pos numJ with h0 | h0
      · subst h0; simp at hx
      · exact (Nat.div_lt_iff_lt_mul h0).mpr (by omega)
    have hj : x % numJ < numJ := Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos numJ with h0 | h0 <;> [simp [h0] at hx; exact h0])
    have hl := csr.hl_len ⟨x / numJ, hv⟩ ⟨x % numJ, hj⟩
    simp only at hl
    rw [Nat.div_add_mod' x numJ] at hl
    have hm := csr.hlOff_mono x (by omega)
    have := ih (by omega)
    rw [Nat.add_mul, Nat.one_mul]; omega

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
# Shared-rows 2.8532298, S1c top: the setup procedure (`ModSr2CapRecTopSetup`)

`sr2ctpSetupBody`: args `[N, numR, numJ, W2, L_OFF, Kc, SCRATCH, R]`. Reads the spec exponents
`eA, eB, ew` at `SCRATCH + 1, 2, 5`, computes `n = log2 N`, `Ltot = M(L_OFF + numR·numJ)`, calls
the parameter procedures `ParA`, `ParB` on `PAR = SCRATCH + 7` and stores `Ltot` at `PAR + 15`.
The 16 record words are `sr2ctpPar …`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The parameter record `PAR + 0..15`. -/
def sr2ctpPar (n numR numJ W2 R Ltot Kc eA eB ew Q Cp : ℕ) : List ℕ :=
  [sr2cpK Kc numJ, sr2cpM eB ew numJ, 2 ^ sr2cpM eB ew numJ,
    sr2cpSlots numJ (sr2cpM eB ew numJ), sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ),
    2 ^ sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ),
    sr2cpL (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ)) numJ,
    2 ^ (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) - sr2cpM eB ew numJ),
    sr2cpC0 W2 eB,
    sr2cpNR numR (2 ^ (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) - sr2cpM eB ew numJ)) Ltot
      (sr2cpC0 W2 eB),
    sr2cpAmax eA n Q,
    sr2cpNR numR (2 ^ (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) - sr2cpM eB ew numJ)) Ltot
      (sr2cpC0 W2 eB) * sr2cpAmax eA n Q,
    sr2cpMexp Cp (sr2cpL (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ)) numJ),
    sr2cpRounds R (sr2cpK Kc numJ), R * sr2cpK Kc numJ, Ltot]

/-- The setup procedure. -/
def sr2ctpSetupBody (iLog2 iParA iParB : ℕ) : Stmt :=
  .set 8 (M (v 6 +' k 1)) ;; .set 9 (M (v 6 +' k 2)) ;; .set 10 (M (v 6 +' k 5)) ;;
  .call iLog2 [v 0] 11 ;;
  .set 12 (M (v 4 +' v 1 *' v 2)) ;;
  .set 13 (v 6 +' k 7) ;;
  .call iParA [v 2, v 5, v 9, v 10, v 13] 14 ;;
  .call iParB [v 11, v 1, v 3, v 7, v 12, v 8, v 9, v 13] 14 ;;
  .store (v 13 +' k 15) (v 12) ;;
  .set 0 (k 0)

/-- Steps of the setup. -/
def sr2ctpSetupSteps (N numR numJ W2 R Ltot Kc eA eB ew Q Cp : ℕ) : ℕ :=
  srLog2Steps N + sr2cmParASteps numJ Kc eB ew +
    sr2cmParBSteps (Nat.log2 N) numR W2 R Ltot eA eB Q Cp (sr2cpK Kc numJ)
      (sr2cpL (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ)) numJ)
      (2 ^ (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) - sr2cpM eB ew numJ)) + 200

set_option maxHeartbeats 4000000 in
theorem sr2ctpSetup_meets {lim : Limits} {P : Program} {p d iLog2 iParA iParB Q Cp iMin iMax
    iPow2 iDiv iLog4 : ℕ} {μ : ℕ → ℤ} {N numR numJ W2 L_OFF Kc SCRATCH R Ltot eA eB ew : ℕ}
    (hp : P[p]? = some (sr2ctpSetupBody iLog2 iParA iParB))
    (hpA : P[iParA]? = some (sr2cmParABody iMin iMax iLog2 iPow2 iDiv))
    (hpB : P[iParB]? = some (sr2cmParBBody Q Cp iMax iLog2 iPow2 iDiv iLog4))
    (hpMin : P[iMin]? = some sr2cmMinBody) (hpMax : P[iMax]? = some sr2cmMaxBody)
    (hpLog2 : P[iLog2]? = some srLog2Body) (hpPow2 : P[iPow2]? = some srPow2ScalarBody)
    (hpDiv : P[iDiv]? = some srDivNatBody) (hpLog4 : P[iLog4]? = some srLog4Plus1Body)
    (hd : d + 2 < lim.depth) (hQ : 1 ≤ Q) (hCp : 1 ≤ Cp) (hN : 1 ≤ N)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : SCRATCH + 23 ≤ lim.space)
    (hLsp : L_OFF + numR * numJ < lim.space)
    (heA : μ (SCRATCH + 1) = (eA : ℤ)) (heB : μ (SCRATCH + 2) = (eB : ℤ))
    (hew : μ (SCRATCH + 5) = (ew : ℤ)) (hLt : μ (L_OFF + numR * numJ) = (Ltot : ℤ))
    (hwN : ((2 * N + 2 : ℕ) : ℤ) ≤ lim.word) (hwRJ : ((numR * numJ : ℕ) : ℤ) ≤ lim.word)
    (hwJ : ((16 * numJ + 4 : ℕ) : ℤ) ≤ lim.word) (hwe : ((eB + ew + 2 : ℕ) : ℤ) ≤ lim.word)
    (hwB : ((2 ^ sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) : ℕ) : ℤ) ≤ lim.word)
    (hw1 : ((2 ^ eB + W2 + Ltot + Nat.log2 N + Q + 4 : ℕ) : ℤ) ≤ lim.word)
    (hw2 : ((sr2cpNR numR (2 ^ (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ) - sr2cpM eB ew numJ))
      Ltot (sr2cpC0 W2 eB) * sr2cpAmax eA (Nat.log2 N) Q : ℕ) : ℤ) ≤ lim.word)
    (hw3 : ((sr2cpAmax eA (Nat.log2 N) Q + eA + Nat.log2 N + 2 : ℕ) : ℤ) ≤ lim.word)
    (hw4 : ((2 * (Cp * sr2cpL (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ)) numJ *
      sr2cpL (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ)) numJ *
      sr2cpL (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ)) numJ *
      (Nat.log2 (sr2cpL (sr2cpBb (sr2cpM eB ew numJ) (sr2cpK Kc numJ)) numJ) + 2)) + 2 : ℕ) : ℤ)
        ≤ lim.word)
    (hw5 : ((4 * (R * sr2cpK Kc numJ + 1) + 4 : ℕ) : ℤ) ≤ lim.word)
    (hwN0 : ((N + numR + numJ + W2 + Kc + R : ℕ) : ℤ) ≤ lim.word ∧ L_OFF ≤ lim.space ∧
      SCRATCH ≤ lim.space) :
    Meets lim P p d [(N : ℤ), (numR : ℤ), (numJ : ℤ), (W2 : ℤ), (L_OFF : ℤ), (Kc : ℤ),
        (SCRATCH : ℤ), (R : ℤ)] μ (sr2ctpSetupSteps N numR numJ W2 R Ltot Kc eA eB ew Q Cp)
      (fun r μ' => r = 0 ∧
        (∀ i < 16, μ' (SCRATCH + 7 + i) =
          ((sr2ctpPar (Nat.log2 N) numR numJ W2 R Ltot Kc eA eB ew Q Cp).getD i 0 : ℤ)) ∧
        ∀ a, (a < SCRATCH + 7 ∨ SCRATCH + 23 ≤ a) → μ' a = μ a) := by
  obtain ⟨hwN0, hwL0, hwS0⟩ := hwN0
  obtain ⟨K, hK⟩ : ∃ K, K = sr2cpK Kc numJ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = sr2cpM eB ew numJ := ⟨_, rfl⟩
  obtain ⟨Bb, hBb⟩ : ∃ Bb, Bb = sr2cpBb m K := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = sr2cpL Bb numJ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.log2 N := ⟨_, rfl⟩
  have hL2 : 2 ≤ L := by rw [hL]; exact sr2cp_two_le_L _ _
  have hA := sr2cmParA_meets (lim := lim) (μ := μ) (d := d + 1) (numJ := numJ) (Kc := Kc) (eB := eB)
    (ew := ew) (PAR := SCRATCH + 7) hpA hpMin hpMax hpLog2 hpPow2 hpDiv (by omega) hsw (by omega)
    hwJ hwe hwB
  rw [← hK, ← hm, ← hBb, ← hL] at hA
  rw [← hK, ← hm, ← hBb] at hwB hw2
  rw [← hK] at hw5
  rw [← hK, ← hm, ← hBb, ← hL] at hw4
  rw [← hn] at hw1 hw2 hw3
  refine Meets.of_body hp ?_
  unfold sr2ctpSetupBody sr2ctpSetupSteps
  rw [← hK, ← hm, ← hBb, ← hL, ← hn]
  have heA' : μ ((SCRATCH : ℤ) + 1).toNat = (eA : ℤ) := by
    rw [show ((SCRATCH : ℤ) + 1).toNat = SCRATCH + 1 by omega]; exact heA
  have heB' : μ ((SCRATCH : ℤ) + 2).toNat = (eB : ℤ) := by
    rw [show ((SCRATCH : ℤ) + 2).toNat = SCRATCH + 2 by omega]; exact heB
  have hew' : μ ((SCRATCH : ℤ) + 5).toNat = (ew : ℤ) := by
    rw [show ((SCRATCH : ℤ) + 5).toNat = SCRATCH + 5 by omega]; exact hew
  have hRJz : ((numR * numJ : ℕ) : ℤ) = (numR : ℤ) * numJ := by push_cast; ring
  have hLt' : μ ((L_OFF : ℤ) + (numR : ℤ) * numJ).toNat = (Ltot : ℤ) := by
    rw [show ((L_OFF : ℤ) + (numR : ℤ) * numJ).toNat = L_OFF + numR * numJ by
      rw [← hRJz]; omega]; exact hLt
  have hRJn : (0 : ℤ) ≤ (numR : ℤ) * numJ := by positivity
  light_set (eA : ℤ) using heA'
  light_set (eB : ℤ) using heB'
  light_set (ew : ℤ) using hew'
  light_call (srLog2_meets (lim := lim) (n := N) hpLog2 hN hwN)
    using srLog2Steps, srPow2ScalarSteps, srDivNatSteps with r1 μ1 ⟨rfl, rfl⟩
  rw [← hn]
  light_set (Ltot : ℤ) using hLt', hRJz
  light_set ((SCRATCH : ℤ) + 7)
  light_call hA using srLog2Steps with r2 μ2 ⟨rfl, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hApres⟩
  have hB := sr2cmParB_meets (lim := lim) (μ := μ2) (d := d + 1) (n := n) (numR := numR)
    (W2 := W2) (R := R) (Ltot := Ltot) (eA := eA) (eB := eB) (PAR := SCRATCH + 7) (K := K)
    (L := L) (H := 2 ^ (Bb - m)) hpB hpMax hpLog2 hpPow2 hpDiv hpLog4 (by omega) hQ hL2 hCp hsw
    (by omega) hA0 hA6 hA7 hw1 hw2 hw3 hw4 hw5
  light_call hB using srLog2Steps with r3 μ3 ⟨rfl, hB8, hB9, hB10, hB11, hB12, hB13, hB14, hBpres⟩
  light_store (SCRATCH + 7 + 15) (Ltot : ℤ) using srLog2Steps
  light_set (0 : ℤ) using srLog2Steps
  refine ⟨by simp [setLocal, frame], ?_, ?_⟩
  · intro i hi
    have hpres : ∀ j < 8, μ3 (SCRATCH + 7 + j) = μ2 (SCRATCH + 7 + j) := fun j hj =>
      hBpres _ (Or.inl (by omega))
    have hpres0 : μ3 (SCRATCH + 7) = μ2 (SCRATCH + 7) := hBpres _ (Or.inl (by omega))
    interval_cases i <;>
      simp only [Function.update_apply, sr2ctpPar, List.getD_cons_succ, List.getD_cons_zero,
        ← hK, ← hm, ← hBb, ← hL, show ∀ j, SCRATCH + 7 + j = SCRATCH + 7 + 15 ↔ j = 15 from
          fun j => by omega] <;> norm_num
    all_goals first
      | assumption
      | (rw [hpres0]; assumption)
      | (rw [hpres _ (by norm_num)]; assumption)
  · intro a ha
    have hne : a ≠ SCRATCH + 7 + 15 := by omega
    simp only [Function.update_apply, hne, ite_false]
    rw [hBpres a (by omega), hApres a (by omega)]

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
# Shared-rows 2.8532298, S1c top: memory layout and the tally context (`ModSr2CapRecTopLay`)

`sr2ctpLayBody`: args `[PAR, numJ, R, ne]`; reads `Bb, P2B, L, Mexp, R·K` from the record and
stores the addresses `sr2ctpAddr …` at `PAR + 16..28`:
`CTX = PAR + 32`, `KNOWN = CTX + 20 + ne`, `CANDS`, `SIEVE`, `POOL_OUT`, `CHOSEN`, `COLL_ARR`,
`AUX`, `BUCKETS`, `RB`, `COLL_OUT`, `WRK`, and `X4 = 4^Mexp`.

`sr2ctpCtxBody`: args `[PAR, N, numR, numI, numJ, W2, T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL, R]`;
stores the 20 tally context words (`sr2ctCtx` order) at `CTX = M(PAR + 16)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The layout addresses (`PAR + 16 + i`), with `RK = R·K`, `RP = R·2^Bb`, `X2 = 2^M`,
`X4 = 2^(2M)`. -/
def sr2ctpAddr (PAR numJ R ne RK RP Bb L M X2 X4 : ℕ) : List ℕ :=
  [PAR + 32, PAR + 32 + 20 + ne,
    PAR + 32 + 20 + ne + 2 * (RK + RP),
    PAR + 32 + 20 + ne + 2 * (RK + RP) + 2 * X4,
    PAR + 32 + 20 + ne + 2 * (RK + RP) + 2 * X4 + 2 * X2,
    PAR + 32 + 20 + ne + 2 * (RK + RP) + 2 * X4 + 2 * X2 + numJ,
    PAR + 32 + 20 + ne + 2 * (RK + RP) + 2 * X4 + 2 * X2 + numJ + 2 * Bb,
    PAR + 32 + 20 + ne + 2 * (RK + RP) + 2 * X4 + 2 * X2 + numJ + 2 * Bb + X4,
    PAR + 32 + 20 + ne + 2 * (RK + RP) + 2 * X4 + 2 * X2 + numJ + 2 * Bb + X4 +
      (2 * L + 3 * numJ + M),
    PAR + 32 + 20 + ne + 2 * (RK + RP) + 2 * X4 + 2 * X2 + numJ + 2 * Bb + X4 +
      (2 * L + 3 * numJ + M) + 3 * RP,
    PAR + 32 + 20 + ne + 2 * (RK + RP) + 2 * X4 + 2 * X2 + numJ + 2 * Bb + X4 +
      (2 * L + 3 * numJ + M) + 3 * RP + R,
    PAR + 32 + 20 + ne + 2 * (RK + RP) + 2 * X4 + 2 * X2 + numJ + 2 * Bb + X4 +
      (2 * L + 3 * numJ + M) + 3 * RP + R + 1,
    X4]

/-- The layout procedure. -/
def sr2ctpLayBody (iPow2 : ℕ) : Stmt :=
  .set 4 (M (v 0 +' k 12)) ;;
  .call iPow2 [v 4] 5 ;;
  .call iPow2 [v 4 +' v 4] 6 ;;
  .set 7 (v 0 +' k 32) ;;
  .set 8 (v 7 +' k 20 +' v 3) ;;
  .set 9 (v 8 +' k 2 *' (M (v 0 +' k 14) +' v 2 *' M (v 0 +' k 5))) ;;
  .set 10 (v 9 +' k 2 *' v 6) ;;
  .set 11 (v 10 +' k 2 *' v 5) ;;
  .set 12 (v 11 +' v 1) ;;
  .set 13 (v 12 +' k 2 *' M (v 0 +' k 4)) ;;
  .set 14 (v 13 +' v 6) ;;
  .set 15 (v 14 +' (k 2 *' M (v 0 +' k 6) +' k 3 *' v 1 +' v 4)) ;;
  .set 16 (v 15 +' k 3 *' (v 2 *' M (v 0 +' k 5))) ;;
  .set 17 (v 16 +' v 2) ;;
  .set 18 (v 17 +' k 1) ;;
  .store (v 0 +' k 16) (v 7) ;; .store (v 0 +' k 17) (v 8) ;; .store (v 0 +' k 18) (v 9) ;;
  .store (v 0 +' k 19) (v 10) ;; .store (v 0 +' k 20) (v 11) ;; .store (v 0 +' k 21) (v 12) ;;
  .store (v 0 +' k 22) (v 13) ;; .store (v 0 +' k 23) (v 14) ;; .store (v 0 +' k 24) (v 15) ;;
  .store (v 0 +' k 25) (v 16) ;; .store (v 0 +' k 26) (v 17) ;; .store (v 0 +' k 27) (v 18) ;;
  .store (v 0 +' k 28) (v 6) ;;
  .set 0 (k 0)

def sr2ctpLaySteps (M : ℕ) : ℕ := srPow2ScalarSteps M + srPow2ScalarSteps (M + M) + 400

set_option maxHeartbeats 8000000 in
theorem sr2ctpLay_meets {lim : Limits} {P : Program} {p d iPow2 : ℕ} {μ : ℕ → ℤ}
    {PAR numJ R ne RK RP P2 Bb L M X2 X4 : ℕ}
    (hp : P[p]? = some (sr2ctpLayBody iPow2)) (hpPow2 : P[iPow2]? = some srPow2ScalarBody)
    (hd : d < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hBb : μ (PAR + 4) = (Bb : ℤ)) (hP2B : μ (PAR + 5) = (P2 : ℤ))
    (hL : μ (PAR + 6) = (L : ℤ)) (hM : μ (PAR + 12) = (M : ℤ))
    (hRK : μ (PAR + 14) = (RK : ℤ)) (hRP : R * P2 = RP) (hX2 : X2 = 2 ^ M)
    (hX4 : X4 = 2 ^ (M + M))
    (hsp : (sr2ctpAddr PAR numJ R ne RK RP Bb L M X2 X4).getD 11 0 + 1 ≤ lim.space)
    (hwX : (X4 : ℤ) ≤ lim.word) :
    Meets lim P p d [(PAR : ℤ), (numJ : ℤ), (R : ℤ), (ne : ℤ)] μ (sr2ctpLaySteps M)
      (fun r μ' => r = 0 ∧
        (∀ i < 13, μ' (PAR + 16 + i) =
          ((sr2ctpAddr PAR numJ R ne RK RP Bb L M X2 X4).getD i 0 : ℤ)) ∧
        ∀ a, (a < PAR + 16 ∨ PAR + 29 ≤ a) → μ' a = μ a) := by
  simp only [sr2ctpAddr, List.getD_cons_succ, List.getD_cons_zero] at hsp
  have hM2 : X2 ≤ X4 := by rw [hX2, hX4]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hMlt : M < X2 := by rw [hX2]; exact Nat.lt_two_pow_self
  have hRPz : (R : ℤ) * (P2 : ℤ) = (RP : ℤ) := by rw [← hRP]; push_cast; ring
  have hBb' : μ ((PAR : ℤ) + 4).toNat = (Bb : ℤ) := by
    rw [show ((PAR : ℤ) + 4).toNat = PAR + 4 by omega]; exact hBb
  have hP2B' : μ ((PAR : ℤ) + 5).toNat = (P2 : ℤ) := by
    rw [show ((PAR : ℤ) + 5).toNat = PAR + 5 by omega]; exact hP2B
  have hL' : μ ((PAR : ℤ) + 6).toNat = (L : ℤ) := by
    rw [show ((PAR : ℤ) + 6).toNat = PAR + 6 by omega]; exact hL
  have hM' : μ ((PAR : ℤ) + 12).toNat = (M : ℤ) := by
    rw [show ((PAR : ℤ) + 12).toNat = PAR + 12 by omega]; exact hM
  have hRK' : μ ((PAR : ℤ) + 14).toNat = (RK : ℤ) := by
    rw [show ((PAR : ℤ) + 14).toNat = PAR + 14 by omega]; exact hRK
  refine Meets.of_body hp ?_
  unfold sr2ctpLayBody sr2ctpLaySteps
  light_set (M : ℤ) using hM'
  light_call (srPow2Scalar_meets (lim := lim) (e := M) hpPow2
    (by rw [← hX2]; exact le_trans (by exact_mod_cast hM2) hwX))
    using srPow2ScalarSteps with r1 μ1 ⟨rfl, rfl⟩
  light_call (srPow2Scalar_meets (lim := lim) (e := M + M) hpPow2 (by rw [← hX4]; exact hwX))
    using srPow2ScalarSteps with r2 μ2 ⟨rfl, rfl⟩
  rw [← hX4, ← hX2]
  obtain ⟨A0, hA0⟩ : ∃ x, x = PAR + 32 := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ x, x = A0 + 20 + ne := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ x, x = A1 + 2 * (RK + RP) := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ x, x = A2 + 2 * X4 := ⟨_, rfl⟩
  obtain ⟨A4, hA4⟩ : ∃ x, x = A3 + 2 * X2 := ⟨_, rfl⟩
  obtain ⟨A5, hA5⟩ : ∃ x, x = A4 + numJ := ⟨_, rfl⟩
  obtain ⟨A6, hA6⟩ : ∃ x, x = A5 + 2 * Bb := ⟨_, rfl⟩
  obtain ⟨A7, hA7⟩ : ∃ x, x = A6 + X4 := ⟨_, rfl⟩
  obtain ⟨A8, hA8⟩ : ∃ x, x = A7 + (2 * L + 3 * numJ + M) := ⟨_, rfl⟩
  obtain ⟨A9, hA9⟩ : ∃ x, x = A8 + 3 * RP := ⟨_, rfl⟩
  obtain ⟨A10, hA10⟩ : ∃ x, x = A9 + R := ⟨_, rfl⟩
  obtain ⟨A11, hA11⟩ : ∃ x, x = A10 + 1 := ⟨_, rfl⟩
  have hA11s : A11 ≤ lim.space := by omega
  light_set (A0 : ℤ)
  light_set (A1 : ℤ)
  light_set (A2 : ℤ) using hRK', hP2B', hRPz
  light_set (A3 : ℤ)
  light_set (A4 : ℤ)
  light_set (A5 : ℤ)
  light_set (A6 : ℤ) using hBb'
  light_set (A7 : ℤ)
  light_set (A8 : ℤ) using hL'
  light_set (A9 : ℤ) using hP2B', hRPz
  light_set (A10 : ℤ)
  light_set (A11 : ℤ)
  light_store (PAR + 16) (A0 : ℤ)
  light_store (PAR + 17) (A1 : ℤ)
  light_store (PAR + 18) (A2 : ℤ)
  light_store (PAR + 19) (A3 : ℤ)
  light_store (PAR + 20) (A4 : ℤ)
  light_store (PAR + 21) (A5 : ℤ)
  light_store (PAR + 22) (A6 : ℤ)
  light_store (PAR + 23) (A7 : ℤ)
  light_store (PAR + 24) (A8 : ℤ)
  light_store (PAR + 25) (A9 : ℤ)
  light_store (PAR + 26) (A10 : ℤ)
  light_store (PAR + 27) (A11 : ℤ)
  light_store (PAR + 28) (X4 : ℤ)
  light_set (0 : ℤ) using srPow2ScalarSteps
  refine ⟨by simp [setLocal, frame], ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp [sr2ctpAddr, Function.update_apply, hA0, hA1, hA2, hA3, hA4, hA5,
      hA6, hA7, hA8, hA9, hA10, hA11] <;> omega
  · intro a ha
    simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]

/-! ## The tally context -/

/-- The tally context words (the order of `sr2ctCtx` in `ModSr2CapRecTallyTop`). -/
def sr2ctpCtxL (N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax
    EMAX : ℕ) : List ℤ :=
  [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), (W2 : ℤ), (T_TAB : ℤ), (E_OFF : ℤ), (E_I : ℤ),
    (E_D : ℤ), (L_OFF : ℤ), (L_VAL : ℤ), (R : ℤ), (Ltot : ℤ), (Mx : ℤ), (SLOTS : ℤ), (P2B : ℤ),
    (WRK : ℤ), (C0 : ℤ), (NRmax : ℤ), (EMAX : ℤ)]

/-- Stores the 20 context words at `CTX = M(PAR + 16)`. -/
def sr2ctpCtxBody : Stmt :=
  .set 13 (M (v 0 +' k 16)) ;;
  .set 14 (M (v 0 +' k 15)) ;; .set 15 (M (v 0 +' k 2)) ;; .set 16 (M (v 0 +' k 3)) ;;
  .set 17 (M (v 0 +' k 5)) ;; .set 18 (M (v 0 +' k 27)) ;; .set 19 (M (v 0 +' k 8)) ;;
  .set 20 (M (v 0 +' k 9)) ;; .set 21 (M (v 0 +' k 11)) ;;
  .store (v 13) (v 1) ;; .store (v 13 +' k 1) (v 2) ;; .store (v 13 +' k 2) (v 3) ;;
  .store (v 13 +' k 3) (v 4) ;; .store (v 13 +' k 4) (v 5) ;; .store (v 13 +' k 5) (v 6) ;;
  .store (v 13 +' k 6) (v 7) ;; .store (v 13 +' k 7) (v 8) ;; .store (v 13 +' k 8) (v 9) ;;
  .store (v 13 +' k 9) (v 10) ;; .store (v 13 +' k 10) (v 11) ;; .store (v 13 +' k 11) (v 12) ;;
  .store (v 13 +' k 12) (v 14) ;; .store (v 13 +' k 13) (v 15) ;; .store (v 13 +' k 14) (v 16) ;;
  .store (v 13 +' k 15) (v 17) ;; .store (v 13 +' k 16) (v 18) ;; .store (v 13 +' k 17) (v 19) ;;
  .store (v 13 +' k 18) (v 20) ;; .store (v 13 +' k 19) (v 21) ;;
  .set 0 (k 0)

set_option maxHeartbeats 8000000 in
theorem sr2ctpCtx_meets {lim : Limits} {P : Program} {p d : ℕ} {μ : ℕ → ℤ}
    {PAR N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax
      EMAX CTX : ℕ}
    (hp : P[p]? = some sr2ctpCtxBody) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hCTX : μ (PAR + 16) = (CTX : ℤ)) (hLt : μ (PAR + 15) = (Ltot : ℤ))
    (hMx : μ (PAR + 2) = (Mx : ℤ)) (hSL : μ (PAR + 3) = (SLOTS : ℤ))
    (hP2B : μ (PAR + 5) = (P2B : ℤ)) (hWRK : μ (PAR + 27) = (WRK : ℤ))
    (hC0 : μ (PAR + 8) = (C0 : ℤ)) (hNR : μ (PAR + 9) = (NRmax : ℤ))
    (hEM : μ (PAR + 11) = (EMAX : ℤ))
    (hsp1 : PAR + 28 ≤ lim.space) (hsp : CTX + 20 ≤ lim.space)
    (hw : ((N + numR + numI + numJ + W2 + R : ℕ) : ℤ) ≤ lim.word ∧ T_TAB ≤ lim.space ∧
      E_OFF ≤ lim.space ∧ E_I ≤ lim.space ∧ E_D ≤ lim.space ∧ L_OFF ≤ lim.space ∧
      L_VAL ≤ lim.space) :
    Meets lim P p d [(PAR : ℤ), (N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), (W2 : ℤ), (T_TAB : ℤ),
        (E_OFF : ℤ), (E_I : ℤ), (E_D : ℤ), (L_OFF : ℤ), (L_VAL : ℤ), (R : ℤ)] μ 400
      (fun r μ' => r = 0 ∧
        (∀ i < 20, μ' (CTX + i) = (sr2ctpCtxL N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R
          Ltot Mx SLOTS P2B WRK C0 NRmax EMAX).getD i 0) ∧
        ∀ a, (a < CTX ∨ CTX + 20 ≤ a) → μ' a = μ a) := by
  obtain ⟨hw, hwT, hwEO, hwEI, hwED, hwLO, hwLV⟩ := hw
  have hCTX' : μ ((PAR : ℤ) + 16).toNat = (CTX : ℤ) := by rw [show ((PAR : ℤ) + 16).toNat = PAR + 16 by omega]; exact hCTX
  have hLt' : μ ((PAR : ℤ) + 15).toNat = (Ltot : ℤ) := by rw [show ((PAR : ℤ) + 15).toNat = PAR + 15 by omega]; exact hLt
  have hMx' : μ ((PAR : ℤ) + 2).toNat = (Mx : ℤ) := by rw [show ((PAR : ℤ) + 2).toNat = PAR + 2 by omega]; exact hMx
  have hSL' : μ ((PAR : ℤ) + 3).toNat = (SLOTS : ℤ) := by rw [show ((PAR : ℤ) + 3).toNat = PAR + 3 by omega]; exact hSL
  have hP2B' : μ ((PAR : ℤ) + 5).toNat = (P2B : ℤ) := by rw [show ((PAR : ℤ) + 5).toNat = PAR + 5 by omega]; exact hP2B
  have hWRK' : μ ((PAR : ℤ) + 27).toNat = (WRK : ℤ) := by rw [show ((PAR : ℤ) + 27).toNat = PAR + 27 by omega]; exact hWRK
  have hC0' : μ ((PAR : ℤ) + 8).toNat = (C0 : ℤ) := by rw [show ((PAR : ℤ) + 8).toNat = PAR + 8 by omega]; exact hC0
  have hNR' : μ ((PAR : ℤ) + 9).toNat = (NRmax : ℤ) := by rw [show ((PAR : ℤ) + 9).toNat = PAR + 9 by omega]; exact hNR
  have hEM' : μ ((PAR : ℤ) + 11).toNat = (EMAX : ℤ) := by rw [show ((PAR : ℤ) + 11).toNat = PAR + 11 by omega]; exact hEM
  refine Meets.of_body hp ?_
  unfold sr2ctpCtxBody
  light_set (CTX : ℤ) using hCTX'
  light_set (Ltot : ℤ) using hLt'
  light_set (Mx : ℤ) using hMx'
  light_set (SLOTS : ℤ) using hSL'
  light_set (P2B : ℤ) using hP2B'
  light_set (WRK : ℤ) using hWRK'
  light_set (C0 : ℤ) using hC0'
  light_set (NRmax : ℤ) using hNR'
  light_set (EMAX : ℤ) using hEM'
  light_store CTX (N : ℤ)
  light_store (CTX + 1) (numR : ℤ)
  light_store (CTX + 2) (numI : ℤ)
  light_store (CTX + 3) (numJ : ℤ)
  light_store (CTX + 4) (W2 : ℤ)
  light_store (CTX + 5) (T_TAB : ℤ)
  light_store (CTX + 6) (E_OFF : ℤ)
  light_store (CTX + 7) (E_I : ℤ)
  light_store (CTX + 8) (E_D : ℤ)
  light_store (CTX + 9) (L_OFF : ℤ)
  light_store (CTX + 10) (L_VAL : ℤ)
  light_store (CTX + 11) (R : ℤ)
  light_store (CTX + 12) (Ltot : ℤ)
  light_store (CTX + 13) (Mx : ℤ)
  light_store (CTX + 14) (SLOTS : ℤ)
  light_store (CTX + 15) (P2B : ℤ)
  light_store (CTX + 16) (WRK : ℤ)
  light_store (CTX + 17) (C0 : ℤ)
  light_store (CTX + 18) (NRmax : ℤ)
  light_store (CTX + 19) (EMAX : ℤ)
  light_set (0 : ℤ)
  refine ⟨by simp [setLocal, frame], ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp [sr2ctpCtxL, Function.update_apply]
  · intro a ha
    simp only [Function.update_apply]
    repeat rw [if_neg (by omega)]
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
# Shared-rows 2.8532298, S1c top: the region facts of the layout (`ModSr2CapRecTopRegs`)

From the address equations of `sr2ctpAddr` (with `PAR = SCRATCH + 7`): the
`SrOracleFreeBitLayout` of the recovery loop, its extra disjointness premises, and the region
premise `hreg` of `sr2crLoop_meets`, for the tally regions `sr2ctpStatic`/`sr2ctpOut` (copies of
`sr2ctStatic`/`sr2ctOut` of `ModSr2CapRecTallyTop`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Cells the tally reads from the loop's static memory (= `sr2ctStatic`). -/
def sr2ctpStatic {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (CTX ne : ℕ) (csr : SrListCsr inst μ) (a : ℕ) : Prop :=
  (CTX ≤ a ∧ a < CTX + 20 + ne) ∨ sr2stIn csr a

/-- Cells the tally may change (= `sr2ctOut`). -/
def sr2ctpOut (WRK BUCKETS R P2B : ℕ) (a : ℕ) : Prop :=
  WRK ≤ a ∨ (BUCKETS ≤ a ∧ a < BUCKETS + 3 * (R * P2B))

/-- The address equations. -/
structure Sr2ctpAddrEq (SCRATCH numJ R ne RK RP Bb L M X2 X4 : ℕ)
    (CTX KNOWN CANDS SIEVE POOL CH CA AUX BK RB CO WRK : ℕ) : Prop where
  e0 : CTX = SCRATCH + 7 + 32
  e1 : KNOWN = CTX + 20 + ne
  e2 : CANDS = KNOWN + 2 * (RK + RP)
  e3 : SIEVE = CANDS + 2 * X4
  e4 : POOL = SIEVE + 2 * X2
  e5 : CH = POOL + numJ
  e6 : CA = CH + 2 * Bb
  e7 : AUX = CA + X4
  e8 : BK = AUX + (2 * L + 3 * numJ + M)
  e9 : RB = BK + 3 * RP
  e10 : CO = RB + R
  e11 : WRK = CO + 1

set_option maxHeartbeats 4000000 in
theorem sr2ctp_layout {lim : Limits} {SCRATCH numJ R ne RK RP Bb L M X2 X4 C : ℕ}
    {CTX KNOWN CANDS SIEVE POOL CH CA AUX BK RB CO WRK : ℕ} {static : ℕ → Prop}
    (E : Sr2ctpAddrEq SCRATCH numJ R ne RK RP Bb L M X2 X4 CTX KNOWN CANDS SIEVE POOL CH CA AUX BK
      RB CO WRK)
    (hRP : RP = R * 2 ^ Bb) (hC : C ≤ X4) (hsp : WRK ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwL : ((2 * 2 ^ L + 1 : ℕ) : ℤ) ≤ lim.word)
    (hwM : ((2 ^ M : ℕ) : ℤ) ≤ lim.word)
    (hst : ∀ a, static a → a < SCRATCH ∨ (CTX ≤ a ∧ a < CTX + 20 + ne)) :
    SrOracleFreeBitLayout lim numJ L Bb R C M (RK + RP) KNOWN CANDS POOL CH CA BK CTX AUX static
      (sr2ctpOut WRK BK R (2 ^ Bb)) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := E
  subst hRP
  have hmax : max L M ≤ 2 * L + M := by omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, hsw, hwL, hwM,
    fun a ha => Or.inr ha, by omega, by omega, by omega, ?_⟩
  intro _ _ _ _ _ _ a

  have h1 := hst a
  unfold sr2ctpOut
  by_cases hs : static a
  · have h2 := h1 hs
    simp only [hs, true_and]
    omega
  · simp only [hs, false_and, not_false_eq_true, true_and]
    omega

set_option maxHeartbeats 4000000 in
/-- The other region premises of `sr2crLoop_meets` and `sr2crCore_meets`. -/
theorem sr2ctp_regs {lim : Limits} {SCRATCH numJ R ne RK RP Bb L M X2 X4 C : ℕ}
    {CTX KNOWN CANDS SIEVE POOL CH CA AUX BK RB CO WRK : ℕ} {static : ℕ → Prop}
    (E : Sr2ctpAddrEq SCRATCH numJ R ne RK RP Bb L M X2 X4 CTX KNOWN CANDS SIEVE POOL CH CA AUX BK
      RB CO WRK)
    (hRP : RP = R * 2 ^ Bb) (hC : C ≤ X4) (hsp : WRK ≤ lim.space)
    (hst : ∀ a, static a → a < SCRATCH ∨ (CTX ≤ a ∧ a < CTX + 20 + ne)) :
    CO < lim.space ∧ ¬ static CO ∧
    (∀ a, KNOWN ≤ a ∧ a < KNOWN + 2 * (RK + R * 2 ^ Bb) → ¬ static a) ∧
    (KNOWN + 2 * (RK + R * 2 ^ Bb) ≤ CANDS ∨ CANDS + 2 * C ≤ KNOWN) ∧
    (CO < KNOWN ∨ KNOWN + 2 * (RK + R * 2 ^ Bb) ≤ CO) ∧
    (CO < CANDS ∨ CANDS + 2 * C ≤ CO) ∧
    (POOL + numJ ≤ BK ∨ BK + 3 * (R * 2 ^ Bb) ≤ POOL) ∧
    (∀ a, (a < SCRATCH ∨ (RB ≤ a ∧ a < RB + R)) →
      (a < KNOWN ∨ KNOWN + 2 * (RK + R * 2 ^ Bb) ≤ a) ∧
      (a < POOL ∨ POOL + numJ ≤ a) ∧ (a < CH ∨ CH + 2 * Bb ≤ a) ∧
      (a < CA ∨ CA + C ≤ a) ∧ (a < AUX ∨ AUX + (L + 3 * numJ + max L M) ≤ a) ∧
      ¬ sr2ctpOut WRK BK R (2 ^ Bb) a ∧ a ≠ CO) ∧
    SCRATCH ≤ KNOWN ∧ SCRATCH ≤ RB ∧ KNOWN + 2 * (RK + R * 2 ^ Bb) ≤ lim.space ∧
    RB + R ≤ lim.space ∧ KNOWN + 2 * (RK + R * 2 ^ Bb) ≤ RB := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := E
  subst hRP
  have hmax : max L M ≤ 2 * L + M := by omega
  refine ⟨by omega, fun h => by have := hst _ h; omega, fun a ha h => by have := hst _ h; omega,
    by omega, by omega, by omega, by omega, fun a ha => ?_, by omega, by omega, by omega, by omega,
    by omega⟩
  unfold sr2ctpOut
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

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
# Shared-rows 2.8532298, S1c step 2: the tally wrapper (`ModSr2CapRecTally`)

`sr2ctBody` serves the recovery loop's tally (`Sr2crTallySpec`) for the reads of a capped
instance, by one call of the Sr2 tally (`Sr2TallyRate`) per loop tally call:
1. pool tables: `QT[a] = a / Mx`, `RT[a] = a mod Mx` (`a < nP`), `BM[b] = b mod nP` (`b < Mx`),
   `QJ[j] = j / nP`, `R2[q] = q mod K2`;
2. virtual pools `POOL[j] = π j` and groups `HS[j] = hs j` (`sr2ctPiBody`);
3. the chunk planner (`Sr2ctPlanHyp`): split records `(v, lo, hi, h)`;
4. the split CSR (`sr2crSplitE/L`), the Sr2 tally with `Mx = 2^m` pools (`Sr2ctTalHyp`);
5. the scatter targets `TG` of the virtual reads, the initial buckets, the scatter-add.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## 1. Contracts -/

/-- The solution names of read `r` of a list instance. -/
def sr2ctSols {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (r : Fin (csr.eOff numR)) : Finset ℕ :=
  ((Finset.univ : Finset (Fin numJ)).filter fun j => ∃ v : Fin numR,
    csr.eOff v.val ≤ r.val ∧ r.val < csr.eOff (v.val + 1) ∧
      inst.T (csr.eI r.val) j - csr.eD r.val ∈ inst.L v j).image Fin.val

/-- The Sr2 tally at fixed `N`, `es`, with `2^m` pools: the first conjunct of `Sr2TallyRate`,
specialised to a program `Prog = P ++ R`. -/
def Sr2ctTalHyp (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) (lim : Limits) (Prog : Program)
    (iT Tt : ℕ) (need : List ℕ → Need) (numI numJ w m : ℕ) : Prop :=
  ∀ (dp numR' : ℕ) (inst' : SrListInst numR' numI numJ w) (μ : ℕ → ℤ) (csr' : SrListCsr inst' μ)
    (π : Fin numJ → Fin (2 ^ m)) (POOL SLOTS BUCKETS SCRATCH : ℕ),
    Sr2TallyPre S η N es inst' μ csr' lim π POOL SLOTS BUCKETS SCRATCH →
    (need [N, numR', numI, numJ, 2 ^ w]).Ok lim SCRATCH dp →
    Meets lim Prog iT dp
      ([(N : ℤ), (numR' : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr' ++
        [((2 ^ m : ℕ) : ℤ), (POOL : ℤ), (SLOTS : ℤ), (BUCKETS : ℤ), (SCRATCH : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ))) μ Tt
      (fun _ μ' =>
        (∀ (v : Fin numR') (p : ℕ), csr'.eOff v.val ≤ p → p < csr'.eOff (v.val + 1) →
          ∀ a : Fin (2 ^ m), Sr2Buckets μ' BUCKETS (2 ^ m) p a.val
            (sr2stCnt inst' π v (csr'.eI p) (csr'.eD p) a)
            (sr2stSum inst' π v (csr'.eI p) (csr'.eD p) a)) ∧
        ∀ a < SCRATCH, (a < BUCKETS ∨ BUCKETS + 3 * (csr'.eOff numR' * 2 ^ m) ≤ a) → μ' a = μ a)


/-! ## 2. Helpers -/

/-- Transport a CSR along a memory change that keeps its regions. -/
def sr2ctCsrMove {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ}
    (csr : SrListCsr inst μ) (h : ∀ a, sr2stIn csr a → μ' a = μ a) : SrListCsr inst μ' where
  T_TAB := csr.T_TAB
  E_OFF := csr.E_OFF
  E_I := csr.E_I
  E_D := csr.E_D
  L_OFF := csr.L_OFF
  L_VAL := csr.L_VAL
  eOff := csr.eOff
  eI := csr.eI
  eD := csr.eD
  lOff := csr.lOff
  hT := fun i j => by
    rw [h _ (Or.inl ⟨by omega, by have := sr2cr_lt_mul i.isLt j.isLt; omega⟩)]
    exact csr.hT i j
  heOff_zero := csr.heOff_zero
  heOff_mono := csr.heOff_mono
  heOff_mem := fun v hv => by
    rw [h _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact csr.heOff_mem v hv
  he_mem := fun p hp => by
    rw [h _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))),
      h _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]
    exact csr.he_mem p hp
  he_sound := csr.he_sound
  he_nodup := csr.he_nodup
  he_complete := csr.he_complete
  hlOff_zero := csr.hlOff_zero
  hlOff_mono := csr.hlOff_mono
  hlOff_mem := fun idx hidx => by
    rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))]
    exact csr.hlOff_mem idx hidx
  hl_len := csr.hl_len
  hl_sorted := fun v j p₁ p₂ h1 h2 h3 => by
    have hm := sr2cr_lOff_mono csr (show v.val * numJ + j.val + 1 ≤ numR * numJ from
      by have := sr2cr_lt_mul v.isLt j.isLt; omega) le_rfl
    rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))),
      h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
    exact csr.hl_sorted v j p₁ p₂ h1 h2 h3
  hl_mem_iff := fun v j l => by
    have hm := sr2cr_lOff_mono csr (show v.val * numJ + j.val + 1 ≤ numR * numJ from
      by have := sr2cr_lt_mul v.isLt j.isLt; omega) le_rfl
    rw [csr.hl_mem_iff v j l]
    constructor
    · rintro ⟨p, h1, h2, h3⟩
      exact ⟨p, h1, h2, by
        rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]; exact h3⟩
    · rintro ⟨p, h1, h2, h3⟩
      exact ⟨p, h1, h2, by
        rw [h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))] at h3; exact h3⟩

/-- The `es` arguments, loaded from `CTX + 20 + q` (`CTX` in local `x`). -/
def sr2ctEsArgs (x ne : ℕ) : List Expr := (List.range ne).map fun q => M (v x +' k (20 + q))

theorem sr2ctEsArgs_val {lim : Limits} {loc μ : ℕ → ℤ} {x CTX : ℕ} (es : List ℕ)
    (hx : loc x = (CTX : ℤ)) (hm : ∀ q (hq : q < es.length), μ (CTX + 20 + q) = (es[q] : ℤ))
    (hsp : CTX + 20 + es.length ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    (∀ e ∈ sr2ctEsArgs x es.length, e.Safe lim ⟨loc, μ⟩) ∧
      (sr2ctEsArgs x es.length).map (·.val ⟨loc, μ⟩) = es.map (fun e : ℕ => (e : ℤ)) := by
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [sr2ctEsArgs, List.mem_map, List.mem_range] at he
    obtain ⟨q, hq, rfl⟩ := he
    simp only [Expr.Safe, Expr.val, Op.eval, hx, Limits.Addr, abs_le]
    refine ⟨⟨trivial, by push_cast; omega, by omega, by omega⟩, by omega, by omega⟩
  · apply List.ext_getElem (by simp [sr2ctEsArgs])
    intro q h1 h2
    simp only [sr2ctEsArgs, List.getElem_map, List.getElem_range, Expr.val, Op.eval, hx]
    rw [show ((CTX : ℤ) + ((20 + q : ℕ) : ℤ)).toNat = CTX + 20 + q by omega]
    exact hm q (by simpa using h2)

theorem sr2ctEsArgs_cost (x ne : ℕ) : ((sr2ctEsArgs x ne).map Expr.cost).sum = 4 * ne := by
  induction ne with
  | zero => simp [sr2ctEsArgs]
  | succ n ih =>
    simp only [sr2ctEsArgs, List.range_succ, List.map_append, List.sum_append] at ih ⊢
    rw [ih]; simp [Expr.cost]; ring

/-! ## 3. Layout of the scratch region -/

/-- The scratch layout above `WRK` (regions in order). -/
structure Sr2ctLay (WRK P2B Mx numJ NRmax EMAX Ltot W2 R : ℕ)
    (QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR SCR : ℕ) : Prop where
  e1 : QT = WRK
  e2 : RT = QT + P2B
  e3 : BMQ = RT + P2B
  e4 : BM = BMQ + Mx
  e5 : QJ = BM + Mx
  e6 : QJR = QJ + numJ
  e7 : R2Q = QJR + numJ
  e8 : R2 = R2Q + numJ
  e9 : HS = R2 + numJ
  e10 : POOL = HS + numJ
  e11 : ROWS = POOL + numJ
  e12 : EO = ROWS + 4 * NRmax
  e13 : EI = EO + NRmax + 1
  e14 : ED = EI + EMAX
  e15 : LO = ED + EMAX
  e16 : LV = LO + NRmax * numJ + 1
  e17 : BK = LV + Ltot + 2 * W2
  e18 : TG = BK + 3 * EMAX * Mx
  e19 : QQ = TG + EMAX
  e20 : RR = QQ + EMAX * Mx
  e21 : QX = RR + EMAX * Mx
  e22 : QXR = QX + R * P2B
  e23 : SCR = QXR + R * P2B

/-- The tally scratch pointer. -/
def sr2ctScr (WRK P2B Mx numJ NRmax EMAX Ltot W2 R : ℕ) : ℕ :=
  WRK + P2B + P2B + Mx + Mx + numJ + numJ + numJ + numJ + numJ + numJ + 4 * NRmax + NRmax + 1 +
    EMAX + EMAX + NRmax * numJ + 1 + Ltot + 2 * W2 + 3 * EMAX * Mx + EMAX + EMAX * Mx +
    EMAX * Mx + R * P2B + R * P2B

/-! ## 4. The worker -/

/-! Worker args (`0..43`): `0 nP, 1 POOL_IN, 2 BUCKETS, 3 Mx, 4 K2, 5 H, 6 N, 7 numR, 8 numI,
9 numJ, 10 2^w, 11 T_TAB, 12 E_OFF, 13 E_I, 14 E_D, 15 L_OFF, 16 L_VAL, 17 R, 18 SLOTS, 19 C0,
20 QT, 21 RT, 22 BMQ, 23 BM, 24 QJ, 25 QJR, 26 R2Q, 27 R2, 28 HS, 29 POOL, 30 ROWS, 31 EO, 32 EI,
33 ED, 34 LO, 35 LV, 36 BK, 37 TG, 38 QQ, 39 RR, 40 QX, 41 QXR, 42 SCR, 43 CTX`. Locals:
`44 nR'`, `45` virtual reads, `46` junk, `47` the tally's result. -/

/-- Part 1: tables and virtual pools. -/
def sr2ctW1 (iDM iPi : ℕ) : Stmt :=
  .call iDM [v 0, v 3, v 20, v 21] 46 ;;
  .call iDM [v 3, v 0, v 22, v 23] 46 ;;
  .call iDM [v 9, v 0, v 24, v 25] 46 ;;
  .call iDM [v 9, v 4, v 26, v 27] 46 ;;
  .call iPi [v 9, v 0, v 1, v 20, v 21, v 24, v 27, v 28, v 29] 46

/-- Part 2: planner, split CSR, Sr2 tally. -/
def sr2ctW2 (ne iPlan iSE iSL iT : ℕ) : Stmt :=
  .call iPlan [v 7, v 9, v 15, v 19, v 30, v 28, v 5] 44 ;;
  .call iSE [v 44, v 30, v 12, v 13, v 14, v 31, v 32, v 33] 45 ;;
  .call iSL [v 44, v 30, v 15, v 16, v 28, v 34, v 35, v 9] 46 ;;
  .call iT ([v 6, v 44, v 8, v 9, v 10, v 11, v 31, v 32, v 33, v 34, v 35, v 3, v 29, v 18,
    v 36, v 42] ++ sr2ctEsArgs 43 ne) 47

/-- Part 3: scatter back to the original reads. -/
def sr2ctW3 (iDM iTg iInit iScat : ℕ) : Stmt :=
  .call iTg [v 44, v 30, v 12, v 37, k 3 *' v 0, k 3 *' v 3] 46 ;;
  .call iDM [v 45 *' v 3, v 3, v 38, v 39] 46 ;;
  .call iDM [v 17 *' v 0, v 0, v 40, v 41] 46 ;;
  .call iInit [v 17 *' v 0, v 40, v 2] 46 ;;
  .call iScat [v 45 *' v 3, v 38, v 39, v 37, v 23, v 36, v 2] 46 ;;
  .set 0 (k 0)

def sr2ctWorkBody (ne iDM iPi iPlan iSE iSL iT iTg iInit iScat : ℕ) : Stmt :=
  sr2ctW1 iDM iPi ;; (sr2ctW2 ne iPlan iSE iSL iT ;; sr2ctW3 iDM iTg iInit iScat)

/-- The worker arguments. -/
def sr2ctWArgs (nP POOL_IN BUCKETS Mx K2 H N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R
    SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR SCR
    CTX : ℕ) : List ℤ :=
  [(nP : ℤ), (POOL_IN : ℤ), (BUCKETS : ℤ), (Mx : ℤ), (K2 : ℤ), (H : ℤ), (N : ℤ), (numR : ℤ),
    (numI : ℤ), (numJ : ℤ), (W2 : ℤ), (T_TAB : ℤ), (E_OFF : ℤ), (E_I : ℤ), (E_D : ℤ), (L_OFF : ℤ),
    (L_VAL : ℤ), (R : ℤ), (SLOTS : ℤ), (C0 : ℤ), (QT : ℤ), (RT : ℤ), (BMQ : ℤ), (BM : ℤ), (QJ : ℤ),
    (QJR : ℤ), (R2Q : ℤ), (R2 : ℤ), (HS : ℤ), (POOL : ℤ), (ROWS : ℤ), (EO : ℤ), (EI : ℤ), (ED : ℤ),
    (LO : ℤ), (LV : ℤ), (BK : ℤ), (TG : ℤ), (QQ : ℤ), (RR : ℤ), (QX : ℤ), (QXR : ℤ), (SCR : ℤ),
    (CTX : ℤ)]

/-! ## 5. Part 1 -/

set_option maxHeartbeats 4000000 in
theorem sr2ctW1_ends {lim : Limits} {P : Program} {d iDM iPi : ℕ} {μ : ℕ → ℤ}
    {nP POOL_IN BUCKETS Mx K2 H N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R
      SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR SCR
      CTX WRK P2B NRmax EMAX Ltot : ℕ} (pv : ℕ → ℕ)
    (hDM : P[iDM]? = some srDivModTabBody) (hPi : P[iPi]? = some sr2ctPiBody)
    (hd : d < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hlay : Sr2ctLay WRK P2B Mx numJ NRmax EMAX Ltot W2 R QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS
      EO EI ED LO LV BK TG QQ RR QX QXR SCR)
    (hSCR : SCR ≤ lim.space) (hnP : 0 < nP) (hMx : 0 < Mx) (hK2 : 0 < K2) (hnPB : nP ≤ P2B)
    (hK2w : Mx + nP * K2 ≤ lim.space) (hKJ : K2 ≤ lim.space)
    (hpv : ∀ j < numJ, μ (POOL_IN + j) = (pv j : ℤ) ∧ pv j < nP)
    (hPI : POOL_IN + numJ ≤ WRK) :
    Ends lim P d (sr2ctW1 iDM iPi)
      ⟨frame (sr2ctWArgs nP POOL_IN BUCKETS Mx K2 H N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF
        L_VAL R SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR
        SCR CTX), μ⟩
      (srDivModTabSteps nP + srDivModTabSteps Mx + 2 * srDivModTabSteps numJ +
        sr2ctPiSteps numJ + 80)
      fun σ => σ.loc = frame (setLocal (sr2ctWArgs nP POOL_IN BUCKETS Mx K2 H N numR numI numJ W2
          T_TAB E_OFF E_I E_D L_OFF L_VAL R SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI
          ED LO LV BK TG QQ RR QX QXR SCR CTX) 46 0) ∧
        (∀ a < nP, σ.mem (QT + a) = ((a / Mx : ℕ) : ℤ) ∧ σ.mem (RT + a) = ((a % Mx : ℕ) : ℤ)) ∧
        (∀ b < Mx, σ.mem (BM + b) = ((b % nP : ℕ) : ℤ)) ∧
        (∀ j < numJ, σ.mem (HS + j) = ((pv j / Mx : ℕ) : ℤ) ∧
          σ.mem (POOL + j) = ((pv j % Mx + nP * (j / nP % K2) : ℕ) : ℤ)) ∧
        ∀ a, (a < QT ∨ ROWS ≤ a) → σ.mem a = μ a := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
    e20, e21, e22, e23⟩ := hlay
  unfold sr2ctW1
  set L0 := sr2ctWArgs nP POOL_IN BUCKETS Mx K2 H N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF
    L_VAL R SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR
    SCR CTX with hL0
  light_call (sr2ctDivMod_meets (P := P) (p := iDM) (dp := d + 1) (n := nP) (d := Mx) (QUOT := QT)
    (REM := RT) (μ := μ) hDM hMx hsw (by omega) (by omega) (by omega) (by omega))
    using hL0, sr2ctWArgs with r μ1 ⟨t1, k1⟩
  light_call (sr2ctDivMod_meets (P := P) (p := iDM) (dp := d + 1) (n := Mx) (d := nP) (QUOT := BMQ)
    (REM := BM) (μ := μ1) hDM hnP hsw (by omega) (by omega) (by omega) (by omega))
    using hL0, sr2ctWArgs with r μ2 ⟨t2, k2⟩
  light_call (sr2ctDivMod_meets (P := P) (p := iDM) (dp := d + 1) (n := numJ) (d := nP) (QUOT := QJ)
    (REM := QJR) (μ := μ2) hDM hnP hsw (by omega) (by omega) (by omega) (by omega))
    using hL0, sr2ctWArgs with r μ3 ⟨t3, k3⟩
  light_call (sr2ctDivMod_meets (P := P) (p := iDM) (dp := d + 1) (n := numJ) (d := K2) (QUOT := R2Q)
    (REM := R2) (μ := μ3) hDM hK2 hsw (by omega) (by omega) (by omega) (by omega))
    using hL0, sr2ctWArgs with r μ4 ⟨t4, k4⟩
  have k41 : ∀ a, (a < BMQ ∨ R2 + numJ ≤ a) → μ4 a = μ1 a := fun a ha => by
    rw [k4 a (by omega) (by omega), k3 a (by omega) (by omega), k2 a (by omega) (by omega)]
  have k40 : ∀ a, (a < QT ∨ HS ≤ a) → μ4 a = μ a := fun a ha => by
    rw [k41 a (by omega), k1 a (by omega) (by omega)]
  light_call (sr2ctPi_meets (P := P) (p := iPi) (d := d + 1) (μ := μ4) (numJ := numJ) (nP := nP)
    (POOL_IN := POOL_IN) (QT := QT) (RT := RT) (QJ := QJ) (R2 := R2) (HS := HS) (POOL := POOL)
    pv (fun a => a / Mx) (fun a => a % Mx) K2 hPi hsw hK2
    (fun j hj => by rw [k40 _ (by omega)]; exact hpv j hj)
    (fun a ha => by
      rw [k41 _ (by omega), k41 _ (by omega)]; exact t1 a ha)
    (fun j hj => by rw [k4 (QJ + j) (by omega) (by omega)]; exact (t3 j hj).1)
    (fun q hq => (t4 q hq).2)
    (fun a _ => by have := Nat.mod_lt a hMx; push_cast; omega)
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    (fun a ha => by omega) (by omega))
    using hL0, sr2ctWArgs with r μ5 ⟨rfl, t5, k5⟩
  refine ⟨by simp [hL0, sr2ctWArgs, setLocal], fun a ha => ?_, fun b hb => ?_, t5, fun a ha => ?_⟩
  · dsimp only
    rw [k5 (QT + a) (by omega) (by omega), k5 (RT + a) (by omega) (by omega),
      k41 (QT + a) (by omega), k41 (RT + a) (by omega)]
    exact t1 a ha
  · dsimp only
    rw [k5 (BM + b) (by omega) (by omega), k4 (BM + b) (by omega) (by omega),
      k3 (BM + b) (by omega) (by omega)]
    exact (t2 b hb).2
  · dsimp only
    rw [k5 a (by omega) (by omega), k40 a (by omega)]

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
# Shared-rows 2.8532298, S1c top: the main procedure (`ModSr2CapRecTopMain`)

`sr2ctpMainBody ne I`: args `[0 N, 1 numR, 2 numI, 3 numJ, 4 W2, 5 T_TAB, 6 E_OFF, 7 E_I, 8 E_D,
9 L_OFF, 10 L_VAL, 11 eb, 12 Kc, 13 SOLS_OUT, 14 SCRATCH]`, run after the spec exponents are at
`SCRATCH + 0..6` and the `es` at `CTX + 20 + q` (`CTX = SCRATCH + 39`; the wrapper
`sr2ctpTopBody` does both). `R := E_OFF[numR]`; `R = 0` or `numJ = 0` return `0`; otherwise
setup (`ParA`, `ParB`), layout, tally context, prime candidates, `READ_BLK`, and the core
(recovery loop then decoder).
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-- Procedure indices of the capped solver. -/
structure Sr2ctpIdx where
  iMain : ℕ
  iSpec : ℕ
  iSetup : ℕ
  iParA : ℕ
  iParB : ℕ
  iMin : ℕ
  iMax : ℕ
  iLog2 : ℕ
  iPow2 : ℕ
  iDiv : ℕ
  iLog4 : ℕ
  iLay : ℕ
  iCtx : ℕ
  iCands : ℕ
  iSieve : ℕ
  iRB : ℕ
  iCore : ℕ
  pLoop : ℕ
  pDec : ℕ
  pHash : ℕ
  pBitSuf : ℕ
  pTryPool : ℕ
  iTally : ℕ
  iSubKnown : ℕ
  iColl : ℕ
  pSelect : ℕ
  pBitSelect : ℕ
  pPeel : ℕ

/-- The main procedure. -/
def sr2ctpMainBody (ne : ℕ) (I : Sr2ctpIdx) : Stmt :=
  .set 15 (M (v 6 +' v 1)) ;;
  .ite (v 15 =' k 0) (.set 0 (k 0))
    (.ite (v 3 =' k 0) (.set 0 (k 0))
      (.call I.iSetup [v 0, v 1, v 3, v 4, v 9, v 12, v 14, v 15] 16 ;;
       .set 17 (v 14 +' k 7) ;;
       .call I.iLay [v 17, v 3, v 15, k ne] 16 ;;
       .call I.iCtx [v 17, v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 15] 16 ;;
       .call I.iCands [M (v 17 +' k 12), M (v 17 +' k 18), M (v 17 +' k 19)] 19 ;;
       .call I.iRB [v 1, v 6, M (v 17 +' k 25)] 16 ;;
       .call I.iCore [M (v 17 +' k 13), v 3, M (v 17 +' k 6), M (v 17 +' k 4), v 15, v 19,
         M (v 17 +' k 12), M (v 17 +' k 17), M (v 17 +' k 18), M (v 17 +' k 20),
         M (v 17 +' k 21), M (v 17 +' k 22), M (v 17 +' k 24), M (v 17 +' k 16),
         M (v 17 +' k 23), M (v 17 +' k 26), v 4, M (v 17 +' k 25), v 7, v 8, v 5, v 13] 0))

/-- The procedures of the capped solver in a program. -/
structure Sr2ctpProgOK (P : Program) (I : Sr2ctpIdx) (Q Cp ne : ℕ) (tallyBody : Stmt) : Prop where
  main : P[I.iMain]? = some (sr2ctpMainBody ne I)
  setup : P[I.iSetup]? = some (sr2ctpSetupBody I.iLog2 I.iParA I.iParB)
  parA : P[I.iParA]? = some (sr2cmParABody I.iMin I.iMax I.iLog2 I.iPow2 I.iDiv)
  parB : P[I.iParB]? = some (sr2cmParBBody Q Cp I.iMax I.iLog2 I.iPow2 I.iDiv I.iLog4)
  min : P[I.iMin]? = some sr2cmMinBody
  max : P[I.iMax]? = some sr2cmMaxBody
  log2 : P[I.iLog2]? = some srLog2Body
  pow2 : P[I.iPow2]? = some srPow2ScalarBody
  div : P[I.iDiv]? = some srDivNatBody
  log4 : P[I.iLog4]? = some srLog4Plus1Body
  lay : P[I.iLay]? = some (sr2ctpLayBody I.iPow2)
  ctx : P[I.iCtx]? = some sr2ctpCtxBody
  cands : P[I.iCands]? = some (srBuildPrimeCandsBody I.iSieve)
  sieve : P[I.iSieve]? = some sieveBody
  rb : P[I.iRB]? = some sr2crReadBlkBody
  core : P[I.iCore]? = some (sr2crCoreBody I.pLoop I.pDec)
  dec : P[I.pDec]? = some srKnownToSubSolsBody
  loop : P[I.pLoop]? = some (srOracleFreeRecoveryLoopBody I.pBitSelect I.iTally I.iSubKnown I.pPeel)
  hash : P[I.pHash]? = some srPrimeParityHashBody
  bitSuf : P[I.pBitSuf]? = some srBitSufArrBody
  tryPool : P[I.pTryPool]? = some (srBuildTryPoolBody I.pHash)
  tally : P[I.iTally]? = some tallyBody
  subKnown : P[I.iSubKnown]? = some srSubtractKnownBody
  coll : P[I.iColl]? = some srOracleFreeCollBody
  select : P[I.pSelect]? = some srGreedyBitSelectBody
  bitSelect : P[I.pBitSelect]? =
    some (srOracleFreeBitSelectBody I.pBitSuf I.pTryPool I.iTally I.iSubKnown I.iColl I.pSelect)
  peel : P[I.pPeel]? = some srTwoMarkPeelBody

/-- The computed values of the capped solver. -/
structure Sr2ctpV where
  K : ℕ
  m : ℕ
  Bb : ℕ
  L : ℕ
  H : ℕ
  C0 : ℕ
  NR : ℕ
  Am : ℕ
  Mexp : ℕ
  nR : ℕ
  RK : ℕ
  RP : ℕ
  X2 : ℕ
  X4 : ℕ
  C : ℕ
  CTX : ℕ
  KNOWN : ℕ
  CANDS : ℕ
  SIEVE : ℕ
  POOL : ℕ
  CH : ℕ
  CA : ℕ
  AUX : ℕ
  BK : ℕ
  RB : ℕ
  CO : ℕ
  WRK : ℕ

/-- The values at the inputs (`n = log2 N`). -/
def sr2ctpV (N numR numJ W2 R Ltot Kc eA eB ew Q Cp SCRATCH ne : ℕ) : Sr2ctpV :=
  let K := sr2cpK Kc numJ
  let m := sr2cpM eB ew numJ
  let Bb := sr2cpBb m K
  let L := sr2cpL Bb numJ
  let Mexp := sr2cpMexp Cp L
  let RK := R * K
  let RP := R * 2 ^ Bb
  let X2 := 2 ^ Mexp
  let X4 := 2 ^ (Mexp + Mexp)
  let CTX := SCRATCH + 7 + 32
  let KNOWN := CTX + 20 + ne
  let CANDS := KNOWN + 2 * (RK + RP)
  let SIEVE := CANDS + 2 * X4
  let POOL := SIEVE + 2 * X2
  let CH := POOL + numJ
  let CA := CH + 2 * Bb
  let AUX := CA + X4
  let BK := AUX + (2 * L + 3 * numJ + Mexp)
  let RB := BK + 3 * RP
  let CO := RB + R
  { K := K, m := m, Bb := Bb, L := L, H := 2 ^ (Bb - m), C0 := sr2cpC0 W2 eB,
    NR := sr2cpNR numR (2 ^ (Bb - m)) Ltot (sr2cpC0 W2 eB), Am := sr2cpAmax eA (Nat.log2 N) Q,
    Mexp := Mexp, nR := sr2cpRounds R K, RK := RK, RP := RP, X2 := X2, X4 := X4,
    C := (Nat.primesLE (2 ^ Mexp - 1)).card * 2 ^ Mexp,
    CTX := CTX, KNOWN := KNOWN, CANDS := CANDS, SIEVE := SIEVE, POOL := POOL, CH := CH, CA := CA,
    AUX := AUX, BK := BK, RB := RB, CO := CO, WRK := CO + 1 }

/-- Word bounds used by the main procedure. -/
structure Sr2ctpWords (lim : Limits) (V : Sr2ctpV) (N numR numI numJ W2 R Ltot Kc eA eB ew Q Cp
    SCRATCH T_TAB E_OFF E_I E_D L_OFF L_VAL : ℕ) : Prop where
  wN : ((2 * N + 2 : ℕ) : ℤ) ≤ lim.word
  wRJ : ((numR * numJ : ℕ) : ℤ) ≤ lim.word
  wJ : ((16 * numJ + 4 : ℕ) : ℤ) ≤ lim.word
  we : ((eB + ew + 2 : ℕ) : ℤ) ≤ lim.word
  wB : ((2 ^ V.Bb : ℕ) : ℤ) ≤ lim.word
  w1 : ((2 ^ eB + W2 + Ltot + Nat.log2 N + Q + 4 : ℕ) : ℤ) ≤ lim.word
  w2 : ((V.NR * V.Am : ℕ) : ℤ) ≤ lim.word
  w3 : ((V.Am + eA + Nat.log2 N + 2 : ℕ) : ℤ) ≤ lim.word
  w4 : ((2 * (Cp * V.L * V.L * V.L * (Nat.log2 V.L + 2)) + 2 : ℕ) : ℤ) ≤ lim.word
  w5 : ((4 * (V.RK + 1) + 4 : ℕ) : ℤ) ≤ lim.word
  wN0 : ((N + numR + numJ + W2 + Kc + R : ℕ) : ℤ) ≤ lim.word ∧ L_OFF ≤ lim.space ∧
    SCRATCH ≤ lim.space
  wX : (V.X4 : ℤ) ≤ lim.word
  wctx : ((N + numR + numI + numJ + W2 + R : ℕ) : ℤ) ≤ lim.word ∧ (0 < R → 0 < numJ →
    T_TAB ≤ lim.space ∧ E_OFF ≤ lim.space ∧ E_I ≤ lim.space ∧ E_D ≤ lim.space ∧
    L_OFF ≤ lim.space ∧ L_VAL ≤ lim.space)
  wL : ((2 * 2 ^ V.L + 1 : ℕ) : ℤ) ≤ lim.word
  wK : ((V.K * numJ : ℕ) : ℤ) ≤ lim.word
  wK0 : (V.K : ℤ) ≤ lim.word
  wcoll : ((V.RK * V.RK : ℕ) : ℤ) ≤ lim.word
  wnR : (V.nR : ℤ) ≤ lim.word
  w5' : (5 : ℤ) ≤ lim.word
  w2w : ((2 * W2 : ℕ) : ℤ) ≤ lim.word

/-- Steps of the main procedure. -/
def sr2ctpMainSteps (V : Sr2ctpV) (N numR numJ W2 R Ltot Kc eA eB ew Q Cp Tt : ℕ) : ℕ :=
  sr2ctpSetupSteps N numR numJ W2 R Ltot Kc eA eB ew Q Cp + sr2ctpLaySteps V.Mexp + 400 +
    srBuildPrimeCandsSteps V.Mexp + sr2crReadBlkSteps numR R +
    (srOracleFreeRecoverySteps V.nR Tt numJ V.L V.Bb V.C V.Mexp V.K R +
      srKnownToSubSolsSteps (R * V.K) + 60) + 400

/-- The number of primes below `2^M` is at most `2^M`. -/
theorem sr2ctp_primes_le (M : ℕ) : (Nat.primesLE (2 ^ M - 1)).card ≤ 2 ^ M := by
  have hsub : Nat.primesLE (2 ^ M - 1) ⊆ Finset.range (2 ^ M) := fun p hp =>
    Finset.mem_range.mpr (by have := (Nat.mem_primesLE.mp hp).1; have := Nat.two_pow_pos M; omega)
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- With no right names there are no solutions. -/
theorem sr2ctp_noJ {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) (h : numJ = 0) :
    srListSolsMasked inst sr2stAll = ∅ := by
  subst h
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s _; exact s.j.elim0

/-- The empty output. -/
theorem sr2ctp_post_nil {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {SOLS_OUT SCRATCH : ℕ} {μ μ' : ℕ → ℤ} (h0 : srListSolsMasked inst sr2stAll = ∅)
    (hpres : ∀ a < SCRATCH, μ' a = μ a) :
    sr2fsPost inst sr2stAll SOLS_OUT SCRATCH μ 0 μ' :=
  ⟨[], List.nodup_nil, by simp [h0], by simp, fun i hi => by simp at hi,
    fun a ha _ => hpres a ha⟩

set_option maxHeartbeats 40000000 in
/-- **The main procedure.** -/
theorem sr2ctpMain_meets {lim : Limits} {P : Program} {dp : ℕ} {I : Sr2ctpIdx} {Q Cp : ℕ}
    {tallyBody : Stmt} {es : List ℕ} (pr : Sr2ctpProgOK P I Q Cp es.length tallyBody)
    {N numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {eb Kc SOLS_OUT SCRATCH eA eB ew Tt R Ltot dS : ℕ} {V : Sr2ctpV}
    (hR : R = csr.eOff numR) (hLt : Ltot = csr.lOff (numR * numJ))
    (hV : V = sr2ctpV N numR numJ (2 ^ w) R Ltot Kc eA eB ew Q Cp SCRATCH es.length)
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hCp : 1 ≤ Cp) (hdep : dp + 12 + dS ≤ lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hroom : Sr2Room csr lim SCRATCH)
    (hS_sp : SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ SCRATCH)
    (hout : ∀ a, sr2stIn csr a →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ a)
    (hdeg : ∀ v i e, e ∈ inst.E v i → sr2stDeg inst v i e ≤ Kc)
    (hCpS : ∀ L : ℕ, 2 ≤ L → ∃ M : ℕ, 2 ≤ M ∧ 2 ^ M ≤ Cp * L ^ 3 * (Nat.log 2 L + 2) ∧
      L ^ 3 ≤ (Nat.primesLE (2 ^ M - 1)).card)
    (heA : μ (SCRATCH + 1) = (eA : ℤ)) (heB : μ (SCRATCH + 2) = (eB : ℤ))
    (hew : μ (SCRATCH + 5) = (ew : ℤ))
    (hes : ∀ q (hq : q < es.length), μ (SCRATCH + 39 + 20 + q) = (es[q] : ℤ))
    (hsp : V.WRK + 1 ≤ lim.space)
    (hW : Sr2ctpWords lim V N numR numI numJ (2 ^ w) R Ltot Kc eA eB ew Q Cp SCRATCH csr.T_TAB
      csr.E_OFF csr.E_I csr.E_D csr.L_OFF csr.L_VAL)
    (htally : ∀ (μc : ℕ → ℤ) (hin : ∀ a, sr2stIn csr a → μc a = μ a),
      0 < R → 0 < numJ →
      (∀ i < 20, μc (V.CTX + i) = (sr2ctpCtxL N numR numI numJ (2 ^ w) csr.T_TAB csr.E_OFF csr.E_I
        csr.E_D csr.L_OFF csr.L_VAL R Ltot (2 ^ V.m) (sr2cpSlots numJ V.m) (2 ^ V.Bb) V.WRK V.C0
        V.NR (V.NR * V.Am)).getD i 0) →
      (∀ q (hq : q < es.length), μc (V.CTX + 20 + q) = (es[q] : ℤ)) →
      (∀ a < SCRATCH, μc a = μ a) →
      Sr2crTallySpec lim P tallyBody numJ V.Bb (sr2crSols (sr2ctCsrMove csr hin)) V.CTX V.BK Tt
        (sr2ctpStatic V.CTX es.length (sr2ctCsrMove csr hin)) (sr2ctpOut V.WRK V.BK R (2 ^ V.Bb))
        μc dS) :
    Meets lim P I.iMain dp
      ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
        [(eb : ℤ), (Kc : ℤ), (SOLS_OUT : ℤ), (SCRATCH : ℤ)]) μ
      (sr2ctpMainSteps V N numR numJ (2 ^ w) R Ltot Kc eA eB ew Q Cp Tt)
      (sr2fsPost inst sr2stAll SOLS_OUT SCRATCH μ) := by
  have hbelow := hroom.below
  have hEsp : csr.E_OFF + numR + 1 ≤ SCRATCH := by
    have := hbelow (csr.E_OFF + numR) (Or.inr (Or.inl ⟨by omega, by omega⟩)); omega
  have hLsp : csr.L_OFF + numR * numJ < SCRATCH :=
    hbelow _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  -- the values
  have eK : V.K = sr2cpK Kc numJ := by rw [hV]; rfl
  have em : V.m = sr2cpM eB ew numJ := by rw [hV]; rfl
  have eBb : V.Bb = sr2cpBb V.m V.K := by rw [hV]; rfl
  have eL : V.L = sr2cpL V.Bb numJ := by rw [hV]; rfl
  have eH : V.H = 2 ^ (V.Bb - V.m) := by rw [hV]; rfl
  have eC0 : V.C0 = sr2cpC0 (2 ^ w) eB := by rw [hV]; rfl
  have eNR : V.NR = sr2cpNR numR V.H Ltot V.C0 := by rw [hV]; rfl
  have eAm : V.Am = sr2cpAmax eA (Nat.log2 N) Q := by rw [hV]; rfl
  have eM : V.Mexp = sr2cpMexp Cp V.L := by rw [hV]; rfl
  have enR : V.nR = sr2cpRounds R V.K := by rw [hV]; rfl
  have eRK : V.RK = R * V.K := by rw [hV]; rfl
  have eRP : V.RP = R * 2 ^ V.Bb := by rw [hV]; rfl
  have eX2 : V.X2 = 2 ^ V.Mexp := by rw [hV]; rfl
  have eX4 : V.X4 = 2 ^ (V.Mexp + V.Mexp) := by rw [hV]; rfl
  have eC : V.C = (Nat.primesLE (2 ^ V.Mexp - 1)).card * 2 ^ V.Mexp := by rw [hV]; rfl
  have E : Sr2ctpAddrEq SCRATCH numJ R es.length V.RK V.RP V.Bb V.L V.Mexp V.X2 V.X4 V.CTX V.KNOWN
      V.CANDS V.SIEVE V.POOL V.CH V.CA V.AUX V.BK V.RB V.CO V.WRK := by
    rw [hV]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hPar : sr2ctpPar (Nat.log2 N) numR numJ (2 ^ w) R Ltot Kc eA eB ew Q Cp =
      [V.K, V.m, 2 ^ V.m, sr2cpSlots numJ V.m, V.Bb, 2 ^ V.Bb, V.L, V.H, V.C0, V.NR, V.Am,
        V.NR * V.Am, V.Mexp, V.nR, V.RK, Ltot] := by rw [hV]; rfl
  have hAddr : sr2ctpAddr (SCRATCH + 7) numJ R es.length V.RK V.RP V.Bb V.L V.Mexp V.X2 V.X4 =
      [V.CTX, V.KNOWN, V.CANDS, V.SIEVE, V.POOL, V.CH, V.CA, V.AUX, V.BK, V.RB, V.CO, V.WRK,
        V.X4] := by rw [hV]; rfl
  have ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := E
  have hRval : μ (csr.E_OFF + numR) = (R : ℤ) := by rw [hR]; exact csr.heOff_mem numR le_rfl
  have hR' : μ ((csr.E_OFF : ℤ) + (numR : ℤ)).toNat = (R : ℤ) := by
    rw [show ((csr.E_OFF : ℤ) + (numR : ℤ)).toNat = csr.E_OFF + numR by omega]; exact hRval
  refine Meets.of_body pr.main ?_
  unfold sr2ctpMainBody sr2ctpMainSteps
  simp only [sr2stCsrArgs, List.cons_append, List.nil_append]
  light_set (R : ℤ) using hR'
  clear hR' hRval
  light_if h0 h0' : R = 0
  · light_set (0 : ℤ)
    exact sr2ctp_post_nil (sr2cr_noReads csr (by omega)) (fun _ _ => rfl)
  light_if h1 h1' : numJ = 0
  · light_set (0 : ℤ)
    exact sr2ctp_post_nil (sr2ctp_noJ inst h1) (fun _ _ => rfl)
  -- the parameter facts
  have hL2 : 2 ≤ V.L := by rw [eL]; exact sr2cp_two_le_L _ _
  obtain ⟨hM2, -, hMcard⟩ := sr2cp_Mexp_spec hCpS hL2
  rw [← eM] at hM2 hMcard
  have hX24 : 2 * V.X2 ≤ V.X4 := by
    rw [eX2, eX4, pow_add]
    exact Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hM2))
  set C' := (Nat.primesLE (2 ^ V.Mexp - 1)).card * 2 ^ V.Mexp with hC'
  have hCX : C' ≤ V.X4 := by
    rw [hC', eX4, pow_add]; exact Nat.mul_le_mul_right _ (sr2ctp_primes_le _)
  have hX2' : 2 ^ V.Mexp = V.X2 := eX2.symm
  have hCX' : (Nat.primesLE (2 ^ V.Mexp - 1)).card * 2 ^ V.Mexp ≤ V.X4 := hCX
  -- setup
  have w2' := hW.w2; rw [eNR, eAm, eH, eC0, eBb, eK, em] at w2'
  have w4' := hW.w4; rw [eL, eBb, eK, em] at w4'
  have w5' := hW.w5; rw [eRK, eK] at w5'
  have wB' := hW.wB; rw [eBb, eK, em] at wB'
  have w3' := hW.w3; rw [eAm] at w3'
  have hSet := sr2ctpSetup_meets (lim := lim) (P := P) (d := dp + 1) (μ := μ) (N := N)
    (numR := numR) (numJ := numJ) (W2 := 2 ^ w) (L_OFF := csr.L_OFF) (Kc := Kc)
    (SCRATCH := SCRATCH) (R := R) (Ltot := Ltot) (eA := eA) (eB := eB) (ew := ew)
    pr.setup pr.parA pr.parB pr.min pr.max pr.log2 pr.pow2 pr.div pr.log4 (by omega) hQ hCp hN
    hsw (by omega) (by omega) heA heB hew (by rw [hLt]; exact csr.hlOff_mem _ le_rfl)
    hW.wN hW.wRJ hW.wJ hW.we wB' hW.w1 w2' w3' w4' w5' hW.wN0
  clear w2' w3' w4' w5' wB' eH eC0 eNR eAm em
  rw [hPar] at hSet
  light_call hSet with r1 μ1 ⟨rfl, hS, hSp⟩
  have q : ∀ i (hi : i < 16), μ1 (SCRATCH + 7 + i) = (([V.K, V.m, 2 ^ V.m, sr2cpSlots numJ V.m,
      V.Bb, 2 ^ V.Bb, V.L, V.H, V.C0, V.NR, V.Am, V.NR * V.Am, V.Mexp, V.nR, V.RK, Ltot] :
      List ℕ).getD i 0 : ℤ) := hS
  have q4 := q 4 (by norm_num); have q5 := q 5 (by norm_num); have q6 := q 6 (by norm_num)
  have q12 := q 12 (by norm_num); have q14 := q 14 (by norm_num)
  simp only [List.getD_cons_succ, List.getD_cons_zero] at q4 q5 q6 q12 q14
  -- layout
  have hAsp : (sr2ctpAddr (SCRATCH + 7) numJ R es.length V.RK V.RP V.Bb V.L V.Mexp V.X2
      V.X4).getD 11 0 + 1 ≤ lim.space := by
    rw [hAddr]; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega
  have hLay := sr2ctpLay_meets (lim := lim) (P := P) (d := dp + 1) (μ := μ1) (PAR := SCRATCH + 7)
    (numJ := numJ) (R := R) (ne := es.length) (RK := V.RK) (RP := V.RP) (P2 := 2 ^ V.Bb)
    (Bb := V.Bb) (L := V.L) (M := V.Mexp) (X2 := V.X2) (X4 := V.X4) pr.lay pr.pow2 (by omega) hsw
    q4 q5 q6 q12 q14 eRP.symm eX2 eX4 hAsp hW.wX
  clear q4 q5 q6 q12 q14
  rw [hAddr] at hLay
  light_set ((SCRATCH : ℤ) + 7)
  light_call hLay with r2 μ2 ⟨rfl, hY, hYp⟩
  have y : ∀ i (hi : i < 13), μ2 (SCRATCH + 7 + 16 + i) = (([V.CTX, V.KNOWN, V.CANDS, V.SIEVE,
      V.POOL, V.CH, V.CA, V.AUX, V.BK, V.RB, V.CO, V.WRK, V.X4] : List ℕ).getD i 0 : ℤ) := hY
  have qq : ∀ i (hi : i < 16), μ2 (SCRATCH + 7 + i) = (([V.K, V.m, 2 ^ V.m, sr2cpSlots numJ V.m,
      V.Bb, 2 ^ V.Bb, V.L, V.H, V.C0, V.NR, V.Am, V.NR * V.Am, V.Mexp, V.nR, V.RK, Ltot] :
      List ℕ).getD i 0 : ℤ) := fun i hi => by rw [hYp _ (by omega)]; exact q i hi
  have c16 : μ2 (SCRATCH + 7 + 16) = (V.CTX : ℤ) := by simpa using y 0 (by norm_num)
  have c15 := qq 15 (by norm_num); have c2 := qq 2 (by norm_num); have c3 := qq 3 (by norm_num)
  have c5 := qq 5 (by norm_num); have c8 := qq 8 (by norm_num); have c9 := qq 9 (by norm_num)
  have c11 := qq 11 (by norm_num)
  have c27 : μ2 (SCRATCH + 7 + 27) = (V.WRK : ℤ) := by simpa using y 11 (by norm_num)
  simp only [List.getD_cons_succ, List.getD_cons_zero] at c15 c2 c3 c5 c8 c9 c11
  -- context
  have hCtx := sr2ctpCtx_meets (lim := lim) (P := P) (d := dp + 1) (μ := μ2) (PAR := SCRATCH + 7)
    (N := N) (numR := numR) (numI := numI) (numJ := numJ) (W2 := 2 ^ w) (T_TAB := csr.T_TAB)
    (E_OFF := csr.E_OFF) (E_I := csr.E_I) (E_D := csr.E_D) (L_OFF := csr.L_OFF)
    (L_VAL := csr.L_VAL) (R := R) (CTX := V.CTX) pr.ctx hsw c16 c15 c2 c3 c5 c27 c8 c9 c11
    (by omega) (by omega) ⟨hW.wctx.1, hW.wctx.2 (by omega) (by omega)⟩
  clear c16 c15 c2 c3 c5 c8 c9 c11 c27
  light_call hCtx with r3 μ3 ⟨rfl, hX, hXp⟩
  -- record facts
  have recf : ∀ μ' : ℕ → ℤ, (∀ j < 29, μ' (SCRATCH + 7 + j) = μ2 (SCRATCH + 7 + j)) →
      μ' ((SCRATCH : ℤ) + 7 + 4).toNat = (V.Bb : ℤ) ∧
      μ' ((SCRATCH : ℤ) + 7 + 6).toNat = (V.L : ℤ) ∧
      μ' ((SCRATCH : ℤ) + 7 + 12).toNat = (V.Mexp : ℤ) ∧
      μ' ((SCRATCH : ℤ) + 7 + 13).toNat = (V.nR : ℤ) ∧
      μ' ((SCRATCH : ℤ) + 7 + 16).toNat = (V.CTX : ℤ) ∧
      μ' ((SCRATCH : ℤ) + 7 + 17).toNat = (V.KNOWN : ℤ) ∧
      μ' ((SCRATCH : ℤ) + 7 + 18).toNat = (V.CANDS : ℤ) ∧
      μ' ((SCRATCH : ℤ) + 7 + 19).toNat = (V.SIEVE : ℤ) ∧
      μ' ((SCRATCH : ℤ) + 7 + 20).toNat = (V.POOL : ℤ) ∧
      μ' ((SCRATCH : ℤ) + 7 + 21).toNat = (V.CH : ℤ) ∧
      μ' ((SCRATCH : ℤ) + 7 + 22).toNat = (V.CA : ℤ) ∧
      μ' ((SCRATCH : ℤ) + 7 + 23).toNat = (V.AUX : ℤ) ∧
      μ' ((SCRATCH : ℤ) + 7 + 24).toNat = (V.BK : ℤ) ∧
      μ' ((SCRATCH : ℤ) + 7 + 25).toNat = (V.RB : ℤ) ∧
      μ' ((SCRATCH : ℤ) + 7 + 26).toNat = (V.CO : ℤ) := by
    intro μ' h
    have t : ∀ j : ℕ, j < 29 → μ' ((SCRATCH : ℤ) + 7 + (j : ℤ)).toNat = μ2 (SCRATCH + 7 + j) :=
      fun (j : ℕ) hj => by rw [show ((SCRATCH : ℤ) + 7 + (j : ℤ)).toNat = SCRATCH + 7 + j by omega]; exact h j hj
    have yy : ∀ (i : ℕ) (hi : i < 13), μ' ((SCRATCH : ℤ) + 7 + ((16 + i : ℕ) : ℤ)).toNat =
        (([V.CTX, V.KNOWN, V.CANDS, V.SIEVE, V.POOL, V.CH, V.CA, V.AUX, V.BK, V.RB, V.CO, V.WRK,
          V.X4] : List ℕ).getD i 0 : ℤ) := fun i hi => by
      rw [t _ (by omega), show SCRATCH + 7 + (16 + i) = SCRATCH + 7 + 16 + i by omega]
      exact y i hi
    have qx : ∀ (i : ℕ) (hi : i < 16), μ' ((SCRATCH : ℤ) + 7 + (i : ℤ)).toNat =
        (([V.K, V.m, 2 ^ V.m, sr2cpSlots numJ V.m, V.Bb, 2 ^ V.Bb, V.L, V.H, V.C0, V.NR, V.Am,
          V.NR * V.Am, V.Mexp, V.nR, V.RK, Ltot] : List ℕ).getD i 0 : ℤ) := fun i hi => by
      rw [t _ (by omega)]; exact qq i hi
    refine ⟨by simpa using qx 4 (by norm_num), by simpa using qx 6 (by norm_num),
      by simpa using qx 12 (by norm_num), by simpa using qx 13 (by norm_num),
      by simpa using yy 0 (by norm_num), by simpa using yy 1 (by norm_num),
      by simpa using yy 2 (by norm_num), by simpa using yy 3 (by norm_num),
      by simpa using yy 4 (by norm_num), by simpa using yy 5 (by norm_num),
      by simpa using yy 6 (by norm_num), by simpa using yy 7 (by norm_num),
      by simpa using yy 8 (by norm_num), by simpa using yy 9 (by norm_num),
      by simpa using yy 10 (by norm_num)⟩
  have rec3 : ∀ j < 29, μ3 (SCRATCH + 7 + j) = μ2 (SCRATCH + 7 + j) :=
    fun j hj => hXp _ (Or.inl (by omega))
  obtain ⟨-, -, f12, -, -, -, f18, f19, -⟩ := recf μ3 rec3
  -- prime candidates
  have hb1 : V.CANDS + 2 * ((Nat.primesLE (2 ^ V.Mexp - 1)).card * 2 ^ V.Mexp) ≤ lim.space := by
    omega
  have hb2 : V.SIEVE + 2 * 2 ^ V.Mexp ≤ lim.space := by omega
  have hb3 : ((2 * 2 ^ V.Mexp : ℕ) : ℤ) ≤ lim.word := by
    rw [hX2']; exact le_trans (by exact_mod_cast hX24) hW.wX
  have hCB : Meets lim P I.iCands (dp + 1) [(V.Mexp : ℤ), (V.CANDS : ℤ), (V.SIEVE : ℤ)] μ3
      (srBuildPrimeCandsSteps V.Mexp)
      (fun r μ' => r = (C' : ℤ) ∧
        (∀ c : Fin C', μ' (V.CANDS + 2 * c.val) = ((srPrimeCandAt V.Mexp c).1 : ℤ) ∧
          μ' (V.CANDS + 2 * c.val + 1) = ((srPrimeCandAt V.Mexp c).2 : ℤ)) ∧
        ∀ a, (a < V.CANDS ∨ V.CANDS + 2 * C' ≤ a) → (a < V.SIEVE ∨ V.SIEVE + 2 * 2 ^ V.Mexp ≤ a) →
          μ' a = μ3 a) :=
    Meets.of_body pr.cands ((srBuildPrimeCands_ends (lim := lim) (P := P) (d := dp + 1)
      (M := V.Mexp) (CANDS := V.CANDS) (SCR := V.SIEVE) (μ := μ3) pr.sieve (by omega)
      hb1 hb2 hsw hb3
      (Or.inl (by omega))).mono le_rfl fun σ h => ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
  light_call hCB using f12, f18, f19 with r4 μ4 ⟨rfl, hCm, hCp4⟩
  clear f12 f18 f19
  -- memory below SCRATCH, es and context after the candidates
  have hlow4 : ∀ a < SCRATCH, μ4 a = μ a := fun a ha => by
    rw [hCp4 a (Or.inl (by omega)) (Or.inl (by omega)), hXp a (Or.inl (by omega)),
      hYp a (Or.inl (by omega)), hSp a (Or.inl (by omega))]
  have hes4 : ∀ q (hq : q < es.length), μ4 (V.CTX + 20 + q) = (es[q] : ℤ) := fun q hq => by
    rw [hCp4 _ (Or.inl (by omega)) (Or.inl (by omega)), hXp _ (Or.inr (by omega)),
      hYp _ (Or.inr (by omega)), hSp _ (Or.inr (by omega)), a0,
      show SCRATCH + 7 + 32 + 20 + q = SCRATCH + 39 + 20 + q by omega]
    exact hes q hq
  have hX4 := fun i (hi : i < 20) =>
    (hCp4 (V.CTX + i) (Or.inl (by omega)) (Or.inl (by omega))).trans (hX i hi)
  have rec4 : ∀ j < 29, μ4 (SCRATCH + 7 + j) = μ2 (SCRATCH + 7 + j) := fun j hj => by
    rw [hCp4 _ (Or.inl (by omega)) (Or.inl (by omega))]; exact rec3 j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, f25, -⟩ := recf μ4 rec4
  -- READ_BLK
  subst hR
  have hin4 : ∀ a, sr2stIn csr a → μ4 a = μ a := fun a ha => hlow4 a (hbelow a ha)
  set csr4 := sr2ctCsrMove csr hin4 with hcsr4
  have hRBm : Meets lim P I.iRB (dp + 1) [(numR : ℤ), (csr.E_OFF : ℤ), (V.RB : ℤ)] μ4
      (sr2crReadBlkSteps numR (csr.eOff numR))
      (fun _ μ' => (∀ r : Fin (csr.eOff numR), μ' (V.RB + r.val) =
          ((sr2crRowOf csr4 r).val : ℤ)) ∧
        ∀ a, (a < V.RB ∨ V.RB + csr.eOff numR ≤ a) → μ' a = μ4 a) :=
    sr2crReadBlk_meets csr4 pr.rb hsw (by show csr.E_OFF + numR + 1 ≤ lim.space; omega)
      (by show V.RB + csr.eOff numR ≤ lim.space; omega)
      (by show _ ∨ csr.E_OFF + numR + 1 ≤ V.RB; omega)
  light_call hRBm using f25 with r5 μ5 ⟨hRB5, hRBp⟩
  clear f25
  -- memory at the core call
  have hlow5 : ∀ a < SCRATCH, μ5 a = μ a := fun a ha => by
    rw [hRBp a (Or.inl (by omega))]; exact hlow4 a ha
  have hin5 : ∀ a, sr2stIn csr a → μ5 a = μ a := fun a ha => hlow5 a (hbelow a ha)
  set csrc := sr2ctCsrMove csr hin5 with hcsrc
  have hRc : csrc.eOff numR = csr.eOff numR := rfl
  have hRKc : csrc.eOff numR * V.K = csr.eOff numR * V.K := rfl
  have hEIc : csrc.E_I = csr.E_I := rfl
  have hEDc : csrc.E_D = csr.E_D := rfl
  have hTc : csrc.T_TAB = csr.T_TAB := rfl
  have rec5 : ∀ j < 29, μ5 (SCRATCH + 7 + j) = μ2 (SCRATCH + 7 + j) := fun j hj => by
    rw [hRBp _ (Or.inl (by omega))]; exact rec4 j hj
  obtain ⟨g4, g6, g12, g13, g16, g17, g18, -, g20, g21, g22, g23, g24, g25, g26⟩ := recf μ5 rec5
  have hctx5 := fun i (hi : i < 20) =>
    (hRBp (V.CTX + i) (Or.inl (by omega))).trans (hX4 i hi)
  have hes5 : ∀ q (hq : q < es.length), μ5 (V.CTX + 20 + q) = (es[q] : ℤ) := fun q hq => by
    rw [hRBp _ (Or.inl (by omega))]; exact hes4 q hq
  have hcm5 : ∀ c : Fin C', μ5 (V.CANDS + 2 * c.val) = ((srPrimeCandAt V.Mexp c).1 : ℤ) ∧
      μ5 (V.CANDS + 2 * c.val + 1) = ((srPrimeCandAt V.Mexp c).2 : ℤ) := fun c => by
    have := c.isLt
    rw [hRBp _ (Or.inl (by omega)), hRBp _ (Or.inl (by omega))]; exact hCm c
  have hRBc : ∀ r : Fin (csrc.eOff numR), μ5 (V.RB + r.val) = ((sr2crRowOf csrc r).val : ℤ) :=
    hRB5
  -- the tally and the loop
  have hst : ∀ a, sr2ctpStatic V.CTX es.length csrc a →
      a < SCRATCH ∨ (V.CTX ≤ a ∧ a < V.CTX + 20 + es.length) :=
    fun a h => h.elim Or.inr (fun h => Or.inl (hbelow a h))
  have layB := sr2ctp_layout E eRP hCX (by omega) hsw hW.wL
    (by rw [hX2']; exact le_trans (by exact_mod_cast le_trans (by omega) hX24) hW.wX) hst
  rw [eRK, eRP] at layB
  obtain ⟨r1', r2', r3', r4', r5', r6', r7', r8', r9', r10', r11', r12', r13'⟩ :=
    sr2ctp_regs (lim := lim) (C := C') (static := sr2ctpStatic V.CTX es.length csrc) E eRP hCX
      (by omega) hst
  rw [eRK] at r3' r4' r5' r8' r11' r13'
  have hTal := htally μ5 hin5 (by clear * - h0'; omega) (by clear * - h1'; omega) hctx5 hes5 hlow5
  obtain ⟨hprime, hbound, -, -, -⟩ := srPrimeCandAt_props V.Mexp
  obtain ⟨-, -, hcmem, hcinj, hcsurj⟩ := srPrimeCandAt_props V.Mexp
  have hcap : ∀ r : Fin (csrc.eOff numR), (sr2crSols csrc r).card ≤ V.K := fun r => by
    rw [eK]; exact sr2crm_sols_capK csrc hdeg r
  have hloop := sr2crLoop_meets (lim := lim) (P := P) (d := dp + 1) (nRounds := V.nR)
    (L := V.L) (B := V.Bb) (C := C') (M := V.Mexp) (T_tally := Tt) (depthSlack := dS)
    (KNOWN := V.KNOWN) (CANDS := V.CANDS) (POOL_OUT := V.POOL) (CHOSEN := V.CH)
    (COLL_ARR := V.CA) (BUCKETS := V.BK) (TALLY_CTX := V.CTX) (AUX := V.AUX)
    (COLL_OUT := V.CO) (tallyBody := tallyBody) csrc (Kc := V.K) (SCRATCH := SCRATCH)
    (RB := V.RB)
    pr.loop pr.hash pr.bitSuf pr.tryPool pr.tally pr.subKnown pr.coll pr.select pr.bitSelect
    pr.peel (by omega) hL2 (by rw [eL]; exact sr2cp_Bb_le_L _ _)
    (by rw [eL]; exact sr2cp_numJ_le_L _ _) (by rw [eBb]; exact sr2cp_8K _ _)
    (Nat.primesLE (2 ^ V.Mexp - 1)) hprime hbound hMcard (srPrimeCandAt V.Mexp) hcmem hcinj
    hcsurj layB r1' r2' r3' r4' r5' r6' r7' hcap
    (by rw [enR, sr2cpRounds]; exact Nat.succ_le_succ (Nat.log_mono_right (Nat.le_succ _)))
    hW.wnR hTal hW.wK0 hW.wK (by have := hW.wcoll; rw [eRK] at this; exact this) hcm5 r8'
  -- the CSR tables lie below SCRATCH (narrow contexts: the full context here carries the
  -- layout disjunctions, on which `omega` case-splits for minutes)
  have hSsp : SCRATCH ≤ lim.space := hW.wN0.2.2
  have hEIs : csr.E_I + csr.eOff numR ≤ lim.space := by
    have := hbelow (csr.E_I + csr.eOff numR - 1)
      (Or.inr (Or.inr (Or.inl ⟨by clear * - h0'; omega, by clear * - h0'; omega⟩)))
    clear * - this h0' hSsp; omega
  have hEDs : csr.E_D + csr.eOff numR ≤ lim.space := by
    have := hbelow (csr.E_D + csr.eOff numR - 1)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear * - h0'; omega, by clear * - h0'; omega⟩))))
    clear * - this h0' hSsp; omega
  have hTs : csr.T_TAB + numI * numJ ≤ lim.space := by
    have hI : 0 < numI := (csr.eI 0).pos
    have hIJ : 0 < numI * numJ := Nat.mul_pos hI (by clear * - h1'; omega)
    have := hbelow (csr.T_TAB + numI * numJ - 1)
      (Or.inl ⟨by clear * - hIJ; omega, by clear * - hIJ; omega⟩)
    clear * - this hIJ hSsp; omega
  have hcore := sr2crCore_meets (lim := lim) (P := P) (p := I.iCore) (pLoop := I.pLoop)
    (pDec := I.pDec) (d := dp + 1) csrc (SOLS_OUT := SOLS_OUT) (SCRATCH := SCRATCH)
    (RB := V.RB) _ rfl (KNOWN := V.KNOWN) rfl rfl _ _ pr.core pr.dec (by omega) hloop hRBc hsw
    hW.w5' hW.w2w r9' r10' (by omega) (by omega) (by omega) hbelow hEIs hEDs hTs
    hS_sp hout (Or.inl (csr.eI 0).pos)
  have hcore' := hcore.mono_time (T' := srOracleFreeRecoverySteps V.nR Tt numJ V.L V.Bb V.C
    V.Mexp V.K (csr.eOff numR) + srKnownToSubSolsSteps (csr.eOff numR * V.K) + 60)
    (by rw [eC]; exact le_refl _)
  clear hloop hcore hTal layB hcm5 hRBc hctx5 hes5 hX4 hes4 hCm hCB hRBm hcap hcmem hcinj hcsurj
    hprime hbound hMcard recf rec3 rec4 rec5 hX hY y q qq hS hLay hCtx hSet htally hes hdeg hout
    hRB5 hst r1' r2' r3' r4' r5' r6' r7' r8' r9' r10' r11' r12' r13' hW
  refine Ends.mono (T := srOracleFreeRecoverySteps V.nR Tt numJ V.L V.Bb V.C V.Mexp V.K
    (csr.eOff numR) + srKnownToSubSolsSteps (csr.eOff numR * V.K) + 60 + 200) ?_ ?_
    (fun _ h => h)
  rotate_left
  · simp only [Nat.sub_sub]
    apply Nat.le_sub_of_add_le
    light_time
  light_head
  refine Ends.callToThen hcore' ?_ ?_ (by omega) ?_
  · rintro r6 μ6 ⟨ol, p1, p2, p3, p4, p5⟩
    light_skip
    refine ⟨ol, p1, p2, ?_, p4, fun a ha hb => (p5 a ha hb).trans (hlow5 a ha)⟩
    simpa [frame_setLocal] using p3
  · clear_value csrc
    have hsp' : SCRATCH + 7 + 26 < lim.space := by omega
    clear hcore'
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, abs_le, -abs_mul] <;>
        (clear * - hsw hsp'; omega)
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, trivial⟩ <;>
        simp [Expr.val, Op.eval, hEIc, hEDc, hTc, hRc, g4, g6, g12, g13, g16, g17, g18, g20, g21,
          g22, g23, g24, g25, g26]
  · light_time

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
# Shared-rows 2.8532298, S1c top: the entry procedure (`ModSr2CapRecTopWrap`)

`sr2ctpTopBody ne I`: args `[N, numR, numI, numJ, 2^w, T_TAB…L_VAL, eb, Kc, SOLS_OUT, SCRATCH] ++
es` (`ne = es.length`). Calls the spec program (exponents at `SCRATCH + 0..6`), copies `es` to
`CTX + 20 + q` (`CTX = SCRATCH + 39`) and calls the main procedure `sr2ctpMainBody`.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-- The entry procedure. -/
def sr2ctpTopBody (ne : ℕ) (I : Sr2ctpIdx) : Stmt :=
  .call I.iSpec ([v 0, v 14] ++ sr2cmEsArgs 15 ne) (15 + ne) ;;
  .set (15 + ne) (v 14 +' k 39) ;;
  sr2cmEsCopy (15 + ne) 15 ne ;;
  .set (15 + ne) (M (v 9 +' v 1 *' v 3)) ;;
  .ite (v (15 + ne) =' k 0) (.set 0 (k 0))
    (.call I.iMain [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14]
      0)

/-- Steps of the entry procedure. -/
def sr2ctpTopSteps (Tspec Tmain ne : ℕ) : ℕ := Tspec + Tmain + 20 * ne + 120

theorem sr2ctp_frame_lt {l m : List ℤ} {i : ℕ} (hi : i < l.length) :
    frame (l ++ m) i = l[i] := by
  show (l ++ m).getD i 0 = _
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left]

theorem sr2ctp_frame_ge {l m : List ℤ} {i : ℕ} (hi : i < m.length) :
    frame (l ++ m) (l.length + i) = m[i] := by
  show (l ++ m).getD (l.length + i) 0 = _
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
  simp

/-- `lOff` is monotone on `[0, numR·numJ]`. -/
theorem sr2ctp_lOff_mono {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {x : ℕ} :
    ∀ y, x ≤ y → y ≤ numR * numJ → csr.lOff x ≤ csr.lOff y := by
  intro y
  induction y with
  | zero => intro h _; rw [Nat.le_zero.mp h]
  | succ y ih =>
    intro h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [h]
    · exact le_trans (ih (by omega) (by omega)) (csr.hlOff_mono y (by omega))

/-- With no right list entries there are no solutions. -/
theorem sr2ctp_noL {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (h : csr.lOff (numR * numJ) = 0) :
    srListSolsMasked inst sr2stAll = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  simp only [srListSolsMasked, Finset.mem_filter, mem_srListSols] at hs
  obtain ⟨p, hp1, hp2, -⟩ := (csr.hl_mem_iff s.v s.j s.l).mp hs.1.2.1
  have hidx : s.v.val * numJ + s.j.val + 1 ≤ numR * numJ := by
    have := s.v.isLt; have := s.j.isLt; nlinarith
  have h3 := lt_of_lt_of_le (lt_of_le_of_lt hp1 hp2)
    (sr2ctp_lOff_mono csr (x := s.v.val * numJ + s.j.val + 1) (numR * numJ) hidx le_rfl)
  rw [h] at h3; exact Nat.not_lt_zero _ h3

set_option maxHeartbeats 8000000 in
/-- **The entry procedure.** -/
theorem sr2ctpTop_meets {lim : Limits} {P : Program} {dp : ℕ} {I : Sr2ctpIdx} {Q Cp : ℕ}
    {tallyBody : Stmt} {es : List ℕ} (pr : Sr2ctpProgOK P I Q Cp es.length tallyBody)
    {iTop : ℕ}
    (hpTop : P[iTop]? = some (sr2ctpTopBody es.length I))
    {N numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {eb Kc SOLS_OUT SCRATCH eA eB ew Tt R Ltot Tspec dS : ℕ}
    {V : Sr2ctpV}
    (hR : R = csr.eOff numR) (hLt : Ltot = csr.lOff (numR * numJ))
    (hV : V = sr2ctpV N numR numJ (2 ^ w) R Ltot Kc eA eB ew Q Cp SCRATCH es.length)
    (hspec : Meets lim P I.iSpec (dp + 1) ([(N : ℤ), (SCRATCH : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ))) μ Tspec
      (fun _ μ' => μ' (SCRATCH + 1) = (eA : ℤ) ∧ μ' (SCRATCH + 2) = (eB : ℤ) ∧
        μ' (SCRATCH + 5) = (ew : ℤ) ∧ ∀ a < SCRATCH, μ' a = μ a))
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hCp : 1 ≤ Cp) (hdep : dp + 13 + dS ≤ lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hroom : Sr2Room csr lim SCRATCH)
    (hS_sp : SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ SCRATCH)
    (hout : ∀ a, sr2stIn csr a →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ a)
    (hdeg : ∀ v i e, e ∈ inst.E v i → sr2stDeg inst v i e ≤ Kc)
    (hCpS : ∀ L : ℕ, 2 ≤ L → ∃ M : ℕ, 2 ≤ M ∧ 2 ^ M ≤ Cp * L ^ 3 * (Nat.log 2 L + 2) ∧
      L ^ 3 ≤ (Nat.primesLE (2 ^ M - 1)).card)
    (hsp : V.WRK + 1 ≤ lim.space)
    (hwes : ∀ e ∈ es, (e : ℤ) ≤ lim.word)
    (hW : Sr2ctpWords lim V N numR numI numJ (2 ^ w) R Ltot Kc eA eB ew Q Cp SCRATCH csr.T_TAB
      csr.E_OFF csr.E_I csr.E_D csr.L_OFF csr.L_VAL)
    (htally : ∀ (μc : ℕ → ℤ) (hin : ∀ a, sr2stIn csr a → μc a = μ a),
      0 < R → 0 < numJ → 0 < Ltot →
      (∀ i < 20, μc (V.CTX + i) = (sr2ctpCtxL N numR numI numJ (2 ^ w) csr.T_TAB csr.E_OFF csr.E_I
        csr.E_D csr.L_OFF csr.L_VAL R Ltot (2 ^ V.m) (sr2cpSlots numJ V.m) (2 ^ V.Bb) V.WRK V.C0
        V.NR (V.NR * V.Am)).getD i 0) →
      (∀ q (hq : q < es.length), μc (V.CTX + 20 + q) = (es[q] : ℤ)) →
      (∀ a < SCRATCH, μc a = μ a) →
      Sr2crTallySpec lim P tallyBody numJ V.Bb (sr2crSols (sr2ctCsrMove csr hin)) V.CTX V.BK Tt
        (sr2ctpStatic V.CTX es.length (sr2ctCsrMove csr hin)) (sr2ctpOut V.WRK V.BK R (2 ^ V.Bb))
        μc dS) :
    Meets lim P iTop dp
      ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
        [(eb : ℤ), (Kc : ℤ), (SOLS_OUT : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2ctpTopSteps Tspec (sr2ctpMainSteps V N numR numJ (2 ^ w) R Ltot Kc eA eB ew Q Cp Tt)
        es.length)
      (sr2fsPost inst sr2stAll SOLS_OUT SCRATCH μ) := by
  have hCTX : V.CTX = SCRATCH + 39 := by rw [hV]; rfl
  have hWRK : V.CTX + 20 + es.length ≤ V.WRK := by rw [hV]; simp only [sr2ctpV]; omega
  set L15 : List ℤ := [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++
    sr2stCsrArgs csr ++ [(eb : ℤ), (Kc : ℤ), (SOLS_OUT : ℤ), (SCRATCH : ℤ)] with hL15
  have hlen : L15.length = 15 := by simp [hL15, sr2stCsrArgs]
  set esz : List ℤ := es.map (fun e : ℕ => (e : ℤ)) with hesz
  have hY0 : ∀ i (hi : i < es.length), frame (L15 ++ esz) (15 + i) = (es[i] : ℤ) := by
    intro i hi
    rw [← hlen, sr2ctp_frame_ge (by simp [hesz]; omega)]; simp [hesz]
  have hF : ∀ i (hi : i < 15), frame (L15 ++ esz) i = L15[i]'(by omega) := fun i hi =>
    sr2ctp_frame_lt (by omega)
  have hne : ∀ i < 15, i ≠ 15 + es.length := fun i hi => by omega
  have hneq : ∀ i < es.length, 15 + i ≠ 15 + es.length := fun i hi => by omega
  have hbelow := hroom.below
  refine Meets.of_body hpTop ?_
  unfold sr2ctpTopBody sr2ctpTopSteps
  refine Ends.mono (T := Tspec + es.length + 4 + (20 + 10 * es.length + 1 +
    (40 + sr2ctpMainSteps V N numR numJ (2 ^ w) R Ltot Kc eA eB ew Q Cp Tt))) ?_ (by omega)
    (fun _ h => h)
  light_head
  refine Ends.callToThen hspec ?_ ?_ (by omega) ?_
  rotate_left
  · obtain ⟨hs1, hs2⟩ := sr2cmEsArgs_val (lim := lim) (μ := μ) (loc := frame (L15 ++ esz)) es hY0
    refine ⟨fun e he => ?_, ?_⟩
    · rw [List.mem_append] at he
      rcases he with he | he
      · simp at he; rcases he with rfl | rfl <;> simp [Expr.Safe]
      · exact hs1 e he
    · rw [List.map_append, hs2]
      have h0 := hF 0 (by norm_num); have h14 := hF 14 (by norm_num)
      simp [Expr.val, h14, hL15, sr2stCsrArgs, hesz]
  · simp only [List.map_append, List.sum_append, sr2cmEsArgs_cost, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Expr.cost]
    omega
  rintro r1 μ1 ⟨heA, heB, hew, hlow⟩
  set l1 := setLocal (L15 ++ esz) (15 + es.length) r1 with hl1
  have hf1 : ∀ i (hi : i < 15), frame l1 i = L15[i]'(by omega) := fun i hi => by
    rw [hl1, frame_setLocal, if_neg (hne i hi)]; exact hF i hi
  have h14 := hf1 14 (by norm_num)
  have h14' : frame l1 14 = (SCRATCH : ℤ) := by rw [h14]; simp [hL15, sr2stCsrArgs]
  light_head
  refine Ends.setToThen ((SCRATCH : ℤ) + 39) ?_ ?_ ?_
  rotate_left
  · have hS39 : SCRATCH + 39 ≤ lim.space := by omega
    have h14g : (l1[14]?).getD 0 = (SCRATCH : ℤ) := h14'
    simp [Expr.Safe, Expr.val, Op.eval, h14', h14g, abs_le, frame]; omega
  · simp [Stmt.blockCost, Expr.cost, sr2cmEsArgs_cost]; omega
  set l2 := setLocal l1 (15 + es.length) ((SCRATCH : ℤ) + 39) with hl2
  have hX : frame l2 (15 + es.length) = ((SCRATCH + 39 : ℕ) : ℤ) := by
    rw [hl2, frame_setLocal, if_pos rfl]; push_cast; rfl
  have hY : ∀ i (hi : i < es.length), frame l2 (15 + i) = (es[i] : ℤ) := fun i hi => by
    rw [hl2, frame_setLocal, if_neg (hneq i hi), hl1, frame_setLocal, if_neg (hneq i hi)]
    exact hY0 i hi
  have hf2 : ∀ i (hi : i < 15), frame l2 i = L15[i]'(by omega) := fun i hi => by
    rw [hl2, frame_setLocal, if_neg (hne i hi)]; exact hf1 i hi
  have hcopy := sr2cmEsCopy_ends (lim := lim) (P := P) (d := dp) (X := 15 + es.length) (Y := 15)
    (CTX := SCRATCH + 39) es hX hY (by rw [← hCTX]; omega) hsw hwes es.length le_rfl μ1
  light_piece hcopy using sr2cmEsArgs_cost with ⟨loc3, μ2⟩ ⟨hl3, hc1, hc2⟩
  simp only at hl3 hc1 hc2; subst hl3
  have hlow2 : ∀ a < SCRATCH, μ2 a = μ a := fun a ha => by
    rw [hc2 a (Or.inl (by omega))]; exact hlow a ha
  have hin2 : ∀ a, sr2stIn csr a → μ2 a = μ a := fun a ha => hlow2 a (hbelow a ha)
  obtain ⟨csr2, hcsr2⟩ : ∃ c : SrListCsr inst μ2, c = sr2ctCsrMove csr hin2 := ⟨_, rfl⟩
  have hLm : μ2 ((csr.L_OFF : ℤ) + (numR : ℤ) * (numJ : ℤ)).toNat = (Ltot : ℤ) := by
    rw [show ((csr.L_OFF : ℤ) + (numR : ℤ) * (numJ : ℤ)).toNat = csr.L_OFF + numR * numJ by
      push_cast; omega, hLt, hin2 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,
        by omega⟩)))))]
    exact csr.hlOff_mem _ le_rfl
  have hf9 := hf2 9 (by norm_num); have hf1' := hf2 1 (by norm_num)
  have hf3 := hf2 3 (by norm_num)
  simp only [hL15, sr2stCsrArgs, List.cons_append, List.nil_append, List.getElem_cons_succ,
    List.getElem_cons_zero] at hf9 hf1' hf3
  have hLsafe : csr.L_OFF + numR * numJ < lim.space := by
    have := hroom.below (csr.L_OFF + numR * numJ)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))); omega
  have hLsafe' : (csr.L_OFF : ℤ) + (numR : ℤ) * (numJ : ℤ) < lim.space := by exact_mod_cast hLsafe
  have hRJ : (0 : ℤ) ≤ (numR : ℤ) * (numJ : ℤ) := by positivity
  light_head
  refine Ends.setToThen (Ltot : ℤ) ?_ ?_ ?_
  rotate_left
  · have g9 : (l2[9]?).getD 0 = (csr.L_OFF : ℤ) := hf9
    have g1 : (l2[1]?).getD 0 = (numR : ℤ) := hf1'
    have g3 : (l2[3]?).getD 0 = (numJ : ℤ) := hf3
    have hRw' : (numR : ℤ) * (numJ : ℤ) ≤ lim.word := by omega
    simp [Expr.Safe, Expr.val, Op.eval, g9, g1, g3, abs_le, Limits.Addr]
    exact ⟨by omega, hLm⟩
  · simp [Stmt.blockCost, Expr.cost, sr2cmEsArgs_cost]
    omega
  have hfL : ((setLocal l2 (15 + es.length) (Ltot : ℤ))[15 + es.length]?).getD 0 = (Ltot : ℤ) := by
    have := frame_setLocal (l := l2) (x := 15 + es.length) (z := (Ltot : ℤ)) (y := 15 + es.length)
    simpa [frame] using this
  light_if hL0 hL0' : Ltot = 0 using sr2cmEsArgs_cost, hfL
  · light_set (0 : ℤ) using sr2cmEsArgs_cost
    have h0 : ∀ l : List ℤ, frame (setLocal l 0 0) 0 = 0 := fun l => by rw [frame_setLocal]; simp
    simp only [h0]
    exact sr2ctp_post_nil (sr2ctp_noL csr (by omega)) (fun a ha => hlow2 a ha)
  have hMain := sr2ctpMain_meets (lim := lim) (P := P) (dp := dp + 1) (I := I) pr csr2
    (eb := eb) (Kc := Kc) (SOLS_OUT := SOLS_OUT) (SCRATCH := SCRATCH) (eA := eA) (eB := eB)
    (ew := ew) (Tt := Tt) (R := R) (Ltot := Ltot) (V := V) (dS := dS)
    (by rw [hcsr2, hR]; rfl) (by rw [hcsr2, hLt]; rfl) hV hN hQ hCp (by omega) hsw
    (by
      rw [hcsr2]
      refine ⟨hroom.below, hroom.sentinel, fun p hp => ?_⟩
      have hp' : p < csr.lOff (numR * numJ) := hp
      show 0 ≤ μ2 (csr.L_VAL + p) ∧ μ2 (csr.L_VAL + p) < 2 ^ w
      rw [hin2 (csr.L_VAL + p) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
      exact hroom.lrange p hp')
    hS_sp (by subst hcsr2; exact hout) hdeg hCpS
    (by rw [hc2 _ (Or.inl (by omega))]; exact heA) (by rw [hc2 _ (Or.inl (by omega))]; exact heB)
    (by rw [hc2 _ (Or.inl (by omega))]; exact hew) (fun q hq => hc1 q hq) hsp
    (by rw [hcsr2]; exact hW)
    (fun μc hin hR0 hJ0 h1 h2 h3 => by
      subst hcsr2
      exact htally μc (fun a ha => (hin a ha).trans (hin2 a ha)) hR0 hJ0 (by omega) h1 h2
        (fun a ha => (h3 a ha).trans (hlow2 a ha)))
  have hf4 : ∀ i (hi : i < 15), frame (setLocal l2 (15 + es.length) (Ltot : ℤ)) i =
      L15[i]'(by omega) := fun i hi => by
    rw [frame_setLocal, if_neg (hne i hi)]; exact hf2 i hi
  light_head
  refine Ends.callToThen hMain ?_ ?_ (by omega) ?_
  · rintro r μ3 ⟨ol, p1, p2, p3, p4, p5⟩
    light_skip
    refine ⟨ol, p1, p2, ?_, p4,
      fun a ha hb => (p5 a ha hb).trans (hlow2 a ha)⟩
    have p3' : r = (ol.length : ℤ) := by simpa [frame_setLocal] using p3
    show frame (setLocal (setLocal l2 (15 + es.length) (Ltot : ℤ)) 0 r) 0 = _
    rw [frame_setLocal]; simpa using p3'
  · refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
    · subst hcsr2
      simp only [List.map_cons, List.map_nil, Expr.val, hf4 0 (by norm_num), hf4 1 (by norm_num), hf4 2 (by norm_num), hf4 3 (by norm_num), hf4 4 (by norm_num), hf4 5 (by norm_num), hf4 6 (by norm_num), hf4 7 (by norm_num), hf4 8 (by norm_num), hf4 9 (by norm_num), hf4 10 (by norm_num), hf4 11 (by norm_num), hf4 12 (by norm_num), hf4 13 (by norm_num), hf4 14 (by norm_num)]
      simp [hL15, sr2stCsrArgs, sr2ctCsrMove]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
      sr2cmEsArgs_cost, List.map_append, List.sum_append, Stmt.blockCost, Cond.cost]
    omega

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
# Shared-rows 2.8532298, S1c step 2: worker part 2, plan, split and Sr2 tally (`ModSr2CapRecTallyW2`)

`sr2ctW2_ends`: the planner (`Sr2crPlanHypC`) writes split records, `sr2crSplitE`/`sr2crSplitL`
write the split CSR (`sr2crSplitCsr`, `capB' = C0`), and the Sr2 tally (`Sr2ctTalHyp`) with
`Mx` pools `π = sr2ctPi` writes the virtual buckets at `BK`, in the form `sr2ctW3_ends` reads.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

section pure
variable {numR numI numJ w : ℕ}

/-- The count of the split instance. -/
theorem sr2ct_cnt_split {μ0 : ℕ → ℤ} {inst : SrListInst numR numI numJ w}
    (csr : SrListCsr inst μ0) {nR' : ℕ} (rv lo hi hsel hs : ℕ → ℕ) (hrv : ∀ ρ < nR', rv ρ < numR)
    (capB' : ℕ)
    (hcapB : ∀ ρ : Fin nR', ∑ j : Fin numJ,
      (if Sr2crKeepRJ lo hi hsel hs ρ.val j.val then
        (inst.L ⟨rv ρ.val, hrv _ ρ.2⟩ j).card else 0) ≤ capB')
    {Mx : ℕ} (π : Fin numJ → Fin Mx) (πv : Fin numJ → ℕ) (hπv : ∀ j, (π j).val = πv j)
    (ρ : Fin nR') (q : ℕ) (b : Fin Mx) :
    sr2stCnt (sr2crSplitInst inst nR' rv lo hi hsel hs hrv capB' hcapB) π ρ (csr.eI q)
        (csr.eD q) b =
      ∑ j : Fin numJ, (if πv j = b.val ∧ Sr2crKeepRJ lo hi hsel hs ρ.val j ∧
        Sr2ctSol csr (rv ρ.val) q j then 1 else 0) ∧
    sr2stSum (sr2crSplitInst inst nR' rv lo hi hsel hs hrv capB' hcapB) π ρ (csr.eI q)
        (csr.eD q) b =
      ∑ j : Fin numJ, (if πv j = b.val ∧ Sr2crKeepRJ lo hi hsel hs ρ.val j ∧
        Sr2ctSol csr (rv ρ.val) q j then j.val else 0) := by
  have hc : ∀ j : Fin numJ, (π j = b ∧
      (sr2crSplitInst inst nR' rv lo hi hsel hs hrv capB' hcapB).T (csr.eI q) j - csr.eD q ∈
        (sr2crSplitInst inst nR' rv lo hi hsel hs hrv capB' hcapB).L ρ j) ↔
      (πv j = b.val ∧ Sr2crKeepRJ lo hi hsel hs ρ.val j ∧ Sr2ctSol csr (rv ρ.val) q j) := by
    intro j
    have hr := hrv _ ρ.2
    simp only [sr2crSplitInst, Sr2ctSol, sr2ctLm, dif_pos hr, Fin.ext_iff, hπv]
    by_cases hk : Sr2crKeepRJ lo hi hsel hs ρ.val j.val
    · simp [hk]
    · simp [hk]
  refine ⟨?_, ?_⟩
  · unfold sr2stCnt
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => if_congr (hc j) rfl rfl
  · unfold sr2stSum
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => if_congr (hc j) rfl rfl

/-- The reads of the split CSR are the copied reads. -/
theorem sr2ct_split_read {μ μ' : ℕ → ℤ} {inst : SrListInst numR numI numJ w}
    (csr : SrListCsr inst μ) {nRows : ℕ} (rv lo hi hsel hs : ℕ → ℕ)
    (hrv : ∀ ρ < nRows, rv ρ < numR) (capB' : ℕ)
    (hcapB : ∀ ρ : Fin nRows, ∑ j : Fin numJ,
      (if Sr2crKeepRJ lo hi hsel hs ρ.val j.val then
        (inst.L ⟨rv ρ.val, hrv _ ρ.2⟩ j).card else 0) ≤ capB')
    (EO EI ED LO LV : ℕ)
    (hT : ∀ (i : Fin numI) (j : Fin numJ),
      μ' (csr.T_TAB + i.val * numJ + j.val) = ((inst.T i j).val : ℤ))
    (hE : Sr2crEOut μ μ' csr.E_I csr.E_D EO EI ED csr.eOff rv
      (sr2bOff (sr2crELen csr.eOff rv)) nRows)
    (hEend : μ' (EO + nRows) = (sr2bOff (sr2crELen csr.eOff rv) nRows : ℤ))
    (hL : Sr2crLOut μ μ' csr.L_VAL LO LV csr.lOff (sr2crLSrc numJ rv)
      (sr2crLLen csr.lOff numJ rv lo hi hsel hs)
      (sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs)) (nRows * numJ))
    (hLend : μ' (LO + nRows * numJ) =
      (sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (nRows * numJ) : ℤ))
    {ρ t : ℕ} (hρ : ρ < nRows) (ht : t < sr2crELen csr.eOff rv ρ) :
    (sr2crSplitCsr csr rv lo hi hsel hs hrv capB' hcapB EO EI ED LO LV hT hE hEend hL hLend).eI
        (sr2bOff (sr2crELen csr.eOff rv) ρ + t) = csr.eI (csr.eOff (rv ρ) + t) ∧
    (sr2crSplitCsr csr rv lo hi hsel hs hrv capB' hcapB EO EI ED LO LV hT hE hEend hL hLend).eD
        (sr2bOff (sr2crELen csr.eOff rv) ρ + t) = csr.eD (csr.eOff (rv ρ) + t) := by
  obtain ⟨-, -, hA, hB⟩ := sr2cr_split_e_at csr hrv hE hρ ht
  refine ⟨Fin.ext ?_, ?_⟩
  · show (μ' (EI + (sr2bOff (sr2crELen csr.eOff rv) ρ + t))).toNat % numI = _
    rw [hA]; simp [Nat.mod_eq_of_lt (csr.eI _).2]
  · show (((μ' (ED + (sr2bOff (sr2crELen csr.eOff rv) ρ + t))).toNat : ℕ) : ZMod (2 ^ w)) = _
    rw [hB, sr2cr_eD_cast]

/-- The `L` values of the split CSR are keys in range. -/
theorem sr2ct_split_lrange {μ μ' : ℕ → ℤ} {inst : SrListInst numR numI numJ w}
    (csr : SrListCsr inst μ) {nRows : ℕ} (rv lo hi hsel hs : ℕ → ℕ)
    (hrv : ∀ ρ < nRows, rv ρ < numR) {LO LV : ℕ}
    (hL : Sr2crLOut μ μ' csr.L_VAL LO LV csr.lOff (sr2crLSrc numJ rv)
      (sr2crLLen csr.lOff numJ rv lo hi hsel hs)
      (sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs)) (nRows * numJ))
    (hlr : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w) :
    ∀ p < sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (nRows * numJ),
      0 ≤ μ' (LV + p) ∧ μ' (LV + p) < 2 ^ w := by
  intro p hp
  obtain ⟨x, hx, h1, h2⟩ := sr2bOff_row _ _ p hp
  rw [sr2bOff_succ] at h2
  have hJ : 0 < numJ := by
    rcases Nat.eq_zero_or_pos numJ with h | h
    · rw [h, Nat.mul_zero] at hx; omega
    · exact h
  have hxe : x = x / numJ * numJ + x % numJ := (Nat.div_add_mod' x numJ).symm
  have hρ : x / numJ < nRows := (Nat.div_lt_iff_lt_mul hJ).mpr hx
  have hj : x % numJ < numJ := Nat.mod_lt _ hJ
  rw [hxe] at h1 h2
  obtain ⟨-, hlen, hm, heq⟩ := sr2cr_split_l_at csr hrv hL hρ hj
    (t := p - sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (x / numJ * numJ + x % numJ))
    (by omega)
  rw [show sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (x / numJ * numJ + x % numJ) +
    (p - sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (x / numJ * numJ + x % numJ)) = p
    by omega] at heq
  rw [heq]
  have hsl := sr2cr_lt_mul (hrv _ hρ) hj
  have := sr2cr_lOff_mono csr (show rv (x / numJ) * numJ + x % numJ + 1 ≤ numR * numJ by omega)
    le_rfl
  exact hlr _ (by omega)

/-- **The Sr2 tally precondition** for the split instance. -/
theorem sr2ct_pre {S : Sr2NodeSpec} {η : ℚ} {N : ℕ} {es : List ℕ} {lim : Limits}
    {μ μ' : ℕ → ℤ} {inst : SrListInst numR numI numJ w}
    (csr : SrListCsr inst μ) {nRows : ℕ} (rv lo hi hsel hs : ℕ → ℕ)
    (hrv : ∀ ρ < nRows, rv ρ < numR) (capB' : ℕ)
    (hcapB : ∀ ρ : Fin nRows, ∑ j : Fin numJ,
      (if Sr2crKeepRJ lo hi hsel hs ρ.val j.val then
        (inst.L ⟨rv ρ.val, hrv _ ρ.2⟩ j).card else 0) ≤ capB')
    (EO EI ED LO LV : ℕ)
    (hT : ∀ (i : Fin numI) (j : Fin numJ),
      μ' (csr.T_TAB + i.val * numJ + j.val) = ((inst.T i j).val : ℤ))
    (hE : Sr2crEOut μ μ' csr.E_I csr.E_D EO EI ED csr.eOff rv
      (sr2bOff (sr2crELen csr.eOff rv)) nRows)
    (hEend : μ' (EO + nRows) = (sr2bOff (sr2crELen csr.eOff rv) nRows : ℤ))
    (hL : Sr2crLOut μ μ' csr.L_VAL LO LV csr.lOff (sr2crLSrc numJ rv)
      (sr2crLLen csr.lOff numJ rv lo hi hsel hs)
      (sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs)) (nRows * numJ))
    (hLend : μ' (LO + nRows * numJ) =
      (sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (nRows * numJ) : ℤ))
    {Mx POOL SLOTS BK SCR WRK : ℕ} (π : Fin numJ → Fin Mx)
    (hdom : S.dom (es.map (srExchRate N)))
    (hszR : nRows ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
    (hszI : numI ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A -
      (S.st (es.map (srExchRate N))).X + η))
    (hszJ : numJ ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      (S.st (es.map (srExchRate N))).G + η))
    (hszA : inst.capA ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η))
    (hszB : capB' ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B + η))
    (hord : Sr2TightOrd N (S.w (es.map (srExchRate N))) w)
    (hpool : Sr2PoolIn μ' N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N))) η π
      POOL SLOTS)
    (hlr : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w)
    (hTT : csr.T_TAB + numI * numJ ≤ WRK) (hWP : WRK ≤ POOL) (hPE : POOL + numJ ≤ EO)
    (hO1 : EO + nRows + 1 ≤ EI) (hO2 : EI + sr2bOff (sr2crELen csr.eOff rv) nRows ≤ ED)
    (hO3 : ED + sr2bOff (sr2crELen csr.eOff rv) nRows ≤ LO) (hO4 : LO + nRows * numJ + 1 ≤ LV)
    (hO5 : LV + sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (nRows * numJ) +
      2 ^ (w + 1) ≤ BK)
    (hO6 : BK + 3 * (sr2bOff (sr2crELen csr.eOff rv) nRows * Mx) ≤ SCR)
    (hsp : SCR ≤ lim.space) :
    Sr2TallyPre S η N es (sr2crSplitInst inst nRows rv lo hi hsel hs hrv capB' hcapB) μ'
      (sr2crSplitCsr csr rv lo hi hsel hs hrv capB' hcapB EO EI ED LO LV hT hE hEend hL hLend)
      lim π POOL SLOTS BK SCR := by
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ w := ⟨_, rfl⟩
  have hO5' : LV + sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel hs) (nRows * numJ) + 2 * W ≤
      BK := by rw [hW, ← pow_succ']; exact hO5
  clear hO5
  have hin : ∀ a, sr2stIn (sr2crSplitCsr csr rv lo hi hsel hs hrv capB' hcapB EO EI ED LO LV hT
      hE hEend hL hLend) a → (csr.T_TAB ≤ a ∧ a < csr.T_TAB + numI * numJ) ∨ (EO ≤ a ∧ a < BK) := by
    intro a ha
    simp only [sr2stIn, sr2crSplitCsr] at ha
    omega
  exact {
    dom := hdom
    size := ⟨hszR, hszI, hszJ, hszA, hszB⟩
    ord := hord
    pool := hpool
    room := {
      below := fun a ha => by have := hin a ha; omega
      sentinel := by simp only [sr2crSplitCsr]; rw [pow_succ', ← hW]; omega
      lrange := sr2ct_split_lrange csr rv lo hi hsel hs hrv hL hlr }
    pool_below := by omega
    buck_below := by simp only [sr2crSplitCsr]; omega
    pool_disj := fun a ha => by have := hin a ha; omega
    buck_disj := fun a ha => by
      rcases ha with ha | ha
      · have := hin a ha; simp only [sr2crSplitCsr]; omega
      · simp only [sr2crSplitCsr]; omega }

end pure

/-! ## The RAM part -/

theorem sr2ct_in_wrk {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {WRK : ℕ}
    (hcW : csr.T_TAB + numI * numJ ≤ WRK ∧ csr.E_OFF + numR + 1 ≤ WRK ∧
      csr.E_I + csr.eOff numR ≤ WRK ∧ csr.E_D + csr.eOff numR ≤ WRK ∧
      csr.L_OFF + numR * numJ + 1 ≤ WRK ∧ csr.L_VAL + csr.lOff (numR * numJ) ≤ WRK) :
    ∀ a, sr2stIn csr a → a < WRK := by
  intro a ha; unfold sr2stIn at ha; omega

set_option maxHeartbeats 16000000 in
/-- **Worker part 2.** -/
theorem sr2ctW2_ends {lim : Limits} {P : Program} {d ne iPlan iSE iSL iCopy iT TP Tt : ℕ}
    {S : Sr2NodeSpec} {η : ℚ} {es : List ℕ} {need : List ℕ → Need} {t m : ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ)
    {nP POOL_IN BUCKETS Mx K2 H N W2 R SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED
      LO LV BK TG QQ RR QX QXR SCR CTX WRK P2B NRmax EMAX Ltot Hmax : ℕ} (pv : ℕ → ℕ)
    (hPlan : Sr2crPlanHypC inst lim P iPlan TP NRmax Hmax)
    (hSE : P[iSE]? = some (sr2crSplitEBody iCopy)) (hSL : P[iSL]? = some (sr2crSplitLBody iCopy))
    (hCopy : P[iCopy]? = some sr2crCopyBody)
    (hTal : Sr2ctTalHyp S η N es lim P iT Tt need numI numJ w m)
    (hd : d + 4 ≤ lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hlay : Sr2ctLay WRK P2B Mx numJ NRmax EMAX Ltot W2 R QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS
      EO EI ED LO LV BK TG QQ RR QX QXR SCR)
    (hSCR : SCR ≤ lim.space)
    (hcW : csr.T_TAB + numI * numJ ≤ WRK ∧ csr.E_OFF + numR + 1 ≤ WRK ∧
      csr.E_I + csr.eOff numR ≤ WRK ∧ csr.E_D + csr.eOff numR ≤ WRK ∧
      csr.L_OFF + numR * numJ + 1 ≤ WRK ∧ csr.L_VAL + csr.lOff (numR * numJ) ≤ WRK)
    (hCTX : CTX + 20 + es.length ≤ WRK) (hne : ne = es.length)
    (hes : ∀ q (hq : q < es.length), μ (CTX + 20 + q) = (es[q] : ℤ))
    (hW2 : W2 = 2 ^ w) (hMx2 : Mx = 2 ^ m) (hnP2 : nP = 2 ^ t) (hK2 : K2 = 2 ^ (m - t))
    (hLtot : Ltot = csr.lOff (numR * numJ)) (hEMAX : NRmax * inst.capA ≤ EMAX)
    (hadm : Sr2crAdmT numJ t pv) (hpv : ∀ j < numJ, pv j < nP)
    (hHS : ∀ j < numJ, μ (HS + j) = ((pv j / Mx : ℕ) : ℤ) ∧
      μ (POOL + j) = ((pv j % Mx + nP * (j / nP % K2) : ℕ) : ℤ))
    (hH0 : 0 < H) (hHm : H ≤ Hmax) (hHs : ∀ j < numJ, pv j / Mx < H)
    (h2w : 2 ^ w ≤ C0) (hNR : numR * Hmax * C0 + 2 * csr.lOff (numR * numJ) ≤ NRmax * C0)
    (hCw : (2 * C0 : ℤ) ≤ lim.word) (hLw : (csr.lOff (numR * numJ) : ℤ) ≤ lim.word)
    (hNw : (N : ℤ) ≤ lim.word) (hRw : (numR : ℤ) ≤ lim.word) (hIw : (numI : ℤ) ≤ lim.word)
    (hSw : (SLOTS : ℤ) ≤ lim.word) (hHw : (H : ℤ) ≤ lim.word)
    (hdom : S.dom (es.map (srExchRate N)))
    (hszR : NRmax ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
    (hszI : numI ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A -
      (S.st (es.map (srExchRate N))).X + η))
    (hszJ : numJ ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      (S.st (es.map (srExchRate N))).G + η))
    (hszA : inst.capA ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η))
    (hszB : C0 ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B + η))
    (hord : Sr2TightOrd N (S.w (es.map (srExchRate N))) w)
    (hsl1 : numJ ≤ Mx * SLOTS) (hsl2 : Mx ≤ numJ + 1)
    (hsl3 : Mx ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      S.w (es.map (srExchRate N)) + η))
    (hsl4 : 0 < SLOTS)
    (hsl5 : SLOTS ≤ srExpSizeExact N (S.w (es.map (srExchRate N)) -
      (S.st (es.map (srExchRate N))).G + η))
    (hneed : ∀ nR' ≤ NRmax, (need [N, nR', numI, numJ, 2 ^ w]).Ok lim SCR (d + 1))
    (hlr : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w) :
    Ends lim P d (sr2ctW2 ne iPlan iSE iSL iT)
      ⟨frame (setLocal (sr2ctWArgs nP POOL_IN BUCKETS Mx K2 H N numR numI numJ W2 csr.T_TAB
        csr.E_OFF csr.E_I csr.E_D csr.L_OFF csr.L_VAL R SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS
        POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR SCR CTX) 46 0), μ⟩
      (TP + sr2crSplitESteps NRmax EMAX + sr2crSplitLSteps (NRmax * numJ) Ltot + Tt + 4 * ne + 200)
      fun σ => ∃ (nR' P' : ℕ) (lt rT : ℤ) (rv lo hi hsel : ℕ → ℕ),
        σ.loc = frame (sr2ctWArgs nP POOL_IN BUCKETS Mx K2 H N numR numI numJ W2 csr.T_TAB
          csr.E_OFF csr.E_I csr.E_D csr.L_OFF csr.L_VAL R SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS
          POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR SCR CTX ++ [(nR' : ℤ), (P' : ℤ), lt, rT]) ∧
        P' = sr2bOff (sr2crELen csr.eOff rv) nR' ∧ nR' ≤ NRmax ∧ P' ≤ EMAX ∧
        (∀ ρ < nR', σ.mem (ROWS + 4 * ρ) = (rv ρ : ℤ) ∧ σ.mem (ROWS + 4 * ρ + 3) = (hsel ρ : ℤ) ∧
          rv ρ < numR ∧ hsel ρ < H) ∧
        (∀ v < numR, ∀ j < numJ, ((Finset.range nR').filter fun ρ =>
          rv ρ = v ∧ Sr2crKeepRJ lo hi hsel (fun j => pv j / Mx) ρ j).card = 1) ∧
        (∀ ρ < nR', ∀ s < sr2crELen csr.eOff rv ρ, ∀ b < Mx,
          σ.mem (BK + 3 * ((sr2bOff (sr2crELen csr.eOff rv) ρ + s) * Mx + b) + 1) =
            ((∑ j : Fin numJ, (if sr2ctPi t m pv j = b ∧
              Sr2crKeepRJ lo hi hsel (fun j => pv j / Mx) ρ j ∧
              Sr2ctSol csr (rv ρ) (csr.eOff (rv ρ) + s) j then 1 else 0) : ℕ) : ℤ)) ∧
        (∀ ρ < nR', ∀ s < sr2crELen csr.eOff rv ρ, ∀ b < Mx,
          σ.mem (BK + 3 * ((sr2bOff (sr2crELen csr.eOff rv) ρ + s) * Mx + b) + 2) =
            ((∑ j : Fin numJ, (if sr2ctPi t m pv j = b ∧
              Sr2crKeepRJ lo hi hsel (fun j => pv j / Mx) ρ j ∧
              Sr2ctSol csr (rv ρ) (csr.eOff (rv ρ) + s) j then j.val else 0) : ℕ) : ℤ)) ∧
        ∀ a < ROWS, σ.mem a = μ a := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
    e20, e21, e22, e23⟩ := hlay
  replace e17 : BK = LV + Ltot + 2 * W2 := e17
  replace e18 : TG = BK + 3 * (EMAX * Mx) := by rw [e18]; ring
  subst hne
  have hcin := sr2ct_in_wrk csr hcW
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcW
  have hMx0 : 0 < Mx := by rw [hMx2]; positivity
  have hnP0 : 0 < nP := by rw [hnP2]; positivity
  unfold sr2ctW2
  set L0 := sr2ctWArgs nP POOL_IN BUCKETS Mx K2 H N numR numI numJ W2 csr.T_TAB
    csr.E_OFF csr.E_I csr.E_D csr.L_OFF csr.L_VAL R SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS
    POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR SCR CTX with hL0
  have hCw' : (C0 : ℤ) ≤ lim.word := by omega
  -- 1. planner
  light_call (hPlan (d + 1) μ csr C0 ROWS HS H (fun j => pv j / Mx) (by omega) hH0 hHm
    (fun j hj => ⟨(hHS j hj).1, hHs j hj⟩) h2w hNR hCw hLw (by omega) (by omega) (by omega)
    (fun a h1 h2 => ⟨by omega, by omega⟩))
    using hL0, sr2ctWArgs with r μ1 ⟨nR', rv, lo, hi, hsel, rfl, hnR, hrows, hpart, hmass, k1⟩
  have hrv : ∀ ρ < nR', rv ρ < numR := fun ρ hρ => (hrows ρ hρ).2.2.2.2.1
  have k1' : ∀ a, a < ROWS → μ1 a = μ a := fun a ha => k1 a (Or.inl ha)
  set csr1 := sr2ctCsrMove csr (μ' := μ1) (fun a ha => k1' a (by have := hcin a ha; omega))
    with hcsr1
  have hELen : ∀ ρ < nR', sr2crELen csr.eOff rv ρ ≤ inst.capA := fun ρ hρ =>
    csr.row_eLen_le ⟨rv ρ, hrv ρ hρ⟩
  have hP'E : sr2bOff (sr2crELen csr.eOff rv) nR' ≤ EMAX := by
    have h1 := sr2ct_off_le (sr2crELen csr.eOff rv) nR' hELen
    have h2 : nR' * inst.capA ≤ NRmax * inst.capA := Nat.mul_le_mul_right _ hnR
    omega
  have hnRJ : nR' * numJ ≤ NRmax * numJ := Nat.mul_le_mul_right _ hnR
  have hLt : sr2bOff (sr2crLLen csr.lOff numJ rv lo hi hsel (fun j => pv j / Mx)) (nR' * numJ) =
      Ltot := (sr2ct_L_total csr rv lo hi hsel _ hrv hpart).trans hLtot.symm
  -- 2. split E
  light_call (sr2crSplitE_meets (P := P) (p := iSE) (pCopy := iCopy) (d := d + 1) csr1
    (nRows := nR') (ROWS := ROWS) (EO := EO) (EI := EI) (ED := ED) rv hSE hCopy (by omega)
    (fun ρ hρ => ⟨(hrows ρ hρ).1, hrv ρ hρ⟩) hsw (by omega) (by simp only [hcsr1, sr2ctCsrMove]; omega)
    (by simp only [hcsr1, sr2ctCsrMove]; omega) (by simp only [hcsr1, sr2ctCsrMove]; omega)
    (by omega) (by simp only [hcsr1, sr2ctCsrMove]; omega)
    (by simp only [hcsr1, sr2ctCsrMove]; omega)
    (fun a ha => by simp only [hcsr1, sr2ctCsrMove] at ha ⊢; omega)
    (by simp only [hcsr1, sr2ctCsrMove]; omega))
    using hL0, sr2ctWArgs, hcsr1, sr2ctCsrMove, sr2crSplitESteps, sr2crSplitLSteps with r μ2 ⟨rfl, hE, hEend, k2⟩
  have k2' : ∀ a, a < EO → μ2 a = μ1 a := fun a ha => k2 a (Or.inl ha) (Or.inl (by omega))
    (Or.inl (by omega))
  set csr2 := sr2ctCsrMove csr1 (μ' := μ2) (fun a ha => k2' a (by have := hcin a ha; omega))
    with hcsr2
  -- 3. split L
  light_call (sr2crSplitL_meets (P := P) (p := iSL) (pCopy := iCopy) (d := d + 1) csr2
    (nRows := nR') (ROWS := ROWS) (HS := HS) (LO := LO) (LV := LV) rv lo hi hsel
    (fun j => pv j / Mx) hSL hCopy (by omega)
    (fun ρ hρ => by
      obtain ⟨a1, a2, a3, a4, a5, -⟩ := hrows ρ hρ
      rw [k2' _ (by omega), k2' _ (by omega), k2' _ (by omega), k2' _ (by omega)]
      exact ⟨a1, a2, a3, a4, a5⟩)
    (fun j hj => by rw [k2' _ (by omega), k1' _ (by omega)]; exact (hHS j hj).1)
    hsw (by omega) (by omega) (by simp only [hcsr2, hcsr1, sr2ctCsrMove]; omega)
    (by simp only [hcsr2, hcsr1, sr2ctCsrMove]; omega) (by omega)
    (by simp only [hcsr2, hcsr1, sr2ctCsrMove]; omega)
    (fun a ha => by simp only [hcsr2, hcsr1, sr2ctCsrMove] at ha ⊢; omega)
    (by omega))
    using hL0, sr2ctWArgs, hcsr1, hcsr2, sr2ctCsrMove, sr2crSplitESteps, sr2crSplitLSteps
    with r μ3 ⟨rfl, hL, hLend, k3⟩
  have k3' : ∀ a, a < LO → μ3 a = μ2 a := fun a ha => k3 a (Or.inl ha) (Or.inl (by omega))
  have hoffle : ∀ ρ < nR', ∀ s < sr2crELen csr.eOff rv ρ,
      sr2bOff (sr2crELen csr.eOff rv) ρ + s < sr2bOff (sr2crELen csr.eOff rv) nR' := by
    intro ρ hρ s hs
    have := sr2bOff_mono (sr2crELen csr.eOff rv) (show ρ + 1 ≤ nR' by omega)
    rw [sr2bOff_succ] at this; omega
  have hT3 : ∀ (i : Fin numI) (j : Fin numJ),
      μ3 (csr.T_TAB + i.val * numJ + j.val) = ((inst.T i j).val : ℤ) := by
    intro i j
    have := sr2cr_lt_mul i.2 j.2
    rw [k3' _ (by omega), k2' _ (by omega), k1' _ (by omega)]
    exact csr.hT i j
  simp only [hcsr1, sr2ctCsrMove] at hE hEend
  have hE3 : Sr2crEOut μ2 μ3 csr.E_I csr.E_D EO EI ED csr.eOff rv
      (sr2bOff (sr2crELen csr.eOff rv)) nR' := by
    refine ⟨fun ρ' h => by rw [k3' _ (by omega)]; exact hE.1 ρ' h, fun ρ' h s hs => ?_⟩
    obtain ⟨a1, a2⟩ := hE.2 ρ' h s hs
    have := hoffle ρ' h s hs
    have hr := hrv ρ' h
    have := sr2cr_eOff_mono csr (show rv ρ' + 1 ≤ numR by omega) le_rfl
    have hsl : csr.eOff (rv ρ') + s < csr.eOff numR := by unfold sr2crELen at hs; omega
    rw [k3' _ (by omega), k3' _ (by omega), a1, a2, k2' _ (by omega), k2' _ (by omega)]
    exact ⟨rfl, rfl⟩
  have hEend3 : μ3 (EO + nR') = (sr2bOff (sr2crELen csr.eOff rv) nR' : ℤ) := by
    rw [k3' _ (by omega)]; exact hEend
  have hcapB : ∀ ρ : Fin nR', ∑ j : Fin numJ,
      (if Sr2crKeepRJ lo hi hsel (fun j => pv j / Mx) ρ.val j.val then
        (inst.L ⟨rv ρ.val, hrv _ ρ.2⟩ j).card else 0) ≤ C0 := by
    intro ρ
    calc ∑ j : Fin numJ, (if Sr2crKeepRJ lo hi hsel (fun j => pv j / Mx) ρ.val j.val then
          (inst.L ⟨rv ρ.val, hrv _ ρ.2⟩ j).card else 0)
        ≤ ∑ j : Fin numJ, (if Sr2crKeepRJ lo hi hsel (fun j => pv j / Mx) ρ.val j.val then
          csr.lOff (rv ρ.val * numJ + j.val + 1) - csr.lOff (rv ρ.val * numJ + j.val) else 0) :=
          Finset.sum_le_sum fun j _ => by
            split_ifs
            · exact sr2ct_card_le csr ⟨rv ρ.val, hrv _ ρ.2⟩ j
            · exact le_rfl
      _ = ∑ j ∈ Finset.range numJ, (if Sr2crKeepRJ lo hi hsel (fun j => pv j / Mx) ρ.val j then
          csr.lOff (rv ρ.val * numJ + j + 1) - csr.lOff (rv ρ.val * numJ + j) else 0) :=
          Fin.sum_univ_eq_sum_range (fun j => if Sr2crKeepRJ lo hi hsel (fun j => pv j / Mx)
            ρ.val j then csr.lOff (rv ρ.val * numJ + j + 1) - csr.lOff (rv ρ.val * numJ + j)
              else 0) numJ
      _ ≤ C0 := hmass ρ.val ρ.2
  have hπlt : ∀ j : Fin numJ, sr2ctPi t m pv j.val < 2 ^ m := fun j =>
    sr2ctPi_lt (by rw [← hnP2]; exact hpv j j.2)
  set π : Fin numJ → Fin (2 ^ m) := fun j => ⟨sr2ctPi t m pv j.val, hπlt j⟩ with hπd
  have hpool : Sr2PoolIn μ3 N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N))) η π
      POOL SLOTS := by
    refine ⟨fun j => ?_, fun j j' h1 h2 => ?_, hMx2 ▸ hsl1, by positivity, hMx2 ▸ hsl2,
      hMx2 ▸ hsl3, hsl4, hsl5⟩
    · rw [k3' _ (by omega), k2' _ (by omega), k1' _ (by omega), (hHS j j.2).2]
      simp only [hπd, sr2ctPi, hMx2, hnP2, hK2]
    · exact Fin.ext (sr2ctPi_tri hadm (fun u hu => hnP2 ▸ hpv u hu) j.2 j'.2
        (congrArg Fin.val h1) h2)
  have hlr2 : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ2 (csr.L_VAL + p) ∧ μ2 (csr.L_VAL + p) < 2 ^ w := by
    intro p hp
    rw [k2' _ (by omega), k1' _ (by omega)]; exact hlr p hp
  have hPMx' : sr2bOff (sr2crELen csr.eOff rv) nR' ≤ EMAX := hP'E
  have hPMx : sr2bOff (sr2crELen csr.eOff rv) nR' * Mx ≤ EMAX * Mx := Nat.mul_le_mul_right _ hP'E
  have hpre := sr2ct_pre csr2 rv lo hi hsel (fun j => pv j / Mx) hrv C0 hcapB EO EI ED LO LV hT3
    hE3 hEend3 hL hLend π hdom (le_trans hnR hszR) hszI hszJ hszA hszB hord hpool hlr2
    (WRK := WRK) (BK := BK) (SCR := SCR) (POOL := POOL) (SLOTS := SLOTS) c1 (by omega) (by omega) (by omega) (by simp only [hcsr2, hcsr1, sr2ctCsrMove]; omega) (by simp only [hcsr2, hcsr1, sr2ctCsrMove]; omega) (by omega)
    (by simp only [hcsr2, hcsr1, sr2ctCsrMove]; rw [hLt, pow_succ', ← hW2]; omega)
    (by simp only [hcsr2, hcsr1, sr2ctCsrMove]; rw [← hMx2]; omega) hSCR
  have hSw' := hSw
  have hNw' := hNw
  -- 4. the Sr2 tally
  light_head
  refine Ends.callToThen (hTal (d + 1) nR' _ μ3 _ π POOL SLOTS BK SCR hpre (hneed nR' hnR))
    ?_ ?_ ?_ ?_
  · rintro r μ4 ⟨hbk, k4⟩
    light_skip
    have k4' : ∀ a, a < BK → μ4 a = μ3 a := fun a ha => k4 a (by omega) (Or.inl ha)
    have hrd := fun ρ (hρ : ρ < nR') s (hs : s < sr2crELen csr.eOff rv ρ) =>
      sr2ct_split_read csr2 rv lo hi hsel (fun j => pv j / Mx) hrv C0 hcapB EO EI ED LO LV hT3
        hE3 hEend3 hL hLend hρ hs
    have hbkv : ∀ ρ < nR', ∀ s < sr2crELen csr.eOff rv ρ, ∀ b < Mx,
        μ4 (BK + 3 * ((sr2bOff (sr2crELen csr.eOff rv) ρ + s) * Mx + b) + 1) =
          ((∑ j : Fin numJ, (if sr2ctPi t m pv j = b ∧
            Sr2crKeepRJ lo hi hsel (fun j => pv j / Mx) ρ j ∧
            Sr2ctSol csr (rv ρ) (csr.eOff (rv ρ) + s) j then 1 else 0) : ℕ) : ℤ) ∧
        μ4 (BK + 3 * ((sr2bOff (sr2crELen csr.eOff rv) ρ + s) * Mx + b) + 2) =
          ((∑ j : Fin numJ, (if sr2ctPi t m pv j = b ∧
            Sr2crKeepRJ lo hi hsel (fun j => pv j / Mx) ρ j ∧
            Sr2ctSol csr (rv ρ) (csr.eOff (rv ρ) + s) j then j.val else 0) : ℕ) : ℤ) := by
      intro ρ hρ s hs b hb
      have hb' : b < 2 ^ m := hMx2 ▸ hb
      have hsucc := sr2bOff_succ (sr2crELen csr.eOff rv) ρ
      have h := hbk ⟨ρ, hρ⟩ (sr2bOff (sr2crELen csr.eOff rv) ρ + s) (by
        show sr2bOff (sr2crELen csr.eOff rv) ρ ≤ _; omega) (by
        show _ < sr2bOff (sr2crELen csr.eOff rv) (ρ + 1); omega) ⟨b, hb'⟩
      obtain ⟨-, h1, h2⟩ := h
      erw [(hrd ρ hρ s hs).1, (hrd ρ hρ s hs).2] at h1 h2
      obtain ⟨c1', c2'⟩ := sr2ct_cnt_split csr2 rv lo hi hsel (fun j => pv j / Mx) hrv C0 hcapB π
        (fun j => sr2ctPi t m pv j) (fun j => rfl) ⟨ρ, hρ⟩ (csr2.eOff (rv ρ) + s) ⟨b, hb'⟩
      rw [c1'] at h1
      rw [c2'] at h2
      simp only [Fin.val_mk] at h1 h2
      have ea : ∀ c, BK + 3 * ((sr2bOff (sr2crELen csr.eOff rv) ρ + s) * Mx + b) + c =
          BK + 3 * ((sr2bOff (sr2crELen csr.eOff rv) ρ + s) * 2 ^ m + b) + c := by
        intro c; rw [hMx2]
      rw [ea 1, ea 2]
      exact ⟨h1, h2⟩
    refine ⟨nR', sr2bOff (sr2crELen csr.eOff rv) nR',
      ((sr2bOff (sr2crLLen csr2.lOff numJ rv lo hi hsel (fun j => pv j / Mx)) (nR' * numJ) : ℕ) :
        ℤ), r, rv, lo, hi, hsel, ?_, rfl, hnR,
      hP'E, fun ρ hρ => ?_, hpart, fun ρ hρ s hs b hb => (hbkv ρ hρ s hs b hb).1,
      fun ρ hρ s hs b hb => (hbkv ρ hρ s hs b hb).2, fun a ha => ?_⟩
    · simp [hL0, sr2ctWArgs, setLocal, hcsr1, sr2ctCsrMove]
    · obtain ⟨a1, -, -, a4, a5, a6⟩ := hrows ρ hρ
      refine ⟨?_, ?_, a5, a6⟩
      · dsimp only; rw [k4' _ (by omega), k3' _ (by omega), k2' _ (by omega)]; exact a1
      · dsimp only; rw [k4' _ (by omega), k3' _ (by omega), k2' _ (by omega)]; exact a4
    · dsimp only; rw [k4' _ (by omega), k3' _ (by omega), k2' _ (by omega), k1' _ ha]
  · have hes' := sr2ctEsArgs_val (lim := lim)
      (loc := frame (setLocal (setLocal (setLocal (setLocal L0 46 0) 44 (nR' : ℤ)) 45
        ((sr2bOff (sr2crELen csr1.eOff rv) nR' : ℕ) : ℤ)) 46
        ((sr2bOff (sr2crLLen csr2.lOff numJ rv lo hi hsel (fun j => pv j / Mx)) (nR' * numJ) :
          ℕ) : ℤ))) (μ := μ3) (x := 43) (CTX := CTX) es (by simp [hL0, sr2ctWArgs])
      (fun q hq => by rw [k3' _ (by omega), k2' _ (by omega), k1' _ (by omega)]; exact hes q hq)
      (by omega) hsw
    refine ⟨fun e he => ?_, ?_⟩
    · rcases List.mem_append.mp he with he | he
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> light_side [hL0, sr2ctWArgs]
      · exact hes'.1 e he
    · rw [List.map_append, hes'.2]
      congr 1
      simp [hL0, sr2ctWArgs, sr2stCsrArgs, sr2crSplitCsr, hcsr2, hcsr1, sr2ctCsrMove, hW2, hMx2]
  all_goals first
    | omega
    | (simp only [hcsr2, hcsr1, sr2ctCsrMove]
       light_time [List.map_append, List.sum_append, sr2ctEsArgs_cost, sr2crSplitESteps,
        sr2crSplitLSteps])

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
# Shared-rows 2.8532298, S1c step 2: the scatter values (`ModSr2CapRecTallyScat`)

The scatter-add `sr2ctScatAdd` of the virtual buckets `BK` (one per virtual read `p' = off ρ + t`
and virtual pool `b < Mx`) to the targets `BUCKETS + TG[p'] + 3·(b mod nP)` with
`TG[off ρ + t] = 3·((eOff (rv ρ) + t)·nP + hsel ρ·Mx)` gives the original buckets
(`sr2ct_scat_val`), touches no `+0` word (`sr2ct_scat_zero`), and writes only inside the bucket
region (`sr2ct_scat_in`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Finset

theorem sr2ct_dm_eq {n r a s q : ℕ} (ha : a < n) (hq : q < n) :
    r * n + a = s * n + q ↔ r = s ∧ a = q := by
  constructor
  · intro h
    have h1 : (r * n + a) / n = (s * n + q) / n := by rw [h]
    have h2 : (r * n + a) % n = (s * n + q) % n := by rw [h]
    obtain ⟨e1, e2⟩ := sr2cr_divmod (n := n) (ρ := r) ha
    obtain ⟨e3, e4⟩ := sr2cr_divmod (n := n) (ρ := s) hq
    rw [e1, e3] at h1; rw [e2, e4] at h2; exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

section
variable {numR numI numJ w : ℕ}

/-- A flat index `x < off nR' · Mx` is `(off ρ + t)·Mx + b`. -/
theorem sr2ct_x_dec {μ0 : ℕ → ℤ} {inst : SrListInst numR numI numJ w} (csr : SrListCsr inst μ0)
    (rv : ℕ → ℕ) {nR' Mx x : ℕ} (hx : x < sr2bOff (sr2crELen csr.eOff rv) nR' * Mx) :
    ∃ ρ < nR', ∃ t < sr2crELen csr.eOff rv ρ,
      x / Mx = sr2bOff (sr2crELen csr.eOff rv) ρ + t ∧ x % Mx < Mx := by
  have hMx : 0 < Mx := by
    rcases Nat.eq_zero_or_pos Mx with h | h
    · rw [h, Nat.mul_zero] at hx; omega
    · exact h
  have hq : x / Mx < sr2bOff (sr2crELen csr.eOff rv) nR' := (Nat.div_lt_iff_lt_mul hMx).mpr hx
  obtain ⟨ρ, hρ, h1, h2⟩ := sr2bOff_row _ nR' _ hq
  rw [sr2bOff_succ] at h2
  exact ⟨ρ, hρ, x / Mx - sr2bOff (sr2crELen csr.eOff rv) ρ, by omega, by omega,
    Nat.mod_lt _ hMx⟩

/-- The scatter target of flat index `x`. -/
theorem sr2ct_D_val {μ0 : ℕ → ℤ} {inst : SrListInst numR numI numJ w} (csr : SrListCsr inst μ0)
    (rv hsel tg : ℕ → ℕ) {nR' Mx nP BUCKETS : ℕ}
    (htg : ∀ ρ < nR', ∀ t < sr2crELen csr.eOff rv ρ,
      tg (sr2bOff (sr2crELen csr.eOff rv) ρ + t) =
        3 * ((csr.eOff (rv ρ) + t) * nP + hsel ρ * Mx))
    {x : ℕ} (hx : x < sr2bOff (sr2crELen csr.eOff rv) nR' * Mx) :
    ∃ ρ < nR', ∃ t < sr2crELen csr.eOff rv ρ,
      BUCKETS + tg (x / Mx) + 3 * (x % Mx % nP) =
        BUCKETS + 3 * ((csr.eOff (rv ρ) + t) * nP + (hsel ρ * Mx + x % Mx % nP)) ∧
      x % Mx < Mx := by
  obtain ⟨ρ, hρ, t, ht, h1, h2⟩ := sr2ct_x_dec csr rv hx
  refine ⟨ρ, hρ, t, ht, ?_, h2⟩
  rw [h1, htg ρ hρ t ht]; ring

/-- The scatter writes inside the bucket region `[BUCKETS, BUCKETS + 3·R·nP)`. -/
theorem sr2ct_scat_in {μ0 : ℕ → ℤ} {inst : SrListInst numR numI numJ w}
    (csr : SrListCsr inst μ0) {nR' : ℕ} (rv hsel tg : ℕ → ℕ) (hrv : ∀ ρ < nR', rv ρ < numR)
    {Mx nP BUCKETS : ℕ}
    (htg : ∀ ρ < nR', ∀ t < sr2crELen csr.eOff rv ρ,
      tg (sr2bOff (sr2crELen csr.eOff rv) ρ + t) =
        3 * ((csr.eOff (rv ρ) + t) * nP + hsel ρ * Mx))
    (hsm : ∀ ρ < nR', ∀ b < Mx, hsel ρ * Mx + b % nP < nP)
    {x : ℕ} (hx : x < sr2bOff (sr2crELen csr.eOff rv) nR' * Mx) :
    BUCKETS ≤ BUCKETS + tg (x / Mx) + 3 * (x % Mx % nP) + 1 ∧
      BUCKETS + tg (x / Mx) + 3 * (x % Mx % nP) + 2 < BUCKETS + 3 * (csr.eOff numR * nP) := by
  obtain ⟨ρ, hρ, t, ht, hD, hb⟩ := sr2ct_D_val (BUCKETS := BUCKETS) csr rv hsel tg htg hx
  rw [hD]
  have hs := hsm ρ hρ _ hb
  have hr : csr.eOff (rv ρ) + t < csr.eOff numR := by
    have h1 := hrv ρ hρ
    have := sr2cr_eOff_mono csr (show rv ρ + 1 ≤ numR by omega) le_rfl
    unfold sr2crELen at ht; omega
  have : (csr.eOff (rv ρ) + t + 1) * nP ≤ csr.eOff numR * nP := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- The scatter does not touch the `+0` word of a bucket. -/
theorem sr2ct_scat_zero {μ0 : ℕ → ℤ} {inst : SrListInst numR numI numJ w}
    (csr : SrListCsr inst μ0) {nR' : ℕ} (rv hsel tg : ℕ → ℕ) {Mx nP BUCKETS BK : ℕ}
    (htg : ∀ ρ < nR', ∀ t < sr2crELen csr.eOff rv ρ,
      tg (sr2bOff (sr2crELen csr.eOff rv) ρ + t) =
        3 * ((csr.eOff (rv ρ) + t) * nP + hsel ρ * Mx))
    (μ : ℕ → ℤ) (y : ℕ) :
    sr2ctScatAdd μ BK (fun x => BUCKETS + tg (x / Mx) + 3 * (x % Mx % nP))
      (sr2bOff (sr2crELen csr.eOff rv) nR' * Mx) (BUCKETS + 3 * y) = 0 := by
  refine sr2ctScatAdd_out μ BK _ fun x hx => ?_
  obtain ⟨ρ, hρ, t, ht, hD, -⟩ := sr2ct_D_val (BUCKETS := BUCKETS) csr rv hsel tg htg hx
  rw [hD]
  omega

/-- **The scatter values.** For `c ∈ {1, 2}`, the scatter adds to word `c` of bucket `(r, a)`
the `f`-weighted count of the solutions of read `r` in pool `a` of `pv`. -/
theorem sr2ct_scat_val {μ0 : ℕ → ℤ} {inst : SrListInst numR numI numJ w}
    (csr : SrListCsr inst μ0) {nR' : ℕ} (rv lo hi hsel hs : ℕ → ℕ)
    (hrv : ∀ ρ < nR', rv ρ < numR)
    (hpart : ∀ v < numR, ∀ j < numJ,
      ((range nR').filter fun ρ => rv ρ = v ∧ Sr2crKeepRJ lo hi hsel hs ρ j).card = 1)
    {Mx nP : ℕ} (πv pv : Fin numJ → ℕ) (hπ : ∀ j, πv j < Mx)
    (hrec : ∀ j : Fin numJ, hs j * Mx + πv j % nP = pv j)
    (μ : ℕ → ℤ) (BK BUCKETS c : ℕ) (tg : ℕ → ℕ) (hc : c = 1 ∨ c = 2) (f : Fin numJ → ℕ)
    (hBK : ∀ ρ < nR', ∀ t < sr2crELen csr.eOff rv ρ, ∀ b < Mx,
      μ (BK + 3 * ((sr2bOff (sr2crELen csr.eOff rv) ρ + t) * Mx + b) + c) =
        ((∑ j : Fin numJ, (if πv j = b ∧ Sr2crKeepRJ lo hi hsel hs ρ j ∧
          Sr2ctSol csr (rv ρ) (csr.eOff (rv ρ) + t) j then f j else 0) : ℕ) : ℤ))
    (htg : ∀ ρ < nR', ∀ t < sr2crELen csr.eOff rv ρ,
      tg (sr2bOff (sr2crELen csr.eOff rv) ρ + t) =
        3 * ((csr.eOff (rv ρ) + t) * nP + hsel ρ * Mx))
    (hsm : ∀ ρ < nR', ∀ b < Mx, hsel ρ * Mx + b % nP < nP)
    {v r : ℕ} (hv : v < numR) (hr1 : csr.eOff v ≤ r) (hr2 : r < csr.eOff (v + 1))
    {a : ℕ} (ha : a < nP) :
    sr2ctScatAdd μ BK (fun x => BUCKETS + tg (x / Mx) + 3 * (x % Mx % nP))
        (sr2bOff (sr2crELen csr.eOff rv) nR' * Mx) (BUCKETS + 3 * (r * nP + a) + c) =
      ((∑ j : Fin numJ, (if Sr2ctSol csr v r j ∧ pv j = a then f j else 0) : ℕ) : ℤ) := by
  rw [← sr2ct_scatter_math csr rv lo hi hsel hs hrv hpart πv pv hπ hrec f hv hr1 hr2 a]
  unfold sr2ctScatAdd
  rw [sr2ct_sum_mul, sr2ct_sum_off (sr2crELen csr.eOff rv)]
  simp only [Nat.cast_sum]
  refine Finset.sum_congr rfl fun ρ hρ => Finset.sum_congr rfl fun t ht =>
    Finset.sum_congr rfl fun b hb => ?_
  simp only [Finset.mem_range] at hρ ht hb
  obtain ⟨hq, hm⟩ := sr2cr_divmod (n := Mx) (ρ := sr2bOff (sr2crELen csr.eOff rv) ρ + t) hb
  beta_reduce
  rw [hq, hm, htg ρ hρ t ht]
  have hs := hsm ρ hρ b hb
  have hdm := sr2ct_dm_eq (n := nP) (r := r) (a := a) (s := csr.eOff (rv ρ) + t)
    (q := hsel ρ * Mx + b % nP) ha hs
  have key : (BUCKETS + 3 * (r * nP + a) + c =
      BUCKETS + 3 * ((csr.eOff (rv ρ) + t) * nP + hsel ρ * Mx) + 3 * (b % nP) + c) ↔
      (csr.eOff (rv ρ) + t = r ∧ hsel ρ * Mx + b % nP = a) := by
    rw [show ∀ A B : ℕ, (BUCKETS + 3 * A + c = BUCKETS + 3 * B + 3 * (b % nP) + c) ↔
      (A = B + b % nP) from fun A B => by omega, add_assoc, hdm]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  rcases hc with rfl | rfl <;> rw [hBK ρ hρ t ht b hb] <;>
    by_cases hk : csr.eOff (rv ρ) + t = r ∧ hsel ρ * Mx + b % nP = a
  all_goals first
    | (rw [if_pos hk]; have hk' := key.mpr hk; split_ifs <;> first | omega | simp)
    | (rw [if_neg hk]; have hk' := fun h => hk (key.mp h); split_ifs <;> first | omega | simp)

end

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
# Shared-rows 2.8532298, S1c step 2: worker part 3, the scatter back (`ModSr2CapRecTallyW3`)

`sr2ctW3_ends`: after the Sr2 tally wrote the virtual buckets at `BK`, part 3 writes the scatter
targets `TG`, the division tables of the virtual flat indices (`QQ`, `RR`) and of the original
flat indices (`QX`, `QXR`), the initial buckets `(r, 0, 0)` and scatter-adds the virtual counts
and sums: bucket `(r, a)` ends as `(r, #{j | Sol(v, r, j) ∧ p j = a}, Σ j)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

section
variable {numR numI numJ w : ℕ}

/-- The row of a read. -/
theorem sr2ct_row_of {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {r : ℕ} (hr : r < csr.eOff numR) :
    ∃ v < numR, csr.eOff v ≤ r ∧ r < csr.eOff (v + 1) := by
  have key : ∀ n ≤ numR, r < csr.eOff n → ∃ v < n, csr.eOff v ≤ r ∧ r < csr.eOff (v + 1) := by
    intro n
    induction n with
    | zero => intro _ h; rw [csr.heOff_zero] at h; omega
    | succ n ih =>
      intro hn h
      by_cases h' : r < csr.eOff n
      · obtain ⟨v, hv, h1, h2⟩ := ih (by omega) h'
        exact ⟨v, by omega, h1, h2⟩
      · exact ⟨n, by omega, by omega, h⟩
  exact key numR le_rfl hr

end

/-- A word of the bucket region. -/
theorem sr2ct_y_dec {B R nP y : ℕ} (hnP : 0 < nP) (h1 : B ≤ y) (h2 : y < B + 3 * (R * nP)) :
    ∃ r < R, ∃ a < nP, ∃ c < 3, y = B + 3 * (r * nP + a) + c := by
  have hq : (y - B) / 3 < R * nP := by omega
  have hr : (y - B) / 3 / nP < R := (Nat.div_lt_iff_lt_mul hnP).mpr hq
  have hd := Nat.div_add_mod' ((y - B) / 3) nP
  exact ⟨(y - B) / 3 / nP, hr, (y - B) / 3 % nP, Nat.mod_lt _ hnP, (y - B) % 3,
    Nat.mod_lt _ (by norm_num), by omega⟩

theorem sr2ct_sum_ite_le {n : ℕ} (C : Fin n → Prop) [DecidablePred C] (f : Fin n → ℕ) {B : ℕ}
    (hf : ∀ j, f j ≤ B) : ∑ j : Fin n, (if C j then f j else 0) ≤ n * B := by
  calc ∑ j : Fin n, (if C j then f j else 0) ≤ ∑ _j : Fin n, B :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> [exact hf j; exact Nat.zero_le _]
    _ = n * B := by simp

theorem sr2ct_tgw {nP R Mx h : ℕ} (h1 : h * Mx < nP) :
    3 * nP * R + 3 * Mx * h ≤ 3 * (R * nP) + 3 * nP := by
  have e1 : 3 * nP * R = 3 * (R * nP) := by ring
  have e2 : 3 * Mx * h = 3 * (h * Mx) := by ring
  omega

theorem sr2ct_qmb {q E b M : ℕ} (hq : q < E) (hb : b < M) : q * M + b < E * M := by
  have : (q + 1) * M ≤ E * M := Nat.mul_le_mul_right _ hq
  rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem sr2ct_mul_lt {x P M E : ℕ} (hx : x < P * M) (hPE : P ≤ E) : x < E * M :=
  lt_of_lt_of_le hx (Nat.mul_le_mul_right _ hPE)

set_option maxHeartbeats 8000000 in
/-- **Worker part 3.** -/
theorem sr2ctW3_ends {lim : Limits} {P : Program} {d iDM iTg iFill iInit iScat : ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ)
    {nP POOL_IN BUCKETS Mx K2 H N W2 R SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED
      LO LV BK TG QQ RR QX QXR SCR CTX WRK P2B NRmax EMAX Ltot nR' P' : ℕ} {lt rT : ℤ}
    (rv lo hi hsel hs : ℕ → ℕ) (πv pv : Fin numJ → ℕ)
    (hDM : P[iDM]? = some srDivModTabBody) (hTg : P[iTg]? = some (sr2ctTgBody iFill))
    (hFill : P[iFill]? = some sr2ctFillBody) (hInit : P[iInit]? = some sr2ctInitBody)
    (hScat : P[iScat]? = some sr2ctScatBody)
    (hd : d + 2 < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hlay : Sr2ctLay WRK P2B Mx numJ NRmax EMAX Ltot W2 R QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS
      EO EI ED LO LV BK TG QQ RR QX QXR SCR)
    (hSCR : SCR ≤ lim.space) (hnP : 0 < nP) (hMx : 0 < Mx) (hnPB : nP ≤ P2B)
    (hR : R = csr.eOff numR) (hEO : csr.E_OFF + numR + 1 ≤ WRK)
    (hBW : BUCKETS + 3 * (R * nP) ≤ WRK)
    (hw3 : ((3 * (R * nP) + 3 * nP : ℕ) : ℤ) ≤ lim.word)
    (hJw : ((numJ * numJ + numJ : ℕ) : ℤ) ≤ lim.word) (hMw : ((3 * Mx : ℕ) : ℤ) ≤ lim.word)
    (hP'd : sr2bOff (sr2crELen csr.eOff rv) nR' = P')
    (hnR : nR' ≤ NRmax) (hP' : P' ≤ EMAX)
    (hrows : ∀ ρ < nR', μ (ROWS + 4 * ρ) = (rv ρ : ℤ) ∧ μ (ROWS + 4 * ρ + 3) = (hsel ρ : ℤ) ∧
      rv ρ < numR)
    (hbm : ∀ b < Mx, μ (BM + b) = ((b % nP : ℕ) : ℤ))
    (hpart : ∀ v < numR, ∀ j < numJ,
      ((Finset.range nR').filter fun ρ => rv ρ = v ∧ Sr2crKeepRJ lo hi hsel hs ρ j).card = 1)
    (hπ : ∀ j, πv j < Mx) (hrec : ∀ j : Fin numJ, hs j * Mx + πv j % nP = pv j)
    (hsm : ∀ ρ < nR', ∀ b < Mx, hsel ρ * Mx + b % nP < nP)
    (hBK1 : ∀ ρ < nR', ∀ t < sr2crELen csr.eOff rv ρ, ∀ b < Mx,
      μ (BK + 3 * ((sr2bOff (sr2crELen csr.eOff rv) ρ + t) * Mx + b) + 1) =
        ((∑ j : Fin numJ, (if πv j = b ∧ Sr2crKeepRJ lo hi hsel hs ρ j ∧
          Sr2ctSol csr (rv ρ) (csr.eOff (rv ρ) + t) j then 1 else 0) : ℕ) : ℤ))
    (hBK2 : ∀ ρ < nR', ∀ t < sr2crELen csr.eOff rv ρ, ∀ b < Mx,
      μ (BK + 3 * ((sr2bOff (sr2crELen csr.eOff rv) ρ + t) * Mx + b) + 2) =
        ((∑ j : Fin numJ, (if πv j = b ∧ Sr2crKeepRJ lo hi hsel hs ρ j ∧
          Sr2ctSol csr (rv ρ) (csr.eOff (rv ρ) + t) j then j.val else 0) : ℕ) : ℤ)) :
    Ends lim P d (sr2ctW3 iDM iTg iInit iScat)
      ⟨frame (sr2ctWArgs nP POOL_IN BUCKETS Mx K2 H N numR numI numJ W2 csr.T_TAB csr.E_OFF
        csr.E_I csr.E_D csr.L_OFF csr.L_VAL R SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO
        EI ED LO LV BK TG QQ RR QX QXR SCR CTX ++ [(nR' : ℤ), (P' : ℤ), lt, rT]), μ⟩
      (sr2ctTgSteps nR' P' + srDivModTabSteps (P' * Mx) + srDivModTabSteps (R * nP) +
        sr2ctInitSteps (R * nP) + sr2ctScatSteps (P' * Mx) + 100)
      fun σ =>
        (∀ v < numR, ∀ r, csr.eOff v ≤ r → r < csr.eOff (v + 1) → ∀ a < nP,
          σ.mem (BUCKETS + 3 * (r * nP + a)) = (r : ℤ) ∧
          σ.mem (BUCKETS + 3 * (r * nP + a) + 1) =
            ((∑ j : Fin numJ, (if Sr2ctSol csr v r j ∧ pv j = a then 1 else 0) : ℕ) : ℤ) ∧
          σ.mem (BUCKETS + 3 * (r * nP + a) + 2) =
            ((∑ j : Fin numJ, (if Sr2ctSol csr v r j ∧ pv j = a then j.val else 0) : ℕ) : ℤ)) ∧
        ∀ a, a < WRK → (a < BUCKETS ∨ BUCKETS + 3 * (R * nP) ≤ a) → σ.mem a = μ a := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
    e20, e21, e22, e23⟩ := hlay
  subst hP'd
  replace e17 : BK = LV + Ltot + 2 * W2 := e17
  replace e18 : TG = BK + 3 * (EMAX * Mx) := by rw [e18]; ring
  have hrv : ∀ ρ < nR', rv ρ < numR := fun ρ hρ => (hrows ρ hρ).2.2
  have hPM : sr2bOff (sr2crELen csr.eOff rv) nR' * Mx ≤ EMAX * Mx := Nat.mul_le_mul_right _ hP'
  have hRP : R * nP ≤ R * P2B := Nat.mul_le_mul_left _ hnPB
  have h3nP : ((3 * nP : ℕ) : ℤ) ≤ lim.word := by push_cast at hw3 ⊢; omega
  have h3nP' : 3 * (nP : ℤ) ≤ lim.word := by push_cast at h3nP; exact h3nP
  have h3Mx' : 3 * (Mx : ℤ) ≤ lim.word := by push_cast at hMw; exact hMw
  have hMxs : Mx ≤ lim.space := by omega
  have hnPs : nP ≤ lim.space := by omega
  unfold sr2ctW3
  set L1 := sr2ctWArgs nP POOL_IN BUCKETS Mx K2 H N numR numI numJ W2 csr.T_TAB csr.E_OFF
    csr.E_I csr.E_D csr.L_OFF csr.L_VAL R SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO
    EI ED LO LV BK TG QQ RR QX QXR SCR CTX ++
      [(nR' : ℤ), ((sr2bOff (sr2crELen csr.eOff rv) nR' : ℕ) : ℤ), lt, rT] with hL1
  -- 1. targets
  have hPMw : ((sr2bOff (sr2crELen csr.eOff rv) nR' : ℕ) : ℤ) * (Mx : ℤ) ≤ lim.word := by
    have : ((sr2bOff (sr2crELen csr.eOff rv) nR' * Mx : ℕ) : ℤ) ≤ lim.word := by omega
    push_cast at this; exact this
  have hRnPw : (R : ℤ) * (nP : ℤ) ≤ lim.word := by
    have : ((R * nP : ℕ) : ℤ) ≤ lim.word := by omega
    push_cast at this; exact this
  light_call (sr2ctTg_meets (P := P) (p := iTg) (pFill := iFill) (d := d + 1) csr (nRows := nR')
    (ROWS := ROWS) (TG := TG) (nP3 := 3 * nP) (M3 := 3 * Mx) rv hsel hTg hFill (by omega)
    (fun ρ hρ => hrows ρ hρ) hsw (by omega) (by omega) (by omega)
    (fun ρ hρ => by
      have h1 := hsm ρ hρ 0 hMx
      rw [Nat.zero_mod, Nat.add_zero] at h1
      have h2 := sr2ct_tgw (R := R) h1
      rw [hR] at h2
      exact le_trans (by exact_mod_cast h2) (hR ▸ hw3))
    (fun a ha => ⟨by omega, by omega⟩))
    using hL1, sr2ctWArgs with r μ1 ⟨rfl, t1, k1⟩
  light_call (sr2ctDivMod_meets (P := P) (p := iDM) (dp := d + 1)
    (n := sr2bOff (sr2crELen csr.eOff rv) nR' * Mx) (d := Mx) (QUOT := QQ) (REM := RR) (μ := μ1)
    hDM hMx hsw (by omega) (by omega) (by omega) (by omega))
    using hL1, sr2ctWArgs with r μ2 ⟨t2, k2⟩
  light_call (sr2ctDivMod_meets (P := P) (p := iDM) (dp := d + 1)
    (n := R * nP) (d := nP) (QUOT := QX) (REM := QXR) (μ := μ2)
    hDM hnP hsw (by omega) (by omega) (by omega) (by omega))
    using hL1, sr2ctWArgs with r μ3 ⟨t3, k3⟩
  light_call (sr2ctInit_meets (P := P) (p := iInit) (d := d + 1) (μ := μ3) (n := R * nP) (QX := QX)
    (BUCKETS := BUCKETS) (fun x => x / nP) hInit hsw (fun x hx => (t3 x hx).1)
    ⟨by omega, by omega⟩ (Or.inr (by omega)))
    using hL1, sr2ctWArgs with r μ4 ⟨rfl, t4, k4⟩
  -- memory after the first four calls
  have k40 : ∀ a, a < TG → (a < BUCKETS ∨ BUCKETS + 3 * (R * nP) ≤ a) → μ4 a = μ a := by
    intro a h1 h2
    rw [k4 a h2, k3 a (by omega) (by omega), k2 a (by omega) (by omega), k1 a (by omega)]
  have kTG : ∀ q < EMAX, μ4 (TG + q) = μ1 (TG + q) := by
    intro q hq
    rw [k4 _ (by omega), k3 _ (by omega) (by omega), k2 _ (by omega) (by omega)]
  have hoffle : ∀ ρ < nR', ∀ t < sr2crELen csr.eOff rv ρ,
      sr2bOff (sr2crELen csr.eOff rv) ρ + t < sr2bOff (sr2crELen csr.eOff rv) nR' := by
    intro ρ hρ t ht
    have := sr2bOff_mono (sr2crELen csr.eOff rv) (show ρ + 1 ≤ nR' by omega)
    rw [sr2bOff_succ] at this; omega
  set tg : ℕ → ℕ := fun q => (μ1 (TG + q)).toNat with htgd
  have htg : ∀ ρ < nR', ∀ t < sr2crELen csr.eOff rv ρ,
      tg (sr2bOff (sr2crELen csr.eOff rv) ρ + t) =
        3 * ((csr.eOff (rv ρ) + t) * nP + hsel ρ * Mx) := by
    intro ρ hρ t ht
    simp only [htgd]
    rw [t1 ρ hρ t ht, Int.toNat_natCast]; ring
  have hBKa : ∀ ρ < nR', ∀ t < sr2crELen csr.eOff rv ρ, ∀ b < Mx, ∀ c < 3,
      μ4 (BK + 3 * ((sr2bOff (sr2crELen csr.eOff rv) ρ + t) * Mx + b) + c) =
        μ (BK + 3 * ((sr2bOff (sr2crELen csr.eOff rv) ρ + t) * Mx + b) + c) := by
    intro ρ hρ t ht b hb c hc
    have h1 := sr2ct_qmb (hoffle ρ hρ t ht) hb
    have h2 := sr2ct_mul_lt h1 hP'
    exact k40 _ (by omega) (Or.inr (by omega))
  have hBK1' : ∀ ρ < nR', ∀ t < sr2crELen csr.eOff rv ρ, ∀ b < Mx,
      μ4 (BK + 3 * ((sr2bOff (sr2crELen csr.eOff rv) ρ + t) * Mx + b) + 1) =
        ((∑ j : Fin numJ, (if πv j = b ∧ Sr2crKeepRJ lo hi hsel hs ρ j ∧
          Sr2ctSol csr (rv ρ) (csr.eOff (rv ρ) + t) j then (fun _ => 1) j else 0) : ℕ) : ℤ) :=
    fun ρ hρ t ht b hb => (hBKa ρ hρ t ht b hb 1 (by norm_num)).trans (hBK1 ρ hρ t ht b hb)
  have hBK2' : ∀ ρ < nR', ∀ t < sr2crELen csr.eOff rv ρ, ∀ b < Mx,
      μ4 (BK + 3 * ((sr2bOff (sr2crELen csr.eOff rv) ρ + t) * Mx + b) + 2) =
        ((∑ j : Fin numJ, (if πv j = b ∧ Sr2crKeepRJ lo hi hsel hs ρ j ∧
          Sr2ctSol csr (rv ρ) (csr.eOff (rv ρ) + t) j then (fun j : Fin numJ => j.val) j
            else 0) : ℕ) : ℤ) :=
    fun ρ hρ t ht b hb => (hBKa ρ hρ t ht b hb 2 (by norm_num)).trans (hBK2 ρ hρ t ht b hb)
  have hx_dec : ∀ x < sr2bOff (sr2crELen csr.eOff rv) nR' * Mx, ∃ ρ < nR',
      ∃ t < sr2crELen csr.eOff rv ρ, x = (sr2bOff (sr2crELen csr.eOff rv) ρ + t) * Mx + x % Mx ∧
        x / Mx = sr2bOff (sr2crELen csr.eOff rv) ρ + t ∧ x % Mx < Mx := by
    intro x hx
    obtain ⟨ρ, hρ, t, ht, h1, h2⟩ := sr2ct_x_dec csr rv hx
    refine ⟨ρ, hρ, t, ht, ?_, h1, h2⟩
    rw [← h1]; exact (Nat.div_add_mod' x Mx).symm
  have hin := fun x (hx : x < sr2bOff (sr2crELen csr.eOff rv) nR' * Mx) =>
    sr2ct_scat_in (BUCKETS := BUCKETS) csr rv hsel tg hrv htg hsm hx
  set Dx : ℕ → ℕ := fun x => BUCKETS + tg (x / Mx) + 3 * (x % Mx % nP) with hDx
  have hval : ∀ v < numR, ∀ r, csr.eOff v ≤ r → r < csr.eOff (v + 1) → ∀ a < nP,
      sr2ctScatAdd μ4 BK Dx (sr2bOff (sr2crELen csr.eOff rv) nR' * Mx)
          (BUCKETS + 3 * (r * nP + a) + 1) =
        ((∑ j : Fin numJ, (if Sr2ctSol csr v r j ∧ pv j = a then 1 else 0) : ℕ) : ℤ) ∧
      sr2ctScatAdd μ4 BK Dx (sr2bOff (sr2crELen csr.eOff rv) nR' * Mx)
          (BUCKETS + 3 * (r * nP + a) + 2) =
        ((∑ j : Fin numJ, (if Sr2ctSol csr v r j ∧ pv j = a then j.val else 0) : ℕ) : ℤ) ∧
      sr2ctScatAdd μ4 BK Dx (sr2bOff (sr2crELen csr.eOff rv) nR' * Mx)
          (BUCKETS + 3 * (r * nP + a)) = 0 := by
    intro v hv r hr1 hr2 a ha
    refine ⟨sr2ct_scat_val csr rv lo hi hsel hs hrv hpart πv pv hπ hrec μ4 BK BUCKETS 1 tg
        (Or.inl rfl) (fun _ => 1) hBK1' htg hsm hv hr1 hr2 ha,
      sr2ct_scat_val csr rv lo hi hsel hs hrv hpart πv pv hπ hrec μ4 BK BUCKETS 2 tg
        (Or.inr rfl) (fun j => j.val) hBK2' htg hsm hv hr1 hr2 ha,
      sr2ct_scat_zero csr rv hsel tg htg μ4 _⟩
  have hRr : ∀ v < numR, ∀ r, r < csr.eOff (v + 1) → r < R := by
    intro v hv r hr
    have := sr2cr_eOff_mono csr (show v + 1 ≤ numR by omega) le_rfl
    omega
  have hrnp : ∀ r < R, ∀ a < nP, r * nP + a < R * nP := by
    intro r hr a ha
    have : (r + 1) * nP ≤ R * nP := Nat.mul_le_mul_right _ hr
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  light_call (sr2ctScat_meets (P := P) (p := iScat) (d := d + 1) (μ := μ4)
    (XT := sr2bOff (sr2crELen csr.eOff rv) nR' * Mx) (QQ := QQ) (RR := RR) (TG := TG) (BM := BM)
    (BK := BK) (BUCKETS := BUCKETS) (WB := BUCKETS) (WS := 3 * (R * nP))
    (fun x => x / Mx) (fun x => x % Mx) tg (fun b => b % nP) hScat hsw
    (fun x hx => by
      obtain ⟨ρ, hρ, t, ht, hxe, hq, hm⟩ := hx_dec x hx
      have hxE := sr2ct_mul_lt hx hP'
      have hq' := hoffle ρ hρ t ht
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [k4 _ (by omega), k3 _ (by omega) (by omega)]; exact (t2 x hx).1
      · rw [k4 _ (by omega), k3 _ (by omega) (by omega)]; exact (t2 x hx).2
      · rw [kTG _ (by omega), hq, htgd]
        dsimp only
        rw [t1 ρ hρ t ht, Int.toNat_natCast]
      · rw [k40 _ (by omega) (Or.inr (by omega)), hbm _ hm])
    (fun x hx a ha => by
      have hxE := sr2ct_mul_lt hx hP'
      have hq : x / Mx < EMAX := (Nat.div_lt_iff_lt_mul hMx).mpr hxE
      have hm := Nat.mod_lt x hMx
      beta_reduce at ha
      generalize x / Mx = q at hq ha
      generalize x % Mx = m' at hm ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, Or.inr (by omega)⟩)
    (fun x hx => hR ▸ hin x hx) (by omega)
    (fun x hx => by
      obtain ⟨ρ, hρ, t, ht, hxe, -, hm⟩ := hx_dec x hx
      rw [hxe, hBK1' ρ hρ t ht _ hm, hBK2' ρ hρ t ht _ hm]
      exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩)
    (fun y hy1 hy2 => by
      obtain ⟨r, hr, a, ha, c, hc, rfl⟩ := sr2ct_y_dec hnP hy1 hy2
      obtain ⟨v, hv, hv1, hv2⟩ := sr2ct_row_of csr (hR ▸ hr)
      obtain ⟨u0, u1, u2⟩ := t4 (r * nP + a) (hrnp r hr a ha)
      obtain ⟨s1, s2, s0⟩ := hval v hv r hv1 hv2 a ha
      have hdiv := (sr2cr_divmod (n := nP) (ρ := r) ha).1
      interval_cases c
      · rw [Nat.add_zero, u0, s0, hdiv]
        have : (r : ℤ) ≤ (R : ℤ) * (nP : ℤ) := by
          exact_mod_cast le_trans hr.le (Nat.le_mul_of_pos_right _ hnP)
        exact ⟨Nat.cast_nonneg _, by omega⟩
      · rw [u1, s1]
        have := sr2ct_sum_ite_le (fun j => Sr2ctSol csr v r j ∧ pv j = a) (fun _ => 1)
          (B := 1) (fun _ => le_rfl)
        refine ⟨le_rfl, ?_⟩
        have h' : ((∑ j : Fin numJ, (if Sr2ctSol csr v r j ∧ pv j = a then 1 else 0) : ℕ) : ℤ) ≤
            ((numJ * numJ + numJ : ℕ) : ℤ) := by exact_mod_cast (by omega)
        omega
      · rw [u2, s2]
        have := sr2ct_sum_ite_le (fun j => Sr2ctSol csr v r j ∧ pv j = a) (fun j => j.val)
          (B := numJ) (fun j => j.isLt.le)
        refine ⟨le_rfl, ?_⟩
        have h' : ((∑ j : Fin numJ, (if Sr2ctSol csr v r j ∧ pv j = a then j.val else 0) : ℕ) :
            ℤ) ≤ ((numJ * numJ + numJ : ℕ) : ℤ) := by exact_mod_cast (by omega)
        omega))
    using hL1, sr2ctWArgs with r μ5 ⟨rfl, t5⟩
  light_set (0 : ℤ)
  refine ⟨fun v hv r hr1 hr2 a ha => ?_, fun a ha1 ha2 => ?_⟩
  · dsimp only
    have hr := hRr v hv r hr2
    obtain ⟨u0, u1, u2⟩ := t4 (r * nP + a) (hrnp r hr a ha)
    obtain ⟨s1, s2, s0⟩ := hval v hv r hr1 hr2 a ha
    have hdiv := (sr2cr_divmod (n := nP) (ρ := r) ha).1
    rw [t5, t5, t5, u0, u1, u2, s0, s1, s2, hdiv]
    simp
  · dsimp only
    rw [t5, k40 a (by omega) ha2]
    have : sr2ctScatAdd μ4 BK Dx (sr2bOff (sr2crELen csr.eOff rv) nR' * Mx) a = 0 :=
      sr2ctScatAdd_out μ4 BK Dx fun x hx => by
        have := hR ▸ hin x hx
        simp only [hDx]; omega
    rw [this, add_zero]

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
# Shared-rows 2.8532298, S1c step 2: the worker and the tally contract (`ModSr2CapRecTallyTop`)

`sr2ctWork_meets`: the worker `sr2ctWorkBody = W1 ;; (W2 ;; W3)` as a procedure.
`sr2ctTally_spec`: `sr2ctMainBody` serves `Sr2crTallySpec` for the reads of the capped instance.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## 1. Pure helpers -/

theorem sr2ct_nPK2 {t m : ℕ} : 2 ^ t * 2 ^ (m - t) ≤ 2 ^ m + 2 ^ t := by
  rcases le_or_gt t m with h | h
  · rw [sr2ct_pow_mul_sub h]; exact Nat.le_add_right _ _
  · rw [show m - t = 0 by omega, pow_zero, Nat.mul_one]; exact Nat.le_add_left _ _

theorem sr2ct_K2_le {t m : ℕ} : 2 ^ (m - t) ≤ 2 ^ m :=
  Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

theorem sr2ct_H_le {t m : ℕ} : 2 ^ (t - m) ≤ 2 ^ t :=
  Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

theorem sr2ct_hsm {t m h b : ℕ} (hh : h < 2 ^ (t - m)) (hb : b < 2 ^ m) :
    h * 2 ^ m + b % 2 ^ t < 2 ^ t := by
  rcases le_or_gt t m with htm | htm
  · rw [show t - m = 0 by omega, pow_zero] at hh
    rw [show h = 0 by omega, Nat.zero_mul, Nat.zero_add]
    exact Nat.mod_lt _ (by positivity)
  · have hbt : b < 2 ^ t := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) htm.le)
    rw [Nat.mod_eq_of_lt hbt]
    have e : 2 ^ (t - m) * 2 ^ m = 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel htm.le]
    have : (h + 1) * 2 ^ m ≤ 2 ^ (t - m) * 2 ^ m := Nat.mul_le_mul_right _ hh
    rw [Nat.add_mul, Nat.one_mul, e] at this
    omega

theorem sr2ct_Hmax {t m Hmax P2B : ℕ} (h1 : 1 ≤ Hmax) (h2 : P2B ≤ Hmax * 2 ^ m)
    (h3 : 2 ^ t ≤ P2B) : 2 ^ (t - m) ≤ Hmax := by
  rcases le_or_gt t m with htm | htm
  · rw [show t - m = 0 by omega, pow_zero]; exact h1
  · have e : 2 ^ (t - m) * 2 ^ m = 2 ^ t := by rw [← pow_add, Nat.sub_add_cancel htm.le]
    have : 2 ^ (t - m) * 2 ^ m ≤ Hmax * 2 ^ m := by omega
    exact Nat.le_of_mul_le_mul_right this (by positivity)

/-! ## 2. The worker -/

/-- Steps of the worker. -/
def sr2ctWSteps (P2B Mx numJ TP NRmax EMAX Ltot Tt ne R : ℕ) : ℕ :=
  (srDivModTabSteps P2B + srDivModTabSteps Mx + 2 * srDivModTabSteps numJ + sr2ctPiSteps numJ +
    80) +
  (TP + sr2crSplitESteps NRmax EMAX + sr2crSplitLSteps (NRmax * numJ) Ltot + Tt + 4 * ne + 200) +
  (sr2ctTgSteps NRmax EMAX + srDivModTabSteps (EMAX * Mx) + srDivModTabSteps (R * P2B) +
    sr2ctInitSteps (R * P2B) + sr2ctScatSteps (EMAX * Mx) + 100)

set_option maxHeartbeats 16000000 in
/-- **The worker.** -/
theorem sr2ctWork_meets {lim : Limits} {P : Program}
    {d ne iW iDM iPi iPlan iSE iSL iCopy iT iTg iFill iInit iScat TP Tt : ℕ}
    {S : Sr2NodeSpec} {η : ℚ} {es : List ℕ} {need : List ℕ → Need} {t m : ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ)
    {nP POOL_IN BUCKETS Mx K2 H N W2 R SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED
      LO LV BK TG QQ RR QX QXR SCR CTX WRK P2B NRmax EMAX Ltot Hmax : ℕ} (pv : ℕ → ℕ)
    (hW : P[iW]? = some (sr2ctWorkBody ne iDM iPi iPlan iSE iSL iT iTg iInit iScat))
    (hDM : P[iDM]? = some srDivModTabBody) (hPi : P[iPi]? = some sr2ctPiBody)
    (hPlan : Sr2crPlanHypC inst lim P iPlan TP NRmax Hmax)
    (hSE : P[iSE]? = some (sr2crSplitEBody iCopy)) (hSL : P[iSL]? = some (sr2crSplitLBody iCopy))
    (hCopy : P[iCopy]? = some sr2crCopyBody)
    (hTal : Sr2ctTalHyp S η N es lim P iT Tt need numI numJ w m)
    (hTg : P[iTg]? = some (sr2ctTgBody iFill)) (hFill : P[iFill]? = some sr2ctFillBody)
    (hInit : P[iInit]? = some sr2ctInitBody) (hScat : P[iScat]? = some sr2ctScatBody)
    (hd : d + 4 ≤ lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hlay : Sr2ctLay WRK P2B Mx numJ NRmax EMAX Ltot W2 R QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS
      EO EI ED LO LV BK TG QQ RR QX QXR SCR)
    (hSCR : SCR ≤ lim.space)
    (hcW : csr.T_TAB + numI * numJ ≤ WRK ∧ csr.E_OFF + numR + 1 ≤ WRK ∧
      csr.E_I + csr.eOff numR ≤ WRK ∧ csr.E_D + csr.eOff numR ≤ WRK ∧
      csr.L_OFF + numR * numJ + 1 ≤ WRK ∧ csr.L_VAL + csr.lOff (numR * numJ) ≤ WRK)
    (hCTX : CTX + 20 + es.length ≤ WRK) (hne : ne = es.length)
    (hes : ∀ q (hq : q < es.length), μ (CTX + 20 + q) = (es[q] : ℤ))
    (hW2 : W2 = 2 ^ w) (hMx2 : Mx = 2 ^ m) (hnP2 : nP = 2 ^ t) (hK2 : K2 = 2 ^ (m - t))
    (hH : H = 2 ^ (t - m)) (hHm1 : 1 ≤ Hmax) (hHm2 : P2B ≤ Hmax * Mx) (hnPB : nP ≤ P2B)
    (hR : R = csr.eOff numR) (hLtot : Ltot = csr.lOff (numR * numJ))
    (hEMAX : NRmax * inst.capA ≤ EMAX) (hBW : BUCKETS + 3 * (R * nP) ≤ WRK)
    (hadm : Sr2crAdmT numJ t pv)
    (hpv : ∀ j < numJ, μ (POOL_IN + j) = (pv j : ℤ) ∧ pv j < nP) (hPI : POOL_IN + numJ ≤ WRK)
    (h2w : 2 ^ w ≤ C0) (hNR : numR * Hmax * C0 + 2 * csr.lOff (numR * numJ) ≤ NRmax * C0)
    (hCw : (2 * C0 : ℤ) ≤ lim.word) (hLw : (csr.lOff (numR * numJ) : ℤ) ≤ lim.word)
    (hNw : (N : ℤ) ≤ lim.word) (hRw : (numR : ℤ) ≤ lim.word) (hIw : (numI : ℤ) ≤ lim.word)
    (hSw : (SLOTS : ℤ) ≤ lim.word)
    (hw3 : ((3 * (R * nP) + 3 * nP : ℕ) : ℤ) ≤ lim.word)
    (hJw : ((numJ * numJ + numJ : ℕ) : ℤ) ≤ lim.word) (hMw : ((3 * Mx : ℕ) : ℤ) ≤ lim.word)
    (hdom : S.dom (es.map (srExchRate N)))
    (hszR : NRmax ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
    (hszI : numI ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A -
      (S.st (es.map (srExchRate N))).X + η))
    (hszJ : numJ ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      (S.st (es.map (srExchRate N))).G + η))
    (hszA : inst.capA ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η))
    (hszB : C0 ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B + η))
    (hord : Sr2TightOrd N (S.w (es.map (srExchRate N))) w)
    (hsl1 : numJ ≤ Mx * SLOTS) (hsl2 : Mx ≤ numJ + 1)
    (hsl3 : Mx ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      S.w (es.map (srExchRate N)) + η))
    (hsl4 : 0 < SLOTS)
    (hsl5 : SLOTS ≤ srExpSizeExact N (S.w (es.map (srExchRate N)) -
      (S.st (es.map (srExchRate N))).G + η))
    (hneed : ∀ nR' ≤ NRmax, (need [N, nR', numI, numJ, 2 ^ w]).Ok lim SCR (d + 1))
    (hlr : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w) :
    Meets lim P iW d (sr2ctWArgs nP POOL_IN BUCKETS Mx K2 H N numR numI numJ W2 csr.T_TAB
        csr.E_OFF csr.E_I csr.E_D csr.L_OFF csr.L_VAL R SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS
        POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR SCR CTX) μ
      (sr2ctWSteps P2B Mx numJ TP NRmax EMAX Ltot Tt ne R)
      (fun _ μ' =>
        (∀ v < numR, ∀ r, csr.eOff v ≤ r → r < csr.eOff (v + 1) → ∀ a < nP,
          μ' (BUCKETS + 3 * (r * nP + a)) = (r : ℤ) ∧
          μ' (BUCKETS + 3 * (r * nP + a) + 1) =
            ((∑ j : Fin numJ, (if Sr2ctSol csr v r j ∧ pv j = a then 1 else 0) : ℕ) : ℤ) ∧
          μ' (BUCKETS + 3 * (r * nP + a) + 2) =
            ((∑ j : Fin numJ, (if Sr2ctSol csr v r j ∧ pv j = a then j.val else 0) : ℕ) : ℤ)) ∧
        ∀ a, a < WRK → (a < BUCKETS ∨ BUCKETS + 3 * (R * nP) ≤ a) → μ' a = μ a) := by
  have hlay' := hlay
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
    e20, e21, e22, e23⟩ := hlay'
  have hMx0 : 0 < Mx := by rw [hMx2]; positivity
  have hnP0 : 0 < nP := by rw [hnP2]; positivity
  have hK20 : 0 < K2 := by rw [hK2]; positivity
  have hnPK : nP * K2 ≤ Mx + nP := by rw [hnP2, hMx2, hK2]; exact sr2ct_nPK2
  have hK2M : K2 ≤ Mx := by rw [hK2, hMx2]; exact sr2ct_K2_le
  have hHn : H ≤ nP := by rw [hH, hnP2]; exact sr2ct_H_le
  have hH0 : 0 < H := by rw [hH]; positivity
  have hHm : H ≤ Hmax := by rw [hH]; exact sr2ct_Hmax hHm1 (hMx2 ▸ hHm2) (hnP2 ▸ hnPB)
  have hHw : (H : ℤ) ≤ lim.word := by omega
  have hpvt : ∀ j < numJ, pv j < 2 ^ t := fun j hj => hnP2 ▸ (hpv j hj).2
  have hHs : ∀ j < numJ, pv j / Mx < H := fun j hj => by
    rw [hMx2, hH]; exact sr2ctHs_lt (hpvt j hj)
  have hRP : R * nP ≤ R * P2B := Nat.mul_le_mul_left _ hnPB
  have hcin := sr2ct_in_wrk csr hcW
  refine Meets.of_body hW ?_
  unfold sr2ctWorkBody
  refine Ends.pieceThen (sr2ctW1_ends (P := P) (d := d) (H := H) (N := N) (numR := numR)
    (numI := numI) (W2 := W2) (T_TAB := csr.T_TAB) (E_OFF := csr.E_OFF) (E_I := csr.E_I)
    (E_D := csr.E_D) (L_OFF := csr.L_OFF) (L_VAL := csr.L_VAL) (R := R) (SLOTS := SLOTS)
    (C0 := C0) (CTX := CTX) (BUCKETS := BUCKETS) pv hDM hPi (by omega) hsw hlay hSCR hnP0 hMx0
    hK20 hnPB (by omega) (by omega) hpv hPI) (fun σ1 h1 => ?_)
    (by unfold sr2ctWSteps srDivModTabSteps; omega)
  obtain ⟨loc1, μ1⟩ := σ1
  obtain ⟨hloc1, -, tBM, tHS, k1⟩ := h1
  dsimp only at hloc1 tBM tHS k1
  subst hloc1
  have k1' : ∀ a, a < WRK → μ1 a = μ a := fun a ha => k1 a (Or.inl (by omega))
  set csr1 := sr2ctCsrMove csr (μ' := μ1) (fun a ha => k1' a (hcin a ha)) with hcsr1
  refine Ends.pieceThen (sr2ctW2_ends (d := d) csr1 pv hPlan hSE hSL hCopy hTal (by omega) hsw
    hlay hSCR hcW hCTX hne (fun q hq => by rw [k1' _ (by omega)]; exact hes q hq) hW2 hMx2 hnP2
    hK2 hLtot hEMAX hadm (fun j hj => (hpv j hj).2) tHS hH0 hHm hHs h2w hNR hCw hLw hNw hRw hIw
    hSw hHw hdom hszR hszI hszJ hszA hszB hord hsl1 hsl2 hsl3 hsl4 hsl5 hneed
    (fun p hp => by
      have hp' : p < csr.lOff (numR * numJ) := hp
      have := hcW.2.2.2.2.2
      show 0 ≤ μ1 (csr.L_VAL + p) ∧ μ1 (csr.L_VAL + p) < 2 ^ w
      rw [k1' _ (by omega)]; exact hlr p hp')) (fun σ2 h2 => ?_)
    (by unfold sr2ctWSteps srDivModTabSteps; omega)
  obtain ⟨loc2, μ2⟩ := σ2
  obtain ⟨nR', P', lt, rT, rv, lo, hi, hsel, hloc2, hP'd, hnR, hPE, hrows, hpart, hbk1, hbk2,
    k2⟩ := h2
  dsimp only at hloc2 hrows hbk1 hbk2 k2
  subst hloc2
  set csr2 := sr2ctCsrMove csr1 (μ' := μ2) (fun a ha => k2 a (by have := hcin a ha; omega))
    with hcsr2
  have hPM : P' * Mx ≤ EMAX * Mx := Nat.mul_le_mul_right _ hPE
  have hnRE : nR' ≤ NRmax := hnR
  refine Ends.pieceLast (sr2ctW3_ends (d := d) csr2 (nR' := nR') (P' := P') (lt := lt) (rT := rT)
    rv lo hi hsel (fun j => pv j / Mx) (fun j => sr2ctPi t m pv j) (fun j : Fin numJ => pv j)
    hDM hTg hFill hInit hScat (by omega) hsw hlay hSCR hnP0 hMx0 hnPB hR hcW.2.1 hBW hw3 hJw
    hMw hP'd.symm hnR hPE
    (fun ρ hρ => ⟨(hrows ρ hρ).1, (hrows ρ hρ).2.1, (hrows ρ hρ).2.2.1⟩)
    (fun b hb => by rw [k2 _ (by omega)]; exact tBM b hb) hpart
    (fun j => by rw [hMx2]; exact sr2ctPi_lt (hpvt j j.2))
    (fun j => by
      have := sr2ctPi_recon (m := m) (hpvt j j.2)
      unfold sr2ctHs at this
      show pv j / Mx * Mx + sr2ctPi t m pv j % nP = pv j
      rw [hMx2, hnP2]; exact this)
    (fun ρ hρ b hb => by
      rw [hMx2, hnP2]
      exact sr2ct_hsm (hH ▸ (hrows ρ hρ).2.2.2) (hMx2 ▸ hb))
    hbk1 hbk2) (fun σ h3 => ?_)
    (by unfold sr2ctWSteps sr2ctTgSteps srDivModTabSteps sr2ctInitSteps sr2ctScatSteps; omega)
  refine ⟨h3.1, fun a ha hb => ?_⟩
  rw [h3.2 a ha hb, k2 a (by omega), k1' a ha]

/-! ## 3. Pure helpers of the main body -/

theorem sr2ct_ceil (a b : ℕ) : (2 ^ a + 2 ^ b - 1) / 2 ^ b = 2 ^ (a - b) := by
  have hb : 0 < 2 ^ b := by positivity
  rcases le_or_gt b a with h | h
  · have e : 2 ^ a = 2 ^ (a - b) * 2 ^ b := by rw [← pow_add, Nat.sub_add_cancel h]
    rw [e, show 2 ^ (a - b) * 2 ^ b + 2 ^ b - 1 = (2 ^ b - 1) + 2 ^ (a - b) * 2 ^ b by omega,
      Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · rw [show a - b = 0 by omega, pow_zero]
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have h2 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) h
    apply Nat.div_eq_of_lt_le <;> omega

/-- The loop's buckets are the worker's sums. -/
theorem sr2ct_bucket {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (r : Fin (csr.eOff numR)) {v : ℕ} (hv : v < numR)
    (h1 : csr.eOff v ≤ r.val) (h2 : r.val < csr.eOff (v + 1)) {nPools : ℕ} (p : ℕ → Fin nPools)
    (a : Fin nPools) :
    bucketCount (sr2ctSols inst csr) p r a =
      ∑ j : Fin numJ, (if Sr2ctSol csr v r.val j ∧ (p j).val = a.val then 1 else 0) ∧
    bucketSum (sr2ctSols inst csr) p r a =
      ∑ j : Fin numJ, (if Sr2ctSol csr v r.val j ∧ (p j).val = a.val then j.val else 0) := by
  have hiff : ∀ j : Fin numJ, ((∃ v' : Fin numR, csr.eOff v'.val ≤ r.val ∧
      r.val < csr.eOff (v'.val + 1) ∧ inst.T (csr.eI r.val) j - csr.eD r.val ∈ inst.L v' j) ∧
      p j.val = a) ↔ (Sr2ctSol csr v r.val j ∧ (p j).val = a.val) := by
    intro j
    rw [Fin.ext_iff]
    unfold Sr2ctSol sr2ctLm
    simp only [hv, dite_true]
    constructor
    · rintro ⟨⟨v', a1, a2, a3⟩, a4⟩
      have e1 := sr2crRowOf_eq csr r v'.isLt a1 a2
      have e2 := sr2crRowOf_eq csr r hv h1 h2
      have : v' = ⟨v, hv⟩ := Fin.ext (e1.symm.trans e2)
      subst this
      exact ⟨a3, a4⟩
    · rintro ⟨a3, a4⟩
      exact ⟨⟨⟨v, hv⟩, h1, h2, a3⟩, a4⟩
  unfold bucketCount bucketSum sr2ctSols
  rw [Finset.filter_image, Finset.card_image_of_injective _ Fin.val_injective,
    Finset.sum_image (fun x _ y _ h => Fin.val_injective h), Finset.filter_filter,
    Finset.card_filter, Finset.sum_filter]
  constructor
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact if_congr (hiff j) rfl rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    exact if_congr (hiff j) rfl rfl

/-! ## 4. The main body -/

/-! Main locals: `0 CTX, 1 nP, 2 POOL_IN, 3 BUCKETS`, `4 K2`, `5 H`, `6` junk, ctx word `i` at
`10 + i` (`i < 20`), the layout `QT … SCR` at `30 … 52`. -/

/-- Part 1 of the main body: the ctx words to locals `10 … 29`. -/
def sr2ctLoadS : Stmt :=
  .set 10 (M (v 0 +' k 0)) ;;
  .set 11 (M (v 0 +' k 1)) ;;
  .set 12 (M (v 0 +' k 2)) ;;
  .set 13 (M (v 0 +' k 3)) ;;
  .set 14 (M (v 0 +' k 4)) ;;
  .set 15 (M (v 0 +' k 5)) ;;
  .set 16 (M (v 0 +' k 6)) ;;
  .set 17 (M (v 0 +' k 7)) ;;
  .set 18 (M (v 0 +' k 8)) ;;
  .set 19 (M (v 0 +' k 9)) ;;
  .set 20 (M (v 0 +' k 10)) ;;
  .set 21 (M (v 0 +' k 11)) ;;
  .set 22 (M (v 0 +' k 12)) ;;
  .set 23 (M (v 0 +' k 13)) ;;
  .set 24 (M (v 0 +' k 14)) ;;
  .set 25 (M (v 0 +' k 15)) ;;
  .set 26 (M (v 0 +' k 16)) ;;
  .set 27 (M (v 0 +' k 17)) ;;
  .set 28 (M (v 0 +' k 18)) ;;
  .set 29 (M (v 0 +' k 19))

/-- Part 2: `K2 = ⌈Mx / nP⌉`, `H = ⌈nP / Mx⌉`. -/
def sr2ctDivS (iDiv : ℕ) : Stmt :=
  .call iDiv [v 23 +' v 1 -' k 1, v 1] 4 ;;
  .call iDiv [v 1 +' v 23 -' k 1, v 23] 5

/-- Part 3: the layout `QT … SCR` to locals `30 … 52`. -/
def sr2ctLayS : Stmt :=
  .set 30 (v 26) ;;
  .set 31 (v 30 +' v 25) ;;
  .set 32 (v 31 +' v 25) ;;
  .set 33 (v 32 +' v 23) ;;
  .set 34 (v 33 +' v 23) ;;
  .set 35 (v 34 +' v 13) ;;
  .set 36 (v 35 +' v 13) ;;
  .set 37 (v 36 +' v 13) ;;
  .set 38 (v 37 +' v 13) ;;
  .set 39 (v 38 +' v 13) ;;
  .set 40 (v 39 +' v 13) ;;
  .set 41 (v 40 +' v 28 +' v 28 +' v 28 +' v 28) ;;
  .set 42 (v 41 +' v 28 +' k 1) ;;
  .set 43 (v 42 +' v 29) ;;
  .set 44 (v 43 +' v 29) ;;
  .set 45 (v 44 +' v 28 *' v 13 +' k 1) ;;
  .set 46 (v 45 +' v 22 +' v 14 +' v 14) ;;
  .set 47 (v 46 +' v 29 *' v 23 +' v 29 *' v 23 +' v 29 *' v 23) ;;
  .set 48 (v 47 +' v 29) ;;
  .set 49 (v 48 +' v 29 *' v 23) ;;
  .set 50 (v 49 +' v 29 *' v 23) ;;
  .set 51 (v 50 +' v 21 *' v 25) ;;
  .set 52 (v 51 +' v 21 *' v 25)

/-- The tally body. -/
def sr2ctMainBody (iW iDiv : ℕ) : Stmt :=
  sr2ctLoadS ;; (sr2ctDivS iDiv ;; (sr2ctLayS ;;
    (.call iW [v 1, v 2, v 3, v 23, v 4, v 5, v 10, v 11, v 12, v 13, v 14, v 15, v 16, v 17, v 18,
      v 19, v 20, v 21, v 24, v 27, v 30, v 31, v 32, v 33, v 34, v 35, v 36, v 37, v 38, v 39,
      v 40, v 41, v 42, v 43, v 44, v 45, v 46, v 47, v 48, v 49, v 50, v 51, v 52, v 0] 6 ;;
    .set 0 (k 0))))

/-- The `TALLY_CTX` words `0 … 19`. -/
def sr2ctCtx (N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax
    EMAX : ℕ) : List ℤ :=
  [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), (W2 : ℤ), (T_TAB : ℤ), (E_OFF : ℤ), (E_I : ℤ),
    (E_D : ℤ), (L_OFF : ℤ), (L_VAL : ℤ), (R : ℤ), (Ltot : ℤ), (Mx : ℤ), (SLOTS : ℤ), (P2B : ℤ),
    (WRK : ℤ), (C0 : ℤ), (NRmax : ℤ), (EMAX : ℤ)]

/-- The main frame after the loads (`K2`, `H` at `4`, `5`). -/
def sr2ctL (CTX nP POOL_IN BUCKETS : ℕ) (K2 H : ℤ) (ctx : List ℤ) : List ℤ :=
  [(CTX : ℤ), (nP : ℤ), (POOL_IN : ℤ), (BUCKETS : ℤ), K2, H, 0, 0, 0, 0] ++ ctx

/-- Cells the tally reads from the loop's static memory: the ctx words, `es`, the CSR. -/
def sr2ctStatic {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (CTX ne : ℕ) (csr : SrListCsr inst μ) (a : ℕ) : Prop :=
  (CTX ≤ a ∧ a < CTX + 20 + ne) ∨ sr2stIn csr a

/-- Cells the tally may change: the buckets and everything from `WRK` on. -/
def sr2ctOut (WRK BUCKETS R P2B : ℕ) (a : ℕ) : Prop :=
  WRK ≤ a ∨ (BUCKETS ≤ a ∧ a < BUCKETS + 3 * (R * P2B))

/-- Steps of one tally call. -/
def sr2ctSteps (P2B Mx numJ TP NRmax EMAX Ltot Tt ne R : ℕ) : ℕ :=
  sr2ctWSteps P2B Mx numJ TP NRmax EMAX Ltot Tt ne R + 60 * (Mx + P2B) + 1000

/-! ## 5. The main body's RAM part -/

set_option maxHeartbeats 4000000 in
/-- Part 1: the loads. -/
theorem sr2ctLoad_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax EMAX CTX nP POOL_IN BUCKETS : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : CTX + 20 ≤ lim.space)
    (hc : ∀ i < 20, μ (CTX + i) = (sr2ctCtx N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax EMAX).getD i 0) :
    Ends lim P d sr2ctLoadS ⟨frame [(CTX : ℤ), (nP : ℤ), (POOL_IN : ℤ), (BUCKETS : ℤ)], μ⟩ 120
      fun σ => σ.mem = μ ∧ σ.loc = frame (sr2ctL CTX nP POOL_IN BUCKETS 0 0 (sr2ctCtx N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax EMAX)) := by
  have c0 := hc 0 (by norm_num)
  have c1 := hc 1 (by norm_num)
  have c2 := hc 2 (by norm_num)
  have c3 := hc 3 (by norm_num)
  have c4 := hc 4 (by norm_num)
  have c5 := hc 5 (by norm_num)
  have c6 := hc 6 (by norm_num)
  have c7 := hc 7 (by norm_num)
  have c8 := hc 8 (by norm_num)
  have c9 := hc 9 (by norm_num)
  have c10 := hc 10 (by norm_num)
  have c11 := hc 11 (by norm_num)
  have c12 := hc 12 (by norm_num)
  have c13 := hc 13 (by norm_num)
  have c14 := hc 14 (by norm_num)
  have c15 := hc 15 (by norm_num)
  have c16 := hc 16 (by norm_num)
  have c17 := hc 17 (by norm_num)
  have c18 := hc 18 (by norm_num)
  have c19 := hc 19 (by norm_num)
  simp only [sr2ctCtx, List.getD_cons_succ, List.getD_cons_zero, add_zero] at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19
  have c2' : μ ((CTX : ℤ) + 2).toNat = (numI : ℤ) := by
    rw [show ((CTX : ℤ) + 2).toNat = CTX + 2 by omega]; exact c2
  have c3' : μ ((CTX : ℤ) + 3).toNat = (numJ : ℤ) := by
    rw [show ((CTX : ℤ) + 3).toNat = CTX + 3 by omega]; exact c3
  have c4' : μ ((CTX : ℤ) + 4).toNat = (W2 : ℤ) := by
    rw [show ((CTX : ℤ) + 4).toNat = CTX + 4 by omega]; exact c4
  have c5' : μ ((CTX : ℤ) + 5).toNat = (T_TAB : ℤ) := by
    rw [show ((CTX : ℤ) + 5).toNat = CTX + 5 by omega]; exact c5
  have c6' : μ ((CTX : ℤ) + 6).toNat = (E_OFF : ℤ) := by
    rw [show ((CTX : ℤ) + 6).toNat = CTX + 6 by omega]; exact c6
  have c7' : μ ((CTX : ℤ) + 7).toNat = (E_I : ℤ) := by
    rw [show ((CTX : ℤ) + 7).toNat = CTX + 7 by omega]; exact c7
  have c8' : μ ((CTX : ℤ) + 8).toNat = (E_D : ℤ) := by
    rw [show ((CTX : ℤ) + 8).toNat = CTX + 8 by omega]; exact c8
  have c9' : μ ((CTX : ℤ) + 9).toNat = (L_OFF : ℤ) := by
    rw [show ((CTX : ℤ) + 9).toNat = CTX + 9 by omega]; exact c9
  have c10' : μ ((CTX : ℤ) + 10).toNat = (L_VAL : ℤ) := by
    rw [show ((CTX : ℤ) + 10).toNat = CTX + 10 by omega]; exact c10
  have c11' : μ ((CTX : ℤ) + 11).toNat = (R : ℤ) := by
    rw [show ((CTX : ℤ) + 11).toNat = CTX + 11 by omega]; exact c11
  have c12' : μ ((CTX : ℤ) + 12).toNat = (Ltot : ℤ) := by
    rw [show ((CTX : ℤ) + 12).toNat = CTX + 12 by omega]; exact c12
  have c13' : μ ((CTX : ℤ) + 13).toNat = (Mx : ℤ) := by
    rw [show ((CTX : ℤ) + 13).toNat = CTX + 13 by omega]; exact c13
  have c14' : μ ((CTX : ℤ) + 14).toNat = (SLOTS : ℤ) := by
    rw [show ((CTX : ℤ) + 14).toNat = CTX + 14 by omega]; exact c14
  have c15' : μ ((CTX : ℤ) + 15).toNat = (P2B : ℤ) := by
    rw [show ((CTX : ℤ) + 15).toNat = CTX + 15 by omega]; exact c15
  have c16' : μ ((CTX : ℤ) + 16).toNat = (WRK : ℤ) := by
    rw [show ((CTX : ℤ) + 16).toNat = CTX + 16 by omega]; exact c16
  have c17' : μ ((CTX : ℤ) + 17).toNat = (C0 : ℤ) := by
    rw [show ((CTX : ℤ) + 17).toNat = CTX + 17 by omega]; exact c17
  have c18' : μ ((CTX : ℤ) + 18).toNat = (NRmax : ℤ) := by
    rw [show ((CTX : ℤ) + 18).toNat = CTX + 18 by omega]; exact c18
  have c19' : μ ((CTX : ℤ) + 19).toNat = (EMAX : ℤ) := by
    rw [show ((CTX : ℤ) + 19).toNat = CTX + 19 by omega]; exact c19
  unfold sr2ctLoadS
  light_set (N : ℤ) using c0
  light_set (numR : ℤ) using c1
  light_set (numI : ℤ) using c2, c2'
  light_set (numJ : ℤ) using c3, c3'
  light_set (W2 : ℤ) using c4, c4'
  light_set (T_TAB : ℤ) using c5, c5'
  light_set (E_OFF : ℤ) using c6, c6'
  light_set (E_I : ℤ) using c7, c7'
  light_set (E_D : ℤ) using c8, c8'
  light_set (L_OFF : ℤ) using c9, c9'
  light_set (L_VAL : ℤ) using c10, c10'
  light_set (R : ℤ) using c11, c11'
  light_set (Ltot : ℤ) using c12, c12'
  light_set (Mx : ℤ) using c13, c13'
  light_set (SLOTS : ℤ) using c14, c14'
  light_set (P2B : ℤ) using c15, c15'
  light_set (WRK : ℤ) using c16, c16'
  light_set (C0 : ℤ) using c17, c17'
  light_set (NRmax : ℤ) using c18, c18'
  light_set (EMAX : ℤ) using c19, c19'
  exact ⟨rfl, by simp [sr2ctL, sr2ctCtx]⟩

set_option maxHeartbeats 4000000 in
/-- Part 2: `K2` and `H`. -/
theorem sr2ctDiv_ends {lim : Limits} {P : Program} {d iDiv : ℕ} {μ : ℕ → ℤ} {m t : ℕ}
    {N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax EMAX CTX nP POOL_IN BUCKETS : ℕ}
    (hDiv : P[iDiv]? = some srDivNatBody) (hd : d < lim.depth)
    (hMx2 : Mx = 2 ^ m) (hnP2 : nP = 2 ^ t)
    (hw1 : ((Mx + 2 * nP : ℕ) : ℤ) ≤ lim.word) (hw2 : ((nP + 2 * Mx : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (sr2ctDivS iDiv) ⟨frame (sr2ctL CTX nP POOL_IN BUCKETS 0 0 (sr2ctCtx N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax EMAX)), μ⟩ (30 * (Mx + nP) + 100)
      fun σ => σ.mem = μ ∧ σ.loc = frame (sr2ctL CTX nP POOL_IN BUCKETS ((2 ^ (m - t) : ℕ) : ℤ) ((2 ^ (t - m) : ℕ) : ℤ) (sr2ctCtx N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax EMAX)) := by
  have hnP0 : 0 < nP := by rw [hnP2]; positivity
  have hMx0 : 0 < Mx := by rw [hMx2]; positivity
  have hK2div : (Mx + nP - 1) / nP = 2 ^ (m - t) := by rw [hMx2, hnP2]; exact sr2ct_ceil m t
  have hHdiv : (nP + Mx - 1) / Mx = 2 ^ (t - m) := by rw [hMx2, hnP2]; exact sr2ct_ceil t m
  have hK2M : 2 ^ (m - t) ≤ Mx := by rw [hMx2]; exact sr2ct_K2_le
  have hHn : 2 ^ (t - m) ≤ nP := by rw [hnP2]; exact sr2ct_H_le
  generalize 2 ^ (m - t) = K2 at hK2div hK2M ⊢
  generalize 2 ^ (t - m) = H at hHdiv hHn ⊢
  unfold sr2ctDivS
  light_call (srDivNat_meets (P := P) (d := d + 1) (a := Mx + nP - 1) (b := nP) hDiv (by omega)
    (by push_cast; omega)) using sr2ctL, sr2ctCtx, srDivNatSteps, hK2div with r1 μ1 ⟨rfl, hr1⟩
  rw [hK2div] at hr1
  subst hr1
  light_call (srDivNat_meets (P := P) (d := d + 1) (a := nP + Mx - 1) (b := Mx) hDiv (by omega)
    (by push_cast; omega)) using sr2ctL, sr2ctCtx, srDivNatSteps, hK2div, hHdiv with r2 μ2 ⟨rfl, hr2⟩
  rw [hHdiv] at hr2
  subst hr2
  exact ⟨rfl, by simp [sr2ctL, sr2ctCtx]⟩

set_option maxHeartbeats 4000000 in
/-- Part 3: the layout. -/
theorem sr2ctLay_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {K2 H : ℤ}
    {N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax EMAX CTX nP POOL_IN BUCKETS : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hMx0 : 0 < Mx)
    (hSCR : sr2ctScr WRK P2B Mx numJ NRmax EMAX Ltot W2 R ≤ lim.space) :
    Ends lim P d sr2ctLayS
      ⟨frame (sr2ctL CTX nP POOL_IN BUCKETS K2 H (sr2ctCtx N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax EMAX)), μ⟩ 300
      fun σ => σ.mem = μ ∧ ∃ QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR SCR : ℕ,
        Sr2ctLay WRK P2B Mx numJ NRmax EMAX Ltot W2 R QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR SCR ∧
        σ.loc = frame (sr2ctL CTX nP POOL_IN BUCKETS K2 H (sr2ctCtx N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax EMAX) ++
          [(QT : ℤ), (RT : ℤ), (BMQ : ℤ), (BM : ℤ), (QJ : ℤ), (QJR : ℤ), (R2Q : ℤ), (R2 : ℤ), (HS : ℤ), (POOL : ℤ), (ROWS : ℤ), (EO : ℤ), (EI : ℤ), (ED : ℤ), (LO : ℤ), (LV : ℤ), (BK : ℤ), (TG : ℤ), (QQ : ℤ), (RR : ℤ), (QX : ℤ), (QXR : ℤ), (SCR : ℤ)]) := by
  obtain ⟨NJ, hNJ⟩ : ∃ x, x = NRmax * numJ := ⟨_, rfl⟩
  obtain ⟨EM, hEM⟩ : ∃ x, x = EMAX * Mx := ⟨_, rfl⟩
  obtain ⟨RP, hRP⟩ : ∃ x, x = R * P2B := ⟨_, rfl⟩
  have hNJz : (NRmax : ℤ) * (numJ : ℤ) = (NJ : ℤ) := by rw [hNJ]; push_cast; ring
  have hEMz : (EMAX : ℤ) * (Mx : ℤ) = (EM : ℤ) := by rw [hEM]; push_cast; ring
  have h3EMz : 3 * (EMAX : ℤ) * (Mx : ℤ) = 3 * (EM : ℤ) := by rw [hEM]; push_cast; ring
  have hRPz : (R : ℤ) * (P2B : ℤ) = (RP : ℤ) := by rw [hRP]; push_cast; ring
  have hScr := hSCR
  unfold sr2ctScr at hScr
  rw [show 3 * EMAX * Mx = 3 * EM by rw [hEM]; ring, ← hNJ, ← hEM, ← hRP] at hScr
  obtain ⟨QT, hQT⟩ : ∃ x, x = WRK := ⟨_, rfl⟩
  obtain ⟨RT, hRT⟩ : ∃ x, x = QT + P2B := ⟨_, rfl⟩
  obtain ⟨BMQ, hBMQ⟩ : ∃ x, x = RT + P2B := ⟨_, rfl⟩
  obtain ⟨BM, hBM⟩ : ∃ x, x = BMQ + Mx := ⟨_, rfl⟩
  obtain ⟨QJ, hQJ⟩ : ∃ x, x = BM + Mx := ⟨_, rfl⟩
  obtain ⟨QJR, hQJR⟩ : ∃ x, x = QJ + numJ := ⟨_, rfl⟩
  obtain ⟨R2Q, hR2Q⟩ : ∃ x, x = QJR + numJ := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ x, x = R2Q + numJ := ⟨_, rfl⟩
  obtain ⟨HS, hHS⟩ : ∃ x, x = R2 + numJ := ⟨_, rfl⟩
  obtain ⟨POOL, hPOOL⟩ : ∃ x, x = HS + numJ := ⟨_, rfl⟩
  obtain ⟨ROWS, hROWS⟩ : ∃ x, x = POOL + numJ := ⟨_, rfl⟩
  obtain ⟨EO, hEO⟩ : ∃ x, x = ROWS + 4 * NRmax := ⟨_, rfl⟩
  obtain ⟨EI, hEI⟩ : ∃ x, x = EO + NRmax + 1 := ⟨_, rfl⟩
  obtain ⟨ED, hED⟩ : ∃ x, x = EI + EMAX := ⟨_, rfl⟩
  obtain ⟨LO, hLO⟩ : ∃ x, x = ED + EMAX := ⟨_, rfl⟩
  obtain ⟨LV, hLV⟩ : ∃ x, x = LO + NJ + 1 := ⟨_, rfl⟩
  obtain ⟨BK, hBK⟩ : ∃ x, x = LV + Ltot + 2 * W2 := ⟨_, rfl⟩
  obtain ⟨TG, hTG⟩ : ∃ x, x = BK + 3 * EM := ⟨_, rfl⟩
  obtain ⟨QQ, hQQ⟩ : ∃ x, x = TG + EMAX := ⟨_, rfl⟩
  obtain ⟨RR, hRR⟩ : ∃ x, x = QQ + EM := ⟨_, rfl⟩
  obtain ⟨QX, hQX⟩ : ∃ x, x = RR + EM := ⟨_, rfl⟩
  obtain ⟨QXR, hQXR⟩ : ∃ x, x = QX + RP := ⟨_, rfl⟩
  obtain ⟨SCR, hSCR'⟩ : ∃ x, x = QXR + RP := ⟨_, rfl⟩
  have hlay : Sr2ctLay WRK P2B Mx numJ NRmax EMAX Ltot W2 R QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR SCR :=
    ⟨hQT, hRT, hBMQ, hBM, hQJ, hQJR, hR2Q, hR2, hHS, hPOOL, hROWS, hEO, hEI, hED, hLO,
      by rw [hLV, hNJ], hBK, by rw [hTG, hEM]; ring, hQQ, by rw [hRR, hEM], by rw [hQX, hEM],
      by rw [hQXR, hRP], by rw [hSCR', hRP]⟩
  unfold sr2ctLayS
  simp only [sr2ctL, sr2ctCtx]
  light_set (QT : ℤ) using hQT
  light_set (RT : ℤ) using hRT
  light_set (BMQ : ℤ) using hBMQ
  light_set (BM : ℤ) using hBM
  light_set (QJ : ℤ) using hQJ
  light_set (QJR : ℤ) using hQJR
  light_set (R2Q : ℤ) using hR2Q
  light_set (R2 : ℤ) using hR2
  light_set (HS : ℤ) using hHS
  light_set (POOL : ℤ) using hPOOL
  light_set (ROWS : ℤ) using hROWS
  light_set (EO : ℤ) using hEO
  light_set (EI : ℤ) using hEI
  light_set (ED : ℤ) using hED
  light_set (LO : ℤ) using hLO
  light_set (LV : ℤ) using hLV, hNJz
  light_set (BK : ℤ) using hBK
  light_set (TG : ℤ) using hTG, hEMz
  light_set (QQ : ℤ) using hQQ
  light_set (RR : ℤ) using hRR, hEMz
  light_set (QX : ℤ) using hQX, hEMz
  light_set (QXR : ℤ) using hQXR, hRPz
  light_set (SCR : ℤ) using hSCR', hRPz
  exact ⟨rfl, QT, RT, BMQ, BM, QJ, QJR, R2Q, R2, HS, POOL, ROWS, EO, EI, ED, LO, LV, BK, TG, QQ, RR, QX, QXR, SCR, hlay, by simp⟩

set_option maxHeartbeats 4000000 in
/-- The main body. -/
theorem sr2ctMain_ends {lim : Limits} {P : Program} {d iW iDiv : ℕ} {μ : ℕ → ℤ} {m t : ℕ}
    {N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax EMAX CTX nP POOL_IN BUCKETS TW : ℕ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (hDiv : P[iDiv]? = some srDivNatBody) (hd : d + 1 < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hSCR : sr2ctScr WRK P2B Mx numJ NRmax EMAX Ltot W2 R ≤ lim.space) (hCTX : CTX + 20 ≤ WRK)
    (hMx2 : Mx = 2 ^ m) (hnP2 : nP = 2 ^ t) (hnPP : nP ≤ P2B)
    (hc : ∀ i < 20, μ (CTX + i) = (sr2ctCtx N numR numI numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax EMAX).getD i 0)
    (hWk : ∀ {QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR SCR : ℕ}, Sr2ctLay WRK P2B Mx numJ NRmax EMAX Ltot W2 R QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR SCR →
      Meets lim P iW (d + 1) (sr2ctWArgs nP POOL_IN BUCKETS Mx (2 ^ (m - t)) (2 ^ (t - m)) N numR numI
        numJ W2 T_TAB E_OFF E_I E_D L_OFF L_VAL R SLOTS C0 QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR SCR CTX) μ TW Q) :
    Ends lim P d (sr2ctMainBody iW iDiv)
      ⟨frame [(CTX : ℤ), (nP : ℤ), (POOL_IN : ℤ), (BUCKETS : ℤ)], μ⟩
      (TW + 60 * (Mx + P2B) + 1000) fun σ => ∃ r, Q r σ.mem := by
  have hScr := hSCR
  unfold sr2ctScr at hScr
  unfold sr2ctMainBody
  refine Ends.pieceThen (sr2ctLoad_ends (P := P) (d := d) (nP := nP) (POOL_IN := POOL_IN)
    (BUCKETS := BUCKETS) hsw (by omega) hc) (fun σ1 h1 => ?_) (by omega)
  obtain ⟨loc1, μ1⟩ := σ1
  obtain ⟨rfl, rfl⟩ := h1
  refine Ends.pieceThen (sr2ctDiv_ends (P := P) (d := d) (iDiv := iDiv) (m := m) (t := t) hDiv
    (by omega) hMx2 hnP2 (by push_cast; omega) (by push_cast; omega)) (fun σ2 h2 => ?_) (by omega)
  obtain ⟨loc2, μ2⟩ := σ2
  obtain ⟨rfl, rfl⟩ := h2
  refine Ends.pieceThen (sr2ctLay_ends (P := P) (d := d) hsw (by rw [hMx2]; positivity) hSCR) (fun σ3 h3 => ?_) (by omega)
  obtain ⟨loc3, μ3⟩ := σ3
  obtain ⟨rfl, QT, RT, BMQ, BM, QJ, QJR, R2Q, R2, HS, POOL, ROWS, EO, EI, ED, LO, LV, BK, TG, QQ, RR, QX,
    QXR, SCR, hlay, rfl⟩ := h3
  light_call (hWk hlay) using sr2ctL, sr2ctCtx, sr2ctWArgs with r μ' hq
  light_set (0 : ℤ)
  exact ⟨r, hq⟩

/-! ## 5. The tally contract -/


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
# Shared-rows 2.8532298, S1c done: the tally contract with a depth slack (`ModSr2CapRecTallyTopD`)

`sr2cpd_tally_spec`: `sr2ctTally_spec` with the tally need's depth `Ds` as a parameter (the
original asks `need` to be `Ok` at every depth `dp` with `dp + 4 ≤ lim.depth`, which a tally with a
depth need above `4` cannot meet). The proof is the original's.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

set_option maxHeartbeats 32000000 in
/-- **The S1c tally, with a depth slack `Ds + 2`** (a copy of `sr2ctTally_spec`, whose `hneed`
fixes the tally's depth need to `4`). `sr2ctMainBody` serves the recovery loop's tally for the reads of the capped
instance `csr` (in `μ₀`), for every admissible pool map with `≤ 2^B` pools. -/
theorem sr2cpd_tally_spec {lim : Limits} {P : Program} {Ds : ℕ} (hDs : 4 ≤ Ds)
    {iW iDiv iDM iPi iPlan iSE iSL iCopy iT iTg iFill iInit iScat TP Tt : ℕ}
    {S : Sr2NodeSpec} {η : ℚ} {es : List ℕ} {need : List ℕ → Need} {m B : ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ₀ : ℕ → ℤ}
    (csr : SrListCsr inst μ₀)
    {N W2 Mx P2B R Ltot SLOTS C0 CTX BUCKETS WRK NRmax EMAX Hmax : ℕ}
    (hW : P[iW]? = some (sr2ctWorkBody es.length iDM iPi iPlan iSE iSL iT iTg iInit iScat))
    (hDiv : P[iDiv]? = some srDivNatBody)
    (hDM : P[iDM]? = some srDivModTabBody) (hPi : P[iPi]? = some sr2ctPiBody)
    (hPlan : Sr2crPlanHypC inst lim P iPlan TP NRmax Hmax)
    (hSE : P[iSE]? = some (sr2crSplitEBody iCopy)) (hSL : P[iSL]? = some (sr2crSplitLBody iCopy))
    (hCopy : P[iCopy]? = some sr2crCopyBody)
    (hTal : Sr2ctTalHyp S η N es lim P iT Tt need numI numJ w m)
    (hTg : P[iTg]? = some (sr2ctTgBody iFill)) (hFill : P[iFill]? = some sr2ctFillBody)
    (hInit : P[iInit]? = some sr2ctInitBody) (hScat : P[iScat]? = some sr2ctScatBody)
    (hctx : ∀ i < 20, μ₀ (CTX + i) = (sr2ctCtx N numR numI numJ W2 csr.T_TAB csr.E_OFF csr.E_I
      csr.E_D csr.L_OFF csr.L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax EMAX).getD i 0)
    (hes : ∀ q (hq : q < es.length), μ₀ (CTX + 20 + q) = (es[q] : ℤ))
    (hCTX : CTX + 20 + es.length ≤ WRK)
    (hcW : csr.T_TAB + numI * numJ ≤ WRK ∧ csr.E_OFF + numR + 1 ≤ WRK ∧
      csr.E_I + csr.eOff numR ≤ WRK ∧ csr.E_D + csr.eOff numR ≤ WRK ∧
      csr.L_OFF + numR * numJ + 1 ≤ WRK ∧ csr.L_VAL + csr.lOff (numR * numJ) ≤ WRK)
    (hBW : BUCKETS + 3 * (R * P2B) ≤ WRK)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hSCR : sr2ctScr WRK P2B Mx numJ NRmax EMAX Ltot W2 R ≤ lim.space)
    (hW2 : W2 = 2 ^ w) (hMx2 : Mx = 2 ^ m) (hP2B : P2B = 2 ^ B)
    (hHm1 : 1 ≤ Hmax) (hHm2 : P2B ≤ Hmax * Mx)
    (hR : R = csr.eOff numR) (hLtot : Ltot = csr.lOff (numR * numJ))
    (hEMAX : NRmax * inst.capA ≤ EMAX) (hJ0 : 0 < numJ)
    (h2w : 2 ^ w ≤ C0) (hNR : numR * Hmax * C0 + 2 * csr.lOff (numR * numJ) ≤ NRmax * C0)
    (hCw : (2 * C0 : ℤ) ≤ lim.word) (hLw : (csr.lOff (numR * numJ) : ℤ) ≤ lim.word)
    (hNw : (N : ℤ) ≤ lim.word) (hRw : (numR : ℤ) ≤ lim.word) (hIw : (numI : ℤ) ≤ lim.word)
    (hSw : (SLOTS : ℤ) ≤ lim.word)
    (hw3 : ((3 * (R * P2B) + 3 * P2B : ℕ) : ℤ) ≤ lim.word)
    (hJw : ((numJ * numJ + numJ : ℕ) : ℤ) ≤ lim.word) (hMw : ((3 * Mx : ℕ) : ℤ) ≤ lim.word)
    (hdom : S.dom (es.map (srExchRate N)))
    (hszR : NRmax ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
    (hszI : numI ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A -
      (S.st (es.map (srExchRate N))).X + η))
    (hszJ : numJ ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      (S.st (es.map (srExchRate N))).G + η))
    (hszA : inst.capA ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η))
    (hszB : C0 ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B + η))
    (hord : Sr2TightOrd N (S.w (es.map (srExchRate N))) w)
    (hsl1 : numJ ≤ Mx * SLOTS) (hsl2 : Mx ≤ numJ + 1)
    (hsl3 : Mx ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      S.w (es.map (srExchRate N)) + η))
    (hsl4 : 0 < SLOTS)
    (hsl5 : SLOTS ≤ srExpSizeExact N (S.w (es.map (srExchRate N)) -
      (S.st (es.map (srExchRate N))).G + η))
    (hneed : ∀ nR' ≤ NRmax, ∀ dp, dp + Ds ≤ lim.depth →
      (need [N, nR', numI, numJ, 2 ^ w]).Ok lim (sr2ctScr WRK P2B Mx numJ NRmax EMAX Ltot W2 R) dp)
    (hlr : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ₀ (csr.L_VAL + p) ∧ μ₀ (csr.L_VAL + p) < 2 ^ w) :
    Sr2crTallySpec lim P (sr2ctMainBody iW iDiv) numJ B (sr2ctSols inst csr) CTX BUCKETS
      (sr2ctSteps P2B Mx numJ TP NRmax EMAX Ltot Tt es.length R) (sr2ctStatic CTX es.length csr)
      (sr2ctOut WRK BUCKETS R P2B) μ₀ (Ds + 2) := by
  intro d hd nP hnP hnPB POOL_IN p μ hadm hst hpm hsp hdj
  obtain ⟨t, hnP2, hadmT⟩ := hadm
  have hk : ∀ a, sr2stIn csr a → μ a = μ₀ a := fun a ha => hst a (Or.inr ha)
  set csrμ := sr2ctCsrMove csr (μ' := μ) hk with hcsrμ
  have hc : ∀ i < 20, μ (CTX + i) = (sr2ctCtx N numR numI numJ W2 csr.T_TAB csr.E_OFF csr.E_I
      csr.E_D csr.L_OFF csr.L_VAL R Ltot Mx SLOTS P2B WRK C0 NRmax EMAX).getD i 0 := fun i hi => by
    rw [hst _ (Or.inl ⟨by omega, by omega⟩)]; exact hctx i hi
  have hesμ : ∀ q (hq : q < es.length), μ (CTX + 20 + q) = (es[q] : ℤ) := fun q hq => by
    rw [hst _ (Or.inl ⟨by omega, by omega⟩)]; exact hes q hq
  have hnPP : nP ≤ P2B := hP2B ▸ hnPB
  have hRnP : R * nP ≤ R * P2B := Nat.mul_le_mul_left _ hnPP
  have hPI : POOL_IN + numJ ≤ WRK := by
    by_contra hcon
    exact hdj (POOL_IN + numJ - 1) ⟨by omega, by omega⟩ (Or.inl (by omega))
  have hw3' : ((3 * (R * nP) + 3 * nP : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show 3 * (R * nP) + 3 * nP ≤ 3 * (R * P2B) + 3 * P2B by omega)) hw3
  have hScr := hSCR
  unfold sr2ctScr at hScr
  refine Ends.pieceLast (sr2ctMain_ends (P := P) (d := d) (iW := iW) (iDiv := iDiv) (m := m)
    (t := t) (nP := nP) (POOL_IN := POOL_IN) (BUCKETS := BUCKETS)
    (TW := sr2ctWSteps P2B Mx numJ TP NRmax EMAX Ltot Tt es.length R)
    (Q := fun _ μ' =>
      (∀ v < numR, ∀ r, csrμ.eOff v ≤ r → r < csrμ.eOff (v + 1) → ∀ a < nP,
        μ' (BUCKETS + 3 * (r * nP + a)) = (r : ℤ) ∧
        μ' (BUCKETS + 3 * (r * nP + a) + 1) =
          ((∑ j : Fin numJ, (if Sr2ctSol csrμ v r j ∧ (p j).val = a then 1 else 0) : ℕ) : ℤ) ∧
        μ' (BUCKETS + 3 * (r * nP + a) + 2) =
          ((∑ j : Fin numJ, (if Sr2ctSol csrμ v r j ∧ (p j).val = a then j.val else 0) : ℕ) : ℤ)) ∧
      ∀ a, a < WRK → (a < BUCKETS ∨ BUCKETS + 3 * (R * nP) ≤ a) → μ' a = μ a)
    hDiv (by omega) hsw hSCR (by omega) hMx2 hnP2 hnPP hc (fun {QT RT BMQ BM QJ QJR R2Q R2 HS POOL ROWS EO EI ED LO LV BK TG QQ RR QX QXR SCR} hlay => ?_))
    (fun σ hσ => ?_) (by unfold sr2ctSteps; omega)
  · have hlay' := hlay
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
      e20, e21, e22, e23⟩ := hlay'
    have hSCReq : SCR = sr2ctScr WRK P2B Mx numJ NRmax EMAX Ltot W2 R := by
      unfold sr2ctScr; omega
    exact sr2ctWork_meets csrμ (fun u => (p u).val) hW hDM hPi hPlan hSE hSL hCopy hTal hTg hFill
      hInit hScat (by omega) hsw hlay (by omega) hcW hCTX rfl hesμ hW2 hMx2 hnP2 rfl rfl hHm1
      hHm2 hnPP hR hLtot hEMAX (by omega) hadmT (fun j hj => ⟨hpm j hj, (p j).isLt⟩) hPI h2w hNR
      hCw hLw hNw hRw hIw hSw hw3' hJw hMw hdom hszR hszI hszJ hszA hszB hord hsl1 hsl2 hsl3 hsl4
      hsl5 (fun nR' hnR' => hSCReq ▸ hneed nR' hnR' (d + 1 + 1) (by omega))
      (fun q hq => by
        have h := hk (csr.L_VAL + q) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hq _⟩)))))
        show 0 ≤ μ (csr.L_VAL + q) ∧ μ (csr.L_VAL + q) < 2 ^ w
        rw [h]; exact hlr q hq)
  · obtain ⟨_, hB, hP⟩ := hσ
    refine ⟨fun r a => ?_, fun a ha => ?_⟩
    · dsimp only
      have hrng := sr2crRowOf_range csr r
      obtain ⟨b0, b1, b2⟩ := hB _ (sr2crRowOf csr r).isLt r.val hrng.1 hrng.2 a.val a.isLt
      obtain ⟨s1, s2⟩ := sr2ct_bucket csr r (sr2crRowOf csr r).isLt hrng.1 hrng.2 p a
      refine ⟨b0, ?_, ?_⟩
      · rw [s1]; exact b1
      · rw [s2]; exact b2
    · unfold sr2ctOut at ha
      push Not at ha
      refine hP a ha.1 ?_
      rcases lt_or_ge a BUCKETS with h | h
      · exact Or.inl h
      · exact Or.inr (by have := ha.2 h; omega)


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298, S1c: the tally wrapper's solution sets are the decoder's
(`ModSr2CapRecSols`)
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2cr_sols_eq {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) : sr2ctSols inst csr = sr2crSols csr := by
  funext r
  ext u
  simp only [sr2ctSols, sr2crSols, srInstSolSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨v, h1, h2, h3⟩, rfl⟩
    have hv : sr2crRowOf csr r = v := Fin.ext (sr2crRowOf_eq csr r v.isLt h1 h2)
    exact ⟨j, by rw [hv]; exact h3, rfl⟩
  · rintro ⟨j, h3, rfl⟩
    obtain ⟨h1, h2⟩ := sr2crRowOf_range csr r
    exact ⟨j, ⟨sr2crRowOf csr r, h1, h2, h3⟩, rfl⟩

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
# Shared-rows 2.8532298, S1c top: entry procedure with the Sr2 tally (`ModSr2CapRecTopFull`)

`sr2ctpFull_meets`: `sr2ctpTop_meets` with its `htally` discharged by `sr2ctTally_spec`
(`tallyBody = sr2ctMainBody iW iDiv`). What remains are program slots, the planner and
tally-rate hypotheses, numeric size, word and space facts, and the tally `need`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 8000000 in
/-- **Entry procedure with the Sr2 tally.** -/
theorem sr2ctpFull_meets {lim : Limits} {P : Program} {dp : ℕ} {I : Sr2ctpIdx} {Q Cp : ℕ}
    {iW iDiv iDM iPi iPlan iSE iSL iCopy iT iTg iFill iInit iScat TP Tt : ℕ}
    {S : Sr2NodeSpec} {η : ℚ} {need : List ℕ → Need} {Hmax : ℕ}
    {es : List ℕ} {Ds : ℕ} (hDs : 4 ≤ Ds)
    (pr : Sr2ctpProgOK P I Q Cp es.length (sr2ctMainBody iW iDiv))
    {iTop : ℕ} (hpTop : P[iTop]? = some (sr2ctpTopBody es.length I))
    (hW' : P[iW]? = some (sr2ctWorkBody es.length iDM iPi iPlan iSE iSL iT iTg iInit iScat))
    (hDiv : P[iDiv]? = some srDivNatBody)
    (hDM : P[iDM]? = some srDivModTabBody) (hPi : P[iPi]? = some sr2ctPiBody)
    (hSE : P[iSE]? = some (sr2crSplitEBody iCopy)) (hSL : P[iSL]? = some (sr2crSplitLBody iCopy))
    (hCopy : P[iCopy]? = some sr2crCopyBody)
    (hTg : P[iTg]? = some (sr2ctTgBody iFill)) (hFill : P[iFill]? = some sr2ctFillBody)
    (hInit : P[iInit]? = some sr2ctInitBody) (hScat : P[iScat]? = some sr2ctScatBody)
    {N numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {eb Kc SOLS_OUT SCRATCH eA eB ew R Ltot Tspec : ℕ} {V : Sr2ctpV}
    (hR : R = csr.eOff numR) (hLt : Ltot = csr.lOff (numR * numJ))
    (hV : V = sr2ctpV N numR numJ (2 ^ w) R Ltot Kc eA eB ew Q Cp SCRATCH es.length)
    (hspec : Meets lim P I.iSpec (dp + 1) ([(N : ℤ), (SCRATCH : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ))) μ Tspec
      (fun _ μ' => μ' (SCRATCH + 1) = (eA : ℤ) ∧ μ' (SCRATCH + 2) = (eB : ℤ) ∧
        μ' (SCRATCH + 5) = (ew : ℤ) ∧ ∀ a < SCRATCH, μ' a = μ a))
    (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hCp : 1 ≤ Cp) (hdep : dp + 15 + Ds ≤ lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hroom : Sr2Room csr lim SCRATCH)
    (hS_sp : SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ SCRATCH)
    (hout : ∀ a, sr2stIn csr a →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ a)
    (hdeg : ∀ v i e, e ∈ inst.E v i → sr2stDeg inst v i e ≤ Kc)
    (hCpS : ∀ L : ℕ, 2 ≤ L → ∃ M : ℕ, 2 ≤ M ∧ 2 ^ M ≤ Cp * L ^ 3 * (Nat.log 2 L + 2) ∧
      L ^ 3 ≤ (Nat.primesLE (2 ^ M - 1)).card)
    (hwes : ∀ e ∈ es, (e : ℤ) ≤ lim.word)
    (hW : Sr2ctpWords lim V N numR numI numJ (2 ^ w) R Ltot Kc eA eB ew Q Cp SCRATCH csr.T_TAB
      csr.E_OFF csr.E_I csr.E_D csr.L_OFF csr.L_VAL)
    -- tally premises
    (hPlan : Sr2crPlanHypC inst lim P iPlan TP V.NR Hmax)
    (hTal : Sr2ctTalHyp S η N es lim P iT Tt need numI numJ w V.m)
    (hSCR : sr2ctScr V.WRK (2 ^ V.Bb) (2 ^ V.m) numJ V.NR (V.NR * V.Am) Ltot (2 ^ w) R ≤
      lim.space)
    (hHm1 : 1 ≤ Hmax) (hHm2 : 2 ^ V.Bb ≤ Hmax * 2 ^ V.m)
    (hEMAX : V.NR * inst.capA ≤ V.NR * V.Am)
    (h2w : 2 ^ w ≤ V.C0) (hNR : numR * Hmax * V.C0 + 2 * Ltot ≤ V.NR * V.C0)
    (hCw : (2 * V.C0 : ℤ) ≤ lim.word) (hLw : (Ltot : ℤ) ≤ lim.word)
    (hNw : (N : ℤ) ≤ lim.word) (hRw : (numR : ℤ) ≤ lim.word) (hIw : (numI : ℤ) ≤ lim.word)
    (hSw : (sr2cpSlots numJ V.m : ℤ) ≤ lim.word)
    (hw3 : ((3 * (R * 2 ^ V.Bb) + 3 * 2 ^ V.Bb : ℕ) : ℤ) ≤ lim.word)
    (hJw : ((numJ * numJ + numJ : ℕ) : ℤ) ≤ lim.word) (hMw : ((3 * 2 ^ V.m : ℕ) : ℤ) ≤ lim.word)
    (hdom : S.dom (es.map (srExchRate N)))
    (hszR : V.NR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
    (hszI : numI ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A -
      (S.st (es.map (srExchRate N))).X + η))
    (hszJ : numJ ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      (S.st (es.map (srExchRate N))).G + η))
    (hszA : inst.capA ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η))
    (hszB : V.C0 ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B + η))
    (hord : Sr2TightOrd N (S.w (es.map (srExchRate N))) w)
    (hsl1 : numJ ≤ 2 ^ V.m * sr2cpSlots numJ V.m) (hsl2 : 2 ^ V.m ≤ numJ + 1)
    (hsl3 : 2 ^ V.m ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      S.w (es.map (srExchRate N)) + η))
    (hsl4 : 0 < sr2cpSlots numJ V.m)
    (hsl5 : sr2cpSlots numJ V.m ≤ srExpSizeExact N (S.w (es.map (srExchRate N)) -
      (S.st (es.map (srExchRate N))).G + η))
    (hneed : ∀ nR' ≤ V.NR, ∀ dp, dp + Ds ≤ lim.depth →
      (need [N, nR', numI, numJ, 2 ^ w]).Ok lim
        (sr2ctScr V.WRK (2 ^ V.Bb) (2 ^ V.m) numJ V.NR (V.NR * V.Am) Ltot (2 ^ w) R) dp) :
    Meets lim P iTop dp
      ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
        [(eb : ℤ), (Kc : ℤ), (SOLS_OUT : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2ctpTopSteps Tspec (sr2ctpMainSteps V N numR numJ (2 ^ w) R Ltot Kc eA eB ew Q Cp
        (sr2ctSteps (2 ^ V.Bb) (2 ^ V.m) numJ TP V.NR (V.NR * V.Am) Ltot Tt es.length R))
        es.length)
      (sr2fsPost inst sr2stAll SOLS_OUT SCRATCH μ) := by
  have hWRKsp : V.WRK + 1 ≤ lim.space := by
    unfold sr2ctScr at hSCR; omega
  have hCTX : V.CTX = SCRATCH + 39 := by rw [hV]; rfl
  have hWRK : V.CTX + 20 + es.length ≤ V.WRK := by rw [hV]; simp only [sr2ctpV]; omega
  have hSW : SCRATCH ≤ V.WRK := by omega
  have hBW : V.BK + 3 * (R * 2 ^ V.Bb) ≤ V.WRK := by rw [hV]; simp only [sr2ctpV]; omega
  have hbelow := hroom.below
  refine sr2ctpTop_meets (dS := Ds + 2) pr hpTop csr hR hLt hV hspec hN hQ hCp
    (by omega) hsw hroom hS_sp hout hdeg
    hCpS hWRKsp hwes hW ?_
  intro μc hin hR0 hJ0 hL0 h1 h2 h3
  have hI0 : 0 < numI := (csr.eI 0).pos
  have hreg : ∀ a, sr2stIn csr a → a < V.WRK := fun a ha => by have := hbelow a ha; omega
  have hcW : csr.T_TAB + numI * numJ ≤ V.WRK ∧ csr.E_OFF + numR + 1 ≤ V.WRK ∧
      csr.E_I + csr.eOff numR ≤ V.WRK ∧ csr.E_D + csr.eOff numR ≤ V.WRK ∧
      csr.L_OFF + numR * numJ + 1 ≤ V.WRK ∧ csr.L_VAL + csr.lOff (numR * numJ) ≤ V.WRK := by
    have hIJ : 0 < numI * numJ := Nat.mul_pos hI0 hJ0
    have e1 := hreg (csr.T_TAB + numI * numJ - 1) (Or.inl ⟨by omega, by omega⟩)
    have e2 := hreg (csr.E_OFF + numR) (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have e3 := hreg (csr.E_I + csr.eOff numR - 1) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    have e4 := hreg (csr.E_D + csr.eOff numR - 1)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    have e5 := hreg (csr.L_OFF + numR * numJ)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
    have e6 := hreg (csr.L_VAL + csr.lOff (numR * numJ) - 1)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hlr : ∀ p < csr.lOff (numR * numJ), 0 ≤ μc (csr.L_VAL + p) ∧
      μc (csr.L_VAL + p) < 2 ^ w := fun p hp => by
    rw [hin _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
    exact hroom.lrange p hp
  have hLe : (sr2ctCsrMove csr hin).lOff (numR * numJ) = Ltot := hLt.symm
  have := sr2cpd_tally_spec hDs (csr := sr2ctCsrMove csr hin) (B := V.Bb) hW' hDiv hDM hPi hPlan hSE hSL
    hCopy hTal hTg hFill hInit hScat h1 h2 hWRK hcW hBW hsw hSCR rfl rfl rfl hHm1 hHm2 hR hLt
    hEMAX hJ0 h2w (by rw [hLe]; exact hNR) hCw (by rw [hLe]; exact hLw) hNw hRw hIw hSw hw3
    hJw hMw hdom hszR hszI hszJ hszA hszB hord hsl1 hsl2 hsl3 hsl4 hsl5 hneed hlr
  rw [sr2cr_sols_eq] at this
  exact this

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
# Shared-rows 2.8532298, S1c top: the program (`ModSr2CapRecTopProg`)

`sr2ctpQ0 ne Q Cp iS0 iT`: the 40 own procedures at fixed indices (entry at 0, see
`sr2ctpIdxOf`; tally slots 28..39). The spec program `PS` sits behind them (`sr2ctpQ1`), then the
tally program `PT` (`sr2ctpQ2`; tally index `iT0 + 40 + |PS|`). `sr2ctp_slots` gives
`Sr2ctpProgOK`, the entry slot and `Sr2ctpTalSlots`. `sr2ctp_meetsS` / `sr2ctp_meetsT` relocate
the spec and tally programs.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The indices (spec at `40 + iS`, tally at `40 + |PS| + iT`). -/
def sr2ctpIdxOf (iS0 : ℕ) : Sr2ctpIdx where
  iMain := 1
  iSpec := 40 + iS0
  iSetup := 2
  iParA := 3
  iParB := 4
  iMin := 5
  iMax := 6
  iLog2 := 7
  iPow2 := 8
  iDiv := 9
  iLog4 := 10
  iLay := 11
  iCtx := 12
  iCands := 13
  iSieve := 14
  iRB := 15
  iCore := 16
  pLoop := 17
  pDec := 18
  pHash := 19
  pBitSuf := 20
  pTryPool := 21
  iTally := 22
  iSubKnown := 23
  iColl := 24
  pSelect := 25
  pBitSelect := 26
  pPeel := 27

/-- The own procedures. `iT` is the tally program's index in the whole program. -/
def sr2ctpQ0 (ne Q Cp iS0 iT : ℕ) : Program :=
  [sr2ctpTopBody ne (sr2ctpIdxOf iS0), sr2ctpMainBody ne (sr2ctpIdxOf iS0),
    sr2ctpSetupBody 7 3 4, sr2cmParABody 5 6 7 8 9, sr2cmParBBody Q Cp 6 7 8 9 10,
    sr2cmMinBody, sr2cmMaxBody, srLog2Body, srPow2ScalarBody, srDivNatBody, srLog4Plus1Body,
    sr2ctpLayBody 8, sr2ctpCtxBody, srBuildPrimeCandsBody 14, sieveBody, sr2crReadBlkBody,
    sr2crCoreBody 17 18, srOracleFreeRecoveryLoopBody 26 22 23 27, srKnownToSubSolsBody,
    srPrimeParityHashBody, srBitSufArrBody, srBuildTryPoolBody 19, sr2ctMainBody 28 9,
    srSubtractKnownBody, srOracleFreeCollBody, srGreedyBitSelectBody,
    srOracleFreeBitSelectBody 20 21 22 23 24 25, srTwoMarkPeelBody,
    sr2ctWorkBody ne 29 30 31 33 34 iT 36 38 39, srDivModTabBody, sr2ctPiBody,
    sr2crPlanBody 32, sr2crPlanRowBody, sr2crSplitEBody 35, sr2crSplitLBody 35, sr2crCopyBody,
    sr2ctTgBody 37, sr2ctFillBody, sr2ctInitBody, sr2ctScatBody]

theorem sr2ctpQ0_len (ne Q Cp iS0 iT : ℕ) : (sr2ctpQ0 ne Q Cp iS0 iT).length = 40 := rfl

/-- Spec program behind the own procedures. -/
def sr2ctpQ1 (ne Q Cp iS0 iT : ℕ) (PS : Program) : Program :=
  Program.behind (sr2ctpQ0 ne Q Cp iS0 iT) PS

/-- The whole program. -/
def sr2ctpQ2 (ne Q Cp iS0 iT0 : ℕ) (PS PT : Program) : Program :=
  Program.behind (sr2ctpQ1 ne Q Cp iS0 (iT0 + 40 + PS.length) PS) PT

theorem sr2ctpQ1_len (ne Q Cp iS0 iT : ℕ) (PS : Program) :
    (sr2ctpQ1 ne Q Cp iS0 iT PS).length = 40 + PS.length := by
  simp [sr2ctpQ1, Program.behind, sr2ctpQ0_len]

theorem sr2ctp_get0 {ne Q Cp iS0 iT0 : ℕ} {PS PT R : Program} {i : ℕ} (hi : i < 40) :
    (sr2ctpQ2 ne Q Cp iS0 iT0 PS PT ++ R)[i]? =
      (sr2ctpQ0 ne Q Cp iS0 (iT0 + 40 + PS.length))[i]? := by
  simp only [sr2ctpQ2, sr2ctpQ1, Program.behind, List.append_assoc]
  rw [List.getElem?_append_left (by rw [sr2ctpQ0_len]; exact hi)]

/-- The tally's own slots. -/
structure Sr2ctpTalSlots (P : Program) (ne iT : ℕ) : Prop where
  work : P[28]? = some (sr2ctWorkBody ne 29 30 31 33 34 iT 36 38 39)
  div : P[9]? = some srDivNatBody
  dm : P[29]? = some srDivModTabBody
  pi : P[30]? = some sr2ctPiBody
  plan : P[31]? = some (sr2crPlanBody 32)
  row : P[32]? = some sr2crPlanRowBody
  se : P[33]? = some (sr2crSplitEBody 35)
  sl : P[34]? = some (sr2crSplitLBody 35)
  copy : P[35]? = some sr2crCopyBody
  tg : P[36]? = some (sr2ctTgBody 37)
  fill : P[37]? = some sr2ctFillBody
  init : P[38]? = some sr2ctInitBody
  scat : P[39]? = some sr2ctScatBody

/-- The slots of the whole program. -/
theorem sr2ctp_slots (ne Q Cp iS0 iT0 : ℕ) (PS PT R : Program) :
    Sr2ctpProgOK (sr2ctpQ2 ne Q Cp iS0 iT0 PS PT ++ R) (sr2ctpIdxOf iS0) Q Cp ne
        (sr2ctMainBody 28 9) ∧
      (sr2ctpQ2 ne Q Cp iS0 iT0 PS PT ++ R)[0]? = some (sr2ctpTopBody ne (sr2ctpIdxOf iS0)) ∧
      Sr2ctpTalSlots (sr2ctpQ2 ne Q Cp iS0 iT0 PS PT ++ R) ne (iT0 + 40 + PS.length) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (rw [sr2ctp_get0 (by simp [sr2ctpIdxOf])]; rfl)

/-- The spec program, relocated. -/
theorem sr2ctp_meetsS {lim : Limits} {ne Q Cp iS0 iT0 : ℕ} {PS PT : Program} {d T : ℕ}
    {vals : List ℤ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (h : Meets lim (PS ++ []) iS0 d vals μ T post) (R : Program) :
    Meets lim (sr2ctpQ2 ne Q Cp iS0 iT0 PS PT ++ R) (40 + iS0) d vals μ T post := by
  have h1 := sr2cd_meets_behind (Q := sr2ctpQ0 ne Q Cp iS0 (iT0 + 40 + PS.length)) h
  rw [sr2ctpQ0_len] at h1
  rw [show 40 + iS0 = iS0 + 40 by omega]
  have hpre : sr2ctpQ1 ne Q Cp iS0 (iT0 + 40 + PS.length) PS <+: sr2ctpQ2 ne Q Cp iS0 iT0 PS PT :=
    List.prefix_append _ _
  exact sr2cd_meets_prefix hpre h1 R

/-- The tally program, relocated. -/
theorem sr2ctp_meetsT {lim : Limits} {ne Q Cp iS0 iT0 : ℕ} {PS PT : Program} {d T : ℕ}
    {vals : List ℤ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (h : Meets lim (PT ++ []) iT0 d vals μ T post) (R : Program) :
    Meets lim (sr2ctpQ2 ne Q Cp iS0 iT0 PS PT ++ R) (iT0 + 40 + PS.length) d vals μ T post := by
  have h1 := sr2cd_meets_behind (Q := sr2ctpQ1 ne Q Cp iS0 (iT0 + 40 + PS.length) PS) h
  rw [sr2ctpQ1_len, ← add_assoc] at h1
  exact h1.append R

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
# Shared-rows 2.8532298, S1c done: `Ltot ≤ numR · capB` (`ModSr2CapRecDoneLtot`)

`sr2cpd_lOff_le_capB`: with the keys of `L_VAL` in range (`Sr2Room.lrange`), the `L` total
`lOff (numR · numJ)` is at most `numR · capB` (each `(v, j)` slice is strictly sorted, so it
holds distinct members of `L v j`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

theorem sr2cpd_toNat_lt {x : ℤ} {w : ℕ} (h0 : 0 ≤ x) (h1 : x < 2 ^ w) : x.toNat < 2 ^ w := by
  have e : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg h0
  have : ((x.toNat : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by rw [e]; push_cast; exact h1
  exact_mod_cast this

/-- One slice is at most `|L v j|`. -/
theorem sr2cpd_slice_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (hlr : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w)
    (v : Fin numR) (j : Fin numJ) :
    csr.lOff (v.val * numJ + j.val + 1) - csr.lOff (v.val * numJ + j.val) ≤ (inst.L v j).card := by
  have hx : v.val * numJ + j.val < numR * numJ := by
    have := Nat.mul_le_mul_right numJ (show v.val + 1 ≤ numR by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hend : csr.lOff (v.val * numJ + j.val + 1) ≤ csr.lOff (numR * numJ) :=
    sr2cr_lOff_mono csr (by omega) le_rfl
  rw [← Nat.card_Ico]
  refine Finset.card_le_card_of_injOn
    (fun p => (((μ (csr.L_VAL + p)).toNat : ℕ) : ZMod (2 ^ w))) ?_ ?_
  · intro p hp
    rcases Finset.mem_Ico.mp hp with ⟨hlo, hhi⟩
    obtain ⟨h0, h1⟩ := hlr p (by omega)
    have hlt : (μ (csr.L_VAL + p)).toNat < 2 ^ w := sr2cpd_toNat_lt h0 h1
    simp only [Finset.mem_coe]
    refine (csr.hl_mem_iff v j _).mpr ⟨p, hlo, hhi, ?_⟩
    rw [ZMod.val_natCast_of_lt hlt]; omega
  · intro p hp q hq hpq
    simp only [Finset.coe_Ico, Set.mem_Ico] at hp hq
    obtain ⟨hp0, hp1⟩ := hlr p (by omega)
    obtain ⟨hq0, hq1⟩ := hlr q (by omega)
    have hpl : (μ (csr.L_VAL + p)).toNat < 2 ^ w := sr2cpd_toNat_lt hp0 hp1
    have hql : (μ (csr.L_VAL + q)).toNat < 2 ^ w := sr2cpd_toNat_lt hq0 hq1
    have := congrArg ZMod.val hpq
    simp only at this
    rw [ZMod.val_natCast_of_lt hpl, ZMod.val_natCast_of_lt hql] at this
    have heq : μ (csr.L_VAL + p) = μ (csr.L_VAL + q) := by omega
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := csr.hl_sorted v j p q hp.1 h hq.2; omega
    · have := csr.hl_sorted v j q p hq.1 h hp.2; omega

/-- **`Ltot ≤ numR · capB`.** -/
theorem sr2cpd_lOff_le_capB {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (hlr : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w) :
    csr.lOff (numR * numJ) ≤ numR * inst.capB := by
  have hrow : ∀ v < numR, csr.lOff ((v + 1) * numJ) ≤ csr.lOff (v * numJ) + inst.capB := by
    intro v hv
    let g : ℕ → ℕ := fun j => if h : j < numJ then (inst.L ⟨v, hv⟩ ⟨j, h⟩).card else 0
    have hin : ∀ j ≤ numJ, csr.lOff (v * numJ + j) ≤ csr.lOff (v * numJ) +
        ∑ j' ∈ Finset.range j, g j' := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h1 := ih (by omega)
        have h2 := sr2cpd_slice_le csr hlr ⟨v, hv⟩ ⟨j, by omega⟩
        have h3 := csr.hlOff_mono (v * numJ + j) (by
          have := Nat.mul_le_mul_right numJ (show v + 1 ≤ numR by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega)
        simp only at h2
        rw [Finset.sum_range_succ]
        have hg : g j = (inst.L ⟨v, hv⟩ ⟨j, by omega⟩).card := by simp [g, show j < numJ by omega]
        rw [hg, show v * numJ + (j + 1) = v * numJ + j + 1 by omega]
        omega
    have hsum : ∑ j' ∈ Finset.range numJ, g j' ≤ inst.capB := by
      have h1 := inst.hcapB ⟨v, hv⟩
      have h2 : ∑ j : Fin numJ, (inst.L ⟨v, hv⟩ j).card = ∑ j : Fin numJ, g j.val :=
        Finset.sum_congr rfl fun j _ => by simp [g, j.isLt]
      rw [h2, Fin.sum_univ_eq_sum_range (fun j => g j) numJ] at h1
      exact h1
    have := hin numJ le_rfl
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have : ∀ v ≤ numR, csr.lOff (v * numJ) ≤ v * inst.capB := by
    intro v
    induction v with
    | zero => intro _; simp [csr.hlOff_zero]
    | succ v ih =>
      intro hv
      have h1 := hrow v (by omega)
      have h2 := ih (by omega)
      calc csr.lOff ((v + 1) * numJ) ≤ csr.lOff (v * numJ) + inst.capB := h1
        _ ≤ v * inst.capB + inst.capB := by omega
        _ = (v + 1) * inst.capB := by ring
  exact this numR le_rfl

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the plan as a function of its geometry (`ModSr2HubPlanDef`)

* `10 ^ 98 ≤ M` (was `10^10`) in `sr2hb_binsRate`, `sr2hb_plan`, `Sr2hpMath`, `Sr2hpRam`,
  `sr2hpS_plan`; `sr2hrM = 10^12`. Reason: the affine per-tuple means lose
  `n^{(6 log₂(0.023M) + 5 log₂(0.075M) + 1)/M}` (multinomial `(sites+1)^{|κ|}` per block plus one
  conditioning bit), ≈ `3.2·10⁻⁸` at `M = 10^10` (more than the ceil − bill gap `3.06·10⁻⁸`),
  ≈ `3.9·10⁻¹⁰` at `M = 10^12`.
* `DebCert` has slack `δ = sr2hbDelta = 10⁻⁹`: moment RHS exponents `3 − gain − c(…) + δ`, local
  steps `≤ (log₂n+1)^k n^{bill + δ}`.
* **Refined menu** (the affine geometry's `ent = sr2lagEnt lay M φ` has one factor
  `sr2itScale kk_g fac` per refined group present at `φ`): `BinScale` asks
  `∃ ks, s = sr2hbRootEnt M ks ∧ |ks| ≤ sr2hbMenuG M ∧ (1 ≤ k ≤ sr2hbMenuK M) ∧
  log₂n + 1 ≤ M·(t·Σks) ∧ 10⁹·M·(t·Σks) ≤ (10⁹+1)(log₂n+1) + 10⁹·M` (finite menu
  `sr2hbRootMenu M`, membership `sr2hb_rootMenu_mem`; `sr2hbScale` is `sr2itScale`). The bins rate
  handles every entry (`sr2hr_bin_real` at `Kc = Σks` copies, `Λ = (1+10⁻⁹)(log₂n+1)`).
  `Sel.OK.ent` has the same shape (old `ent`/`tpow` clauses removed). So the root layout needs:
  root type `fac = .sparse a 1` (`a` = the capPrimary axes), blocks of `M` bits,
  `log₂n + 1 ≤ M·nB ≤ log₂n + M`, `t = max 1 (nB / Kc)` with `Kc ≥ 10⁹·sr2hbMenuG M`
  (then `Σ_g ⌈n_g/t⌉ ≤ nB/t + G` gives the slack); `sr2hbMenuG M = 2^2^(2M)` must dominate the
  root seed count `(nO!·272^nO)^(2^(ap+tp))` (true if `nO, ap + tp ≤ M`).
Remaining, in order (decisions approved by main, 2026-12-22):
(1) **`layRoot M n : Sr2lakLay`** (interface from a19d1cf9e65b11a91: `nTy = 1`, `blkTy = 0`,
  widths `⌊M·rate⌋` from `srCert2Primary.aff`, `fac = .sparse a 1`, `Lt`, `recs i` for every
  seed code, all satisfying `Sr2lagLayOK` (ModSr2LayAffineKindGeoOK)); `sr2lagFD lay M π v₀ j₀ Dn
  T si tile` now takes `M` instead of `ent t`. Prove `Sel.OK.ent` for it.
(2) **Canonical selection** (new file, prefix `sr2hpc`): one rectangle per tuple `τ < lab.nT`,
  rows = frame-edge pairs `(R, D)` with an enabled donor name `j` and `etup (D.1, j, R) = τ`
  (pair-level, any `j`); cols/slab the minimal sets for `rtup`/`rslab`. Pieces per outer bin
  (rows of one tuple span many outer bins!), rows chunked by `bR(x)` (`R_rect ≤ 4N^{1−x}`), cols
  chunked by `bC(x)` (`J_rect ≤ 4N^{1−ν−x}`; size 1 for tail) — use index chunks
  `(l.drop (c·b)).take b` so `batEx/batInj` and nodup of the piece list are index arithmetic
  (**done**: `ModSr2HubPlanChunk`, `sr2hpcCh`/`sr2hpcNCh` with membership, nonempty, uniqueness,
  injectivity, nodup, length lemmas).
  Child parameters: a rule of the root geometry from `(sig τ, pop τ)` (`e = Σ sig`,
  `N = 2^⌊log₂n·199401/200000⌋`, tail iff `x > 79/250`, `f` first stop `≥ x`,
  `2^{wRed+s} ≤ 16N^{w_f(x)}`). So `Sr2hpRootGeo` becomes a structure `{fd, par, bR, bC}`.
  Tighten `Sel.OK` (`rects k = canon k`, `rt = id`, `rc = pop`, `List.ofFn (rk, pieces) = canon`);
  old rectangle/batching clauses become lemmas with the same names (`OK.rnd`, …) so
  `sr2hpy_ok`/Phase keep compiling; drop `bcnt`; add the slab/capA/cols size facts that
  `Sr2HubPiece.Ok.hchild` (SrChildCallPre2) needs on the math side (as indicator tests with
  allowance `< 1/(#T+1)`, forcing the bad count to `0`).
(3) **Root tests** `T` (rational digit functions given `E, sub`): per moment class the exact
  DebCert summands over canonical non-tail pieces, `wt` replaced by a power-of-2 upper bound and
  `IwM` by `3·cand/2^{wRed}` (phase clause + `sr2hpz_mean_le`); local steps likewise; `nOut`;
  per-bin size maxima; size indicators. Allowances `θ_i` = ceilings of target/(#T+1); with
  `b_i = θ_i`, `μ_i = 1`, `Dn = 1`, `sr2lagPe_final` gives `T_i ≤ (#T+1)θ_i`.
  The φ-dependence of the weights is a power of `2^σ`:
  `cR τ = 2^{UT}·NOvT·2^{FT+OT−σ}`, `cJ τ = const·2^{FS+OS−σ}`, `2^σ` tuples per base tuple, so
  `Σ_τ 2^{−uσ}·cR·cJ = Σ_τb const·2^{−(1+u)σ}` (use `u' = u + 1`). Its per-base-tuple means:
  `sr2ltbr_crF_eq` (|CrF| = Σ srSiteExch), `sr2ltf_sep_le`, `sr2ltf_conj_shift` +
  `sr2lkt_blk_mean_le`, `ModSr2LayAffineKindMomTupFD`; omitted (`CrO`) analogue pending. The
  main-class bound holds only for the class sum (over Δx and source pairs). Put the
  `(n+1)^{|κ|}` per block and the `Lt` constant `2|us|+1` into `θ`. The instance masses
  (`|L|·|E|` per candidate) must still be bounded per tuple (e.g. by the bucket caps `capA/capB`
  of the root instance), not by the moments.

* this file: the plan `sr2hpLayout p G Ad` and the geometry hypotheses `Sr2hpGeo.Ok`;
* `ModSr2HubPlanGeom`: `sr2hpg_geom : G.Ok p → BinGeom ∧ PiecesSem`;
* `ModSr2HubPlanKey`: the generic key transporter (trivial groups, invariant = key, label =
  point): `toPhys` injective, `sameKey ↔` same key, accepted ↔ distinct with same key;
* `ModSr2HubPlanFrame`: `sr2hpxGeo Fr sub orig pieces`, the root geometry of a core frame
  (`bin = outer·ACU^t + inner`, one product per outer bin) and `sr2hpx_frameOK` (frame clause
  of every outer bin from `Sr2lcFrameOK` + global `Sr2lnkLocFun` + decoder). Φ uniqueness: the
  affine frames are globally functional (`sr2lakf_locFun`), so `BinGeom`/`sr2hb_binsSem` were
  NOT changed;
  The math half is
  `G.Ok p → G.Sel rg M → BinScale ∧ DebCert`; the RAM half is the planner writing a
  selected plan.
* `ModSr2HubPlanPhase`: phase means. `sr2hpz_iw_sum` (Σ over uniform class phases of a piece's
  `Iw` = `(2^w)^#cls / 2^wRed · cand`), `sr2hpz_iwM_le`, `sr2hpz_sol_le`, and
  `Sr2hpySel.sr2hpz_mean_le : S.mean orig t ≤ S.candTest t` (phase-independent).
* `Sr2HubPiece.Ok.hJn : J_rect ≤ n` (added for the mask encoder; `sr2hpy_J_le` discharges it).
  Its labelling is
  pair-level. Define `rg M E nSub sub` = its `Sr2lakFD` at `srCert2Primary.aff`, one block type,
  entry `sr2hbPrimaryMenu M`, power `srTensorPower (log₂ n) M 1`. Its `pe` (normalized potential
  `sr2lkmPot`, rational allowances `ModSr2LayAffineKindRat`) must include tests for:
  `S.candTest 0/1` (weighted candidate counts of the moment classes; cand counts are tuple
  candidates of the rectangles, batched), `candTest 2`, the outer-bin count `nOut`, and the
  per-outer-bin `qList`/`donors`/`totalL` sizes. **Shared construction exists**
  (ModSr2LayAffineKindGeoMap): `sr2lagFD lay ent t π v₀ j₀ Dn T si tile : Sr2lakFD`, so
  `rg M E nSub sub := sr2lagFD layRoot (sr2hbPrimaryMenu M) (srTensorPower (log₂ n) M 1) sub
  ⟨0,_⟩ ⟨0,_⟩ Dn T si tile` (needs `0 < n`; `ent`/`t` then hold by `rfl`). Still to write here:
  `layRoot : Sr2lakLay` (one type, `G = 1`, `kk 0 = 1`; widths = block length `b` × the
  `srCert2Primary.aff` rates, `dX ≈ xf·log N/log₂17`, `dZ ≈ z·log N/log₂17`; nobody has written
  the rates→layout map yet), and the root tests `T : Sr2lagTests lay = List ((digits → ℚ) × ℚ)`.
  Tests must be **rational functions of the digits only**, so the hub rectangles must be the
  canonical tuple rectangles of `lab` (one per tuple, rows = its pairs) and the batching
  canonical (chunks of `Bt`), so that `candTest` is a digit function. Final bound:
  `sr2lagPe_final` (`T_i ≤ θ_i (Σ μ_j + 1/Dn)` at `pe ≤ pe []`). Open on the geometry side:
  `Sr2lakLocOK/PtsOK` for `sr2lagPts`, `LabOK/RpOK` for `sr2lagLab`.
(b) **Math half** `Sr2hpMath rg`: from `pe ≤ peB` (final bound: each test ≤ #tests · allowance),
  `phase` + `sr2hpz_mean_le` give the `IwM` parts of the `DebCert` moments; the `1 +` part and
  the local steps come from rectangle counts and `bcnt`; per-piece `DebCert` facts from
  `rparN/rparTail/rparF`; `BinScale` from the size tests, `hBd`, `ent`, `tpow`, `hwinHi`.
(c)
Pitfalls: state lemmas with `b : Fin G.nOuter` and avoid `simp only [sr2hpLayout, …]` on terms
whose type mentions `(sr2hpLayout p G Ad).nBin` (simp then produces ill-typed motives); use
`show`/type ascriptions to unfold instead. In multi-line structure instances inside `⟨{ … }⟩`,
start the first field on a new line. In `sr2hpxGeo`, `G.pieces pc` and `S.pieces pc` agree only
up to defeq (`Fin G.nPieces` vs `Fin S.nPieces`): give explicit terms (`(S.pieces pc).rows.get r`)
instead of `_`, and restate `pcPred` facts at `G.sub` before passing them on.

Items 1–3 of `sr2hb_plan`; proofs in `ModSr2HubPlanGeom`.

The plan splits into a **geometry** `Sr2hpGeo E nPools` (all mathematical choices: sub-pools,
outer bins, per-bin product data, one transporter frame, the debit pieces with their child
parameters) and **addresses** `Sr2hpAddr G` (the arena of every bin, the table addresses and
scratch base of every piece, `ORIG_POOL`, `POOL_IN`, `AUX_END` and the frozen image `img`; RAM
only). `sr2hpLayout G Ad : Sr2HubLayout E nPools p` assembles them. Everything that the math
certificates `BinScale`/`DebCert` read is geometry (`sr2hpLayout_binScale_iff`,
`sr2hpLayout_debCert_iff` are `Iff.rfl`).

**Derived (not chosen) parts.**
* Bin `b` is outer bin `b`: `outerOf := G.outerOf`, `ob := b`; its instance is the root restricted
  to the cells `(v, j)` with `outerOf (v, sub j) = b`.
* Queries of bin `b` (`sr2hpQList`): the pairs `(r, s)` with `outerOf (readBlk r, s) = b`, in
  lexicographic order (read major). So every `(read, sub-pool)` pair is queried exactly once, in a
  bin that keeps it.
* Donors of bin `b` (`sr2hpDonors`): the enabled cells `(v, j)` of the restricted instance, row
  major. `totalL` is its total `L` mass.
* A piece (`Sr2hpPcG`) lists **rows** = pairs `(receiver point R, donor point D)`, **columns** =
  names `j`, and a **slab** of `i`s. Child row `r'` is receiver block `R.1` with receiver sub-pool
  `R.2` (`aOf = orig R.2`); cell `(r', j')` is active iff `sub j = D.2`, its donor block is `D.1`
  and its phase shift is `ξ R − ξ D` (the bin's `pointPhase`). `eIn/eOut/lOut` are the exact
  sizes (root `E` entries of the rows, extracted `L` mass, receiver `E` cells of the slab).
* `fgn := Σ_pc deb`, so `PiecesSem` holds by `rfl`.

**Geometry hypotheses `Sr2hpGeo.Ok`** (consumed by `ModSr2HubPlanGeom`): pools refine (`hsub`),
the per-bin frame clause of `BinGeom` (`hframe`), every row pair lies in its piece's bin and is
accepted by some tuple, and the pieces cover the active cells exactly (`hcovEx`, `hcovInj`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Geometry -/

/-- Product data of one outer bin (math only; the arena is in `Sr2hpAddr`). Points are
`(block, sub-pool)`. -/
structure Sr2hpBinG (E : Sr2PlanEnv) (nSub : ℕ) where
  nBin : ℕ
  nRow : ℕ
  nMid : ℕ
  Bd : ℕ
  s : List IncFactor × ℕ
  t : ℕ
  Φ_block : List ℤ
  pointBin : Fin E.x.n × Fin nSub → Fin nBin
  pointFullRow : Fin E.x.n × Fin nSub → Fin nRow
  pointPhase : Fin E.x.n × Fin nSub → ZMod (2 ^ E.w)
  leftMiddle : Fin E.x.n → Fin E.x.n → Fin nMid
  decodeMid : Fin nMid → Option (Fin E.x.n)

/-- One debit piece (math only): its outer bin, rows `(receiver point, donor point)`, columns
(names), slab (`i`s, distinct) and child call data. -/
structure Sr2hpPcG (E : Sr2PlanEnv) (nSub nOuter : ℕ) where
  bin : Fin nOuter
  rows : List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub))
  cols : List (Fin E.x.n)
  slab : List (Fin E.x.n)
  hslab : slab.Nodup
  tail : Bool
  N : ℕ
  f : Fin 6
  e : ℕ
  wRed : ℕ
  s : ℕ
  hwRed : wRed ≤ E.w

/-- The plan's geometry: sub-pools, outer bins with their product data, one transporter frame
(types, action `A b` and physical map `toPhys b` per outer bin), and the debit pieces. -/
structure Sr2hpGeo (E : Sr2PlanEnv) (nPools : ℕ) where
  nSub : ℕ
  sub : Fin E.x.n → Fin nSub
  orig : Fin nSub → Fin nPools
  nOuter : ℕ
  outerOf : Fin E.x.n × Fin nSub → Fin nOuter
  bins : Fin nOuter → Sr2hpBinG E nSub
  nPieces : ℕ
  pieces : Fin nPieces → Sr2hpPcG E nSub nOuter
  X : Type
  K : Type
  U : Type
  V : Type
  Inv : Type
  Lbl : Type
  instXg : AddCommGroup X
  instXf : Fintype X
  instXd : DecidableEq X
  instXo : LinearOrder X
  instKg : AddCommGroup K
  instKf : Fintype K
  instKd : DecidableEq K
  instKo : LinearOrder K
  instUd : DecidableEq U
  instUo : LinearOrder U
  instVd : DecidableEq V
  instVo : LinearOrder V
  instInvd : DecidableEq Inv
  instLbld : DecidableEq Lbl
  instLblf : Fintype Lbl
  A : Fin nOuter → TransporterAction X K U V
  toPhys : Fin nOuter → Fin E.x.n × Fin nSub → PhysPoint Inv Lbl U V

attribute [instance] Sr2hpGeo.instXg Sr2hpGeo.instXf Sr2hpGeo.instXd Sr2hpGeo.instXo
  Sr2hpGeo.instKg Sr2hpGeo.instKf Sr2hpGeo.instKd Sr2hpGeo.instKo Sr2hpGeo.instUd
  Sr2hpGeo.instUo Sr2hpGeo.instVd Sr2hpGeo.instVo Sr2hpGeo.instInvd Sr2hpGeo.instLbld
  Sr2hpGeo.instLblf

namespace Sr2hpGeo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hpGeo E nPools)

/-- The layout-wide sub-pool slicing (address `ORIG_POOL` supplied by the RAM). -/
def subOf (ORIG_POOL : ℕ) : Sr2HubSub E nPools where
  nSub := G.nSub
  sub := G.sub
  orig := G.orig
  ORIG_POOL := ORIG_POOL

/-- The list instance of outer bin `b`: the root restricted to the cells kept by `b`. -/
def binInst (b : Fin G.nOuter) : SrListInst E.x.n E.x.n E.x.n E.w :=
  srBinRestrictInst (rootInstOfListInst E.x E.w) G.sub G.outerOf b

/-- Queries of outer bin `b`: the pairs `(read, sub-pool)` kept by `b`, read major. -/
def qList (b : Fin G.nOuter) : List (Fin E.R × Fin G.nSub) :=
  (List.finRange E.R).flatMap fun r =>
    ((List.finRange G.nSub).filter fun s => decide (G.outerOf (E.readBlk r, s) = b)).map
      fun s => (r, s)

/-- Donors of outer bin `b`: its enabled cells, row major. -/
def donors (b : Fin G.nOuter) : List (Fin E.x.n × Fin E.x.n) :=
  (List.finRange E.x.n).flatMap fun v =>
    ((List.finRange E.x.n).filter fun j => decide ((G.binInst b).L v j).Nonempty).map
      fun j => (v, j)

/-- Total `L` mass of outer bin `b`. -/
def totalL (b : Fin G.nOuter) : ℕ :=
  ∑ v : Fin E.x.n, ∑ j : Fin E.x.n, ((G.binInst b).L v j).card

/-! ### Pieces -/

section Pc

variable (pc : Fin G.nPieces)

/-- Receiver point of row `r'`. -/
def pcR (r' : Fin (G.pieces pc).rows.length) : Fin E.x.n × Fin G.nSub :=
  ((G.pieces pc).rows.get r').1

/-- Donor point of row `r'`. -/
def pcD (r' : Fin (G.pieces pc).rows.length) : Fin E.x.n × Fin G.nSub :=
  ((G.pieces pc).rows.get r').2

/-- Column names. -/
def pcJ (j' : Fin (G.pieces pc).cols.length) : Fin E.x.n := (G.pieces pc).cols.get j'

/-- Slab `i`s. -/
def pcI (i' : Fin (G.pieces pc).slab.length) : Fin E.x.n := (G.pieces pc).slab.get i'

lemma pcI_inj : Function.Injective (G.pcI pc) :=
  List.nodup_iff_injective_get.1 (G.pieces pc).hslab

/-- Active cell: the column's sub-pool is the donor's. -/
def pcPred (r' : Fin (G.pieces pc).rows.length) (j' : Fin (G.pieces pc).cols.length) : Bool :=
  decide (G.sub (G.pcJ pc j') = (G.pcD pc r').2)

/-- Phase shift of a cell: `ξ R − ξ D` (the bin's phases). -/
def pcDelta (r' : Fin (G.pieces pc).rows.length) (_j' : Fin (G.pieces pc).cols.length) :
    ZMod (2 ^ E.w) :=
  (G.bins (G.pieces pc).bin).pointPhase (G.pcR pc r') -
    (G.bins (G.pieces pc).bin).pointPhase (G.pcD pc r')

/-- Donor `L` mass of child row `r'`. -/
def pcRowMass (r' : Fin (G.pieces pc).rows.length) : ℕ :=
  ∑ j' : Fin (G.pieces pc).cols.length,
    if G.pcPred pc r' j' then
      ((rootInstOfListInst E.x E.w).L (G.pcD pc r').1 (G.pcJ pc j')).card else 0

/-- Child `E` cap: the largest row mass. -/
def pcCapA : ℕ := Finset.univ.sup (G.pcRowMass pc)

/-- Receiver `E` count of child row `r'` over the slab. -/
def pcRowE (r' : Fin (G.pieces pc).rows.length) : ℕ :=
  ∑ i' : Fin (G.pieces pc).slab.length,
    ((rootInstOfListInst E.x E.w).E (G.pcR pc r').1 (G.pcI pc i')).card

/-- Child `L` cap: the largest receiver `E` count of a row. -/
def pcCapB : ℕ := Finset.univ.sup (G.pcRowE pc)

/-- Inverse slab map. -/
def pcIInv (i : Fin E.x.n) : Option (Fin (G.pieces pc).slab.length) :=
  if h : i ∈ (G.pieces pc).slab then some ⟨(G.pieces pc).slab.idxOf i, List.idxOf_lt_length_of_mem h⟩
  else none

/-- Root `E` entries read by the extractor (all rows). -/
def pcEIn : ℕ :=
  ∑ r' : Fin (G.pieces pc).rows.length, ∑ i : Fin E.x.n,
    ((rootInstOfListInst E.x E.w).E (G.pcR pc r').1 i).card

/-- Extracted `L` mass (active cells). -/
def pcEOut : ℕ :=
  ∑ r' : Fin (G.pieces pc).rows.length, G.pcRowMass pc r'

/-- Receiver `E` cells of the slab (transposed child `L` total). -/
def pcLOut : ℕ :=
  ∑ r' : Fin (G.pieces pc).rows.length, ∑ i' : Fin (G.pieces pc).slab.length,
    if ((rootInstOfListInst E.x E.w).E (G.pcR pc r').1 (G.pcI pc i')).Nonempty then 1 else 0

end Pc

end Sr2hpGeo

/-! ## 2. Addresses (RAM data) -/

/-- Table addresses and scratch base of one piece. -/
structure Sr2hpPcAddr where
  VR_MAP : ℕ
  I_MAP : ℕ
  I_INV : ℕ
  J_MAP : ℕ
  VD_MAP : ℕ
  PRED : ℕ
  DELTA : ℕ
  MASK_C : ℕ
  A_MAP : ℕ
  RT_TAB : ℕ
  RE_OFF : ℕ
  RE_I : ℕ
  RE_D : ℕ
  RL_OFF : ℕ
  RL_VAL : ℕ
  MOD_TAB : ℕ
  SCR : ℕ

/-- Addresses of a plan with geometry `G`: the arena of every outer bin, the piece tables,
`ORIG_POOL`, `POOL_IN`, `AUX_END` and the frozen image. -/
structure Sr2hpAddr (E : Sr2PlanEnv) {nPools : ℕ} (G : Sr2hpGeo E nPools) where
  ORIG_POOL : ℕ
  POOL_IN : ℕ
  AUX_END : ℕ
  img : ℕ → ℤ
  ar : ∀ b : Fin G.nOuter, SrCyclicPackArena E.x.n E.x.n E.x.n E.w G.nSub (G.bins b).nBin
    (G.bins b).nRow (G.bins b).nMid E.R (G.qList b).length (G.donors b).length (G.totalL b)
    (incMixDims (G.bins b).s.1 (G.bins b).s.2) (G.bins b).t E.lim.space
  pc : Fin G.nPieces → Sr2hpPcAddr

/-! ## 3. The layout -/

namespace Sr2hpGeo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hpGeo E nPools)

/-- Bin record of outer bin `b`. -/
def binRec (Ad : Sr2hpAddr E G) (b : Fin G.nOuter) : Sr2HubBin E nPools (G.subOf Ad.ORIG_POOL) where
  nOuter := G.nOuter
  outerOf := G.outerOf
  ob := b
  nBin := (G.bins b).nBin
  nRow := (G.bins b).nRow
  nMid := (G.bins b).nMid
  nQueries := (G.qList b).length
  Bd := (G.bins b).Bd
  totalL := G.totalL b
  s := (G.bins b).s
  t := (G.bins b).t
  Φ_block := (G.bins b).Φ_block
  pointBin := (G.bins b).pointBin
  pointFullRow := (G.bins b).pointFullRow
  pointPhase := (G.bins b).pointPhase
  leftMiddle := (G.bins b).leftMiddle
  decodeMid := (G.bins b).decodeMid
  qRead := fun q => ((G.qList b).get q).1
  qPool := fun q => ((G.qList b).get q).2
  donors := G.donors b
  ar := Ad.ar b

/-- Piece record of piece `pc`. -/
def pcRec (p : ℕ → Fin nPools) (Ad : Sr2hpAddr E G) (pc : Fin G.nPieces) :
    Sr2HubPiece E nPools p where
  tail := (G.pieces pc).tail
  R_rect := (G.pieces pc).rows.length
  I_slab := (G.pieces pc).slab.length
  J_rect := (G.pieces pc).cols.length
  capA_child := G.pcCapA pc
  vRMap := fun r' => (G.pcR pc r').1
  iMap := G.pcI pc
  hiMap := G.pcI_inj pc
  iInv := G.pcIInv pc
  jMap := G.pcJ pc
  vDMap := fun r' _ => (G.pcD pc r').1
  pred := G.pcPred pc
  delta := G.pcDelta pc
  hcapA := fun r' => Finset.le_sup (f := G.pcRowMass pc) (Finset.mem_univ r')
  capB_child := G.pcCapB pc
  hcapB := fun r' => Finset.le_sup (f := G.pcRowE pc) (Finset.mem_univ r')
  childMask := fun j' i' => srRootEyMask E.x (G.pcI pc i') (G.pcJ pc j')
  aOf := fun r' => G.orig (G.pcR pc r').2
  N := (G.pieces pc).N
  f := (G.pieces pc).f
  e := (G.pieces pc).e
  wRed := (G.pieces pc).wRed
  s := (G.pieces pc).s
  hwRed := (G.pieces pc).hwRed
  eIn := G.pcEIn pc
  eOut := G.pcEOut pc
  lOut := G.pcLOut pc
  VR_MAP := (Ad.pc pc).VR_MAP
  I_MAP := (Ad.pc pc).I_MAP
  I_INV := (Ad.pc pc).I_INV
  J_MAP := (Ad.pc pc).J_MAP
  VD_MAP := (Ad.pc pc).VD_MAP
  PRED := (Ad.pc pc).PRED
  DELTA := (Ad.pc pc).DELTA
  MASK_C := (Ad.pc pc).MASK_C
  A_MAP := (Ad.pc pc).A_MAP
  RT_TAB := (Ad.pc pc).RT_TAB
  RE_OFF := (Ad.pc pc).RE_OFF
  RE_I := (Ad.pc pc).RE_I
  RE_D := (Ad.pc pc).RE_D
  RL_OFF := (Ad.pc pc).RL_OFF
  RL_VAL := (Ad.pc pc).RL_VAL
  MOD_TAB := (Ad.pc pc).MOD_TAB
  SCR := (Ad.pc pc).SCR

end Sr2hpGeo

/-- **The plan** with geometry `G` and addresses `Ad`: bins are the outer bins, pieces as given,
`fgn := Σ deb`. -/
def sr2hpLayout {E : Sr2PlanEnv} {nPools : ℕ} (p : ℕ → Fin nPools) (G : Sr2hpGeo E nPools)
    (Ad : Sr2hpAddr E G) : Sr2HubLayout E nPools p where
  sp := G.subOf Ad.ORIG_POOL
  nBin := G.nOuter
  nPieces := G.nPieces
  bins := G.binRec Ad
  pieces := G.pcRec p Ad
  POOL_IN := Ad.POOL_IN
  AUX_END := Ad.AUX_END
  img := Ad.img
  fgn := ∑ pc, (G.pcRec p Ad pc).deb


/-! ## 4. Geometry hypotheses -/

namespace Sr2hpGeo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hpGeo E nPools)

/-- The incidence-product instance of outer bin `b` at placeholder addresses (only `Φ`, `t`,
dims matter for `incPhi`). -/
def binInc (b : Fin G.nOuter) : IncProdInst :=
  srCyclicMenuIncInstMasked (G.bins b).s (G.bins b).t (G.bins b).Φ_block (G.binInst b)
    (srRootEyMask E.x) G.sub (G.bins b).pointBin (G.bins b).pointFullRow (G.bins b).pointPhase
    (G.bins b).leftMiddle (G.bins b).decodeMid (G.bins b).Bd 0 0 0 0

/-- The per-bin frame clause of `BinGeom` (R1 data), on the geometry. -/
def FrameOK (b : Fin G.nOuter) : Prop :=
  let B := G.bins b
  let d := incMixDims B.s.1 B.s.2
  E.x.n ≤ d.BC ^ B.t ∧ B.nBin ≤ d.ACU ^ B.t ∧ B.nMid ≤ d.AB ^ B.t * d.ABU ^ B.t ∧
  B.nRow ≤ d.AC ^ B.t * d.CU ^ B.t ∧ 0 < d.ACU ∧ 0 < d.ABU ∧ 0 < d.CU ∧
  (∀ v j, ((G.binInst b).L v j).Nonempty → B.decodeMid (B.leftMiddle v j) = some j) ∧
  (∀ v j, ((G.binInst b).L v j).Nonempty →
    incPhi (G.binInc b) (B.pointBin (v, G.sub j)).val ((B.leftMiddle v j).val % d.ABU ^ B.t)
      ((B.pointFullRow (v, G.sub j)).val % d.CU ^ B.t) = 1) ∧
  (∀ acu < d.ACU, ∀ abu < d.ABU, ∀ cu₁ < d.CU, ∀ cu₂ < d.CU,
    B.Φ_block.getD ((acu * d.ABU + abu) * d.CU + cu₁) 0 ≠ 0 →
    B.Φ_block.getD ((acu * d.ABU + abu) * d.CU + cu₂) 0 ≠ 0 → cu₁ = cu₂) ∧
  Function.Injective (G.toPhys b) ∧
  (∀ p₁ p₂, (B.pointBin p₁ = B.pointBin p₂ ∧ B.pointFullRow p₁ = B.pointFullRow p₂) ↔
    sameKey (G.A b) (G.toPhys b p₁) (G.toPhys b p₂))

/-- A piece index with a row and a column (an active cell is such a triple with `pcPred`). -/
abbrev PcCell := Σ pc : Fin G.nPieces,
  Fin (G.pieces pc).rows.length × Fin (G.pieces pc).cols.length

/-- **Geometry hypotheses** of the plan (consumed by `ModSr2HubPlanGeom`).
* `hsub`: sub-pools refine the pools;
* `hframe`: the per-bin frame clause;
* `hrowR`/`hrowD`: both points of a row lie in the piece's bin; `hrowAcc`: some tuple accepts it;
* `hcovEx`: every accepted foreign cell `(R, D, j, i)` of a bin (`sub j = D.2`, `L (D.1, j)`
  nonempty, `EY (i, j)`, some read at `(R.1, i)`) is a row/column/slab cell of some piece of that
  bin;
* `hcovInj`: such a cell is covered once: two active (row, column) pairs of pieces of one bin with
  the same row pair and the same name, whose slabs share an `i` with a read at `(R.1, i)`, are
  equal. -/
structure Ok (p : ℕ → Fin nPools) : Prop where
  hsub : ∀ j : Fin E.x.n, p j.val = G.orig (G.sub j)
  hframe : ∀ b, G.FrameOK b
  hrowR : ∀ pc r', G.outerOf (G.pcR pc r') = (G.pieces pc).bin
  hrowD : ∀ pc r', G.outerOf (G.pcD pc r') = (G.pieces pc).bin
  hrowAcc : ∀ pc r', ∃ τ : TransporterTuple G.Lbl G.X G.K,
    accepts (G.A (G.pieces pc).bin) τ (G.toPhys (G.pieces pc).bin (G.pcD pc r'))
      (G.toPhys (G.pieces pc).bin (G.pcR pc r'))
  hcovEx : ∀ (b : Fin G.nOuter) (R D : Fin E.x.n × Fin G.nSub) (j i : Fin E.x.n) (r : Fin E.R),
    G.outerOf R = b → G.outerOf D = b → G.sub j = D.2 →
    (∃ τ : TransporterTuple G.Lbl G.X G.K, accepts (G.A b) τ (G.toPhys b D) (G.toPhys b R)) →
    ((rootInstOfListInst E.x E.w).L D.1 j).Nonempty → srRootEyMask E.x i j = true →
    E.readBlk r = R.1 → E.readI r = i →
    ∃ (pc : Fin G.nPieces) (r' : Fin (G.pieces pc).rows.length)
      (j' : Fin (G.pieces pc).cols.length) (i' : Fin (G.pieces pc).slab.length),
      (G.pieces pc).bin = b ∧ G.pcR pc r' = R ∧ G.pcD pc r' = D ∧ G.pcJ pc j' = j ∧
        G.pcI pc i' = i
  hcovInj : ∀ (c₁ c₂ : G.PcCell) (i₁ : Fin (G.pieces c₁.1).slab.length)
    (i₂ : Fin (G.pieces c₂.1).slab.length) (r : Fin E.R),
    (G.pieces c₁.1).bin = (G.pieces c₂.1).bin →
    G.pcPred c₁.1 c₁.2.1 c₁.2.2 = true → G.pcPred c₂.1 c₂.2.1 c₂.2.2 = true →
    G.pcR c₁.1 c₁.2.1 = G.pcR c₂.1 c₂.2.1 → G.pcD c₁.1 c₁.2.1 = G.pcD c₂.1 c₂.2.1 →
    G.pcJ c₁.1 c₁.2.2 = G.pcJ c₂.1 c₂.2.2 →
    E.readBlk r = (G.pcR c₁.1 c₁.2.1).1 → G.pcI c₁.1 i₁ = E.readI r → G.pcI c₂.1 i₂ = E.readI r →
    srRootEyMask E.x (E.readI r) (G.pcJ c₁.1 c₁.2.2) = true →
    ((rootInstOfListInst E.x E.w).L (G.pcD c₁.1 c₁.2.1).1 (G.pcJ c₁.1 c₁.2.2)).Nonempty →
    c₁ = c₂

end Sr2hpGeo

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Planner hub: the key transporter (`ModSr2HubPlanKey`)

The hub needs, per outer bin, one transporter frame whose key classes are the product keys
`(inner bin, product row)` (`Sr2hpGeo.FrameOK`: `toPhys` injective, `sameKey ↔` same key). We
take the **generic transporter of a key map**: trivial groups and words, the key as the invariant
coordinate and the point itself as its label. A tuple is then an ordered pair of labels, and a
pair `(D, R)` is accepted iff `R ≠ D` and they share the key (`sr2hpk_accepts_iff`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The trivial transporter action. -/
def sr2hpkA : TransporterAction PUnit PUnit PUnit PUnit where
  F _ u := u
  O _ _ v := v
  F_zero _ := rfl
  F_add _ _ _ := rfl
  O_zero _ := rfl
  O_add _ _ _ _ _ := rfl

/-- The physical point of `P` under the key map `key`: invariant `key P`, label `P`. -/
def sr2hpkPhys {α : Type} (key : α → ℕ × ℕ) (P : α) : PhysPoint (ℕ × ℕ) α PUnit PUnit :=
  ⟨key P, P, PUnit.unit, PUnit.unit⟩

theorem sr2hpk_inj {α : Type} (key : α → ℕ × ℕ) : Function.Injective (sr2hpkPhys key) := by
  intro P Q h
  exact congrArg PhysPoint.lbl h

theorem sr2hpk_sameKey_iff {α : Type} [DecidableEq α] (key : α → ℕ × ℕ) (P Q : α) :
    sameKey sr2hpkA (sr2hpkPhys key P) (sr2hpkPhys key Q) ↔ key P = key Q := by
  unfold sameKey canonKey sr2hpkPhys
  constructor
  · intro h; exact congrArg Prod.fst h
  · intro h
    simp only [h]

/-- A pair `(D, R)` is accepted by some tuple iff `R ≠ D` and they share the key. -/
theorem sr2hpk_accepts_iff {α : Type} [DecidableEq α] (key : α → ℕ × ℕ)
    (D R : α) :
    (∃ τ : TransporterTuple α PUnit PUnit,
      accepts sr2hpkA τ (sr2hpkPhys key D) (sr2hpkPhys key R)) ↔ key D = key R ∧ D ≠ R := by
  have h := isForeignPair_iff_existsUnique_accepts (X := PUnit) (K := PUnit) sr2hpkA
    (sr2hpkPhys key D) (sr2hpkPhys key R)
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨hk, hne⟩ := accepts_imp_isForeignPair sr2hpkA hτ
    refine ⟨(sr2hpk_sameKey_iff key D R).1 hk, fun hDR => hne (by rw [hDR])⟩
  · rintro ⟨hk, hne⟩
    obtain ⟨τ, hτ, -⟩ := h.1 ⟨(sr2hpk_sameKey_iff key D R).2 hk,
      fun he => hne (sr2hpk_inj key he)⟩
    exact ⟨τ, hτ⟩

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
# Planner hub, R4: the pieces' debits are the bins' foreign sums (`ModSr2HubPlanR4`)

1. Define the plan:
   * sub-pools `L.sp`;
   * bins with `outerOf/ob` (padding as in the old `ModSrRootPrimaryPlanOuter`);
   * pieces with `aOf`;
   * `fgn := Σ_pc deb`, so `PiecesSem` holds by `rfl`.
2. Per bin, prove `Sr2hpfPartition` from the point map and batching, then feed it to
   `sr2hpr_fgn_eq` to get the last `BinGeom` clause.
3. The other `BinGeom` clauses: hsub, ∃!-queries, keep, and the frame (R1 data).
4. `BinScale`, with `δ = 10⁻⁹` absorbing the floor loss `n^{6/M}`, and `DebCert` (R8, two moments).
5. The RAM program `iPlan` together with `Placed`/`Ok`/`Sr2PlanMem` (R2). This includes the cleaned
   root CSR copy, a MOD_TAB per piece, and the eIn/eOut/lOut bounds.

Bridges the generic partition theorem `sr2hpf_pieces_eq_foreign_val` (`ModSr2HubPlanForeign`)
to the hub records of `ModSr2HubDefs`:

* `sr2hprConv`: a hub piece seen as a generic piece over the restricted instance of its bin, with
  a sub-pool `sOf r'` per child row (`orig (sOf r') = aOf r'`);
* `sr2hpr_deb_val`: the slot value of a hub piece's `deb` is the generic charge;
* `sr2hpr_queries_sum`: a sum over the `(read, sub-pool)` pairs queried by a bin is the sum over
  its queries;
* **`sr2hpr_fgn_eq`**: given a bin for every piece (`binOf`), the donor cells of each piece kept by
  its bin, child masks equal to the root `EY` mask, and per bin the partition hypotheses
  (`Sr2hpfPartition`) for the bin's queries, the slot value of all debits is exactly the foreign
  part of `BinGeom`:
  `Σ_b Σ_q single (slot (qRead q, orig (qPool q))) (Σ_τ srCyclicForeignTupleSumMasked …)`.
  Choosing `fgn := Σ_pc deb` then gives `PiecesSem` by `rfl` and the last clause of `BinGeom`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Conv

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}

lemma sr2hpr_slotVal_sum {ι : Type*} (s : Finset ι)
    (g : ι → Multiset (Fin (E.R * nPools) × ℕ)) :
    sr2hbSlotVal E nPools (∑ i ∈ s, g i) = ∑ i ∈ s, sr2hbSlotVal E nPools (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sr2hbSlotVal]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [sr2hbSlotVal, Multiset.map_add, Multiset.sum_add]




end Conv

/-- A sum over the `(read, sub-pool)` pairs queried by a bin (queries injective) is the sum over
its queries. -/
lemma sr2hpr_queries_sum {nR nS nQ : ℕ} {M : Type*} [AddCommMonoid M] (qR : Fin nQ → Fin nR)
    (qS : Fin nQ → Fin nS) (hinj : Function.Injective fun q => (qR q, qS q))
    (h : Fin nR → Fin nS → M) :
    (∑ r : Fin nR, ∑ s : Fin nS, if decide (∃ q, qR q = r ∧ qS q = s) = true then h r s else 0) =
      ∑ q, h (qR q) (qS q) := by
  classical
  rw [← Fintype.sum_prod_type' (f := fun r s =>
    if decide (∃ q, qR q = r ∧ qS q = s) = true then h r s else 0)]
  rw [← Finset.sum_filter]
  have hset : (Finset.univ.filter fun x : Fin nR × Fin nS =>
      decide (∃ q, qR q = x.1 ∧ qS q = x.2) = true) =
      Finset.univ.image fun q => (qR q, qS q) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_image]
    constructor
    · rintro ⟨q, h1, h2⟩; exact ⟨q, by rw [h1, h2]⟩
    · rintro ⟨q, hq⟩; exact ⟨q, by rw [← hq], by rw [← hq]⟩
  rw [hset, Finset.sum_image fun a _ b _ hab => hinj hab]

section Main

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}

/-- The `(read, sub-pool)` pairs queried by bin `B`. -/
def sr2hprQ {S : Sr2HubSub E nPools} (B : Sr2HubBin E nPools S) (r : Fin E.R)
    (s : Fin S.nSub) : Bool :=
  decide (∃ q, B.qRead q = r ∧ B.qPool q = s)


end Main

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
# R5 piece library: the accumulator computes `Sr2HubPiece.val` (`ModSr2HubPieceAccSem`)

(In progress: only the slot-value formula and the read lookup are here so far.)
Bridges `sr2hpAcc_ends` (`ModSr2HubPieceAcc`) to the piece value
`Sr2HubPiece.val = sr2hbDebVal E nPools pc.deb`: if the records `0 … nSols − 1` list the masked
full child solutions without repetition, and `rd c` is the (unique) tally read of the receiver
cell of record `c`, then the count and name sum the accumulator adds at slot `q` are the two
components of `pc.val q`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section SlotVal

variable {E : Sr2PlanEnv} {nPools : ℕ}

/-- The slot value as a filtered count and name sum. -/
lemma sr2hp_slotVal_apply (m : Multiset (Fin (E.R * nPools) × ℕ)) (q : Fin (E.R * nPools)) :
    sr2hbSlotVal E nPools m q =
      (((m.filter fun x => x.1 = q).card : ℤ), (((m.filter fun x => x.1 = q).map (·.2)).sum : ℤ)) := by
  unfold sr2hbSlotVal
  induction m using Multiset.induction_on with
  | empty => simp; rfl
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.filter_cons]
    by_cases h : a.1 = q
    · subst h; simp [Prod.ext_iff]; ring
    · rw [Pi.single_eq_of_ne (Ne.symm h)]; simp [h]

end SlotVal

namespace Sr2HubPiece

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece E nPools p)



end Sr2HubPiece

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
The three native parts of the round (`sr2bd_round_of_cap`), contracts in `ModSr2BandRound2Defs`:

|---|---|---|
| `sr2bd2_phase` | S1b-2a | rotations `ξ` (greedy phases on HIST), registration scan with `X = ⌊2Θ/2^w⌋` |
| `sr2bd2_gcsr` | S1b-2b | the CSR of `sr2bd2GInst` (registered reads) at the layout `sr2bd2G*` |
| `sr2bd2_dem` | S1b-2c | de-merge of the group solutions to the registered reads, then clear their flags |

`sr2bd2_round_of_parts` (`ModSr2BandRound2Main`) proves the round from these and `Sr2CapRate`.
-/

namespace APSPResearch.Modular.SharedRows


set_option linter.unusedVariables false in
/-- **S1b-2b. The group CSR.** -/
def sr2bd2_gcsr.stmt (_ : Sr2bd2GcsrSpec) :
    Prop := True


end APSPResearch.Modular.SharedRows

end
end

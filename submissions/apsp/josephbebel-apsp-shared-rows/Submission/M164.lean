module

public import Submission.M11
public import Submission.M110
public import Submission.M118
public import Submission.M126
public import Submission.M129
public import Submission.M13
public import Submission.M130
public import Submission.M142
public import Submission.M145
public import Submission.M149
public import Submission.M151
public import Submission.M152
public import Submission.M160
public import Submission.M170
public meta import Submission.M3
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Hub redesign: merged-donor piece records (`ModSr2HubDefs2`)

Parallel to `ModSr2HubDefs` §3–§5 (never edited: it is in the import closure of
`ModSr2Assembly`).  Bins (`Sr2HubBin`, `Sr2HubSub`),
slot/value conventions (`sr2hbSlot`, `sr2hbSlotVal`, `sr2hbDebVal`, `sr2hbOwn`), the frozen
image (`sr2hbFrozen`, `sr2hbAux`), the menu and `BinGeom`/`BinsSem`/`BinScale` are reused
unchanged. `BinGeom`, `BinsSem`, `BinScale` mention no piece, so they are taken literally from
the **bin part** `L.binPart : Sr2HubLayout E nPools p` (the same layout with no pieces).

**Piece record `Sr2HubPiece2 E nPools p`.** One child call on a **merged transposed child**
`child : SrListInst R_rect J_rect I_slab E.w` at the full order:
* child row `r'` = receiving block `vRMap r'` (not necessarily injective: heavy rows are split);
* donor column `j'` = donor name `jMap j'` (row-independent);
* receiver side `child.L r' i' = root.E (vRMap r') (iMap i')` (`hL`, cells of size `≤ 1`) and
  table `child.T j' i' = root.T (iMap i') (jMap j')` (`hT`);
* donor side `child.E r' j'`: the **union** of the shifted donor lists of all donors labelled
  `(τ, ρ, j')` (arbitrary here; the plan layer constrains it through the layers of
  `ModSr2Hub2Math`), and per key `d` the multiset `pre r' j' d` of **receiving pools** of the
  donor records with that key (collisions are multiplicities; `hpre`: `d ∈ child.E ↔ pre ≠ 0`).

Its debits `deb`: every masked full-order child solution `s`, every read `r` at its receiver
cell, and every pool `a ∈ pre s.v s.i s.d` give the slot incidence `(slot (r, a), jMap s.i)`.

**Memory (`InMem`).** The planner materializes the merged child as an `SrListCsr pc.child μ`
at the record's addresses `T_TAB … L_VAL` (so the callee has no extractor), the pool preimages
as a CSR over `E` positions (`PRE_OFF[q] … PRE_OFF[q+1]` index `PRE`, which lists the pools of
`pre v (eI q) (eD q)` for the `E` position `q` of row `v`), and the tables
`VR_MAP, I_MAP, I_INV, J_MAP, MASK_C, MOD_TAB`.

**Descriptor (`descWords`, 36 words, same positions as the old record where possible).**
`0` mode, `1..3` `R, I, J`, `4..8` `N, f, e, wRed, s`, `9..12` `VR_MAP, I_MAP, I_INV, J_MAP`,
`13` `PRE_OFF`, `14` `PRE`, `15` `nPre`, `16` `MASK_C`, `17` `E_COFF`, `18` `READ_IDX`, `19` `SCR`,
`20` `0`, `21` `eOut`, `22` `lOut`, `23..28` child CSR `T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL`,
`29` `n`, `30` `q`, `31` `nPools`, `32` `ACC_CNT`, `33` `ACC_SUM`, `34` `POOL_IN`, `35` `MOD_TAB`.

**Costs.** `IwM` = masked solutions of the reduced merged child (handed to the child solver);
`Iw` = **unmerged** reduced occurrences, weighted by `|pre|` (pays the lift walk and the
accumulator; `IwM ≤ Iw` is `sr2hm2_IwM_le_Iw` in `ModSr2Hub2Math`). `locSteps` adds `nPre` and
drops the old extractor size `eIn`. `steps` and `DebCert2` have the old shapes.
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

/-! ## 1. The merged piece record -/

structure Sr2HubPiece2 (E : Sr2PlanEnv) (nPools : ℕ) (p : ℕ → Fin nPools) where
  tail : Bool
  R_rect : ℕ
  I_slab : ℕ
  J_rect : ℕ
  /-- Receiving block of a child row (not necessarily injective). -/
  vRMap : Fin R_rect → Fin E.x.n
  iMap : Fin I_slab → Fin E.x.n
  hiMap : Function.Injective iMap
  iInv : Fin E.x.n → Option (Fin I_slab)
  /-- Donor name of a column (row-independent). -/
  jMap : Fin J_rect → Fin E.x.n
  /-- The merged transposed child at the full order (donors on the `E` side). -/
  child : SrListInst R_rect J_rect I_slab E.w
  hT : ∀ (j' : Fin J_rect) (i' : Fin I_slab),
    child.T j' i' = (rootInstOfListInst E.x E.w).T (iMap i') (jMap j')
  hL : ∀ (r' : Fin R_rect) (i' : Fin I_slab),
    child.L r' i' = (rootInstOfListInst E.x E.w).E (vRMap r') (iMap i')
  /-- Receiving pools of the donor records with key `d` in cell `(r', j')` (with multiplicity). -/
  pre : Fin R_rect → Fin J_rect → ZMod (2 ^ E.w) → Multiset (Fin nPools)
  hpre : ∀ r' j' d, d ∈ child.E r' j' ↔ pre r' j' d ≠ 0
  /-- Child mask (enabled cells of the transposed child). -/
  childMask : Fin J_rect → Fin I_slab → Bool
  /-- Child call (mode child): base `N`, family `f`, exchange bits `e`, reduced order
  `wRed ≤ w`, adapter shift `s ≥ 1`. -/
  N : ℕ
  f : Fin 6
  e : ℕ
  wRed : ℕ
  s : ℕ
  hwRed : wRed ≤ E.w
  /-- Sizes: child `E` total, child `L` total, `PRE` length (installed donor records). -/
  eOut : ℕ
  lOut : ℕ
  nPre : ℕ
  /-- Child CSR addresses (frozen). -/
  T_TAB : ℕ
  E_OFF : ℕ
  /-- Cell offsets of the child `E` records (grouped by cell `(r', j')`, `CellMem`). -/
  E_COFF : ℕ
  E_I : ℕ
  E_D : ℕ
  L_OFF : ℕ
  L_VAL : ℕ
  /-- Pool preimages over `E` positions (frozen). -/
  PRE_OFF : ℕ
  PRE : ℕ
  /-- Tables (frozen) and scratch base. -/
  I_MAP : ℕ
  I_INV : ℕ
  J_MAP : ℕ
  VR_MAP : ℕ
  MASK_C : ℕ
  /-- Table `x ↦ x mod 2^wRed` for `x < 2^w`, frozen. -/
  MOD_TAB : ℕ
  SCR : ℕ

namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

/-- The piece's debits: every masked full-order child solution `s`, every read `r` at its
receiver cell (`readBlk r = vRMap s.v`, `readI r = iMap s.j`) and every receiving pool
`a ∈ pre s.v s.i s.d` give the slot incidence `(slot (r, a), jMap s.i)`. -/
def deb : Multiset (Fin (E.R * nPools) × ℕ) :=
  (((srListSolsMasked pc.child pc.childMask) ×ˢ (Finset.univ : Finset (Fin E.R))).filter
      fun sr => E.readBlk sr.2 = pc.vRMap sr.1.v ∧ E.readI sr.2 = pc.iMap sr.1.j).val.bind
    fun sr => (pc.pre sr.1.v sr.1.i sr.1.d).map
      fun a => (sr2hbSlot E nPools sr.2 a, (pc.jMap sr.1.i).val)

/-- What the piece call adds to `ACC_*`. -/
def val : Fin (E.R * nPools) → ℤ × ℤ := sr2hbDebVal E nPools pc.deb

/-- Merged incidence count handed to the child solver: masked solutions of the reduced merged
child (by `sr2ma_card_eq`, the count of the adapted instance at `wRed + s`). -/
def IwM : ℕ := (srListSolsMasked (pc.child.reduce pc.hwRed) pc.childMask).card

/-- Pays the lift walk and the accumulator. -/
def Iw : ℕ :=
  ∑ s ∈ (Finset.univ.filter fun s : SrSol pc.R_rect pc.J_rect pc.I_slab E.w =>
      pc.childMask s.i s.j = true ∧ s.d ∈ pc.child.E s.v s.i ∧ s.l ∈ pc.child.L s.v s.j ∧
      reduceMod pc.hwRed s.d + reduceMod pc.hwRed s.l = reduceMod pc.hwRed (pc.child.T s.i s.j)),
    Multiset.card (pc.pre s.v s.i s.d)

/-- Local (non-child) steps: reduce-copy, mask adapter, lift (walk paid by `Iw`), accumulation
over `PRE` (paid by `Iw` and `nPre`), all linear in the sizes. -/
def locSteps : ℕ :=
  1000 * (pc.R_rect * pc.J_rect + pc.R_rect * pc.I_slab + pc.J_rect * pc.I_slab +
    pc.eOut + pc.lOut + pc.nPre + 2 ^ (pc.wRed + pc.s) + pc.R_rect + pc.I_slab + pc.J_rect +
    pc.Iw + (srListSolsMasked pc.child pc.childMask).card + E.x.n + 1)

/-- Step budget of one piece call (same shape as `Sr2HubPiece.steps`). -/
def steps (stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ) : ℕ :=
  if pc.tail then pc.locSteps + 1000 * (pc.R_rect + 1) * (E.x.n + E.x.q + 1)
  else pc.locSteps + stepsC pc.N pc.f pc.e pc.IwM

/-- **Compact piece descriptor** (36 meaningful words of the 96-word slot; positions in the
module docstring). -/
def descWords (POOL_IN : ℕ) : List ℤ :=
  [if pc.tail then 1 else 0, pc.R_rect, pc.I_slab, pc.J_rect, pc.N, (pc.f.val : ℕ), pc.e, pc.wRed,
    pc.s, pc.VR_MAP, pc.I_MAP, pc.I_INV, pc.J_MAP, pc.PRE_OFF, pc.PRE, pc.nPre, pc.MASK_C,
    pc.E_COFF, E.READ_IDX, pc.SCR, 0, pc.eOut, pc.lOut, pc.T_TAB, pc.E_OFF, pc.E_I,
    pc.E_D, pc.L_OFF, pc.L_VAL, E.x.n, E.x.q, nPools, E.ctx.ACC_CNT, E.ctx.ACC_SUM,
    POOL_IN, pc.MOD_TAB]

/-- The descriptor as a 96-word table. -/
def desc (POOL_IN : ℕ) : Fin srRootDebitFixedDescStride → ℤ :=
  fun j => (pc.descWords POOL_IN).getD j.val 0

lemma descWords_length (POOL_IN : ℕ) : (pc.descWords POOL_IN).length = 36 := by
  simp [descWords]

/-- The pool-preimage CSR over the `E` positions of a child CSR `csr`: offsets `preOff` at
`PRE_OFF`, and for the `E` position `q` of row `v` the cells `PRE[preOff q … preOff (q+1))` list
the pools of `pre v (eI q) (eD q)` (as a multiset). -/
def PreMem (μ : ℕ → ℤ) (csr : SrListCsr pc.child μ) : Prop :=
  ∃ preOff : ℕ → ℕ, preOff 0 = 0 ∧
    (∀ q < csr.eOff pc.R_rect, preOff q ≤ preOff (q + 1)) ∧
    (∀ q ≤ csr.eOff pc.R_rect, μ (pc.PRE_OFF + q) = (preOff q : ℤ)) ∧
    preOff (csr.eOff pc.R_rect) ≤ pc.nPre ∧
    pc.PRE_OFF + csr.eOff pc.R_rect + 1 ≤ pc.SCR ∧ pc.PRE + pc.nPre ≤ pc.SCR ∧
    ∀ (v : Fin pc.R_rect) (q : ℕ), csr.eOff v.val ≤ q → q < csr.eOff (v.val + 1) →
      (((List.range (preOff (q + 1) - preOff q)).map fun t => μ (pc.PRE + preOff q + t) :
          List ℤ) : Multiset ℤ) =
        (pc.pre v (csr.eI q) (csr.eD q)).map fun a => (a.val : ℤ)

/-- The child's `E` records are grouped by cell: offsets `cOff` at `E_COFF` over the
`R·J` cells (row-major, `cOff (v·J) = eOff v`), and the records of cell `(v, j)` have `eI = j`. -/
def CellMem (μ : ℕ → ℤ) (csr : SrListCsr pc.child μ) : Prop :=
  ∃ cOff : ℕ → ℕ,
    (∀ v ≤ pc.R_rect, cOff (v * pc.J_rect) = csr.eOff v) ∧
    (∀ idx < pc.R_rect * pc.J_rect, cOff idx ≤ cOff (idx + 1)) ∧
    (∀ idx ≤ pc.R_rect * pc.J_rect, μ (pc.E_COFF + idx) = (cOff idx : ℤ)) ∧
    (∀ (v : Fin pc.R_rect) (j : Fin pc.J_rect) (q : ℕ), cOff (v.val * pc.J_rect + j.val) ≤ q →
      q < cOff (v.val * pc.J_rect + j.val + 1) → csr.eI q = j) ∧
    pc.E_COFF + pc.R_rect * pc.J_rect + 1 ≤ pc.SCR

/-- The piece's input tables in memory `μ`: the maps, the child mask row-major (as in
`SrChildSolves2`), the merged child CSR at the record's addresses with its sizes and placement
below `SCR`, the pool preimages (`PreMem`), the cell offsets (`CellMem`), and `MOD_TAB`. -/
def InMem (μ : ℕ → ℤ) : Prop :=
  (∀ r' : Fin pc.R_rect, μ (pc.VR_MAP + r'.val) = ((pc.vRMap r').val : ℤ)) ∧
  (∀ i' : Fin pc.I_slab, μ (pc.I_MAP + i'.val) = ((pc.iMap i').val : ℤ)) ∧
  (∀ i : Fin E.x.n, μ (pc.I_INV + i.val) =
    match pc.iInv i with | some i' => (i'.val : ℤ) | none => -1) ∧
  (∀ j' : Fin pc.J_rect, μ (pc.J_MAP + j'.val) = ((pc.jMap j').val : ℤ)) ∧
  (∀ (j' : Fin pc.J_rect) (i' : Fin pc.I_slab),
    μ (pc.MASK_C + j'.val * pc.I_slab + i'.val) = if pc.childMask j' i' then 1 else 0) ∧
  (∃ csr : SrListCsr pc.child μ,
    csr.T_TAB = pc.T_TAB ∧ csr.E_OFF = pc.E_OFF ∧ csr.E_I = pc.E_I ∧ csr.E_D = pc.E_D ∧
    csr.L_OFF = pc.L_OFF ∧ csr.L_VAL = pc.L_VAL ∧
    (∀ q < csr.lOff (pc.R_rect * pc.I_slab),
      0 ≤ μ (csr.L_VAL + q) ∧ μ (csr.L_VAL + q) < ((2 ^ E.w : ℕ) : ℤ)) ∧
    csr.eOff pc.R_rect ≤ pc.eOut ∧ csr.lOff (pc.R_rect * pc.I_slab) ≤ pc.lOut ∧
    csr.T_TAB + pc.J_rect * pc.I_slab ≤ pc.SCR ∧ csr.E_OFF + pc.R_rect + 1 ≤ pc.SCR ∧
    csr.E_I + csr.eOff pc.R_rect ≤ pc.SCR ∧ csr.E_D + csr.eOff pc.R_rect ≤ pc.SCR ∧
    csr.L_OFF + pc.R_rect * pc.I_slab + 1 ≤ pc.SCR ∧
    csr.L_VAL + csr.lOff (pc.R_rect * pc.I_slab) ≤ pc.SCR ∧
    pc.PreMem μ csr ∧ pc.CellMem μ csr) ∧
  (∀ x < 2 ^ E.w, μ (pc.MOD_TAB + x) = ((x % 2 ^ pc.wRed : ℕ) : ℤ))

/-- Pure side conditions (the old `Sr2HubPiece.Ok` minus the extractor clauses `hlOut`,
`A_MAP/VD_MAP/PRED/DELTA` placement; the child CSR placement is in `InMem`). -/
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
  htab : pc.VR_MAP + pc.R_rect ≤ pc.SCR ∧ pc.I_MAP + pc.I_slab ≤ pc.SCR ∧
    pc.I_INV + E.x.n ≤ pc.SCR ∧ pc.J_MAP + pc.J_rect ≤ pc.SCR ∧
    pc.MASK_C + pc.J_rect * pc.I_slab ≤ pc.SCR ∧ pc.MOD_TAB + 2 ^ E.w ≤ pc.SCR
  /-- Tail pieces have one donor-name column. -/
  hTailJ : pc.tail = true → pc.J_rect = 1
  /-- At most `n` columns. -/
  hJn : pc.J_rect ≤ E.x.n

/-- Receiver cells of the merged child have at most one key (root `E` cells are singletons). -/
lemma L_card_le_one (r' : Fin pc.R_rect) (i' : Fin pc.I_slab) : (pc.child.L r' i').card ≤ 1 := by
  rw [pc.hL]
  simp only [rootInstOfListInst, SrListInst.ofRoot]
  split_ifs <;> simp

end Sr2HubPiece2

/-! ## 2. The layout -/

/-- What the planner materializes (merged pieces). -/
structure Sr2HubLayout2 (E : Sr2PlanEnv) (nPools : ℕ) (p : ℕ → Fin nPools) where
  sp : Sr2HubSub E nPools
  nBin : ℕ
  nPieces : ℕ
  bins : Fin nBin → Sr2HubBin E nPools sp
  pieces : Fin nPieces → Sr2HubPiece2 E nPools p
  POOL_IN : ℕ
  AUX_END : ℕ
  img : ℕ → ℤ
  fgn : Multiset (Fin (E.R * nPools) × ℕ)

namespace Sr2HubLayout2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (L : Sr2HubLayout2 E nPools p)

/-- The bin part: the same layout with no pieces (an old-format layout; `BinGeom`, `BinsSem`,
`BinScale` read only this). -/
def binPart : Sr2HubLayout E nPools p where
  sp := L.sp
  nBin := L.nBin
  nPieces := 0
  bins := L.bins
  pieces := Fin.elim0
  POOL_IN := L.POOL_IN
  AUX_END := L.AUX_END
  img := L.img
  fgn := L.fgn

@[simp] lemma binPart_sp : L.binPart.sp = L.sp := rfl
@[simp] lemma binPart_nBin : L.binPart.nBin = L.nBin := rfl
@[simp] lemma binPart_bins : L.binPart.bins = L.bins := rfl
@[simp] lemma binPart_POOL_IN : L.binPart.POOL_IN = L.POOL_IN := rfl
@[simp] lemma binPart_AUX_END : L.binPart.AUX_END = L.AUX_END := rfl
@[simp] lemma binPart_img : L.binPart.img = L.img := rfl
@[simp] lemma binPart_fgn : L.binPart.fgn = L.fgn := rfl

/-- Memory/layout facts the planner establishes (`Sr2HubLayout.Placed` with merged pieces). -/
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
  totWord : ∀ q, (sr2hbRawVal E nPools p (sr2hbOwn E) q + sr2hbSlotVal E nPools L.fgn q).1 ≤
      E.lim.word ∧
    (sr2hbRawVal E nPools p (sr2hbOwn E) q + sr2hbSlotVal E nPools L.fgn q).2 ≤ E.lim.word
  debWord : ∀ q, (sr2hbDebVal E nPools L.fgn q).2 ≤ E.lim.word

/-- **Bin geometry** (unchanged text, on the bin part). -/
def BinGeom : Prop := L.binPart.BinGeom


/-- **Bin scale** (unchanged text, on the bin part). -/
def BinScale (M k : ℕ) : Prop := L.binPart.BinScale M k

/-- **R4 semantics** (foreign partition): the merged pieces' debits are exactly the foreign
incidences, with multiplicity. -/
def PiecesSem : Prop :=
  ∑ pc, (L.pieces pc).deb = L.fgn

end Sr2HubLayout2

/-! ## 3. Cost certificate -/

/-- The merged hub's own slack `δ₂ = 1.200001·10⁻⁹²` (`bill + δ₂ < srCeilExp2Q = bill + 2.52·10⁻⁹²`,
`srCeil_gt_bill_add`; only the debits rate uses it, the bins rate has its own exponent). -/
def sr2hb2Delta : ℚ := 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Child cost proxy of a merged piece (same text as `sr2hbPieceProxy`). -/
noncomputable def sr2hbPieceProxy2 {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}
    (pc : Sr2HubPiece2 E nPools p) : ℝ :=
  let x := srExchRate pc.N pc.e
  (1 + (pc.IwM : ℝ) / (pc.N : ℝ) ^ (((srH2 - x - srFamOrder2 pc.f x : ℚ) : ℝ))) *
    (pc.N : ℝ) ^ (((srH2 - x - srFamSaving2 pc.f x : ℚ) : ℝ))

namespace Sr2HubLayout2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (L : Sr2HubLayout2 E nPools p)

/-- **Debit certificate** (same text as `Sr2HubLayout.DebCert`, over merged pieces). -/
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
          sr2hbPieceProxy2 (L.pieces pc)) ≤
        ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k *
          ∑ f : Fin 6,
            ((E.x.n : ℝ) ^ (((3 - ug.2 - srC2 * (srFamSaving2 f (srFamChargedL2 f) -
                ug.1 * srFamChargedL2 f) + sr2hb2Delta : ℚ) : ℝ)) +
              (E.x.n : ℝ) ^ (((3 - ug.2 - srC2 * (srFamSaving2 f (srFamStop2 f) -
                ug.1 * srFamStop2 f) + sr2hb2Delta : ℚ) : ℝ)))) ∧
    ((L.nPieces : ℝ) + ∑ pc, ((L.pieces pc).locSteps : ℝ) +
        ∑ pc ∈ Finset.univ.filter (fun pc => (L.pieces pc).tail = true),
          (1000 * ((L.pieces pc).R_rect + 1) * (E.x.n + E.x.q + 1) : ℝ)) ≤
      ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k * (E.x.n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)

end Sr2HubLayout2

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
# Hub redesign: the plan with merged pieces (`ModSr2Hub2PlanDef`)

**Merged piece geometry `Sr2hp2PcG`.** A piece has an outer bin, **rows** = receiving blocks `v`,
each with its list of **layers** = frame pairs `(R, D)` (receiver point `R`, `R.1 = v`, donor
point `D`), **columns** = names `j`, a slab of `i`s and the child call data. Cell `(r', j')`
holds the layers `x` of row `r'` with `sub j = x.2.2` (`pcAct`): donor `(x.2.1, j)`, key shift
`ξ R − ξ D` (the bin's `pointPhase`), receiving pool `orig R.2`.

* merged child `pcChild`: `E r' j' = ⋃_{x ∈ pcAct r' j'} (L (x.2.1, j) + shift x)`,
  `L r' i' = root.E (v, i)`, `T j' i' = root.T (i, j)`, caps = the largest row masses;
* pool preimages `pcPre r' j' d`: over the layers `x ∈ pcAct r' j'` (a list, with
  multiplicity) and the donor keys `l` with `l + shift x = d`, the pool `orig x.1.2`;
  `pcPre_iff` is the record's `hpre`.

**Geometry `Sr2hp2Geo`** = an old geometry `base` (sub-pools, outer bins with product data, the
transporter frame; its own `pieces` are ignored) plus the merged pieces. **Addresses**
`Sr2hp2Addr` = old addresses of `base` plus the merged piece tables. `sr2hp2Layout p G Ad`
assembles the `Sr2HubLayout2`; `fgn := Σ_pc deb`, so `PiecesSem` holds by `rfl`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Geometry -/

/-- One merged debit piece (math only). -/
structure Sr2hp2PcG (E : Sr2PlanEnv) (nSub nOuter : ℕ) where
  bin : Fin nOuter
  /-- Rows: receiving block and its layers `(R, D)`. -/
  rows : List (Fin E.x.n × List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)))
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

/-- The merged plan's geometry: an old geometry for the bins and the frame, and merged pieces. -/
structure Sr2hp2Geo (E : Sr2PlanEnv) (nPools : ℕ) where
  base : Sr2hpGeo E nPools
  nPc : ℕ
  pcs : Fin nPc → Sr2hp2PcG E base.nSub base.nOuter

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools)

/-- A layer: a frame pair `(receiver point, donor point)`. -/
abbrev Lay := (Fin E.x.n × Fin G.base.nSub) × (Fin E.x.n × Fin G.base.nSub)

section Pc

variable (pc : Fin G.nPc)

/-- Receiving block of row `r'`. -/
def pcV (r' : Fin (G.pcs pc).rows.length) : Fin E.x.n := ((G.pcs pc).rows.get r').1

/-- Layers of row `r'`. -/
def pcLay (r' : Fin (G.pcs pc).rows.length) : List G.Lay := ((G.pcs pc).rows.get r').2

/-- Column names. -/
def pcJ (j' : Fin (G.pcs pc).cols.length) : Fin E.x.n := (G.pcs pc).cols.get j'

/-- Slab `i`s. -/
def pcI (i' : Fin (G.pcs pc).slab.length) : Fin E.x.n := (G.pcs pc).slab.get i'

lemma pcI_inj : Function.Injective (G.pcI pc) :=
  List.nodup_iff_injective_get.1 (G.pcs pc).hslab

/-- Key shift of a layer: `ξ R − ξ D` (the piece bin's phases). -/
def pcSh (x : G.Lay) : ZMod (2 ^ E.w) :=
  (G.base.bins (G.pcs pc).bin).pointPhase x.1 - (G.base.bins (G.pcs pc).bin).pointPhase x.2

/-- Active layers of cell `(r', j')`: the donor's sub-pool is the name's. -/
def pcAct (r' : Fin (G.pcs pc).rows.length) (j' : Fin (G.pcs pc).cols.length) : List G.Lay :=
  (G.pcLay pc r').filter fun x => decide (G.base.sub (G.pcJ pc j') = x.2.2)

/-- Merged donor cell. -/
def pcE (r' : Fin (G.pcs pc).rows.length) (j' : Fin (G.pcs pc).cols.length) :
    Finset (ZMod (2 ^ E.w)) :=
  (G.pcAct pc r' j').toFinset.biUnion fun x =>
    ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).image (· + G.pcSh pc x)

/-- Receiving pools of the donor records of key `d` in cell `(r', j')`. -/
def pcPre (r' : Fin (G.pcs pc).rows.length) (j' : Fin (G.pcs pc).cols.length)
    (d : ZMod (2 ^ E.w)) : Multiset (Fin nPools) :=
  ((G.pcAct pc r' j' : List G.Lay) : Multiset G.Lay).bind fun x =>
    (((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).filter
      fun l => l + G.pcSh pc x = d).val.map fun _ => G.base.orig x.1.2

lemma pcPre_iff (r' : Fin (G.pcs pc).rows.length) (j' : Fin (G.pcs pc).cols.length)
    (d : ZMod (2 ^ E.w)) : d ∈ G.pcE pc r' j' ↔ G.pcPre pc r' j' d ≠ 0 := by
  classical
  simp only [pcE, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, l, hl, rfl⟩ h
    have hm : G.base.orig x.1.2 ∈ G.pcPre pc r' j' (l + G.pcSh pc x) :=
      Multiset.mem_bind.2 ⟨x, Multiset.mem_coe.2 hx,
        Multiset.mem_map.2 ⟨l, Finset.mem_filter.2 ⟨hl, rfl⟩, rfl⟩⟩
    rw [h] at hm; exact Multiset.notMem_zero _ hm
  · intro hne
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨x, hx, ha'⟩ := Multiset.mem_bind.1 ha
    obtain ⟨l, hl, -⟩ := Multiset.mem_map.1 ha'
    rw [Finset.mem_val, Finset.mem_filter] at hl
    exact ⟨x, Multiset.mem_coe.1 hx, l, hl.1, hl.2⟩

/-- Merged mass of child row `r'`. -/
def pcRowMass (r' : Fin (G.pcs pc).rows.length) : ℕ :=
  ∑ j' : Fin (G.pcs pc).cols.length, (G.pcE pc r' j').card

/-- Receiver `E` count of child row `r'` over the slab. -/
def pcRowE (r' : Fin (G.pcs pc).rows.length) : ℕ :=
  ∑ i' : Fin (G.pcs pc).slab.length,
    ((rootInstOfListInst E.x E.w).E (G.pcV pc r') (G.pcI pc i')).card

/-- The merged transposed child (caps: the largest row masses). -/
def pcChild : SrListInst (G.pcs pc).rows.length (G.pcs pc).cols.length (G.pcs pc).slab.length
    E.w where
  T := fun j' i' => (rootInstOfListInst E.x E.w).T (G.pcI pc i') (G.pcJ pc j')
  E := G.pcE pc
  L := fun r' i' => (rootInstOfListInst E.x E.w).E (G.pcV pc r') (G.pcI pc i')
  capA := Finset.univ.sup (G.pcRowMass pc)
  capB := Finset.univ.sup (G.pcRowE pc)
  hcapA := fun r' => Finset.le_sup (f := G.pcRowMass pc) (Finset.mem_univ r')
  hcapB := fun r' => Finset.le_sup (f := G.pcRowE pc) (Finset.mem_univ r')

/-- Inverse slab map. -/
def pcIInv (i : Fin E.x.n) : Option (Fin (G.pcs pc).slab.length) :=
  if h : i ∈ (G.pcs pc).slab then some ⟨(G.pcs pc).slab.idxOf i, List.idxOf_lt_length_of_mem h⟩
  else none

/-- Child `E` total (merged). -/
def pcEOut : ℕ := ∑ r' : Fin (G.pcs pc).rows.length, G.pcRowMass pc r'

/-- Receiver `E` cells of the slab (child `L` total). -/
def pcLOut : ℕ :=
  ∑ r' : Fin (G.pcs pc).rows.length, ∑ i' : Fin (G.pcs pc).slab.length,
    if ((rootInstOfListInst E.x E.w).E (G.pcV pc r') (G.pcI pc i')).Nonempty then 1 else 0

/-- Installed donor records (`PRE` length). -/
def pcNPre : ℕ :=
  ∑ r' : Fin (G.pcs pc).rows.length, ∑ j' : Fin (G.pcs pc).cols.length,
    ((G.pcAct pc r' j').map fun x =>
      ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).card).sum

end Pc

end Sr2hp2Geo

/-! ## 2. Addresses -/

/-- Table addresses and scratch base of one merged piece. -/
structure Sr2hp2PcAddr where
  T_TAB : ℕ
  E_OFF : ℕ
  E_COFF : ℕ
  E_I : ℕ
  E_D : ℕ
  L_OFF : ℕ
  L_VAL : ℕ
  PRE_OFF : ℕ
  PRE : ℕ
  I_MAP : ℕ
  I_INV : ℕ
  J_MAP : ℕ
  VR_MAP : ℕ
  MASK_C : ℕ
  MOD_TAB : ℕ
  SCR : ℕ

/-- Addresses of a merged plan: the old addresses of the base geometry and the piece tables. -/
structure Sr2hp2Addr (E : Sr2PlanEnv) {nPools : ℕ} (G : Sr2hp2Geo E nPools) where
  base : Sr2hpAddr E G.base
  pc : Fin G.nPc → Sr2hp2PcAddr

/-! ## 3. The layout -/

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools)

/-- The merged piece record of piece `pc`. -/
def pcRec (p : ℕ → Fin nPools) (Ad : Sr2hp2Addr E G) (pc : Fin G.nPc) :
    Sr2HubPiece2 E nPools p where
  tail := (G.pcs pc).tail
  R_rect := (G.pcs pc).rows.length
  I_slab := (G.pcs pc).slab.length
  J_rect := (G.pcs pc).cols.length
  vRMap := G.pcV pc
  iMap := G.pcI pc
  hiMap := G.pcI_inj pc
  iInv := G.pcIInv pc
  jMap := G.pcJ pc
  child := G.pcChild pc
  hT := fun _ _ => rfl
  hL := fun _ _ => rfl
  pre := G.pcPre pc
  hpre := G.pcPre_iff pc
  childMask := fun j' i' => srRootEyMask E.x (G.pcI pc i') (G.pcJ pc j')
  N := (G.pcs pc).N
  f := (G.pcs pc).f
  e := (G.pcs pc).e
  wRed := (G.pcs pc).wRed
  s := (G.pcs pc).s
  hwRed := (G.pcs pc).hwRed
  eOut := G.pcEOut pc
  lOut := G.pcLOut pc
  nPre := G.pcNPre pc
  T_TAB := (Ad.pc pc).T_TAB
  E_OFF := (Ad.pc pc).E_OFF
  E_COFF := (Ad.pc pc).E_COFF
  E_I := (Ad.pc pc).E_I
  E_D := (Ad.pc pc).E_D
  L_OFF := (Ad.pc pc).L_OFF
  L_VAL := (Ad.pc pc).L_VAL
  PRE_OFF := (Ad.pc pc).PRE_OFF
  PRE := (Ad.pc pc).PRE
  I_MAP := (Ad.pc pc).I_MAP
  I_INV := (Ad.pc pc).I_INV
  J_MAP := (Ad.pc pc).J_MAP
  VR_MAP := (Ad.pc pc).VR_MAP
  MASK_C := (Ad.pc pc).MASK_C
  MOD_TAB := (Ad.pc pc).MOD_TAB
  SCR := (Ad.pc pc).SCR

end Sr2hp2Geo

/-- **The merged plan** with geometry `G` and addresses `Ad`. -/
def sr2hp2Layout {E : Sr2PlanEnv} {nPools : ℕ} (p : ℕ → Fin nPools) (G : Sr2hp2Geo E nPools)
    (Ad : Sr2hp2Addr E G) : Sr2HubLayout2 E nPools p where
  sp := G.base.subOf Ad.base.ORIG_POOL
  nBin := G.base.nOuter
  nPieces := G.nPc
  bins := G.base.binRec Ad.base
  pieces := G.pcRec p Ad
  POOL_IN := Ad.base.POOL_IN
  AUX_END := Ad.base.AUX_END
  img := Ad.base.img
  fgn := ∑ pc, (G.pcRec p Ad pc).deb

/-- `PiecesSem` holds by definition. -/
theorem sr2hp2Layout_piecesSem {E : Sr2PlanEnv} {nPools : ℕ} (p : ℕ → Fin nPools)
    (G : Sr2hp2Geo E nPools) (Ad : Sr2hp2Addr E G) : (sr2hp2Layout p G Ad).PiecesSem := rfl

/-! ## 4. Geometry hypotheses -/

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools)

/-- A merged piece cell: piece, row, column. -/
abbrev PcCell := Σ pc : Fin G.nPc, Fin (G.pcs pc).rows.length × Fin (G.pcs pc).cols.length

/-- **Geometry hypotheses** of the merged plan (the old `Sr2hpGeo.Ok`, rows replaced by layers):
`hsub`, `hframe` as before; `hlayV`: a layer's receiver block is its row's; `hlayD`: both points
of a layer lie in one bin (**the layer's bin** `outerOf x.1`; a piece may span bins, its `bin`
field is only a tag for `pcSh`); `hlayAcc`: some tuple of that bin accepts it; `hphase`: phases
are bin-independent; `hlayNodup`; `hcovEx`: every accepted foreign cell `(R, D, j, i)` of a bin
is a (layer, column, slab) cell of some piece; `hcovInj`: two active cells sharing a layer and the
name, whose slabs share a read `i`, are equal. -/
structure Ok (p : ℕ → Fin nPools) : Prop where
  hsub : ∀ j : Fin E.x.n, p j.val = G.base.orig (G.base.sub j)
  hframe : ∀ b, G.base.FrameOK b
  hlayV : ∀ pc r', ∀ x ∈ G.pcLay pc r', x.1.1 = G.pcV pc r'
  hlayD : ∀ pc r', ∀ x ∈ G.pcLay pc r', G.base.outerOf x.2 = G.base.outerOf x.1
  hlayAcc : ∀ pc r', ∀ x ∈ G.pcLay pc r', ∃ τ : TransporterTuple G.base.Lbl G.base.X G.base.K,
    accepts (G.base.A (G.base.outerOf x.1)) τ (G.base.toPhys (G.base.outerOf x.1) x.2)
      (G.base.toPhys (G.base.outerOf x.1) x.1)
  /-- Phases do not depend on the bin (`rfl` for `sr2hpxGeo`), so `pcSh` at the piece's tag bin is
  the layer's own phase difference. -/
  hphase : ∀ (b b' : Fin G.base.nOuter) (P : Fin E.x.n × Fin G.base.nSub),
    (G.base.bins b).pointPhase P = (G.base.bins b').pointPhase P
  hlayNodup : ∀ pc r', (G.pcLay pc r').Nodup
  hcovEx : ∀ (b : Fin G.base.nOuter) (R D : Fin E.x.n × Fin G.base.nSub) (j i : Fin E.x.n)
    (r : Fin E.R),
    G.base.outerOf R = b → G.base.outerOf D = b → G.base.sub j = D.2 →
    (∃ τ : TransporterTuple G.base.Lbl G.base.X G.base.K,
      accepts (G.base.A b) τ (G.base.toPhys b D) (G.base.toPhys b R)) →
    ((rootInstOfListInst E.x E.w).L D.1 j).Nonempty → srRootEyMask E.x i j = true →
    E.readBlk r = R.1 → E.readI r = i →
    ∃ (pc : Fin G.nPc) (r' : Fin (G.pcs pc).rows.length)
      (j' : Fin (G.pcs pc).cols.length) (i' : Fin (G.pcs pc).slab.length),
      (R, D) ∈ G.pcLay pc r' ∧ G.pcJ pc j' = j ∧ G.pcI pc i' = i
  hcovInj : ∀ (c₁ c₂ : G.PcCell) (x : G.Lay) (i₁ : Fin (G.pcs c₁.1).slab.length)
    (i₂ : Fin (G.pcs c₂.1).slab.length) (r : Fin E.R),
    x ∈ G.pcAct c₁.1 c₁.2.1 c₁.2.2 → x ∈ G.pcAct c₂.1 c₂.2.1 c₂.2.2 →
    G.pcJ c₁.1 c₁.2.2 = G.pcJ c₂.1 c₂.2.2 →
    E.readBlk r = x.1.1 → G.pcI c₁.1 i₁ = E.readI r → G.pcI c₂.1 i₂ = E.readI r →
    srRootEyMask E.x (E.readI r) (G.pcJ c₁.1 c₁.2.2) = true →
    ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ c₁.1 c₁.2.2)).Nonempty →
    c₁ = c₂

end Sr2hp2Geo

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2hp2c` (canonical) and `sr2hrb2` (bridge statements). Staging (imports
`ModSr2HubRootBridge`, the Sel4 chain).

**Canonical merged pieces of a selection `S`** (fix A of `ModSr2HubRootMom`: pieces span outer
bins, each layer lives in its own bin; the paper's packing). For tuple `τ` and column chunk `c`
(size `bC`, `sr2hp2cColCh`), the layers of receiving block `v` **active on `c`**
(`sr2hp2cLays τ c v`: `R.1 = v`, donor sub-pool among the chunk's names') are cut into **mass
chunks** of cap `N^{1−ν}` (`sr2hp2cCap`; layer mass `sr2hp2cMass` = `Σ_{j ∈ c, sub j = D.2}
|L(D.1, j)| ≤ |c|`; chunk = `⌊prefix mass / cap⌋`, `sr2hp2cLayCh`), giving `sr2hp2cNRP τ c v`
(`= ⌊mass(v,c)/cap⌋ + 1`, or `0` if none active) **packed rows** `(v, chunk)`
(`sr2hp2cRowPcs τ c`, a block may occupy several rows). A key `(τ, b, cr, cc)` is column chunk
`cc / 2`, slab half `cc % 2`, and chunk `cr` (size `bR = N^{1−x}`) of the packed rows; `b` is a
tag bin (first layer's bin), used only for `pcSh` (phases are bin-independent, `Ok.hphase`).
Per-row mass `< 2·cap`; pieces of `τ` `≤ 2·NCh(cols)·(1 + |blocks τ|/bR) + 2·lMass(τ)/(cap·bR)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Canon

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- Installed-mass cap per row of a piece: `N^{1−ν}`. -/
def sr2hp2cCap (P : Sr2hpyPar E) : ℕ := srExpSizeExact P.N (1 - srNu2)

/-- Tag every element of a list with its **mass chunk** index `⌊(mass before it) / cap⌋`. -/
def sr2hp2cTagM {α : Type*} (m : α → ℕ) (cap : ℕ) : List α → ℕ → List (α × ℕ)
  | [], _ => []
  | x :: t, acc => (x, acc / cap) :: sr2hp2cTagM m cap t (acc + m x)

/-- Mass chunk `cl` of a list: the elements whose prefix mass lies in `[cl·cap, (cl+1)·cap)`. -/
def sr2hp2cMCh {α : Type*} (m : α → ℕ) (cap : ℕ) (l : List α) (cl : ℕ) : List α :=
  ((sr2hp2cTagM m cap l 0).filter fun y => decide (y.2 = cl)).map Prod.fst

/-- Receiving blocks of tuple `τ` (all outer bins: a piece spans bins, `Sr2hp2Geo.Ok.hlayD`). -/
def sr2hp2cBlocks (τ : ℕ) : List (Fin E.x.n) :=
  ((sr2hpcRows E sub Fr lab τ).map fun x => x.1.1).dedup

/-- Column chunk `c` of tuple `τ`. -/
def sr2hp2cColCh (τ c : ℕ) : List (Fin E.x.n) :=
  sr2hpcCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ)) c

/-- Layers of block `v` of tuple `τ` **active on column chunk `c`** (donor sub-pool among the
chunk's names' sub-pools). -/
def sr2hp2cLays (τ c : ℕ) (v : Fin E.x.n) :
    List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :=
  (sr2hpcRows E sub Fr lab τ).filter fun x =>
    decide (x.1.1 = v) && (sr2hp2cColCh E sub Fr lab τ c).any fun j => sr2hpcEn E sub x.2 j

/-- Installed mass of layer `x = (R, D)` on column chunk `c`:
`Σ_{j ∈ c, sub j = D.2} |L(D.1, j)|`. -/
noncomputable def sr2hp2cMass (τ c : ℕ) (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) : ℕ :=
  ((sr2hp2cColCh E sub Fr lab τ c).filter fun j => decide (sub j = x.2.2)).map
    (fun j => ((rootInstOfListInst E.x E.w).L x.2.1 j).card) |>.sum

/-- Installed mass of block `v` of `τ` on column chunk `c`. -/
noncomputable def sr2hp2cMassV (τ c : ℕ) (v : Fin E.x.n) : ℕ :=
  ((sr2hp2cLays E sub Fr lab τ c v).map (sr2hp2cMass E sub Fr lab τ c)).sum

/-- Layer chunk `cl` of block `v` on column chunk `c` (**mass chunks** of cap `N^{1−ν}`: a
chunk's mass is `< cap + max mass ≤ cap + bC`). -/
noncomputable def sr2hp2cLayCh (τ c : ℕ) (v : Fin E.x.n) (cl : ℕ) :
    List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :=
  sr2hp2cMCh (sr2hp2cMass E sub Fr lab τ c) (sr2hp2cCap E (sr2hpcParT E lab τ))
    (sr2hp2cLays E sub Fr lab τ c v) cl

/-- Number of mass chunks of block `v` on column chunk `c` (`0` if no layer is active). -/
noncomputable def sr2hp2cNRP (τ c : ℕ) (v : Fin E.x.n) : ℕ :=
  if sr2hp2cLays E sub Fr lab τ c v = [] then 0
  else sr2hp2cMassV E sub Fr lab τ c v / sr2hp2cCap E (sr2hpcParT E lab τ) + 1

/-- **Packed rows** of tuple `τ` on column chunk `c`: every (block `v`, mass chunk `cl`) is a
row; a block may occupy several rows (`vRMap` non-injective). -/
noncomputable def sr2hp2cRowPcs (τ c : ℕ) :
    List (Fin E.x.n × List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub))) :=
  (sr2hp2cBlocks E sub Fr lab τ).flatMap fun v =>
    (List.range (sr2hp2cNRP E sub Fr lab τ c v)).map fun cl =>
      (v, sr2hp2cLayCh E sub Fr lab τ c v cl)

/-- Rows of key `(τ, cr, cc)`: chunk `cr` (size `bR = N^{1−x}`) of the packed rows on column
chunk `cc / 2`. -/
noncomputable def sr2hp2cRowsK (τ cr cc : ℕ) :
    List (Fin E.x.n × List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub))) :=
  sr2hpcCh (sr2hp2cRowPcs E sub Fr lab τ (cc / 2)) (sr2hpcBR (sr2hpcParT E lab τ)) cr

/-- Tag bin of a key: the outer bin of its first layer (only used for `pcSh`; phases are
bin-independent). -/
noncomputable def sr2hp2cTag (τ cr cc : ℕ) : Option (Fin Fr.F.nOut) :=
  ((sr2hp2cRowsK E sub Fr lab τ cr cc).flatMap fun r => r.2).head?.map fun x => Fr.outer x.1

/-- **Merged piece keys** `(τ, b, cr, cc)`: column chunk `cc / 2`, slab half `cc % 2`, packed-row
chunk `cr`; `b` is the tag bin (keys without layers are dropped). -/
noncomputable def sr2hp2cKeys : List (Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :=
  (List.finRange lab.nT).flatMap fun τ : Fin lab.nT =>
    (List.range (2 * sr2hpcNCh (sr2hpcCols E sub Fr lab τ.val)
        (sr2hpcBC (sr2hpcParT E lab τ.val)))).flatMap fun cc =>
      (List.range (sr2hpcNCh (sr2hp2cRowPcs E sub Fr lab τ.val (cc / 2))
          (sr2hpcBR (sr2hpcParT E lab τ.val)))).filterMap fun cr =>
        (sr2hp2cTag E sub Fr lab τ.val cr cc).map fun b => (τ, b, cr, cc)

/-- **The merged piece of a key.** -/
noncomputable def sr2hp2cPiece (k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ) :
    Sr2hp2PcG E nSub Fr.F.nOut where
  bin := k.2.1
  rows := sr2hp2cRowsK E sub Fr lab k.1 k.2.2.1 k.2.2.2
  cols := sr2hp2cColCh E sub Fr lab k.1 (k.2.2.2 / 2)
  slab := sr2hpcSlabH E sub Fr lab k.1 (k.2.2.2 % 2)
  hslab := sr2hpc_slabH_nodup E sub Fr lab k.1 (k.2.2.2 % 2)
  tail := (sr2hpcParT E lab k.1).tail
  N := (sr2hpcParT E lab k.1).N
  f := (sr2hpcParT E lab k.1).f
  e := (sr2hpcParT E lab k.1).e
  wRed := (sr2hpcParT E lab k.1).wRed
  s := (sr2hpcParT E lab k.1).s
  hwRed := (sr2hpc_par_W E _).1

end Canon

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- The merged piece keys of the selection. -/
noncomputable abbrev keys2 : List (Fin S.dat.lab.nT × Fin S.Fr.F.nOut × ℕ × ℕ) :=
  sr2hp2cKeys E S.sub S.Fr S.dat.lab

noncomputable abbrev nPc2 : ℕ := S.keys2.length

/-- Rectangle (tuple) of a merged piece. -/
noncomputable def rk2 (pc : Fin S.nPc2) : Fin S.nRect := (S.keys2.get pc).1

/-- The merged pieces. -/
noncomputable def pcs2 (pc : Fin S.nPc2) : Sr2hp2PcG E S.nSub S.Fr.F.nOut :=
  sr2hp2cPiece E S.sub S.Fr S.dat.lab (S.keys2.get pc)

/-- The merged geometry with phases `ξ` (base: the frame geometry with no old pieces). -/
noncomputable def geo2 {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w)) :
    Sr2hp2Geo E nPools where
  base := sr2hpxGeo { S.Fr with ξ := ξ } S.sub orig 0 Fin.elim0
  nPc := S.nPc2
  pcs := S.pcs2

theorem geo2_nPc {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w)) :
    (S.geo2 orig ξ).nPc = S.nPc2 := rfl

end Sr2hpySel

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
**Route for Mom (class m, u = ug.1)**, remaining steps:
1. Per piece: `proxy2 = N^{H−x−s} + wtR·IwM`, `wtR = N^{d−s} ≤ wt2`; so the IwM part of the class
   is `≤ test2 m ≤ 3·candTest2 m` (`Sr2h2sPhase`).
2. `pcCand2 ≤ |rows|·2cap·|slab|` (`|E(v,i)| ≤ 1`: `sr2pc_root_E_card`; row mass `< cap + bC ≤
   2cap` from the mass chunks `sr2hp2cMCh`); `2^{wRed} ≥ 4·N^{d}` (needs `E.w` large, from
   `Env.Ok.hwinLo`); with `|rows| ≤ bR = N^{1−x}`, `n ≤ 4^{1/c}·N^{1+J}`:
   `wt2·cand2/2^{wRed} ≤ C·N^{H−x−s}`. So the IwM part is `≤ C ×` the count part.
3. Count part: `sr2h2mn_keys_le` with `h τ = [class m, non-tail]·N^{H−x_τ−s(x_τ)}`, then
   `sr2h2mn_cnt_le`. Write `N^{H−x−s} = N^H·2^{−σ}·N^{−(s−ux)}·2^{−uσ}` (`N^x = 2^σ` exactly),
   `N^{−(s−ux)} ≤ 16Φ` (`sr2h2me_end`; Φ = Σ_f endpoints), `2^{−uσ} ≤ F(τb)`.
   `|blocks τ| ≤ cR τ`, `|cols τ| ≤ cJ τ` (Sr2lvtLabOK), with `cR·2^σ = CR0` (`sr2latu_cR_mul`) and
   `cJ·2^σ = CJ0` (still to prove: `|NcF|+|NcO| = FS+OS−σ`, i.e. `DCr` nodup).
   With `mass τ = sr2h2mhMass` (`sr2h2mn_mass_edges`), apply `sr2h2mh_link` with
   `A ≈ 2(2CJ0/N^{1−ν} + 1)(1 + CR0/N)·N^H·16Φ`, `B ≈ 32Φ·N^{H−1}/cap`.
4. `T_p ≤ 7·mean_p` (`sr2hrd_tb_cls`) `≤ 28·labS·labT·Bq_p` (`sr2late_cls_mean_le`,
   `sr2hrqb_secOK_main/pure`); the `B` term cancels `labS·labT`. `Bq` from `sr2hrqb_E_pow_le` and
   `K^{nB} ≤ 2^{log₂K·(log₂n + M)/M}`.
5. Root-layout numerics (to do): `labS·labT ≤ n^{t+y+o(1)}`, `CR0/N ≤ n^{1−c−t+o(1)}`,
   `CJ0/N^{1−ν} ≤ n^{1−c+cν−y+o(1)}`, `μ_tot ≤ n²`; exponent `3 − g − c(...)`, slack `δ2 = 10⁻⁸`.
**Loc**: per piece `locSteps`; `Iw + sols` from `test2 2 ≤ 3·candTest2 2` (Sr2h2sPhase), step 2; the sizes
`R·J + R·I + J·I + eOut + lOut + nPre + 2^{wRed+s}` from `|rows| ≤ bR`, `|cols| ≤ bC`, row mass
`< 2cap`, `|slab| ≤ n`; tail pieces through the class moments at `x ∈ (0.316, 1]`.

# Hub redesign, root moment: the merged phase tests (`ModSr2Hub2RootMomPh`)

Prefix `sr2h2mp`. Definitions only: the merged tests `test2` (`t < 2`: `Σ wt2·IwM` over the
non-tail merged pieces of moment class `t`; `t = 2`: `Σ (Iw + sols)`), their means `mean2`, and
the candidate bounds `candTest2`, with
`cand2 pc = Σ_{r', j', i' masked} (Σ_{x active at (r', j')} |L(x.D, j')|)·|E(v_{r'}, i')|`
(unmerged candidate occurrences) divided by `2^wRed`, with factor `2` for `t = 2`. The phase
clause `Sr2h2sPhase` (`test2 ≤ 3·candTest2`) is in ModSr2Hub2SelOK.

The geometry-level costs `pcIwM2/pcIw2/pcSol2` are the layout record's `IwM`/`Iw`/sols by `rfl`
(`sr2h2mp_IwM_eq`, `sr2h2mp_Iw_eq`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)

/-- Child mask of a merged piece. -/
def pcMask2 (j' : Fin (G.pcs pc).cols.length) (i' : Fin (G.pcs pc).slab.length) : Bool :=
  srRootEyMask E.x (G.pcI pc i') (G.pcJ pc j')

/-- `IwM` of a merged piece (masked solutions of the reduced merged child). -/
def pcIwM2 : ℕ :=
  (srListSolsMasked ((G.pcChild pc).reduce (G.pcs pc).hwRed) (G.pcMask2 pc)).card

/-- `Iw` of a merged piece (unmerged reduced occurrences, weighted by `|pre|`). -/
def pcIw2 : ℕ :=
  ∑ s ∈ (Finset.univ.filter fun s : SrSol (G.pcs pc).rows.length (G.pcs pc).cols.length
        (G.pcs pc).slab.length E.w =>
      G.pcMask2 pc s.i s.j = true ∧ s.d ∈ (G.pcChild pc).E s.v s.i ∧
        s.l ∈ (G.pcChild pc).L s.v s.j ∧
        reduceMod (G.pcs pc).hwRed s.d + reduceMod (G.pcs pc).hwRed s.l =
          reduceMod (G.pcs pc).hwRed ((G.pcChild pc).T s.i s.j)),
    Multiset.card (G.pcPre pc s.v s.i s.d)

/-- Full-order masked solutions of the merged child. -/
def pcSol2 : ℕ := (srListSolsMasked (G.pcChild pc) (G.pcMask2 pc)).card


/-- **Candidate occurrences** of a merged piece (phase-independent), over **all** masked reads
`i` (not only the slab): the RAM's estimator counts them from the full masked histogram. -/
def pcCand2 : ℕ :=
  ∑ r' : Fin (G.pcs pc).rows.length, ∑ j' : Fin (G.pcs pc).cols.length,
    ∑ i : Fin E.x.n,
      if srRootEyMask E.x i (G.pcJ pc j') = true then
        ((G.pcAct pc r' j').map fun x =>
            ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).card).sum *
          ((rootInstOfListInst E.x E.w).E (G.pcV pc r') i).card
      else 0





end Sr2hp2Geo

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- Dyadic phase weight of a merged piece: `2^{⌈L·(d_f(x) − s_f(x))⌉}`, `L = log₂ N` (as `wt`). -/
noncomputable def wt2 (pc : Fin S.nPc2) : ℝ :=
  let x := srExchRate (S.pcs2 pc).N (S.pcs2 pc).e
  (2 : ℝ) ^ (⌈(Nat.log2 (S.pcs2 pc).N : ℚ) *
    (srFamOrder2 (S.pcs2 pc).f x - srFamSaving2 (S.pcs2 pc).f x)⌉)

/-- **Merged phase tests** at phases `ξ`: `t < 2`: the weighted `IwM` of the non-tail merged
pieces of moment class `t`; `t = 2`: `Σ (Iw + sols)` over all merged pieces. -/
noncomputable def test2 {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))
    (t : Fin 3) : ℝ :=
  if t.val < 2 then
    ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
        (S.rc (S.rk2 pc)).val = t.val ∧ (S.pcs2 pc).tail = false),
      S.wt2 pc * ((S.geo2 orig ξ).pcIwM2 pc : ℝ)
  else ∑ pc : Fin S.nPc2, (((S.geo2 orig ξ).pcIw2 pc + (S.geo2 orig ξ).pcSol2 pc : ℕ) : ℝ)


/-- Candidate bound of a merged test (at the selection's own geometry; `pcCand2` does not
depend on the phases). -/
noncomputable def candTest2 {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (t : Fin 3) : ℝ :=
  if t.val < 2 then
    ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
        (S.rc (S.rk2 pc)).val = t.val ∧ (S.pcs2 pc).tail = false),
      S.wt2 pc * (((S.geo2 orig S.Fr.ξ).pcCand2 pc : ℝ) / 2 ^ (S.pcs2 pc).wRed)
  else ∑ pc : Fin S.nPc2, 2 * (((S.geo2 orig S.Fr.ξ).pcCand2 pc : ℝ) / 2 ^ (S.pcs2 pc).wRed)

end Sr2hpySel

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2h2s`. Staging (Sel4 chain). Interface owner's file.

  The RAM meets it by a pessimistic estimator on the unmerged
  `Iw` (`IwM ≤ Iw`, `sols ≤ Iw`; its conditional means are per-layer, `sr2hm2_Iw_layers`); the
  existence argument is the mean bound of `ModSr2Hub2SelMean`.
* **Merged selection rule** `S.OK2 orig := S.OK orig ∧ Sr2h2sPhase S orig` (`S.OK` of Sel4 is
  frame-only: it has no phase field).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The merged phase clause**: every merged phase test at the selection's phases is at most
`3×` its candidate bound. -/
def Sr2h2sPhase {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M nPools : ℕ} (S : Sr2hpySel E rg M)
    (orig : Fin S.nSub → Fin nPools) : Prop :=
  ∀ t : Fin 3, S.test2 orig S.Fr.ξ t ≤ 3 * S.candTest2 orig t

/-- **The merged selection rule**: the frame-only Sel4 rule and the merged phase clause. -/
def Sr2hpySel.OK2 {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M nPools : ℕ} (S : Sr2hpySel E rg M)
    (orig : Fin S.nSub → Fin nPools) : Prop :=
  S.OK orig ∧ Sr2h2sPhase S orig

def Sr2hrb2Ctx (M : ℕ) (E : Sr2PlanEnv) {nPools : ℕ} (p : ℕ → Fin nPools)
    (S : Sr2hpySel E sr2hrdD.rg M) (orig : Fin S.nSub → Fin nPools) : Prop :=
  S.OK orig ∧ Sr2h2sPhase S orig ∧ (S.geo2 orig S.Fr.ξ).Ok p ∧ Sr2hrdTB M E S.sub S.srk S.φ

/-- A merged plan piece as a selection piece. -/
noncomputable def sr2hrb2Pc {M : ℕ} {E : Sr2PlanEnv} (S : Sr2hpySel E sr2hrdD.rg M) {nPools : ℕ}
    (orig : Fin S.nSub → Fin nPools) (p : ℕ → Fin nPools) (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ))
    (pc : Fin (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).nPieces) : Fin S.nPc2 :=
  Fin.cast (S.geo2_nPc orig S.Fr.ξ) pc

def Sr2hrb2Mom : Prop :=
  ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ k₀ N1 : ℕ, ∀ k, k₀ ≤ k → ∀ (N0 kThreshNum : ℕ)
    (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 →
    Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
      (orig : Fin S.nSub → Fin nPools) (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ)),
      Sr2hrb2Ctx M E p S orig →
      ∀ m : Fin 2, ∀ ug ∈ sr2plMoments, ug = sr2plMoments.getD m.val (0, 0) →
        (∑ pc ∈ Finset.univ.filter (fun pc => S.rc (S.rk2 (sr2hrb2Pc S orig p Ad pc)) = m ∧
            ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).tail = false),
          sr2hbPieceProxy2 ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc)) ≤
        ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k *
          ∑ f : Fin 6,
            ((E.x.n : ℝ) ^ (((3 - ug.2 - srC2 * (srFamSaving2 f (srFamChargedL2 f) -
                ug.1 * srFamChargedL2 f) + sr2hb2Delta : ℚ) : ℝ)) +
              (E.x.n : ℝ) ^ (((3 - ug.2 - srC2 * (srFamSaving2 f (srFamStop2 f) -
                ug.1 * srFamStop2 f) + sr2hb2Delta : ℚ) : ℝ)))

def Sr2hrb2Loc : Prop :=
  ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ k₀ N1 : ℕ, ∀ k, k₀ ≤ k → ∀ (N0 kThreshNum : ℕ)
    (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 →
    Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
      (orig : Fin S.nSub → Fin nPools) (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ)),
      Sr2hrb2Ctx M E p S orig →
      (((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).nPieces : ℝ) +
          ∑ pc, (((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).locSteps : ℝ) +
          ∑ pc ∈ Finset.univ.filter
              (fun pc => ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).tail = true),
            (1000 * (((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).R_rect + 1) *
              (E.x.n + E.x.q + 1) : ℝ)) ≤
        ((Nat.log2 E.x.n + 1 : ℕ) : ℝ) ^ k *
          (E.x.n : ℝ) ^ ((srPrimaryBill2 + sr2hb2Delta : ℚ) : ℝ)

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
# Hub redesign: phase means of the merged pieces (`ModSr2Hub2SelMean`)

Prefix `sr2h2s`. Staging. The existence half of the merged phase clause `Sr2h2sPhase`
(ModSr2Hub2SelOK): the RAM derandomizes a pessimistic estimator on the **unmerged** count `Iw`;
this file gives its two facts.

* `sr2h2s_iw2_eq`: `Iw` of a merged piece as a candidate sum over (row, column, slab, active layer,
  donor key, receiver key) of the reduced congruence with the layer's shift (the per-layer form,
  cf. `sr2hm2_Iw_layers`);
* `sr2h2s_iwM_le`, `sr2h2s_sol_le`: `IwM ≤ Iw`, `sols ≤ Iw`;
* `Sr2hpySel.testW` (`t < 2`: `Σ wt2·Iw`, `t = 2`: `Σ 2·Iw`), `meanW`;
  `sr2h2s_test2_le_W`: `test2 ξ t ≤ testW ξ t` for every `ξ`;
* `sr2h2s_meanW_eq`: `meanW t ≤ candTest2 t` (`S.OK` gives distinct phase classes on every layer;
  the mean is exactly the slab candidate `pcCandS`, at most `pcCand2`, which counts all masked reads).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. `Iw` as a candidate sum -/

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)

/-- A list sum commutes with a finite sum (helper). -/
theorem sr2h2s_list_sum_comm {α ι R : Type*} [AddCommMonoid R] (s : Finset ι) (l : List α)
    (f : α → ι → R) :
    ∑ i ∈ s, (l.map fun x => f x i).sum = (l.map fun x => ∑ i ∈ s, f x i).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [Finset.sum_add_distrib, ih]

theorem sr2h2s_card_pre (r' : Fin (G.pcs pc).rows.length) (j' : Fin (G.pcs pc).cols.length)
    (d : ZMod (2 ^ E.w)) :
    Multiset.card (G.pcPre pc r' j' d) = ((G.pcAct pc r' j').map fun x =>
      (((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).filter
        fun l => l + G.pcSh pc x = d).card).sum := by
  unfold pcPre
  rw [Multiset.card_bind, Multiset.map_coe, Multiset.sum_coe]
  simp only [Function.comp_def, Multiset.card_map]
  rfl

/-- **`Iw` of a merged piece as a candidate sum.** -/
theorem sr2h2s_iw2_eq : G.pcIw2 pc = ∑ r' : Fin (G.pcs pc).rows.length,
    ∑ j' : Fin (G.pcs pc).cols.length, ∑ i' : Fin (G.pcs pc).slab.length,
      if G.pcMask2 pc j' i' = true then
        ((G.pcAct pc r' j').map fun x =>
          ∑ l0 ∈ (rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j'),
            ∑ e ∈ (rootInstOfListInst E.x E.w).E (G.pcV pc r') (G.pcI pc i'),
              if reduceMod (G.pcs pc).hwRed (l0 + G.pcSh pc x) + reduceMod (G.pcs pc).hwRed e =
                reduceMod (G.pcs pc).hwRed ((rootInstOfListInst E.x E.w).T (G.pcI pc i')
                  (G.pcJ pc j')) then 1 else 0).sum
      else 0 := by
  classical
  set hw := (G.pcs pc).hwRed
  set P : SrSol (G.pcs pc).rows.length (G.pcs pc).cols.length (G.pcs pc).slab.length E.w →
      Prop := fun s =>
    G.pcMask2 pc s.i s.j = true ∧ s.l ∈ (G.pcChild pc).L s.v s.j ∧
      reduceMod hw s.d + reduceMod hw s.l = reduceMod hw ((G.pcChild pc).T s.i s.j) with hP
  have hdrop : G.pcIw2 pc = ∑ s ∈ univ.filter P, Multiset.card (G.pcPre pc s.v s.i s.d) := by
    unfold pcIw2
    refine Finset.sum_subset (fun s hs => ?_) (fun s hs hns => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP] at hs ⊢
      exact ⟨hs.1, hs.2.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP] at hs hns
      have hE : s.d ∉ (G.pcChild pc).E s.v s.i := fun h => hns ⟨hs.1, h, hs.2⟩
      have := (G.pcPre_iff pc s.v s.i s.d).not.1 hE
      rw [not_not] at this
      rw [this]; rfl
  rw [hdrop, Finset.sum_filter]
  rw [← (sr2hpzSolEquiv _ _ _ E.w).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  simp only [sr2hpzSolEquiv, Equiv.coe_fn_symm_mk, pcChild]
  by_cases hm : G.pcMask2 pc j' i' = true
  · simp only [hm, true_and, if_true]
    simp_rw [sr2h2s_card_pre]
    -- Σ_d Σ_l [l ∈ E ∧ cong] · Σ_x |{l0 : l0 + sh = d}|
    have h1 : ∀ d : ZMod (2 ^ E.w), (∑ l : ZMod (2 ^ E.w),
        if l ∈ (rootInstOfListInst E.x E.w).E (G.pcV pc r') (G.pcI pc i') ∧
          reduceMod hw d + reduceMod hw l = reduceMod hw ((rootInstOfListInst E.x E.w).T
            (G.pcI pc i') (G.pcJ pc j')) then
          ((G.pcAct pc r' j').map fun x =>
            (((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).filter
              fun l => l + G.pcSh pc x = d).card).sum else 0) =
        ((G.pcAct pc r' j').map fun x =>
          ∑ l ∈ (rootInstOfListInst E.x E.w).E (G.pcV pc r') (G.pcI pc i'),
            if reduceMod hw d + reduceMod hw l = reduceMod hw ((rootInstOfListInst E.x E.w).T
              (G.pcI pc i') (G.pcJ pc j')) then
              (((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).filter
                fun l => l + G.pcSh pc x = d).card else 0).sum := by
      intro d
      rw [← Finset.sum_filter_add_sum_filter_not univ
        (fun l => l ∈ (rootInstOfListInst E.x E.w).E (G.pcV pc r') (G.pcI pc i'))]
      rw [Finset.sum_eq_zero (s := univ.filter fun l => l ∉ _) (fun l hl => by
        rw [if_neg (fun h => (Finset.mem_filter.1 hl).2 h.1)]), add_zero,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [← sr2h2s_list_sum_comm]
      refine Finset.sum_congr rfl fun l hl => ?_
      by_cases hc : reduceMod hw d + reduceMod hw l = reduceMod hw
          ((rootInstOfListInst E.x E.w).T (G.pcI pc i') (G.pcJ pc j'))
      · simp only [hl, hc, and_self, if_true]
      · simp [hc]
    rw [Finset.sum_congr rfl fun d _ => h1 d, sr2h2s_list_sum_comm]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    -- per layer: swap `d` inside
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun e _ => ?_).trans Finset.sum_comm
    simp_rw [Finset.card_filter]
    have h2 : ∀ d : ZMod (2 ^ E.w), (if reduceMod hw d + reduceMod hw e = reduceMod hw
          ((rootInstOfListInst E.x E.w).T (G.pcI pc i') (G.pcJ pc j')) then
          ∑ l0 ∈ (rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j'),
            (if l0 + G.pcSh pc x = d then 1 else 0) else 0) =
        ∑ l0 ∈ (rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j'),
          if l0 + G.pcSh pc x = d then
            (if reduceMod hw (l0 + G.pcSh pc x) + reduceMod hw e = reduceMod hw
              ((rootInstOfListInst E.x E.w).T (G.pcI pc i') (G.pcJ pc j')) then 1 else 0)
          else 0 := by
      intro d
      split_ifs with hc
      · refine Finset.sum_congr rfl fun l0 _ => ?_
        by_cases hd : l0 + G.pcSh pc x = d
        · subst hd; simp only [if_true, if_pos hc]
        · simp only [if_neg hd]
      · symm
        refine Finset.sum_eq_zero fun l0 _ => ?_
        by_cases hd : l0 + G.pcSh pc x = d
        · subst hd; simp only [if_true, if_neg hc]
        · simp only [if_neg hd]
    rw [Finset.sum_congr rfl fun d _ => h2 d, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l0 _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
  · simp [hm]

/-- **`IwM ≤ Iw`** for a merged geometry piece (as `sr2hm2_IwM_le_Iw`). -/
theorem sr2h2s_iwM_le : G.pcIwM2 pc ≤ G.pcIw2 pc := by
  classical
  set hw := (G.pcs pc).hwRed
  set F := (Finset.univ.filter fun s : SrSol (G.pcs pc).rows.length (G.pcs pc).cols.length
      (G.pcs pc).slab.length E.w =>
      G.pcMask2 pc s.i s.j = true ∧ s.d ∈ (G.pcChild pc).E s.v s.i ∧
        s.l ∈ (G.pcChild pc).L s.v s.j ∧
        reduceMod hw s.d + reduceMod hw s.l = reduceMod hw ((G.pcChild pc).T s.i s.j))
    with hF
  have hle : G.pcIwM2 pc ≤ F.card := by
    rw [pcIwM2]
    have hd : ∀ s ∈ srListSolsMasked ((G.pcChild pc).reduce hw) (G.pcMask2 pc),
        ∃ d ∈ (G.pcChild pc).E s.v s.i, reduceMod hw d = s.d := fun s hs => by
      rw [mem_srListSolsMasked] at hs
      simpa [SrListInst.reduce] using hs.2.1
    have hl : ∀ s ∈ srListSolsMasked ((G.pcChild pc).reduce hw) (G.pcMask2 pc),
        ∃ l ∈ (G.pcChild pc).L s.v s.j, reduceMod hw l = s.l := fun s hs => by
      rw [mem_srListSolsMasked] at hs
      simpa [SrListInst.reduce] using hs.2.2.1
    let up : SrSol (G.pcs pc).rows.length (G.pcs pc).cols.length (G.pcs pc).slab.length
        (G.pcs pc).wRed → SrSol (G.pcs pc).rows.length (G.pcs pc).cols.length
          (G.pcs pc).slab.length E.w :=
      fun s => if h : s ∈ srListSolsMasked ((G.pcChild pc).reduce hw) (G.pcMask2 pc) then
        ⟨s.v, s.i, (hd s h).choose, s.j, (hl s h).choose⟩ else ⟨s.v, s.i, 0, s.j, 0⟩
    refine Finset.card_le_card_of_injOn up (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ heq => ?_)
    · have hs' := hs
      rw [Finset.mem_coe, mem_srListSolsMasked] at hs'
      simp only [up, dif_pos (Finset.mem_coe.1 hs), hF, Finset.coe_filter, Finset.mem_univ,
        true_and, Set.mem_setOf_eq]
      obtain ⟨hdm, hdr⟩ := (hd s hs).choose_spec
      obtain ⟨hlm, hlr⟩ := (hl s hs).choose_spec
      refine ⟨hs'.1, hdm, hlm, ?_⟩
      rw [hdr, hlr]; simpa [SrListInst.reduce] using hs'.2.2.2
    · have e1 := (hd s₁ hs₁).choose_spec.2
      have e2 := (hd s₂ hs₂).choose_spec.2
      have f1 := (hl s₁ hs₁).choose_spec.2
      have f2 := (hl s₂ hs₂).choose_spec.2
      simp only [up, dif_pos (Finset.mem_coe.1 hs₁), dif_pos (Finset.mem_coe.1 hs₂),
        SrSol.mk.injEq] at heq
      obtain ⟨hv, hi, hdd, hj, hll⟩ := heq
      ext
      · exact congrArg Fin.val hv
      · exact congrArg Fin.val hi
      · rw [← e1, ← e2, hdd]
      · exact congrArg Fin.val hj
      · rw [← f1, ← f2, hll]
  refine hle.trans ?_
  rw [Finset.card_eq_sum_ones, pcIw2, ← hF]
  refine Finset.sum_le_sum fun s hs => ?_
  simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have := (G.pcPre_iff pc s.v s.i s.d).1 hs.2.1
  exact Nat.one_le_iff_ne_zero.2 (fun h => this (Multiset.card_eq_zero.1 h))

/-- **`sols ≤ Iw`**: a full-order masked solution satisfies the reduced congruence and has a
donor record. -/
theorem sr2h2s_sol_le : G.pcSol2 pc ≤ G.pcIw2 pc := by
  classical
  rw [pcSol2, Finset.card_eq_sum_ones, pcIw2]
  refine (Finset.sum_le_sum_of_subset (fun s hs => ?_)).trans
    (Finset.sum_le_sum fun s hs => ?_)
  · rw [mem_srListSolsMasked] at hs
    obtain ⟨hm, hd, hl, heq⟩ := hs
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hm, hd, hl, by rw [← map_add, heq]⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have := (G.pcPre_iff pc s.v s.i s.d).1 hs.2.1
    exact Nat.one_le_iff_ne_zero.2 (fun h => this (Multiset.card_eq_zero.1 h))

end Sr2hp2Geo

/-! ## 2. The `Iw`-based tests and their means -/

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- **`Iw`-based phase tests** (the RAM's estimator targets): `t < 2`: `Σ wt2·Iw` over the
non-tail merged pieces of moment class `t`; `t = 2`: `Σ 2·Iw` over all merged pieces. -/
noncomputable def testW {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))
    (t : Fin 3) : ℝ :=
  if t.val < 2 then
    ∑ pc ∈ Finset.univ.filter (fun pc : Fin S.nPc2 =>
        (S.rc (S.rk2 pc)).val = t.val ∧ (S.pcs2 pc).tail = false),
      S.wt2 pc * ((S.geo2 orig ξ).pcIw2 pc : ℝ)
  else ∑ pc : Fin S.nPc2, 2 * ((S.geo2 orig ξ).pcIw2 pc : ℝ)


theorem sr2h2s_wt2_nonneg (pc : Fin S.nPc2) : 0 ≤ S.wt2 pc := by
  unfold wt2; positivity

/-- **The merged tests are at most the `Iw`-based ones**, at every phase vector. -/
theorem sr2h2s_test2_le_W {nPools : ℕ} (orig : Fin S.nSub → Fin nPools)
    (ξ : ℕ → ZMod (2 ^ E.w)) (t : Fin 3) : S.test2 orig ξ t ≤ S.testW orig ξ t := by
  unfold test2 testW
  split_ifs
  · refine Finset.sum_le_sum fun pc _ => mul_le_mul_of_nonneg_left ?_ (S.sr2h2s_wt2_nonneg pc)
    exact_mod_cast (S.geo2 orig ξ).sr2h2s_iwM_le pc
  · refine Finset.sum_le_sum fun pc _ => ?_
    have h := (S.geo2 orig ξ).sr2h2s_sol_le pc
    have h' : ((S.geo2 orig ξ).pcSol2 pc : ℝ) ≤ ((S.geo2 orig ξ).pcIw2 pc : ℝ) := by
      exact_mod_cast h
    push_cast; linarith

end Sr2hpySel

/-! ## 3. Layers of the canonical merged pieces -/

section Mem

theorem sr2h2s_tagM_fst {α : Type*} (m : α → ℕ) (cap : ℕ) :
    ∀ (l : List α) (acc : ℕ), (sr2hp2cTagM m cap l acc).map Prod.fst = l
  | [], _ => rfl
  | x :: t, acc => by simp [sr2hp2cTagM, sr2h2s_tagM_fst m cap t]

theorem sr2h2s_mch_sub {α : Type*} (m : α → ℕ) (cap : ℕ) (l : List α) (cl : ℕ) :
    sr2hp2cMCh m cap l cl ⊆ l := by
  intro x hx
  unfold sr2hp2cMCh at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rw [← sr2h2s_tagM_fst m cap l 0]
  exact List.mem_map_of_mem (List.mem_filter.1 hy).1

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- A layer of a packed row is a frame pair of the tuple, with the row's receiving block. -/
theorem sr2h2s_rowPcs_mem {τ c : ℕ}
    {y : Fin E.x.n × List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub))}
    (hy : y ∈ sr2hp2cRowPcs E sub Fr lab τ c) {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)}
    (hx : x ∈ y.2) : x ∈ sr2hpcRows E sub Fr lab τ ∧ x.1.1 = y.1 := by
  unfold sr2hp2cRowPcs at hy
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 hy
  obtain ⟨cl, -, rfl⟩ := List.mem_map.1 hv
  have h := sr2h2s_mch_sub _ _ _ _ hx
  unfold sr2hp2cLays at h
  rw [List.mem_filter] at h
  obtain ⟨h1, h2⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h1, h2.1⟩

end Mem

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M)

/-- **Layers of a merged piece** are frame pairs of its tuple, with the row's block. -/
theorem sr2h2s_lay_rows {nPools : ℕ} (orig : Fin S.nSub → Fin nPools) (ξ : ℕ → ZMod (2 ^ E.w))
    (pc : Fin S.nPc2) (r' : Fin ((S.geo2 orig ξ).pcs pc).rows.length)
    {x : (Fin E.x.n × Fin S.nSub) × (Fin E.x.n × Fin S.nSub)}
    (hx : x ∈ (S.geo2 orig ξ).pcLay pc r') :
    x ∈ sr2hpcRows E S.sub S.Fr S.dat.lab (S.rk2 pc).val ∧
      x.1.1 = (S.geo2 orig ξ).pcV pc r' := by
  have hrow : ((S.geo2 orig ξ).pcs pc).rows.get r' ∈
      sr2hp2cRowPcs E S.sub S.Fr S.dat.lab (S.keys2.get pc).1 ((S.keys2.get pc).2.2.2 / 2) :=
    sr2hpc_ch_sub _ _ _ (List.get_mem _ _)
  exact sr2h2s_rowPcs_mem E S.sub S.Fr S.dat.lab hrow hx

/-- Under `S.OK`, both points of a layer have distinct phase classes. -/
theorem sr2h2s_lay_cls {nPools : ℕ} {orig : Fin S.nSub → Fin nPools} (hS : S.OK orig)
    (ξ : ℕ → ZMod (2 ^ E.w)) (pc : Fin S.nPc2) (r' : Fin ((S.geo2 orig ξ).pcs pc).rows.length)
    {x : (Fin E.x.n × Fin S.nSub) × (Fin E.x.n × Fin S.nSub)}
    (hx : x ∈ (S.geo2 orig ξ).pcLay pc r') : S.Fr.F.cls x.1 ≠ S.Fr.F.cls x.2 := fun h =>
  (sr2hpc_redge E S.sub S.Fr S.dat.lab (S.sr2h2s_lay_rows orig ξ pc r' hx).1).2.2.2
    (S.sr2hpz_cls_inj hS h)





end Sr2hpySel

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
# Hub redesign: the math of merged pieces (`ModSr2Hub2Math`)

**Layers (`Sr2hm2Lay pc nSub`).** A merged piece is described by its donor records grouped in
**layers** `k`: child row `row k`, donor column `col k`, donor block `don k` (the donor cell is
`(don k, jMap (col k))` of the root), key shift `sh k` (`ξ_R − ξ_D`) and receiving sub-pool
`pool k`. `Exact orig` says `pre r' j' d` is the multiset of `orig (pool k)` over the layers at
`(r', j')` and the donor keys `l` of the layer's root cell with `l + sh k = d`
(`Sr2hm2Lay.preOf`). Layer `k` is the **old single-donor piece** `Ly.piece inst k`
(`Sr2hpfPiece` with one row, one column, `vDMap = don k`, `delta = sh k`, `aOf = pool k`).

**Results.**
* `sr2hm2_sum_pre`: generic reindexing `Σ_s Σ_{a ∈ preOf s} V s a = Σ_k Σ_{t ∈ layer k} V …`;
* `Sr2HubPiece2.charge`, `deb_eq_charge` (`deb` is the multiset charge with singletons),
  `slotVal_deb` (slot value = charge with `Pi.single`);
* **master identity** `sr2hm2_charge_layers`: the merged charge equals the sum of the layer
  charges, for every weight `g`; `sr2hm2_deb_layers`: `deb = Σ_k` (old single-donor debits);
* `sr2hm2_Iw_layers`: `Iw = Σ_k` the layer's unmerged reduced count
  (`reducedSolCountMasked`); `sr2hm2_IwM_le_Iw`: `IwM ≤ Iw` (from `hpre` only).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Layers -/

/-- The donor layers of a merged piece (see the module docstring). -/
structure Sr2hm2Lay {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}
    (pc : Sr2HubPiece2 E nPools p) (nSub : ℕ) where
  nLay : ℕ
  row : Fin nLay → Fin pc.R_rect
  col : Fin nLay → Fin pc.J_rect
  don : Fin nLay → Fin E.x.n
  sh : Fin nLay → ZMod (2 ^ E.w)
  pool : Fin nLay → Fin nSub

namespace Sr2hm2Lay

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} {pc : Sr2HubPiece2 E nPools p}
  {nSub : ℕ} (Ly : Sr2hm2Lay pc nSub)

/-- The root donor list of layer `k`. -/
def lst (k : Fin Ly.nLay) : Finset (ZMod (2 ^ E.w)) :=
  (rootInstOfListInst E.x E.w).L (Ly.don k) (pc.jMap (Ly.col k))

/-- Receiving sub-pools of the donor records of key `d` in cell `(r', j')`. -/
def preOf (r' : Fin pc.R_rect) (j' : Fin pc.J_rect) (d : ZMod (2 ^ E.w)) : Multiset (Fin nSub) :=
  (univ.filter fun k => Ly.row k = r' ∧ Ly.col k = j').val.bind fun k =>
    ((Ly.lst k).filter fun l => l + Ly.sh k = d).val.map fun _ => Ly.pool k

/-- The layers describe the piece's pool preimages exactly (through `orig`). -/
def Exact (orig : Fin nSub → Fin nPools) : Prop :=
  ∀ r' j' d, pc.pre r' j' d = (Ly.preOf r' j' d).map orig

/-- Lift a layer tuple to the merged child. -/
def lift (k : Fin Ly.nLay) (t : SrSol 1 1 pc.I_slab E.w) : SrSol pc.R_rect pc.J_rect pc.I_slab E.w :=
  ⟨Ly.row k, Ly.col k, t.d, t.j, t.l⟩

/-- Layer `k` as an old single-donor piece over a list instance `inst` (the root, or a bin's
restricted root). -/
def piece (inst : SrListInst E.x.n E.x.n E.x.n E.w) (k : Fin Ly.nLay) : Sr2hpfPiece nSub inst where
  R_rect := 1
  I_slab := pc.I_slab
  J_rect := 1
  capA_child := (inst.L (Ly.don k) (pc.jMap (Ly.col k))).card
  vRMap := fun _ => pc.vRMap (Ly.row k)
  iMap := pc.iMap
  hiMap := pc.hiMap
  jMap := fun _ => pc.jMap (Ly.col k)
  vDMap := fun _ _ => Ly.don k
  pred := fun _ _ => true
  delta := fun _ _ => Ly.sh k
  hcapA := fun _ => by simp
  aOf := fun _ => Ly.pool k

end Sr2hm2Lay

/-! ## 2. Reindexing over layers -/

section Reindex

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} {pc : Sr2HubPiece2 E nPools p}
  {nSub : ℕ} (Ly : Sr2hm2Lay pc nSub)

lemma sr2hm2_lift_inj (k : Fin Ly.nLay) {t₁ t₂ : SrSol 1 1 pc.I_slab E.w}
    (h : Ly.lift k t₁ = Ly.lift k t₂) : t₁ = t₂ := by
  simp only [Sr2hm2Lay.lift, SrSol.mk.injEq] at h
  obtain ⟨-, -, h1, h2, h3⟩ := h
  have hv := Subsingleton.elim t₁.v t₂.v
  have hi := Subsingleton.elim t₁.i t₂.i
  ext <;> simp [hv, hi, h1, h2, h3]

/-- **Generic reindexing.** For any predicate `P` and value `V`, summing `V s a` over the
sub-pools `a ∈ preOf s` of the tuples `s` with `P s` is summing over the layers `k` and the
layer tuples `t` whose donor key `t.d − sh k` is a record of the layer. -/
theorem sr2hm2_sum_pre (P : SrSol pc.R_rect pc.J_rect pc.I_slab E.w → Prop) [DecidablePred P]
    {M : Type*} [AddCommMonoid M] (V : SrSol pc.R_rect pc.J_rect pc.I_slab E.w → Fin nSub → M) :
    ∑ s ∈ univ.filter P, ((Ly.preOf s.v s.i s.d).map (V s)).sum =
      ∑ k : Fin Ly.nLay, ∑ t ∈ (univ.filter fun t : SrSol 1 1 pc.I_slab E.w =>
          t.d - Ly.sh k ∈ Ly.lst k ∧ P (Ly.lift k t)),
        V (Ly.lift k t) (Ly.pool k) := by
  classical
  -- expand the multiset
  have h1 : ∀ s : SrSol pc.R_rect pc.J_rect pc.I_slab E.w,
      ((Ly.preOf s.v s.i s.d).map (V s)).sum =
        ∑ k : Fin Ly.nLay, if Ly.row k = s.v ∧ Ly.col k = s.i then
          ∑ l ∈ (Ly.lst k).filter (fun l => l + Ly.sh k = s.d), V s (Ly.pool k) else 0 := by
    intro s
    simp only [Sr2hm2Lay.preOf, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map,
      Function.comp_def]
    rw [← Finset.sum_filter]
    rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- for a fixed layer: the tuples `s` with a record are the lifts of the layer tuples
  have hmem : ∀ s : SrSol pc.R_rect pc.J_rect pc.I_slab E.w,
      s ∈ (univ.filter fun t : SrSol 1 1 pc.I_slab E.w =>
          t.d - Ly.sh k ∈ Ly.lst k ∧ P (Ly.lift k t)).image (Ly.lift k) ↔
        P s ∧ (Ly.row k = s.v ∧ Ly.col k = s.i) ∧ s.d - Ly.sh k ∈ Ly.lst k := by
    intro s
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨hP, ⟨rfl, rfl⟩, ht⟩
    · rintro ⟨hP, ⟨hr, hc⟩, hd⟩
      refine ⟨⟨0, 0, s.d, s.j, s.l⟩, ⟨hd, ?_⟩, ?_⟩
      · convert hP using 2; simp only [Sr2hm2Lay.lift]; rw [hr, hc]
      · simp only [Sr2hm2Lay.lift]; rw [hr, hc]
  have hterm : ∀ s : SrSol pc.R_rect pc.J_rect pc.I_slab E.w,
      (if P s then (if Ly.row k = s.v ∧ Ly.col k = s.i then
          ∑ l ∈ (Ly.lst k).filter (fun l => l + Ly.sh k = s.d), V s (Ly.pool k) else 0) else 0) =
        if P s ∧ (Ly.row k = s.v ∧ Ly.col k = s.i) ∧ s.d - Ly.sh k ∈ Ly.lst k then
          V s (Ly.pool k) else 0 := by
    intro s
    have hf : (Ly.lst k).filter (fun l => l + Ly.sh k = s.d) =
        if s.d - Ly.sh k ∈ Ly.lst k then {s.d - Ly.sh k} else ∅ := by
      ext l
      simp only [Finset.mem_filter]
      split_ifs with h
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨-, he⟩; rw [← he]; ring
        · rintro rfl; exact ⟨h, by ring⟩
      · simp only [Finset.notMem_empty, iff_false, not_and]
        intro hl he; apply h; rw [← he]; simpa using hl
    rw [hf]
    by_cases hP : P s <;> by_cases hrc : Ly.row k = s.v ∧ Ly.col k = s.i <;>
      by_cases hd : s.d - Ly.sh k ∈ Ly.lst k <;> simp [hP, hrc, hd]
  rw [Finset.sum_filter]
  simp_rw [hterm]
  try rw [← Finset.sum_filter]
  rw [← Finset.sum_image (f := fun s => V s (Ly.pool k))
    (fun t₁ _ t₂ _ h => sr2hm2_lift_inj Ly k h)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext s; rw [hmem]; simp

end Reindex

/-! ## 3. Charges and the master identity -/

lemma sr2hm2_msum_fsum {ι κ M : Type*} [AddCommMonoid M] (m : Multiset ι) (s : Finset κ)
    (f : ι → κ → M) : (m.map fun a => ∑ b ∈ s, f a b).sum = ∑ b ∈ s, (m.map fun a => f a b).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih, Finset.sum_add_distrib]

lemma sr2hm2_msum_ite {ι M : Type*} [AddCommMonoid M] (m : Multiset ι) (c : Prop) [Decidable c]
    (f : ι → M) : (m.map fun a => if c then f a else 0).sum = if c then (m.map f).sum else 0 := by
  split_ifs <;> simp

namespace Sr2HubPiece2

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece2 E nPools p)

/-- Total charge of a merged piece for the weight `g r a j` (read, receiving pool, donor name). -/
def charge {M : Type*} [AddCommMonoid M] (g : Fin E.R → Fin nPools → ℕ → M) : M :=
  ∑ s ∈ srListSolsMasked pc.child pc.childMask, ∑ r : Fin E.R,
    if E.readBlk r = pc.vRMap s.v ∧ E.readI r = pc.iMap s.j then
      ((pc.pre s.v s.i s.d).map fun a => g r a (pc.jMap s.i).val).sum else 0

/-- Additive maps commute with the charge. -/
lemma charge_map {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M'] (F : M →+ M')
    (g : Fin E.R → Fin nPools → ℕ → M) :
    F (pc.charge g) = pc.charge fun r a j => F (g r a j) := by
  simp only [charge, map_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [map_multiset_sum, Multiset.map_map]; rfl
  · simp

/-- The debits are the multiset charge with singletons. -/
lemma deb_eq_charge : pc.deb = pc.charge fun r a j => ({(sr2hbSlot E nPools r a, j)} : Multiset _) := by
  classical
  have hs : ∀ (m : Multiset (Fin nPools)) (x : Fin nPools → Fin (E.R * nPools) × ℕ),
      (m.map fun a => ({x a} : Multiset _)).sum = m.map x := by
    intro m x
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp [ih, Multiset.singleton_add]
  simp only [deb, charge, hs]
  rw [Multiset.bind, Multiset.join, ← Finset.sum_eq_multiset_sum, Finset.sum_filter,
    Finset.sum_product]

/-- The slot value of the debits is the charge with `Pi.single`. -/
lemma slotVal_deb : sr2hbSlotVal E nPools pc.deb =
    pc.charge fun r a j => Pi.single (M := fun _ : Fin (E.R * nPools) => ℤ × ℤ)
      (sr2hbSlot E nPools r a) ((1 : ℤ), (j : ℤ)) := by
  let F : Multiset (Fin (E.R * nPools) × ℕ) →+ (Fin (E.R * nPools) → ℤ × ℤ) :=
    (Multiset.sumAddMonoidHom).comp (Multiset.mapAddMonoidHom fun qj =>
      Pi.single (M := fun _ : Fin (E.R * nPools) => ℤ × ℤ) qj.1 ((1 : ℤ), (qj.2 : ℤ)))
  have hF : ∀ m, sr2hbSlotVal E nPools m = F m := fun m => rfl
  rw [hF, deb_eq_charge, charge_map]
  congr 1; funext r a j
  simp [F]

end Sr2HubPiece2

section Master

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} {pc : Sr2HubPiece2 E nPools p}
  {nSub : ℕ} (Ly : Sr2hm2Lay pc nSub)

lemma sr2hm2_preOf_ne_zero (k : Fin Ly.nLay) {d : ZMod (2 ^ E.w)} (hd : d - Ly.sh k ∈ Ly.lst k) :
    Ly.preOf (Ly.row k) (Ly.col k) d ≠ 0 := by
  classical
  intro h0
  have hm : Ly.pool k ∈ Ly.preOf (Ly.row k) (Ly.col k) d := by
    simp only [Sr2hm2Lay.preOf, Multiset.mem_bind, Finset.mem_val, Finset.mem_filter,
      Finset.mem_univ, true_and, Multiset.mem_map]
    exact ⟨k, ⟨rfl, rfl⟩, d - Ly.sh k, by simpa using hd, rfl⟩
  rw [h0] at hm; exact Multiset.notMem_zero _ hm

lemma sr2hm2_E_of_lay {orig : Fin nSub → Fin nPools} (hEx : Ly.Exact orig) (k : Fin Ly.nLay)
    {d : ZMod (2 ^ E.w)} (hd : d - Ly.sh k ∈ Ly.lst k) : d ∈ pc.child.E (Ly.row k) (Ly.col k) := by
  rw [pc.hpre, hEx, Ne, Multiset.map_eq_zero]
  exact sr2hm2_preOf_ne_zero Ly k hd

/-- Membership in a layer's (old single-donor) solution set over the root. -/
lemma sr2hm2_mem_lay_sols (k : Fin Ly.nLay) (t : SrSol 1 1 pc.I_slab E.w) :
    t ∈ (Ly.piece (rootInstOfListInst E.x E.w) k).sols (srRootEyMask E.x) ↔
      srRootEyMask E.x (pc.iMap t.j) (pc.jMap (Ly.col k)) = true ∧
      t.l ∈ (rootInstOfListInst E.x E.w).E (pc.vRMap (Ly.row k)) (pc.iMap t.j) ∧
      t.d - Ly.sh k ∈ Ly.lst k ∧
      t.l + t.d = (rootInstOfListInst E.x E.w).T (pc.iMap t.j) (pc.jMap (Ly.col k)) := by
  exact (Sr2hpfPiece.mem_sols (Ly.piece (rootInstOfListInst E.x E.w) k) (srRootEyMask E.x) t).trans
    (by simp only [Sr2hm2Lay.piece, Sr2hm2Lay.lst, true_and])

/-- **Master identity.** The merged charge is the sum of the layers' (old single-donor) charges,
for every weight. -/
theorem sr2hm2_charge_layers {orig : Fin nSub → Fin nPools} (hEx : Ly.Exact orig)
    (hmask : ∀ j' i', pc.childMask j' i' = srRootEyMask E.x (pc.iMap i') (pc.jMap j'))
    {M : Type*} [AddCommMonoid M] (g : Fin E.R → Fin nPools → ℕ → M) :
    pc.charge g = ∑ k : Fin Ly.nLay,
      (Ly.piece (rootInstOfListInst E.x E.w) k).charge (srRootEyMask E.x) E.readBlk E.readI
        (fun r s j => g r (orig s) j) := by
  classical
  have h1 : ∀ s : SrSol pc.R_rect pc.J_rect pc.I_slab E.w,
      (∑ r : Fin E.R, if E.readBlk r = pc.vRMap s.v ∧ E.readI r = pc.iMap s.j then
        ((pc.pre s.v s.i s.d).map fun a => g r a (pc.jMap s.i).val).sum else 0) =
      ((Ly.preOf s.v s.i s.d).map fun a => ∑ r : Fin E.R,
        if E.readBlk r = pc.vRMap s.v ∧ E.readI r = pc.iMap s.j then
          g r (orig a) (pc.jMap s.i).val else 0).sum := by
    intro s
    rw [sr2hm2_msum_fsum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sr2hm2_msum_ite, hEx, Multiset.map_map]; rfl
  rw [Sr2HubPiece2.charge, Finset.sum_congr rfl fun s _ => h1 s]
  rw [← Finset.filter_univ_mem (srListSolsMasked pc.child pc.childMask), sr2hm2_sum_pre]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Sr2hpfPiece.charge]
  refine Finset.sum_congr ?_ fun t _ => rfl
  ext t
  rw [Finset.mem_filter]
  refine Iff.trans ?_ (sr2hm2_mem_lay_sols Ly k t).symm
  rw [mem_srListSolsMasked]
  simp only [Finset.mem_univ, true_and, Sr2hm2Lay.lift, hmask, pc.hL, pc.hT]
  constructor
  · rintro ⟨hd, hm, -, hl, hs⟩
    exact ⟨hm, hl, hd, by rw [add_comm]; exact hs⟩
  · rintro ⟨hm, hl, hd, hs⟩
    exact ⟨hd, hm, sr2hm2_E_of_lay Ly hEx k hd, hl, by rw [add_comm]; exact hs⟩


/-- **Master identity, slot-value form.** -/
theorem sr2hm2_slotVal_layers {orig : Fin nSub → Fin nPools} (hEx : Ly.Exact orig)
    (hmask : ∀ j' i', pc.childMask j' i' = srRootEyMask E.x (pc.iMap i') (pc.jMap j')) :
    sr2hbSlotVal E nPools pc.deb = ∑ k : Fin Ly.nLay,
      (Ly.piece (rootInstOfListInst E.x E.w) k).charge (srRootEyMask E.x) E.readBlk E.readI
        (fun r s j => Pi.single (M := fun _ : Fin (E.R * nPools) => ℤ × ℤ)
          (sr2hbSlot E nPools r (orig s)) ((1 : ℤ), (j : ℤ))) := by
  rw [pc.slotVal_deb, sr2hm2_charge_layers Ly hEx hmask]

end Master

/-! ## 4. Reduced counts -/

section Counts

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} {pc : Sr2HubPiece2 E nPools p}
  {nSub : ℕ} (Ly : Sr2hm2Lay pc nSub)


end Counts

/-- **`IwM ≤ Iw`.** Every masked solution of the reduced merged child lifts to a full-order
tuple counted by `Iw` with at least one donor record (from `hpre` alone). -/
theorem sr2hm2_IwM_le_Iw {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}
    (pc : Sr2HubPiece2 E nPools p) : pc.IwM ≤ pc.Iw := by
  classical
  set F := (Finset.univ.filter fun s : SrSol pc.R_rect pc.J_rect pc.I_slab E.w =>
      pc.childMask s.i s.j = true ∧ s.d ∈ pc.child.E s.v s.i ∧ s.l ∈ pc.child.L s.v s.j ∧
      reduceMod pc.hwRed s.d + reduceMod pc.hwRed s.l = reduceMod pc.hwRed (pc.child.T s.i s.j))
    with hF
  have hle : pc.IwM ≤ F.card := by
    rw [Sr2HubPiece2.IwM]
    have hd : ∀ s ∈ srListSolsMasked (pc.child.reduce pc.hwRed) pc.childMask,
        ∃ d ∈ pc.child.E s.v s.i, reduceMod pc.hwRed d = s.d := fun s hs => by
      rw [mem_srListSolsMasked] at hs
      simpa [SrListInst.reduce] using hs.2.1
    have hl : ∀ s ∈ srListSolsMasked (pc.child.reduce pc.hwRed) pc.childMask,
        ∃ l ∈ pc.child.L s.v s.j, reduceMod pc.hwRed l = s.l := fun s hs => by
      rw [mem_srListSolsMasked] at hs
      simpa [SrListInst.reduce] using hs.2.2.1
    let up : SrSol pc.R_rect pc.J_rect pc.I_slab pc.wRed → SrSol pc.R_rect pc.J_rect pc.I_slab E.w :=
      fun s => if h : s ∈ srListSolsMasked (pc.child.reduce pc.hwRed) pc.childMask then
        ⟨s.v, s.i, (hd s h).choose, s.j, (hl s h).choose⟩ else ⟨s.v, s.i, 0, s.j, 0⟩
    refine Finset.card_le_card_of_injOn up (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ heq => ?_)
    · have hs' := hs
      rw [Finset.mem_coe, mem_srListSolsMasked] at hs'
      simp only [up, dif_pos (Finset.mem_coe.1 hs), hF, Finset.coe_filter, Finset.mem_univ,
        true_and, Set.mem_setOf_eq]
      obtain ⟨hdm, hdr⟩ := (hd s hs).choose_spec
      obtain ⟨hlm, hlr⟩ := (hl s hs).choose_spec
      refine ⟨hs'.1, hdm, hlm, ?_⟩
      rw [hdr, hlr]; simpa [SrListInst.reduce] using hs'.2.2.2
    · have e1 := (hd s₁ hs₁).choose_spec.2
      have e2 := (hd s₂ hs₂).choose_spec.2
      have f1 := (hl s₁ hs₁).choose_spec.2
      have f2 := (hl s₂ hs₂).choose_spec.2
      simp only [up, dif_pos (Finset.mem_coe.1 hs₁), dif_pos (Finset.mem_coe.1 hs₂),
        SrSol.mk.injEq] at heq
      obtain ⟨hv, hi, hdd, hj, hll⟩ := heq
      ext
      · exact congrArg Fin.val hv
      · exact congrArg Fin.val hi
      · rw [← e1, ← e2, hdd]
      · exact congrArg Fin.val hj
      · rw [← f1, ← f2, hll]
  refine hle.trans ?_
  rw [Finset.card_eq_sum_ones, Sr2HubPiece2.Iw, ← hF]
  refine Finset.sum_le_sum fun s hs => ?_
  simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have := (pc.hpre s.v s.i s.d).1 hs.2.1
  exact Nat.one_le_iff_ne_zero.2 (fun h => this (Multiset.card_eq_zero.1 h))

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
# Hub redesign, R4 by layers (`ModSr2Hub2R4`)

The merged analogue of `sr2hpr_fgn_eq` (`ModSr2HubPlanR4`). Each merged piece `pc` comes with
layers `Ly pc` (`Sr2hm2Lay`) that describe its pool preimages exactly
(`(Ly pc).Exact L.sp.orig`). By the master identity (`sr2hm2_slotVal_layers`) the slot value of
its debits is the sum of the layers' old single-donor charges, and the generic partition theorem
`sr2hpf_pieces_eq_foreign_val` (`ModSr2HubPlanForeign`, unchanged) applies per bin with the
**layer** index `{x : Σ pc, Fin (Ly pc).nLay // binOf x = b}` (each layer has its own bin; a
piece may span bins). The partition hypotheses
(`Sr2hpfPartition` on the layer pieces) are the plan layer's obligation (from `Sr2lvtLabOK`
plus chunking); `hkeep` says each layer's donor cell is kept by its piece's bin.

Choosing `fgn := Σ_pc deb` gives `PiecesSem` by `rfl` and, with this theorem, the last clause of
`BinGeom` (on `L.binPart`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Keep

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} {pc : Sr2HubPiece2 E nPools p}
  {nSub : ℕ} (Ly : Sr2hm2Lay pc nSub)

open Classical in
/-- A layer's charge as a sum over all layer tuples (stated over `SrSol 1 1 I w`, so that pieces
over different instances can be compared without unifying the instances). -/
lemma sr2hm2_lay_charge_univ (inst : SrListInst E.x.n E.x.n E.x.n E.w) (k : Fin Ly.nLay)
    {M : Type*} [AddCommMonoid M] (g : Fin E.R → Fin nSub → ℕ → M) :
    (Ly.piece inst k).charge (srRootEyMask E.x) E.readBlk E.readI g =
      ∑ t : SrSol 1 1 pc.I_slab E.w, if t ∈ (Ly.piece inst k).sols (srRootEyMask E.x) then
        ∑ r : Fin E.R, (if E.readBlk r = pc.vRMap (Ly.row k) ∧ E.readI r = pc.iMap t.j then
          g r (Ly.pool k) (pc.jMap (Ly.col k)).val else 0) else 0 := by
  unfold Sr2hpfPiece.charge
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun t _ => rfl
  exact (Finset.filter_univ_mem _).symm.trans (Finset.filter_congr_decidable _ _ _).symm

/-- A layer whose donor cell is kept by a bin has the same solutions over the bin's restricted
instance as over the root. -/
lemma sr2hm2_lay_sols_bin {S : Sr2HubSub E nPools} (B : Sr2HubBin E nPools S) (hS : S.nSub = nSub)
    (k : Fin Ly.nLay)
    (hkeep : B.outerOf (Ly.don k, S.sub (pc.jMap (Ly.col k))) = B.ob)
    (t : SrSol 1 1 pc.I_slab E.w) :
    t ∈ (Ly.piece B.inst k).sols (srRootEyMask E.x) ↔
      t ∈ (Ly.piece (rootInstOfListInst E.x E.w) k).sols (srRootEyMask E.x) := by
  subst hS
  have hL : B.inst.L (Ly.don k) (pc.jMap (Ly.col k)) =
      (rootInstOfListInst E.x E.w).L (Ly.don k) (pc.jMap (Ly.col k)) := by
    show (if B.outerOf (Ly.don k, S.sub (pc.jMap (Ly.col k))) = B.ob then _ else _) = _
    rw [if_pos hkeep]
  refine (Sr2hpfPiece.mem_sols (Ly.piece B.inst k) (srRootEyMask E.x) t).trans
    (Iff.trans ?_ (sr2hm2_mem_lay_sols Ly k t).symm)
  simp only [Sr2hm2Lay.piece, Sr2hm2Lay.lst, true_and]
  constructor
  · rintro ⟨h1, h3, h4, h5⟩
    refine ⟨h1, h3, ?_, h5⟩
    rw [← hL]; exact h4
  · rintro ⟨h1, h3, h4, h5⟩
    refine ⟨h1, h3, ?_, h5⟩
    rw [hL]; exact h4

lemma sr2hm2_lay_charge_bin {S : Sr2HubSub E nPools} (B : Sr2HubBin E nPools S)
    (hS : S.nSub = nSub) (k : Fin Ly.nLay)
    (hkeep : B.outerOf (Ly.don k, S.sub (pc.jMap (Ly.col k))) = B.ob)
    {M : Type*} [AddCommMonoid M] (g : Fin E.R → Fin nSub → ℕ → M) :
    (Ly.piece B.inst k).charge (srRootEyMask E.x) E.readBlk E.readI g =
      (Ly.piece (rootInstOfListInst E.x E.w) k).charge (srRootEyMask E.x) E.readBlk E.readI g := by
  classical
  rw [sr2hm2_lay_charge_univ, sr2hm2_lay_charge_univ]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact if_congr (sr2hm2_lay_sols_bin Ly B hS k hkeep t) rfl rfl

end Keep

section Main

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}

/-- **R4 for merged layouts (by layers).** The slot value of all merged debits is the foreign
part of `BinGeom`. Every **layer** `x = ⟨pc, k⟩` has its own bin `binOf x` (a piece may span
bins; `hkeep`: the layer's donor cell is kept by its bin), and the partition hypotheses are per
bin over the layers of that bin. -/
theorem sr2hm2_fgn_eq (L : Sr2HubLayout2 E nPools p)
    {X K U V Inv Lbl : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder X]
    [AddCommGroup K] [Fintype K] [DecidableEq K] [LinearOrder K]
    [DecidableEq U] [LinearOrder U] [DecidableEq V] [LinearOrder V]
    [DecidableEq Inv] [DecidableEq Lbl] [Fintype Lbl]
    (A : Fin L.nBin → TransporterAction X K U V)
    (toPhys : Fin L.nBin → Fin E.x.n × Fin L.sp.nSub → PhysPoint Inv Lbl U V)
    (Ly : ∀ pc, Sr2hm2Lay (L.pieces pc) L.sp.nSub)
    (hEx : ∀ pc, (Ly pc).Exact L.sp.orig)
    (hmask : ∀ pc j' i', (L.pieces pc).childMask j' i' =
      srRootEyMask E.x ((L.pieces pc).iMap i') ((L.pieces pc).jMap j'))
    (binOf : (Σ pc, Fin (Ly pc).nLay) → Fin L.nBin)
    (hkeep : ∀ x : (Σ pc, Fin (Ly pc).nLay),
      (L.bins (binOf x)).outerOf ((Ly x.1).don x.2,
        L.sp.sub ((L.pieces x.1).jMap ((Ly x.1).col x.2))) = (L.bins (binOf x)).ob)
    (hP : ∀ b, Sr2hpfPartition (L.bins b).inst (srRootEyMask E.x) L.sp.sub
      (L.bins b).pointPhase E.readBlk E.readI (A b) (toPhys b) (sr2hprQ (L.bins b))
      (fun x : {x : (Σ pc, Fin (Ly pc).nLay) // binOf x = b} =>
        (Ly x.1.1).piece (L.bins b).inst x.1.2))
    (hreadE : ∀ r, (rootInstOfListInst E.x E.w).E (E.readBlk r) (E.readI r) = {E.readD r})
    (hqinj : ∀ b, Function.Injective fun q => ((L.bins b).qRead q, (L.bins b).qPool q)) :
    sr2hbSlotVal E nPools (∑ pc, (L.pieces pc).deb) =
      ∑ b : Fin L.nBin, ∑ q : Fin (L.bins b).nQueries,
        Pi.single (sr2hbSlot E nPools ((L.bins b).qRead q) (L.sp.orig ((L.bins b).qPool q)))
          (∑ τ : TransporterTuple Lbl X K,
            srCyclicForeignTupleSumMasked (L.bins b).inst (srRootEyMask E.x)
              L.sp.sub (L.bins b).pointPhase E.readBlk E.readI E.readD (A b) (toPhys b) τ
              ((L.bins b).qRead q) ((L.bins b).qPool q)) := by
  classical
  set g := fun (r : Fin E.R) (s : Fin L.sp.nSub) (j : ℕ) =>
    Pi.single (M := fun _ : Fin (E.R * nPools) => ℤ × ℤ)
      (sr2hbSlot E nPools r (L.sp.orig s)) ((1 : ℤ), (j : ℤ)) with hg
  rw [sr2hpr_slotVal_sum,
    Finset.sum_congr rfl fun pc _ => sr2hm2_slotVal_layers (Ly pc) (hEx pc) (hmask pc),
    ← Fintype.sum_sigma (fun x : (Σ pc, Fin (Ly pc).nLay) =>
      ((Ly x.1).piece (rootInstOfListInst E.x E.w) x.2).charge (srRootEyMask E.x) E.readBlk
        E.readI g),
    ← Finset.sum_fiberwise Finset.univ binOf]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_subtype (Finset.univ.filter fun x => binOf x = b)
    (p := fun x => binOf x = b) (by simp)]
  have h1 : ∀ y : {x : (Σ pc, Fin (Ly pc).nLay) // binOf x = b},
      ((Ly y.1.1).piece (rootInstOfListInst E.x E.w) y.1.2).charge (srRootEyMask E.x) E.readBlk
        E.readI g =
      ((Ly y.1.1).piece (L.bins b).inst y.1.2).charge (srRootEyMask E.x) E.readBlk E.readI g := by
    rintro ⟨x, rfl⟩
    exact (sr2hm2_lay_charge_bin (Ly x.1) (L.bins (binOf x)) rfl x.2 (hkeep x) g).symm
  rw [Finset.sum_congr rfl fun y _ => h1 y]
  rw [sr2hpf_pieces_eq_foreign_val (L.bins b).inst (srRootEyMask E.x) L.sp.sub
    (L.bins b).pointPhase E.readBlk E.readI E.readD (A b) (toPhys b) (sr2hprQ (L.bins b)) _ (hP b)
    (fun r => hreadE r) (fun r s => sr2hbSlot E nPools r (L.sp.orig s))]
  exact sr2hpr_queries_sum _ _ (hqinj b) (fun r s => Pi.single
    (M := fun _ : Fin (E.R * nPools) => ℤ × ℤ) (sr2hbSlot E nPools r (L.sp.orig s))
    (∑ τ : TransporterTuple Lbl X K, srCyclicForeignTupleSumMasked (L.bins b).inst
      (srRootEyMask E.x) L.sp.sub (L.bins b).pointPhase E.readBlk E.readI E.readD (A b)
      (toPhys b) τ r s))


end Main

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
```
sr2pl_planner_done2                               (ModSr2Hub2Parts, glue)
├ sr2hb2_plan       R2 + R4 + R8 choice            planner (merged CSRs + PRE written by the planner)
├ sr2hb_binsSem, sr2hb_ownVal, sr2hb_binsRate      (unchanged, on L.binPart)
├ sr2hb2_binLib     R3 (copy of sr2hb_binLib_done; Placed now has merged pieces)
├ sr2hb2_pieceLib   R5 merged callee: CSR pointers → reduce-copy → encode → child → down →
│                   lift (outputs E positions) → accumulate over PRE / direct tail
└ sr2hb2_debitsRate R8 (copy of sr2hb_debitsRate_done: steps/DebCert have the old shapes)
```

Its value is
`pc.val = sr2hbDebVal (deb)`; `Sr2HubPiece2.deb_eq_charge` (ModSr2Hub2Math) is the charge form.
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

set_option linter.unusedVariables false in
/-- **R3 bin wrapper library.** `code o iIP` is a list of procedures meant to be placed at index
`o`, calling the incidence-product solver at `iIP`; procedure `o + entry` is the bin callee.
It runs `srCyclicMenuCallBody` on the 49 frame words (answers into the bin's own
`ar.RAW_OUT`, `srCyclicMenuCall_ends_pres_masked`), then adds answer `q` at tally slot
`(qRead q, qPool q)` (`RAW_OUT` base in cell `ar.ROW_QUOT − 1`, `nPools` in `ar.ROW_QUOT − 2`).
Scratch: `[ar.ROW_QUOT, ∞)`, at or above `AUX_END`. -/
def sr2hb2_binLib.stmt (_ :
    ∃ (code : ℕ → ℕ → List Stmt) (entry : ℕ),
      ∀ (Prog : Program) (o iIP : ℕ) (T_IP : List ℕ → ℕ) (need_IP : List ℕ → Need),
        sr2hbAt Prog o (code o iIP) → SolvesN incProdTask Prog iIP T_IP need_IP →
      ∀ (N0 kT : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv),
        Sr2PlanEnv.Ok N0 kT planNeed E →
      ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (L : Sr2HubLayout2 E nPools p) (μent : ℕ → ℤ) (d : ℕ)
        (b : Fin L.nBin),
        L.Placed → (∀ a, a < sr2hbTallyLo E → L.img a = μent a) →
        Sr2PlanCallPre E d nPools L.POOL_IN p μent → (L.bins b).Ok need_IP d →
        Sr2BinCallOK E nPools Prog (o + entry) (d + 2) (sr2hbAux E L.AUX_END L.img) μent
          (L.bins b).desc (L.bins b).val ((L.bins b).steps T_IP)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **R5 piece library (merged pieces).** `code o ic` is placed at `o` and calls the child solver
at `ic`; procedure `o + entry` is the piece callee (argument: the descriptor pointer). It unpacks
the compact descriptor (`Sr2HubPiece2.descWords`) and runs, in mode `0` (no extractor): the
reduce-copy from the child CSR in memory (`InMem`, cells grouped by `CellMem`) → `sr2maEncodeBody`
→ the child solver at order `wRed + s` (`SrChildSolves2`) → `sr2maDownBody` → lift (outputs the
`E` position `q` of the matched full key) → accumulate `(1, J_MAP[j'] + 1)` at slot
`(rdOf v, a)` for every pool `a` in `PRE[PRE_OFF[q] … PRE_OFF[q+1])` (`PreMem`); in mode `1` the
direct masked dictionary instead of the child. Scratch: `[SCR, ∞)`, at or above `AUX_END`. -/
def sr2hb2_pieceLib.stmt (_ :
    ∃ (code : ℕ → ℕ → List Stmt) (entry : ℕ),
      ∀ (Prog : Program) (o ic N0c : ℕ) (stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ)
        (needC : List ℕ → Need),
        sr2hbAt Prog o (code o ic) → SrChildSolves2 (fun _ => True) N0c Prog ic stepsC needC →
      ∀ (N0 kT : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv),
        Sr2PlanEnv.Ok N0 kT planNeed E →
      ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (L : Sr2HubLayout2 E nPools p) (μent : ℕ → ℤ) (d : ℕ)
        (pc : Fin L.nPieces),
        L.Placed → (∀ a, a < sr2hbTallyLo E → L.img a = μent a) →
        Sr2PlanCallPre E d nPools L.POOL_IN p μent → (L.pieces pc).Ok N0c needC d →
        Sr2PieceCallOK E nPools Prog (o + entry) (d + 2) (sr2hbAux E L.AUX_END L.img) μent
          (E.ctx.RDESC_BASE + pc.val * srRootDebitFixedDescStride) (L.pieces pc).val
          ((L.pieces pc).steps stepsC)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **R8 debits rate.** Given a child solver with the rate of `SrChildListRate2` at `ε/4` and
the root charge (R7), the debits loop over any layout with a debit certificate (two-moment sums
with the padding `sr2Root_padding_exponent`) fits a budget at exponent `≤ srCeilExp2 + ε/2`. -/
def sr2hb2_debitsRate.stmt (_ :
    Sr2RootChargeOK → ∀ ε : ℝ, 0 < ε →
      ∀ (N0c : ℕ) (stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ) (C : ℝ) (K : ℕ), 0 ≤ C →
        (∀ (N : ℕ) (f : Fin 6) (e Iw : ℕ), N0c ≤ N → srInFamInterval2 f (srExchRate N e) →
          (stepsC N f e Iw : ℝ) ≤ srChildCost2 C K (ε / 4) N f (srExchRate N e) Iw) →
      ∀ k : ℕ, ∃ (CD kD : ℕ) (eD : ℚ), 0 ≤ eD ∧ (eD : ℝ) ≤ srCeilExp2 + ε / 2 ∧
        ∀ (E : Sr2PlanEnv) (nPools : ℕ) (p : ℕ → Fin nPools) (L : Sr2HubLayout2 E nPools p),
          L.DebCert k → (∀ pc, (L.pieces pc).tail = false → N0c ≤ (L.pieces pc).N) →
          (∑ pc, ((L.pieces pc).steps stepsC + 32)) + 40 ≤ sr2plBudget CD kD eD E.x.n) :
    Prop := True

structure Sr2HubPlanOut2 (binCode pieceCode : ℕ → ℕ → List Stmt) (binEntry pieceEntry M : ℕ)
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
        (fun rB μ1 => ∃ L : Sr2HubLayout2 E nPools p,
          L.POOL_IN = POOL_IN ∧ rB = (L.nBin : ℤ) ∧ L.Placed ∧ L.BinGeom ∧ L.PiecesSem ∧
          L.BinScale M kS ∧ L.DebCert kS ∧
          (∀ b, (L.bins b).Ok need_IP d) ∧ (∀ pc, (L.pieces pc).Ok N0c needC d) ∧
          (∀ a, a < sr2hbTallyLo E → L.img a = μ a) ∧
          Sr2PlanMem E nPools (sr2hbAux E L.AUX_END L.img) μ 0 0 μ1)

set_option linter.unusedVariables false in
/-- **★ R2 planner (with R4 and the R8 choice).** For given libraries, IP solver and child
solver, a linked program whose `iPlan` writes a layout: bins of the one primary product per bin
and trial with their geometry (R1 data: prime-17 masks, `srRootBlk_TO_exists`,
pointBin/phase, leftMiddle, suffix router), pieces from the batching lemma (`ModSr2Batch*`) at
the transposed child state with the point map (`ModSr2PointMap*`) so that
`PiecesSem` holds (R4), the derandomized two-moment choice (`ModSr2Moments*`; use
`srDerandPrefixBal_ends_exact`/`_tab_exact` for table contents) giving `DebCert` (R8 choice),
and the bin scale. -/
def sr2hb2_plan.stmt (_ :
    ∀ (binCode pieceCode : ℕ → ℕ → List Stmt) (binEntry pieceEntry M : ℕ), 10 ^ 98 ≤ M →
    ∀ (P_IP : Program) (iIP : ℕ) (T_IP : List ℕ → ℕ) (need_IP : List ℕ → Need),
      SolvesN incProdTask P_IP iIP T_IP need_IP → PolyNeedN need_IP →
    ∀ (Pc : Program) (ic N0c : ℕ) (stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ) (needC : List ℕ → Need),
      SrChildSolves2 (fun _ => True) N0c Pc ic stepsC needC → PolyNeedN needC →
      Sr2PrimaryPriceOK → Sr2RootChargeOK →
      (∀ (f : Fin 6) (x : ℚ), srInFamInterval2 f x → srC2 * srFamOrder2 f x < srP2) →
      (∀ x : ℚ, 0 ≤ x → x ≤ srTail2 →
        ∃ f : Fin 6, srFamChargedL2 f ≤ x ∧ x ≤ srFamStop2 f ∧ srInFamInterval2 f x ∧
          ∀ g : Fin 6, g < f → srFamStop2 g < x) →
      Nonempty (Sr2HubPlanOut2 binCode pieceCode binEntry pieceEntry M T_IP need_IP N0c stepsC
        needC)) :
    Prop := True

set_option linter.unusedVariables false in
/-- Route: the first `BinGeom` clauses are the old ones at `base` (bins are
`base.binRec`); for the foreign clause build layers `Sr2hm2Lay (G.pcRec p Ad pc)` from the
lists `pcAct` (layer = (row, column, element of `pcAct`)), prove `Exact` (`pcPre` is the list
form of `preOf`), get `Sr2hpfPartition` on the layer pieces from `G.Ok`, and apply
`sr2hm2_fgn_eq` (ModSr2Hub2R4). -/
def sr2hp2g_geom.stmt {E : Sr2PlanEnv} {nPools : ℕ} (p : ℕ → Fin nPools) (G : Sr2hp2Geo E nPools)
    (Ad : Sr2hp2Addr E G) (hG : G.Ok p)
    (hreadE : ∀ r, (rootInstOfListInst E.x E.w).E (E.readBlk r) (E.readI r) = {E.readD r}) (_ :
    (sr2hp2Layout p G Ad).BinGeom ∧ (sr2hp2Layout p G Ad).PiecesSem) :
    Prop := True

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
# Hub redesign: `BinGeom` and `PiecesSem` of the merged plan (`ModSr2Hub2Geom`)

* **Layers** `sr2hp2gLy G pc`: the triples `(r', j', x)` with `x ∈ pcAct pc r' j'`
  (`sr2hp2gLays`, row major); layer `(r', j', (R, D))` has donor block `D.1`, shift `pcSh x`,
  sub-pool `R.2`. `sr2hp2g_exact`: they describe `pcPre` exactly (`Sr2hm2Lay.Exact`).
* **Partition** `sr2hp2g_partition`: `Sr2hpfPartition` on the layer pieces of each bin, from
  `hlayV/hlayR/hlayD/hlayAcc/hlayNodup/hcovEx/hcovInj`, as in `sr2hpg_partition`.
* `BinGeom`: the first clauses are the old ones at `G.base` (`sr2hpg_exists_unique`, …); the
  foreign clause is `sr2hm2_fgn_eq` with `binOf` = outer bin of the layer's receiver point.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools)

/-! ## 1. Layers -/

/-- The layers of piece `pc`: `(row, column, layer)` with the layer active in the cell. -/
def sr2hp2gLays (pc : Fin G.nPc) :
    List (Fin (G.pcs pc).rows.length × Fin (G.pcs pc).cols.length × G.Lay) :=
  (List.finRange (G.pcs pc).rows.length).flatMap fun r' =>
    (List.finRange (G.pcs pc).cols.length).flatMap fun j' =>
      (G.pcAct pc r' j').map fun x => (r', j', x)

lemma sr2hp2g_mem_lays (pc : Fin G.nPc) (r' : Fin (G.pcs pc).rows.length)
    (j' : Fin (G.pcs pc).cols.length) (x : G.Lay) :
    (r', j', x) ∈ G.sr2hp2gLays pc ↔ x ∈ G.pcAct pc r' j' := by
  simp only [sr2hp2gLays, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, hx, rfl, rfl, rfl⟩; exact hx
  · intro hx; exact ⟨r', j', x, hx, rfl, rfl, rfl⟩

lemma sr2hp2g_get_mem (pc : Fin G.nPc) (k : Fin (G.sr2hp2gLays pc).length) :
    ((G.sr2hp2gLays pc).get k).2.2 ∈
      G.pcAct pc ((G.sr2hp2gLays pc).get k).1 ((G.sr2hp2gLays pc).get k).2.1 :=
  (G.sr2hp2g_mem_lays pc _ _ _).1 (List.get_mem _ _)

lemma sr2hp2g_mem_act {pc : Fin G.nPc} {r' : Fin (G.pcs pc).rows.length}
    {j' : Fin (G.pcs pc).cols.length} {x : G.Lay} (h : x ∈ G.pcAct pc r' j') :
    x ∈ G.pcLay pc r' ∧ G.base.sub (G.pcJ pc j') = x.2.2 := by
  unfold pcAct at h
  rw [List.mem_filter] at h
  exact ⟨h.1, of_decide_eq_true h.2⟩

lemma sr2hp2g_lays_nodup (pc : Fin G.nPc) (hnd : ∀ r', (G.pcLay pc r').Nodup) : (G.sr2hp2gLays pc).Nodup := by
  unfold sr2hp2gLays
  rw [List.nodup_flatMap]
  refine ⟨fun r' _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j' _ => ?_, ?_⟩
    · exact ((hnd r').filter _).map fun a b h => by simpa using h
    · refine (List.nodup_finRange _).imp fun {j₁ j₂} hne => ?_
      rw [Function.onFun, List.disjoint_left]
      intro y h1 h2
      simp only [List.mem_map] at h1 h2
      obtain ⟨_, -, rfl⟩ := h1
      obtain ⟨_, -, h⟩ := h2
      exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  · refine (List.nodup_finRange _).imp fun {r₁ r₂} hne => ?_
    rw [Function.onFun, List.disjoint_left]
    intro y h1 h2
    simp only [List.mem_flatMap, List.mem_map] at h1 h2
    obtain ⟨_, -, _, -, rfl⟩ := h1
    obtain ⟨_, -, _, -, h⟩ := h2
    exact hne (Prod.mk.inj h).1.symm

variable (p : ℕ → Fin nPools) (Ad : Sr2hp2Addr E G)

/-- The layers of a merged piece (`Sr2hm2Lay`). -/
def sr2hp2gLy (pc : Fin G.nPc) : Sr2hm2Lay (G.pcRec p Ad pc) G.base.nSub where
  nLay := (G.sr2hp2gLays pc).length
  row k := ((G.sr2hp2gLays pc).get k).1
  col k := ((G.sr2hp2gLays pc).get k).2.1
  don k := ((G.sr2hp2gLays pc).get k).2.2.2.1
  sh k := G.pcSh pc ((G.sr2hp2gLays pc).get k).2.2
  pool k := ((G.sr2hp2gLays pc).get k).2.2.1.2

/-! ## 2. Exactness -/

lemma sr2hp2g_sum_lays (pc : Fin G.nPc) {M : Type*} [AddCommMonoid M]
    (F : Fin (G.pcs pc).rows.length × Fin (G.pcs pc).cols.length × G.Lay → M) :
    ((G.sr2hp2gLays pc).map F).sum =
      ∑ r'', ∑ j'', ((G.pcAct pc r'' j'').map fun x => F (r'', j'', x)).sum := by
  simp [sr2hp2gLays, List.sum_flatten, List.flatMap, List.map_map,
    Function.comp_def, Fin.sum_univ_def]

lemma sr2hp2g_map_sum {α β ι : Type*} (f : α → β) (s : Finset ι) (g : ι → Multiset α) :
    Multiset.map f (∑ i ∈ s, g i) = ∑ i ∈ s, Multiset.map f (g i) :=
  map_sum (Multiset.mapAddMonoidHom f) g s

/-- The donor records of layer `y = (r', j', x)` with key `d` (as sub-pools). -/
def sr2hp2gRec (pc : Fin G.nPc) (d : ZMod (2 ^ E.w))
    (y : Fin (G.pcs pc).rows.length × Fin (G.pcs pc).cols.length × G.Lay) :
    Multiset (Fin G.base.nSub) :=
  (((rootInstOfListInst E.x E.w).L y.2.2.2.1 (G.pcJ pc y.2.1)).filter
      fun l => l + G.pcSh pc y.2.2 = d).val.map fun _ => y.2.2.1.2

lemma sr2hp2g_pre_core (pc : Fin G.nPc) (r' : Fin (G.pcs pc).rows.length)
    (j' : Fin (G.pcs pc).cols.length) (d : ZMod (2 ^ E.w)) :
    G.pcPre pc r' j' d = Multiset.map G.base.orig (∑ k : Fin (G.sr2hp2gLays pc).length,
      if ((G.sr2hp2gLays pc).get k).1 = r' ∧ ((G.sr2hp2gLays pc).get k).2.1 = j' then
        G.sr2hp2gRec pc d ((G.sr2hp2gLays pc).get k) else 0) := by
  rw [sr2hp2g_map_sum]
  have hL : ∀ y : Fin (G.pcs pc).rows.length × Fin (G.pcs pc).cols.length × G.Lay,
      Multiset.map G.base.orig (if y.1 = r' ∧ y.2.1 = j' then G.sr2hp2gRec pc d y else 0) =
        if y.1 = r' ∧ y.2.1 = j' then (G.sr2hp2gRec pc d y).map G.base.orig else 0 := by
    intro y; split_ifs
    · rfl
    · exact Multiset.map_zero _
  simp only [hL, List.get_eq_getElem]
  rw [Fin.sum_univ_fun_getElem (G.sr2hp2gLays pc) (fun y =>
        if y.1 = r' ∧ y.2.1 = j' then (G.sr2hp2gRec pc d y).map G.base.orig else 0),
    sr2hp2g_sum_lays]
  rw [Finset.sum_eq_single r' (fun r'' _ hr => Finset.sum_eq_zero fun j'' _ => by simp [hr])
    (by simp), Finset.sum_eq_single j' (fun j'' _ hj => by simp [hj]) (by simp)]
  simp only [and_self, ite_true]
  rw [pcPre, Multiset.bind, Multiset.map_coe, Multiset.join, Multiset.sum_coe]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [sr2hp2gRec, Multiset.map_map]
  rfl

lemma sr2hp2g_exact (pc : Fin G.nPc) : (G.sr2hp2gLy p Ad pc).Exact G.base.orig := by
  intro r' j' d
  refine (G.sr2hp2g_pre_core pc r' j' d).trans (congrArg _ ?_)
  unfold Sr2hm2Lay.preOf
  rw [Multiset.bind, Multiset.join, ← Finset.sum_eq_multiset_sum, Finset.sum_filter]
  rfl

end Sr2hp2Geo

/-! ## 3. The per-bin partition of the layer pieces -/

section Part

variable {E : Sr2PlanEnv} {nPools : ℕ} (p : ℕ → Fin nPools) (G : Sr2hp2Geo E nPools)
  (Ad : Sr2hp2Addr E G)

lemma sr2hp2g_lay_spec (hG : G.Ok p) (pc : Fin G.nPc) (k : Fin (G.sr2hp2gLays pc).length) :
    ((G.sr2hp2gLays pc).get k).2.2 ∈ G.pcLay pc ((G.sr2hp2gLays pc).get k).1 ∧
      G.base.sub (G.pcJ pc ((G.sr2hp2gLays pc).get k).2.1) = ((G.sr2hp2gLays pc).get k).2.2.2.2 ∧
      ((G.sr2hp2gLays pc).get k).2.2.1.1 = G.pcV pc ((G.sr2hp2gLays pc).get k).1 := by
  obtain ⟨h1, h2⟩ := G.sr2hp2g_mem_act (G.sr2hp2g_get_mem pc k)
  exact ⟨h1, h2, hG.hlayV pc _ _ h1⟩

/-- The bin of a layer: the outer bin of its receiver point. -/
def sr2hp2gBinOf (x : Σ pc : Fin G.nPc, Fin (G.sr2hp2gLy p Ad pc).nLay) : Fin G.base.nOuter :=
  G.base.outerOf ((G.sr2hp2gLays x.1).get x.2).2.2.1

theorem sr2hp2g_partition (hG : G.Ok p) (b : Fin G.base.nOuter) :
    Sr2hpfPartition ((sr2hp2Layout p G Ad).bins b).inst (srRootEyMask E.x)
      (sr2hp2Layout p G Ad).sp.sub ((sr2hp2Layout p G Ad).bins b).pointPhase E.readBlk E.readI
      (G.base.A b) (G.base.toPhys b) (sr2hprQ ((sr2hp2Layout p G Ad).bins b))
      (fun x : {x : (Σ pc : Fin G.nPc, Fin (G.sr2hp2gLy p Ad pc).nLay) //
          sr2hp2gBinOf p G Ad x = b} =>
        (G.sr2hp2gLy p Ad x.1.1).piece ((sr2hp2Layout p G Ad).bins b).inst x.1.2) := by
  have hL : ∀ v j, (((sr2hp2Layout p G Ad).bins b).inst.L v j).Nonempty →
      G.base.outerOf (v, G.base.sub j) = b ∧ ((rootInstOfListInst E.x E.w).L v j).Nonempty :=
    fun v j h => G.base.sr2hpg_L_ne b v j h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- hdelta
    rintro ⟨⟨⟨⟨pc, k⟩, hb⟩, r0, j0⟩, r⟩ ⟨-, hrb, -, -, -⟩
    obtain ⟨-, hs, hv⟩ := sr2hp2g_lay_spec p G hG pc k
    simp only [Sr2hm2Lay.piece, Sr2hp2Geo.sr2hp2gLy, sr2hp2Layout, Sr2hp2Geo.pcRec, Sr2hpGeo.binRec, Sr2hpGeo.subOf] at hrb ⊢
    rw [hrb, hs, ← hv]
    show G.pcSh pc ((G.sr2hp2gLays pc).get k).2.2 =
      (G.base.bins b).pointPhase ((G.sr2hp2gLays pc).get k).2.2.1 -
        (G.base.bins b).pointPhase ((G.sr2hp2gLays pc).get k).2.2.2
    unfold Sr2hp2Geo.pcSh
    rw [hG.hphase (G.pcs pc).bin b, hG.hphase (G.pcs pc).bin b]
  · -- hQ
    rintro ⟨⟨⟨⟨pc, k⟩, hb⟩, r0, j0⟩, r⟩ ⟨-, hrb, -, -, -⟩
    obtain ⟨-, -, hv⟩ := sr2hp2g_lay_spec p G hG pc k
    simp only [sr2hp2gBinOf] at hb
    simp only [Sr2hm2Lay.piece, Sr2hp2Geo.sr2hp2gLy, sr2hp2Layout, Sr2hp2Geo.pcRec, Sr2hpGeo.binRec, Sr2hpGeo.subOf] at hrb ⊢
    simp only [sr2hprQ, decide_eq_true_eq]
    have hmem : (r, ((G.sr2hp2gLays pc).get k).2.2.1.2) ∈ G.base.qList b := by
      rw [Sr2hpGeo.sr2hpg_mem_qList, hrb, ← hv]; exact hb
    obtain ⟨q, hq⟩ := List.get_of_mem hmem
    exact ⟨q, show ((G.base.qList _).get q).1 = r by rw [hq],
      show ((G.base.qList _).get q).2 = _ by rw [hq]⟩
  · -- hacc
    rintro ⟨⟨⟨⟨pc, k⟩, hb⟩, r0, j0⟩, r⟩ ⟨-, hrb, -, -, -⟩
    obtain ⟨hm, hs, hv⟩ := sr2hp2g_lay_spec p G hG pc k
    simp only [sr2hp2gBinOf] at hb
    simp only [Sr2hm2Lay.piece, Sr2hp2Geo.sr2hp2gLy, sr2hp2Layout, Sr2hp2Geo.pcRec, Sr2hpGeo.binRec, Sr2hpGeo.subOf] at hrb ⊢
    rw [hrb, hs, ← hv]
    have := hG.hlayAcc pc _ _ hm
    rw [hb] at this
    exact this
  · -- hinj
    rintro ⟨⟨⟨⟨pc₁, k₁⟩, hb₁⟩, a₁, b₁⟩, rd₁⟩ ⟨⟨⟨⟨pc₂, k₂⟩, hb₂⟩, a₂, b₂⟩, rd₂⟩
      ⟨-, hrb₁, ⟨i₁, hi₁⟩, hey₁, hL₁⟩ ⟨-, hrb₂, ⟨i₂, hi₂⟩, -, -⟩ himg
    obtain ⟨hm₁, hs₁, hv₁⟩ := sr2hp2g_lay_spec p G hG pc₁ k₁
    obtain ⟨hm₂, hs₂, hv₂⟩ := sr2hp2g_lay_spec p G hG pc₂ k₂
    simp only [sr2hpfCellImg, Sr2hm2Lay.piece, Sr2hp2Geo.sr2hp2gLy, sr2hp2Layout, Sr2hp2Geo.pcRec, Sr2hpGeo.binRec, Sr2hpGeo.subOf, Prod.mk.injEq] at hrb₁ hrb₂ hi₁ hi₂ hey₁ hL₁ himg
    obtain ⟨hrd, hpool, hdon, hj⟩ := himg
    subst hrd
    have hz : ((G.sr2hp2gLays pc₁).get k₁).2.2 = ((G.sr2hp2gLays pc₂).get k₂).2.2 :=
      Prod.ext (Prod.ext (by rw [hv₁, hv₂, ← hrb₁, ← hrb₂]) hpool)
        (Prod.ext hdon (by rw [← hs₁, ← hs₂, hj]))
    have hc := hG.hcovInj ⟨pc₁, (((G.sr2hp2gLays pc₁).get k₁).1, ((G.sr2hp2gLays pc₁).get k₁).2.1)⟩
      ⟨pc₂, (((G.sr2hp2gLays pc₂).get k₂).1, ((G.sr2hp2gLays pc₂).get k₂).2.1)⟩
      ((G.sr2hp2gLays pc₁).get k₁).2.2 i₁ i₂ rd₁ (G.sr2hp2g_get_mem pc₁ k₁)
      (hz ▸ G.sr2hp2g_get_mem pc₂ k₂) hj (by rw [hrb₁, hv₁]) hi₁ hi₂ hey₁ (hL _ _ hL₁).2
    obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 hc
    have hpair := eq_of_heq hh
    have hk : (G.sr2hp2gLays pc₁).get k₁ = (G.sr2hp2gLays pc₁).get k₂ :=
      Prod.ext (Prod.mk.inj hpair).1 (Prod.ext (Prod.mk.inj hpair).2 hz)
    obtain rfl := ((G.sr2hp2g_lays_nodup pc₁ (hG.hlayNodup pc₁)).get_inj_iff).1 hk
    have ha : a₁ = a₂ := Fin.ext (by have := a₁.2; have := a₂.2; simp only [Sr2hm2Lay.piece, Sr2hp2Geo.sr2hp2gLy, sr2hp2Layout, Sr2hp2Geo.pcRec, Sr2hpGeo.binRec, Sr2hpGeo.subOf] at *; omega)
    have hb : b₁ = b₂ := Fin.ext (by have := b₁.2; have := b₂.2; simp only [Sr2hm2Lay.piece, Sr2hp2Geo.sr2hp2gLy, sr2hp2Layout, Sr2hp2Geo.pcRec, Sr2hpGeo.binRec, Sr2hpGeo.subOf] at *; omega)
    subst ha hb
    rfl
  · -- hsurj
    rintro r a ⟨v', j⟩ τ hQ hey hne hacc
    obtain ⟨hkeep, hroot⟩ := hL v' j hne
    simp only [sr2hprQ, decide_eq_true_eq] at hQ
    obtain ⟨q, hq1, hq2⟩ := hQ
    have hRb : G.base.outerOf (E.readBlk r, a) = b := by
      have := G.base.sr2hpg_get_mem b q
      have hq1' : ((G.base.qList b).get q).1 = r := hq1
      have hq2' : ((G.base.qList b).get q).2 = a := hq2
      rw [hq1', hq2'] at this; exact this
    obtain ⟨pc, r', j', i', hRD, hJ, hI⟩ := hG.hcovEx b (E.readBlk r, a) (v', G.base.sub j)
      j (E.readI r) r hRb hkeep rfl ⟨τ, hacc⟩ hroot hey rfl rfl
    have hact : ((E.readBlk r, a), (v', G.base.sub j)) ∈ G.pcAct pc r' j' := by
      unfold Sr2hp2Geo.pcAct
      exact List.mem_filter.2 ⟨hRD, decide_eq_true (by rw [hJ])⟩
    obtain ⟨k, hk⟩ := List.get_of_mem ((G.sr2hp2g_mem_lays pc r' j' _).2 hact)
    have hv := hG.hlayV pc r' _ hRD
    have hbk : sr2hp2gBinOf p G Ad ⟨pc, k⟩ = b := by
      simp only [sr2hp2gBinOf]; rw [hk]; exact hRb
    refine ⟨(⟨⟨⟨pc, k⟩, hbk⟩, (⟨0, Nat.one_pos⟩, ⟨0, Nat.one_pos⟩)⟩, r),
      ⟨rfl, ?_, ⟨i', ?_⟩, ?_, ?_⟩, ?_⟩
    · simp only [Sr2hm2Lay.piece, Sr2hp2Geo.sr2hp2gLy, sr2hp2Layout, Sr2hp2Geo.pcRec, Sr2hpGeo.binRec, Sr2hpGeo.subOf]; rw [hk]; exact hv
    · simp only [Sr2hm2Lay.piece, Sr2hp2Geo.sr2hp2gLy, sr2hp2Layout, Sr2hp2Geo.pcRec, Sr2hpGeo.binRec, Sr2hpGeo.subOf]; exact hI
    · simp only [Sr2hm2Lay.piece, Sr2hp2Geo.sr2hp2gLy, sr2hp2Layout, Sr2hp2Geo.pcRec, Sr2hpGeo.binRec, Sr2hpGeo.subOf]; rw [hk]; simp only [hJ]; exact hey
    · simp only [Sr2hm2Lay.piece, Sr2hp2Geo.sr2hp2gLy, sr2hp2Layout, Sr2hp2Geo.pcRec, Sr2hpGeo.binRec, Sr2hpGeo.subOf]; rw [hk]; simp only [hJ]; exact hne
    · simp only [sr2hpfCellImg, Sr2hm2Lay.piece, Sr2hp2Geo.sr2hp2gLy, sr2hp2Layout, Sr2hp2Geo.pcRec, Sr2hpGeo.binRec, Sr2hpGeo.subOf]; rw [hk]; simp only [hJ]

theorem sr2hp2g_hkeep (hG : G.Ok p) (x : Σ pc : Fin G.nPc, Fin (G.sr2hp2gLy p Ad pc).nLay) :
    ((sr2hp2Layout p G Ad).bins (sr2hp2gBinOf p G Ad x)).outerOf
        ((G.sr2hp2gLy p Ad x.1).don x.2,
          (sr2hp2Layout p G Ad).sp.sub ((G.pcRec p Ad x.1).jMap ((G.sr2hp2gLy p Ad x.1).col x.2))) =
      ((sr2hp2Layout p G Ad).bins (sr2hp2gBinOf p G Ad x)).ob := by
  obtain ⟨pc, k⟩ := x
  obtain ⟨hm, hs, -⟩ := sr2hp2g_lay_spec p G hG pc k
  simp only [Sr2hp2Geo.sr2hp2gLy, sr2hp2Layout, Sr2hp2Geo.pcRec, Sr2hpGeo.binRec, Sr2hpGeo.subOf, sr2hp2gBinOf]
  rw [hs]
  exact hG.hlayD pc _ _ hm

end Part

/-! ## 4. `BinGeom` -/

section Main

variable {E : Sr2PlanEnv} {nPools : ℕ} (p : ℕ → Fin nPools) (G : Sr2hp2Geo E nPools)
  (Ad : Sr2hp2Addr E G)

/-- **`sr2hp2g_geom`.** The merged plan of a geometry satisfying `Sr2hp2Geo.Ok` has the bin
geometry and `PiecesSem`. -/
theorem sr2hp2g_geom_main (hG : G.Ok p)
    (hreadE : ∀ r, (rootInstOfListInst E.x E.w).E (E.readBlk r) (E.readI r) = {E.readD r}) :
    (sr2hp2Layout p G Ad).BinGeom ∧ (sr2hp2Layout p G Ad).PiecesSem := by
  refine ⟨?_, sr2hp2Layout_piecesSem p G Ad⟩
  refine ⟨fun j => hG.hsub j, fun r s => sr2hpg_exists_unique p G.base Ad.base r s,
    fun b q => sr2hpg_keep p G.base Ad.base b q, G.base.X, G.base.K, G.base.U, G.base.V,
    G.base.Inv, G.base.Lbl, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, G.base.A, G.base.toPhys, fun b => hG.hframe b, ?_⟩
  exact sr2hm2_fgn_eq (sr2hp2Layout p G Ad) G.base.A G.base.toPhys (G.sr2hp2gLy p Ad)
    (G.sr2hp2g_exact p Ad) (fun _ _ _ => rfl) (sr2hp2gBinOf p G Ad) (sr2hp2g_hkeep p G Ad hG)
    (fun b => sr2hp2g_partition p G Ad hG b) hreadE (fun b => sr2hpg_qinj p G.base Ad.base b)

end Main

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2hp2g_geom_done` (`ModSr2Hub2GeomDone`)
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2hp2g_geom_done : stub_pi% @sr2hp2g_geom.stmt := @sr2hp2g_geom_main

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign: the planner split into math half and RAM half (`ModSr2Hub2PlanRStubs`)

Prefix `sr2h2r`. The merged analogue of `ModSr2HubPlanStubs4` (`sr2hpS_plan`, `sr2hb_plan_done`).

```
sr2h2r_plan_of     (this file, proved glue)  Math rg Q → Ram rg Q → type_of% @sr2hb2_plan
├ Sr2hp2Math rg Q  math half (interface owner): every selection `S` with `Q S orig` and
│                  `p = orig ∘ sub` has `(S.geo2 …).Ok p`, `BinScale`, `DebCert`
│                  for a selection `S` with `Q S orig`
└ sr2hp2g_geom_done  (ModSr2Hub2GeomDone): Ok → BinGeom ∧ PiecesSem
```

`Q` is the selection clause. It is a parameter so this glue does not depend on where the merged
clause lives. The agreed instance is `Sr2hpySel.OK2` (ModSr2Hub2SelOK, interface owner):
`S.OK orig ∧ Sr2h2sPhase S orig`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

/-- A selection clause: a predicate on selections `S` with original-pool maps `orig`. -/
abbrev Sr2h2rSelPred (rg : Sr2hpRootGeo) : Type :=
  ∀ {E : Sr2PlanEnv} {M nPools : ℕ} (S : Sr2hpySel E rg M), (Fin S.nSub → Fin nPools) → Prop

/-- **Math half** over merged pieces: every selection satisfying `Q` whose sub-pools refine the
input pools gives the merged geometry hypotheses, the bin scale and the debit certificate. -/
def Sr2hp2Math (rg : Sr2hpRootGeo) (Q : Sr2h2rSelPred rg) : Prop :=
  ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ kS N1 : ℕ, ∀ (N0 kThreshNum : ℕ) (planNeed : List ℕ → Need)
    (E : Sr2PlanEnv), N1 ≤ N0 → 16 ≤ N0 → Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E rg M) (orig : Fin S.nSub → Fin nPools)
      (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ)),
      Q S orig → (∀ j : Fin E.x.n, p j.val = orig (S.sub j)) →
      (S.geo2 orig S.Fr.ξ).Ok p ∧ (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).BinScale M kS ∧
        (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).DebCert kS

/-- Output of the RAM half: the fields of `Sr2HubPlanOut2` without `kS`; the planner writes the
merged plan of a selection satisfying `Q`. -/
structure Sr2hp2RamOut (rg : Sr2hpRootGeo) (Q : Sr2h2rSelPred rg)
    (binCode pieceCode : ℕ → ℕ → List Stmt) (binEntry pieceEntry M : ℕ) (T_IP : List ℕ → ℕ)
    (need_IP : List ℕ → Need) (N0c : ℕ) (stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ)
    (needC : List ℕ → Need) where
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
        (fun rB μ1 => ∃ (S : Sr2hpySel E rg M) (orig : Fin S.nSub → Fin nPools)
          (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ)),
          Q S orig ∧ (∀ j : Fin E.x.n, p j.val = orig (S.sub j)) ∧
          (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).POOL_IN = POOL_IN ∧
          rB = ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).nBin : ℤ) ∧
          (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).Placed ∧
          (∀ b, ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).bins b).Ok need_IP d) ∧
          (∀ pc, ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).Ok N0c needC d) ∧
          (∀ a, a < sr2hbTallyLo E → (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).img a = μ a) ∧
          Sr2PlanMem E nPools (sr2hbAux E (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).AUX_END
            (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).img) μ 0 0 μ1)

/-- **RAM half** over merged pieces at a root geometry map and selection clause (same
hypotheses as `sr2hb2_plan`). -/
def Sr2hp2Ram (rg : Sr2hpRootGeo) (Q : Sr2h2rSelPred rg) : Prop :=
  ∀ (binCode pieceCode : ℕ → ℕ → List Stmt) (binEntry pieceEntry M : ℕ), 10 ^ 98 ≤ M →
    ∀ (P_IP : Program) (iIP : ℕ) (T_IP : List ℕ → ℕ) (need_IP : List ℕ → Need),
      SolvesN incProdTask P_IP iIP T_IP need_IP → PolyNeedN need_IP →
    ∀ (Pc : Program) (ic N0c : ℕ) (stepsC : ℕ → Fin 6 → ℕ → ℕ → ℕ) (needC : List ℕ → Need),
      SrChildSolves2 (fun _ => True) N0c Pc ic stepsC needC → PolyNeedN needC →
      Sr2PrimaryPriceOK → Sr2RootChargeOK →
      (∀ (f : Fin 6) (x : ℚ), srInFamInterval2 f x → srC2 * srFamOrder2 f x < srP2) →
      (∀ x : ℚ, 0 ≤ x → x ≤ srTail2 →
        ∃ f : Fin 6, srFamChargedL2 f ≤ x ∧ x ≤ srFamStop2 f ∧ srInFamInterval2 f x ∧
          ∀ g : Fin 6, g < f → srFamStop2 g < x) →
      Nonempty (Sr2hp2RamOut rg Q binCode pieceCode binEntry pieceEntry M T_IP need_IP N0c
        stepsC needC)

/-- **`sr2hb2_plan` from the math half and the RAM half** (any root map and selection clause). -/
theorem sr2h2r_plan_of {rg : Sr2hpRootGeo} {Q : Sr2h2rSelPred rg} (hMath : Sr2hp2Math rg Q)
    (hRam : Sr2hp2Ram rg Q) : stub_pi% @sr2hb2_plan.stmt := by
  intro binCode pieceCode binEntry pieceEntry M hM P_IP iIP T_IP need_IP hIP hpIP Pc ic N0c
    stepsC needC hC hpC hPrice hCharge hOrd hCover
  obtain ⟨kS, N1, hK⟩ := hMath M hM
  obtain ⟨H⟩ := hRam binCode pieceCode binEntry pieceEntry M hM P_IP iIP T_IP need_IP hIP hpIP
    Pc ic N0c stepsC needC hC hpC hPrice hCharge hOrd hCover
  refine ⟨{
    N0 := max H.N0 N1, kThreshNum := H.kThreshNum, P_plan := H.P_plan, iPlan := H.iPlan,
    iBins := H.iBins, iDebits := H.iDebits, oBin := H.oBin, oPiece := H.oPiece, iIP := H.iIP,
    ic := H.ic, planNeed := H.planNeed, CP := H.CP, kP := H.kP, eP := H.eP, kS := kS,
    hN0 := le_trans H.hN0 (le_max_left _ _), hkThresh_lo := H.hkThresh_lo,
    hkThresh_hi := H.hkThresh_hi, hPoly := H.hPoly,
    heP := H.heP, hBinsBody := H.hBinsBody, hDebitsBody := H.hDebitsBody, hBinAt := H.hBinAt,
    hPieceAt := H.hPieceAt, hIP := H.hIP, hChild := H.hChild, hPlan := ?_ }⟩
  intro Rext E hOk d nPools POOL_IN p μ hpre hdE
  have hOk' : Sr2PlanEnv.Ok H.N0 H.kThreshNum H.planNeed E :=
    { hOk with hN0 := le_trans (le_max_left _ _) hOk.hN0 }
  obtain ⟨b, hb, he⟩ := H.hPlan Rext E hOk' d nPools POOL_IN p μ hpre hdE
  refine ⟨b, hb, he.mono le_rfl fun σ h => ?_⟩
  obtain ⟨S, orig, Ad, hQ, hsub, hP, hrB, hPl, hbOk, hpOk, hagree, hmem⟩ := h
  obtain ⟨hG, hBS, hDC⟩ := hK (max H.N0 N1) H.kThreshNum H.planNeed E (le_max_right _ _)
    (le_trans H.hN0 (le_max_left _ _)) hOk nPools p S orig Ad hQ hsub
  obtain ⟨hBG, hPS⟩ := sr2hp2g_geom_done p (S.geo2 orig S.Fr.ξ) Ad hG hOk.hreadE
  exact ⟨sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad, hP, hrB, hPl, hBG, hPS, hBS, hDC, hbOk, hpOk,
    hagree, hmem⟩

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
# Hub redesign: the math half `Sr2hp2Math` at the root data (`ModSr2Hub2SelMath`)

Prefix `sr2h2s`. Staging. Glue, merged analogue of `sr2hrm_math` + `sr2hrb_bridge_of`:

`sr2h2s_math : Sr2h2sGeoOK → Sr2hrb2Mom → Sr2hrb2Loc → Sr2hp2Math sr2hrdD.rg (OK2)`.

* test bounds at the selected digits: the root means (`sr2hrd_means_of`, proved) and `OK.pe`
  (`sr2hrm_test_le`); label validity `sr2hrp_lab`;
* `BinScale`: the bins of the merged plan are those of the old plan `S.geo` (same frame), so the
  proved `sr2hrn_binScale_done` applies (`sr2h2sAddr` transports the addresses);
* `DebCert`: parameter clauses (`sr2h2s_par`, from `OK.rparN/rparF/rparTail` and the tail test),
  the moment clause (`Sr2hrb2Mom`) and the local clause (`Sr2hrb2Loc`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

def Sr2h2sGeoOK : Prop :=
  ∀ {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M nPools : ℕ} (S : Sr2hpySel E rg M)
    (orig : Fin S.nSub → Fin nPools) (p : ℕ → Fin nPools), S.OK orig → S.LabOK →
    (∀ j : Fin E.x.n, p j.val = orig (S.sub j)) → (S.geo2 orig S.Fr.ξ).Ok p

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {rg : Sr2hpRootGeo} {M : ℕ} (S : Sr2hpySel E rg M) {nPools : ℕ}
  (orig : Fin S.nSub → Fin nPools)

/-- The old-plan addresses with the merged plan's bin data (no old pieces are used). -/
def sr2h2sAddr (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ)) : Sr2hpAddr E (S.geo orig S.Fr.ξ) where
  ORIG_POOL := Ad.base.ORIG_POOL
  POOL_IN := Ad.base.POOL_IN
  AUX_END := Ad.base.AUX_END
  img := Ad.base.img
  ar := Ad.base.ar
  pc := fun _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- **The merged plan has the old plan's bins.** -/
theorem sr2h2s_binScale_iff (p : ℕ → Fin nPools) (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ))
    (k : ℕ) :
    (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).BinScale M k ↔
      (sr2hpLayout p (S.geo orig S.Fr.ξ) (S.sr2h2sAddr orig Ad)).BinScale M k :=
  Iff.rfl

/-- A merged piece key's tuple has frame pairs (its tag is some layer). -/
theorem sr2h2s_key_rows {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)
    (Fr : Sr2hpxFr E nSub) (lab : Sr2lvtLab E.x.n E.x.n nSub)
    {k : Fin lab.nT × Fin Fr.F.nOut × ℕ × ℕ} (hk : k ∈ sr2hp2cKeys E sub Fr lab) :
    sr2hpcRows E sub Fr lab k.1.val ≠ [] := by
  unfold sr2hp2cKeys at hk
  obtain ⟨τ, -, hτ⟩ := List.mem_flatMap.1 hk
  obtain ⟨cc, -, hcc⟩ := List.mem_flatMap.1 hτ
  obtain ⟨cr, -, hcr⟩ := List.mem_filterMap.1 hcc
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hcr
  unfold sr2hp2cTag at hb
  obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 hb
  have hx' : x ∈ (sr2hp2cRowsK E sub Fr lab τ cr cc).flatMap fun r => r.2 :=
    List.mem_of_mem_head? hx
  obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 hx'
  have hy' := sr2hpc_ch_sub _ _ _ hy
  exact List.ne_nil_of_mem (sr2h2s_rowPcs_mem E sub Fr lab hy' hxy).1

/-- A merged piece's tuple has frame pairs. -/
theorem sr2h2s_rows_ne (q : Fin S.nPc2) :
    sr2hpcRows E S.sub S.Fr S.dat.lab (S.rk2 q).val ≠ [] :=
  sr2h2s_key_rows S.sub S.Fr S.dat.lab (List.get_mem _ _)

end Sr2hpySel

section Par

variable {M : ℕ} {E : Sr2PlanEnv} (S : Sr2hpySel E sr2hrdD.rg M) {nPools : ℕ}
  (orig : Fin S.nSub → Fin nPools)

set_option maxHeartbeats 2000000 in
/-- A merged plan piece carries its tuple's parameters. -/
theorem sr2h2s_pc_eq (p : ℕ → Fin nPools) (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ))
    (pc : Fin (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).nPieces) :
    ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).tail =
        (S.rpar (S.rk2 (sr2hrb2Pc S orig p Ad pc))).tail ∧
      ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).N =
        (S.rpar (S.rk2 (sr2hrb2Pc S orig p Ad pc))).N ∧
      ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).f =
        (S.rpar (S.rk2 (sr2hrb2Pc S orig p Ad pc))).f ∧
      ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).e =
        (S.rpar (S.rk2 (sr2hrb2Pc S orig p Ad pc))).e :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The parameter clauses of `DebCert`** for the merged plan. -/
theorem sr2h2s_par (hS : S.OK orig) (hT : Sr2hrdTB M E S.sub S.srk S.φ) (p : ℕ → Fin nPools)
    (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ)) :
    (∀ pc, ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).tail = false →
      ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).N =
          2 ^ ((Nat.log2 E.x.n * 199401) / 200000) ∧
      srExchRate ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).N
          ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).e =
        srExchRate ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).N
          ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).e ∧
      srFamChargedL2 ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).f ≤
        srExchRate ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).N
          ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).e ∧
      srExchRate ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).N
          ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).e ≤
        srFamStop2 ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).f ∧
      srInFamInterval2 ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).f
        (srExchRate ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).N
          ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).e)) ∧
    (∀ pc, ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).tail = true →
      srTail2 < srExchRate ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).N
          ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).e ∧
      srExchRate ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).N
          ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).e ≤ 1 + 1 / 10 ^ 7) := by
  refine ⟨fun pc ht => ?_, fun pc ht => ?_⟩
  · obtain ⟨eT, eN, eF, eE⟩ := sr2h2s_pc_eq S orig p Ad pc
    rw [eT] at ht
    rw [eN, eF, eE]
    obtain ⟨h1, h2, h3, -⟩ := hS.rparF (S.rk2 (sr2hrb2Pc S orig p Ad pc)) ht
    exact ⟨hS.rparN (S.rk2 (sr2hrb2Pc S orig p Ad pc)), rfl, h1, h2, h3⟩
  · obtain ⟨eT, eN, -, eE⟩ := sr2h2s_pc_eq S orig p Ad pc
    rw [eT] at ht
    rw [eN, eE]
    refine ⟨(hS.rparTail (S.rk2 (sr2hrb2Pc S orig p Ad pc))).1 ht, ?_⟩
    set τ := S.rk2 (sr2hrb2Pc S orig p Ad pc) with hτ
    have hrows : sr2hrdRows E S.sub (S.dat.frame S.sub) S.dat.lab τ.val ≠ [] := by
      rw [← hS.frame, ← sr2hrd_rows_eq]
      exact S.sr2h2s_rows_ne (sr2hrb2Pc S orig p Ad pc)
    have hok := sr2hrd_tb_tail_ok hT S.hn τ.val τ.isLt
    by_contra hx
    exact hok ⟨hrows, ht, not_le.1 hx⟩

end Par

theorem sr2h2s_math (hY : Sr2h2sGeoOK) (hMo : Sr2hrb2Mom) (hLo : Sr2hrb2Loc) :
    Sr2hp2Math sr2hrdD.rg (fun S orig => S.OK2 orig) := by
  intro M hM12
  obtain ⟨kB, NB, hkB⟩ := sr2hrn_binScale_done M hM12
  obtain ⟨kM, NM, hkM⟩ := hMo M hM12
  obtain ⟨kL, NL, hkL⟩ := hLo M hM12
  obtain ⟨N2, hMn⟩ := sr2hrd_means_of (sr2hrh_thr_of sr2hrj_indMeans) sr2hrn_outTh M hM12
  refine ⟨max kB (max kM kL), max (max NB NM) (max NL N2), ?_⟩
  intro N0 kThreshNum planNeed E hN1 hN0 hOk nPools p S orig Ad hQ hsub
  obtain ⟨hS, hPh⟩ := hQ
  have hT : Sr2hrdTB M E S.sub S.srk S.φ := sr2hrm_test_le sr2hrdD S hS
    (hMn N0 kThreshNum planNeed E (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN1)
      hN0 hOk S.nSub S.sub S.srk hS.hpool).1
  have hlab := sr2hrp_lab M hM12 E S orig hS hT
  have hG : (S.geo2 orig S.Fr.ξ).Ok p := hY S orig p hS hlab hsub
  have hG4 := sr2hpy_ok S orig p hS hlab hsub
  have hC : Sr2hrb2Ctx M E p S orig := ⟨hS, hPh, hG, hT⟩
  have hNB : NB ≤ N0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN1
  have hNM : NM ≤ N0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN1
  have hNL : NL ≤ N0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN1
  refine ⟨hG, ?_, ?_⟩
  · exact (S.sr2h2s_binScale_iff orig p Ad _).2
      (hkB (max kB (max kM kL)) (le_max_left _ _) N0 kThreshNum planNeed E hNB hN0 hOk nPools p
        S orig (S.sr2h2sAddr orig Ad) ⟨hS, hG4, hT⟩)
  · obtain ⟨hp1, hp2⟩ := sr2h2s_par S orig hS hT p Ad
    refine ⟨fun pc => S.rc (S.rk2 (sr2hrb2Pc S orig p Ad pc)),
      fun pc => srExchRate ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).N
        ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).e, hp1, hp2, ?_, ?_⟩
    · exact hkM (max kB (max kM kL)) (le_trans (le_max_left _ _) (le_max_right _ _)) N0
        kThreshNum planNeed E hNM hN0 hOk nPools p S orig Ad hC
    · exact hkL (max kB (max kM kL)) (le_trans (le_max_right _ _) (le_max_right _ _)) N0
        kThreshNum planNeed E hNL hN0 hOk nPools p S orig Ad hC

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
```
sr2pl_planner_final                 (ModSr2Hub2Final) := sr2pl_planner_done2 (ModSr2Hub2Parts)
├ sr2hb2_binLib_done, sr2hb2_debitsRate_done        proved
└ sr2hb2_plan_done                  (ModSr2Hub2Final) := sr2h2r_plan_of Math Ram
  ├ sr2h2s_math (ModSr2Hub2SelMath) Sr2h2sGeoOK → Mom → Loc → Sr2hp2Math sr2hrdD.rg OK2
  │ ├ sr2h2y_ok_done                proved (ModSr2Hub2SelGeo)
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
/-- **Stub: the moment clause** of the merged debit certificate. -/
def sr2h2f_mom.stmt (_ : Sr2hrb2Mom) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub: the local-steps clause** of the merged debit certificate. -/
def sr2h2f_loc.stmt (_ : Sr2hrb2Loc) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub: the planner RAM half** at the root data, with the merged selection rule `OK2`. -/
def sr2h2f_ram.stmt (_ : Sr2hp2Ram sr2hrdD.rg (fun S orig => S.OK2 orig)) :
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
# Hub redesign planner: the installed donor records of a merged piece (`ModSr2Hub2PlanRRec`)

Prefix `sr2h2r`. Math only. The planner materializes a merged piece (`Sr2hp2Geo.pcRec`) by
generating one **record** `(slot, key, pool)` per installed donor record:
* `slot = r'·J + j'` (the child cell `(r', j')`, row-major);
* `key = (l + pcSh x).val` for a layer `x ∈ pcAct r' j'` and a donor key
  `l ∈ root.L (x.D.1, jMap j')`;
* `pool = orig (x.R.2)`, the receiving pool.

It then sorts the records and groups them by `(slot, key)`. This file proves that the records
determine the merged child exactly:
* `sr2h2r_cell_filter`: the records of slot `r'·J + j'` are those of cell `(r', j')`;
* `sr2h2r_cell_pre`: in a cell, the pools of the records with key `d.val` are `pcPre r' j' d`;
* `sr2h2r_cell_mem`: a key occurs in a cell iff it lies in `pcE r' j'`;
* `sr2h2r_recs_card`: there are `pcNPre` records.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)

/-- The records of cell `(r', j')`: `(slot, key, pool)`. -/
def pcCellRecs (r' : Fin (G.pcs pc).rows.length) (j' : Fin (G.pcs pc).cols.length) :
    Multiset (ℕ × ℕ × ℕ) :=
  ((G.pcAct pc r' j' : List G.Lay) : Multiset G.Lay).bind fun x =>
    ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).val.map fun l =>
      (r'.val * (G.pcs pc).cols.length + j'.val, (l + G.pcSh pc x).val, (G.base.orig x.1.2).val)

/-- All records of the piece. -/
def pcRecs : Multiset (ℕ × ℕ × ℕ) :=
  (Finset.univ : Finset (Fin (G.pcs pc).rows.length × Fin (G.pcs pc).cols.length)).val.bind
    fun c => G.pcCellRecs pc c.1 c.2

theorem sr2h2r_slot_inj {J : ℕ} {r₁ r₂ j₁ j₂ : ℕ} (h₁ : j₁ < J) (h₂ : j₂ < J)
    (h : r₁ * J + j₁ = r₂ * J + j₂) : r₁ = r₂ ∧ j₁ = j₂ := by
  have hJ : 0 < J := lt_of_le_of_lt (Nat.zero_le _) h₁
  have e1 : (r₁ * J + j₁) / J = r₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hJ, Nat.div_eq_of_lt h₁, Nat.zero_add]
  have e2 : (r₂ * J + j₂) / J = r₂ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hJ, Nat.div_eq_of_lt h₂, Nat.zero_add]
  have hr : r₁ = r₂ := by rw [← e1, ← e2, h]
  subst hr
  exact ⟨rfl, by omega⟩

/-- Every record of cell `(r', j')` has slot `r'·J + j'`, key `< 2^w` and pool `< nPools`. -/
theorem sr2h2r_cell_rec {r' : Fin (G.pcs pc).rows.length} {j' : Fin (G.pcs pc).cols.length}
    {t : ℕ × ℕ × ℕ} (ht : t ∈ G.pcCellRecs pc r' j') :
    t.1 = r'.val * (G.pcs pc).cols.length + j'.val ∧ t.2.1 < 2 ^ E.w ∧ t.2.2 < nPools := by
  simp only [pcCellRecs, Multiset.mem_bind, Multiset.mem_map, Finset.mem_val] at ht
  obtain ⟨x, -, l, -, rfl⟩ := ht
  exact ⟨rfl, ZMod.val_lt _, Fin.isLt _⟩

/-- A record of the piece lies in some cell. -/
theorem sr2h2r_rec_cell {t : ℕ × ℕ × ℕ} (ht : t ∈ G.pcRecs pc) :
    ∃ (r' : Fin (G.pcs pc).rows.length) (j' : Fin (G.pcs pc).cols.length),
      t ∈ G.pcCellRecs pc r' j' := by
  simp only [pcRecs, Multiset.mem_bind] at ht
  obtain ⟨c, -, hc⟩ := ht
  exact ⟨c.1, c.2, hc⟩

/-- Slots, keys and pools of the records are bounded. -/
theorem sr2h2r_rec_bounds {t : ℕ × ℕ × ℕ} (ht : t ∈ G.pcRecs pc) :
    t.1 < (G.pcs pc).rows.length * (G.pcs pc).cols.length ∧ t.2.1 < 2 ^ E.w ∧ t.2.2 < nPools := by
  obtain ⟨r', j', h⟩ := G.sr2h2r_rec_cell pc ht
  obtain ⟨h1, h2, h3⟩ := G.sr2h2r_cell_rec pc h
  refine ⟨?_, h2, h3⟩
  rw [h1]
  have := r'.isLt; have := j'.isLt
  calc r'.val * (G.pcs pc).cols.length + j'.val
      < r'.val * (G.pcs pc).cols.length + (G.pcs pc).cols.length := by omega
    _ = (r'.val + 1) * (G.pcs pc).cols.length := by ring
    _ ≤ (G.pcs pc).rows.length * (G.pcs pc).cols.length := Nat.mul_le_mul_right _ (by omega)

/-- **The records of slot `r'·J + j'` are those of cell `(r', j')`.** -/
theorem sr2h2r_cell_filter (r' : Fin (G.pcs pc).rows.length) (j' : Fin (G.pcs pc).cols.length) :
    (G.pcRecs pc).filter (fun t => t.1 = r'.val * (G.pcs pc).cols.length + j'.val) =
      G.pcCellRecs pc r' j' := by
  classical
  unfold pcRecs
  rw [Multiset.filter_bind]
  have hcell : ∀ c : Fin (G.pcs pc).rows.length × Fin (G.pcs pc).cols.length,
      (G.pcCellRecs pc c.1 c.2).filter
          (fun t => t.1 = r'.val * (G.pcs pc).cols.length + j'.val) =
        if c = (r', j') then G.pcCellRecs pc r' j' else 0 := by
    intro c
    split_ifs with h
    · subst h
      exact Multiset.filter_eq_self.2 fun t ht => (G.sr2h2r_cell_rec pc ht).1
    · refine Multiset.filter_eq_nil.2 fun t ht heq => h ?_
      have h1 := (G.sr2h2r_cell_rec pc ht).1
      rw [h1] at heq
      obtain ⟨e1, e2⟩ := sr2h2r_slot_inj c.2.isLt j'.isLt heq
      exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  simp only [hcell]
  rw [Multiset.bind, Multiset.join]
  change ∑ c : Fin (G.pcs pc).rows.length × Fin (G.pcs pc).cols.length,
    (if c = (r', j') then G.pcCellRecs pc r' j' else 0) = _
  simp

/-- **Pools of a key in a cell**: the pools of the records of cell `(r', j')` with key `d.val`
are `pcPre r' j' d`. -/
theorem sr2h2r_cell_pre (r' : Fin (G.pcs pc).rows.length) (j' : Fin (G.pcs pc).cols.length)
    (d : ZMod (2 ^ E.w)) :
    ((G.pcCellRecs pc r' j').filter (fun t => t.2.1 = d.val)).map (fun t => t.2.2) =
      (G.pcPre pc r' j' d).map (fun a => a.val) := by
  classical
  unfold pcCellRecs pcPre
  rw [Multiset.filter_bind, Multiset.map_bind, Multiset.map_bind]
  refine Multiset.bind_congr fun x _ => ?_
  rw [Multiset.filter_map, Multiset.map_map, Multiset.map_map, Finset.filter_val]
  congr 1
  refine Multiset.filter_congr fun l _ => ?_
  simp only [Function.comp]
  exact ⟨fun h => ZMod.val_injective _ h, fun h => by rw [h]⟩

/-- **Keys of a cell**: some record of cell `(r', j')` has key `d.val` iff `d ∈ pcE r' j'`. -/
theorem sr2h2r_cell_mem (r' : Fin (G.pcs pc).rows.length) (j' : Fin (G.pcs pc).cols.length)
    (d : ZMod (2 ^ E.w)) :
    (∃ t ∈ G.pcCellRecs pc r' j', t.2.1 = d.val) ↔ d ∈ G.pcE pc r' j' := by
  classical
  rw [G.pcPre_iff pc r' j' d]
  have h := G.sr2h2r_cell_pre pc r' j' d
  constructor
  · rintro ⟨t, ht, hk⟩ h0
    have hm : t.2.2 ∈ ((G.pcCellRecs pc r' j').filter (fun t => t.2.1 = d.val)).map
        (fun t => t.2.2) := Multiset.mem_map.2 ⟨t, Multiset.mem_filter.2 ⟨ht, hk⟩, rfl⟩
    rw [h, h0] at hm
    simp at hm
  · intro hne
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have hm : a.val ∈ (G.pcPre pc r' j' d).map (fun a => a.val) := Multiset.mem_map_of_mem _ ha
    rw [← h] at hm
    obtain ⟨t, ht, -⟩ := Multiset.mem_map.1 hm
    exact ⟨t, (Multiset.mem_filter.1 ht).1, (Multiset.mem_filter.1 ht).2⟩

/-- **Number of records** = `pcNPre`. -/
theorem sr2h2r_recs_card : Multiset.card (G.pcRecs pc) = G.pcNPre pc := by
  classical
  unfold pcRecs pcNPre
  rw [Multiset.card_bind]
  change ∑ c : Fin (G.pcs pc).rows.length × Fin (G.pcs pc).cols.length,
    Multiset.card (G.pcCellRecs pc c.1 c.2) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun j' _ => ?_
  unfold pcCellRecs
  rw [Multiset.card_bind, Multiset.map_coe, Multiset.sum_coe]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp [Function.comp]

end Sr2hp2Geo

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
# Hub redesign planner: the merged `E` side from the sorted records (`ModSr2Hub2PlanRGrp`)

Prefix `sr2h2r`. Math only. The records `pcRecs` (ModSr2Hub2PlanRRec), sorted, are a sequence
`(z i, pl i)` for `i < m` with `z = slot·W + key` (`W = 2^w`) nondecreasing (`Sr2h2rSrt`). The
groups of equal `z` are the merged child's `E` entries (`sr2lkrtZl z m g`, `g < |D|`, the
distinct values in increasing order). This file defines the CSR functions read off the groups:
* `cOff s` = number of groups with slot `< s` (the cell offsets, `E_COFF`), `eOff v = cOff (v·J)`;
* `eI g = slot % J`, `eD g = key` of group `g`; `preOff g` = first record of group `g`;
and proves the `SrListCsr` facts of the `E` side (`sound`, `nodup`, `complete`), the cell facts
of `CellMem`, the pool multisets of `PreMem` and the sizes.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The `z` value `slot·W + key` of a record. -/
def sr2h2rRecZ (w : ℕ) (t : ℕ × ℕ × ℕ) : ℤ := ((t.1 * 2 ^ w + t.2.1 : ℕ) : ℤ)

/-- Number of groups with slot `< s`. -/
def sr2h2rCOff (w m : ℕ) (z : ℕ → ℤ) (s : ℕ) : ℕ :=
  ((sr2lkrtD z m).filter (· < ((s * 2 ^ w : ℕ) : ℤ))).card

/-- Key of group `g`. -/
def sr2h2rED (w m : ℕ) (z : ℕ → ℤ) (g : ℕ) : ZMod (2 ^ w) :=
  (((sr2lkrtZl z m g).toNat % 2 ^ w : ℕ) : ZMod (2 ^ w))

/-- First record of group `g` (`m` past the last group). -/
def sr2h2rPreO (m : ℕ) (z : ℕ → ℤ) (g : ℕ) : ℕ :=
  if g < (sr2lkrtD z m).card then sr2lkrtLtCnt z m (sr2lkrtZl z m g) else m

/-! ### Decoding a record's `z` -/

theorem sr2h2r_recZ_div {w : ℕ} {t : ℕ × ℕ × ℕ} (hk : t.2.1 < 2 ^ w) :
    (sr2h2rRecZ w t).toNat / 2 ^ w = t.1 ∧ (sr2h2rRecZ w t).toNat % 2 ^ w = t.2.1 := by
  unfold sr2h2rRecZ
  rw [Int.toNat_natCast]
  have hW : 0 < 2 ^ w := by positivity
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hk, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]


namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)


/-- **Sorted records**: `(z i, pl i)` for `i < m` is a nondecreasing enumeration (in `z`) of
the records `(recZ t, pool t)`. -/
structure Sr2h2rSrt (m : ℕ) (z : ℕ → ℤ) (pl : ℕ → ℕ) : Prop where
  mono : Sr2lkrtMono z m
  perm : (((List.range m).map fun i => (z i, pl i) : List (ℤ × ℕ)) : Multiset (ℤ × ℕ)) =
    (G.pcRecs pc).map fun t => (sr2h2rRecZ E.w t, t.2.2)

section Srt

variable {G pc} {m : ℕ} {z : ℕ → ℤ} {pl : ℕ → ℕ} (hS : G.Sr2h2rSrt pc m z pl)
include hS

theorem sr2h2r_srt_card : m = G.pcNPre pc := by
  have h := congrArg Multiset.card hS.perm
  simp only [Multiset.coe_card, List.length_map, List.length_range, Multiset.card_map] at h
  rw [h, G.sr2h2r_recs_card pc]

/-- An index of the sorted sequence comes from a record. -/
theorem sr2h2r_srt_rec {i : ℕ} (hi : i < m) :
    ∃ t ∈ G.pcRecs pc, sr2h2rRecZ E.w t = z i ∧ t.2.2 = pl i := by
  have hm : (z i, pl i) ∈ (((List.range m).map fun i => (z i, pl i) : List (ℤ × ℕ)) :
      Multiset (ℤ × ℕ)) := Multiset.mem_coe.2 (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  rw [hS.perm] at hm
  obtain ⟨t, ht, e⟩ := Multiset.mem_map.1 hm
  exact ⟨t, ht, (Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2⟩

/-- A record occurs in the sorted sequence. -/
theorem sr2h2r_rec_srt {t : ℕ × ℕ × ℕ} (ht : t ∈ G.pcRecs pc) :
    ∃ i < m, z i = sr2h2rRecZ E.w t ∧ pl i = t.2.2 := by
  have hm : (sr2h2rRecZ E.w t, t.2.2) ∈ (G.pcRecs pc).map fun t => (sr2h2rRecZ E.w t, t.2.2) :=
    Multiset.mem_map.2 ⟨t, ht, rfl⟩
  rw [← hS.perm] at hm
  obtain ⟨i, hi, e⟩ := List.mem_map.1 (Multiset.mem_coe.1 hm)
  exact ⟨i, List.mem_range.1 hi, (Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2⟩

/-- Distinct `z` values are the `z` values of records. -/
theorem sr2h2r_mem_D {u : ℤ} : u ∈ sr2lkrtD z m ↔ ∃ t ∈ G.pcRecs pc, sr2h2rRecZ E.w t = u := by
  rw [sr2lkrt_mem_D]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨t, ht, e, -⟩ := sr2h2r_srt_rec hS hi
    exact ⟨t, ht, e⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨i, hi, e, -⟩ := sr2h2r_rec_srt hS ht
    exact ⟨i, hi, e⟩

end Srt

/-! ### The CSR functions -/

section Csr

variable (m : ℕ) (z : ℕ → ℤ)

/-- Row offsets: groups of rows `< v`. -/
def grpEOff (v : ℕ) : ℕ := sr2h2rCOff E.w m z (v * (G.pcs pc).cols.length)

/-- Column of group `g`. -/
def grpEI (hJ : 0 < (G.pcs pc).cols.length) (g : ℕ) : Fin (G.pcs pc).cols.length :=
  ⟨((sr2lkrtZl z m g).toNat / 2 ^ E.w) % (G.pcs pc).cols.length, Nat.mod_lt _ hJ⟩


end Csr

section Facts

variable {G pc} {m : ℕ} {z : ℕ → ℤ} {pl : ℕ → ℕ} (hS : G.Sr2h2rSrt pc m z pl)
include hS

/-- The group `g` as a record. -/
theorem sr2h2r_grp_rec {g : ℕ} (hg : g < (sr2lkrtD z m).card) :
    ∃ t ∈ G.pcRecs pc, sr2h2rRecZ E.w t = sr2lkrtZl z m g :=
  (sr2h2r_mem_D hS).1 (sr2lkrt_zl_mem hg)

/-- **Rank**: `cOff s ≤ g ↔ s·W ≤ zl g` for a group `g`. -/
theorem sr2h2r_cOff_le {g : ℕ} (hg : g < (sr2lkrtD z m).card) (s : ℕ) :
    sr2h2rCOff E.w m z s ≤ g ↔ ((s * 2 ^ E.w : ℕ) : ℤ) ≤ sr2lkrtZl z m g := by
  unfold sr2h2rCOff
  rw [sr2lkrt_D_filter_card]
  have h := sr2lkrt_lt_iff_cnt (sr2lkrt_zl_mono (z := z) (m := m)) ((s * 2 ^ E.w : ℕ) : ℤ) hg
  constructor
  · intro hle; by_contra hc; push Not at hc; have := h.1 hc; omega
  · intro hle; by_contra hc; push Not at hc; have := h.2 hc; omega

theorem sr2h2r_cOff_mono {s s' : ℕ} (h : s ≤ s') : sr2h2rCOff E.w m z s ≤ sr2h2rCOff E.w m z s' := by
  unfold sr2h2rCOff
  have : ((s * 2 ^ E.w : ℕ) : ℤ) ≤ ((s' * 2 ^ E.w : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right _ h
  refine card_le_card fun u hu => ?_
  simp only [mem_filter] at hu ⊢
  exact ⟨hu.1, lt_of_lt_of_le hu.2 this⟩

theorem sr2h2r_cOff_zero : sr2h2rCOff E.w m z 0 = 0 := by
  unfold sr2h2rCOff
  rw [card_eq_zero, filter_eq_empty_iff]
  intro u hu
  obtain ⟨t, -, rfl⟩ := (sr2h2r_mem_D hS).1 hu
  simp only [sr2h2rRecZ, not_lt]; simp; positivity

theorem sr2h2r_cOff_le_card (s : ℕ) : sr2h2rCOff E.w m z s ≤ (sr2lkrtD z m).card :=
  card_filter_le _ _

/-- All groups have slot `< R·J`. -/
theorem sr2h2r_cOff_top :
    sr2h2rCOff E.w m z ((G.pcs pc).rows.length * (G.pcs pc).cols.length) = (sr2lkrtD z m).card := by
  unfold sr2h2rCOff
  congr 1
  rw [filter_eq_self]
  intro u hu
  obtain ⟨t, ht, rfl⟩ := (sr2h2r_mem_D hS).1 hu
  obtain ⟨h1, h2, -⟩ := G.sr2h2r_rec_bounds pc ht
  unfold sr2h2rRecZ
  have : t.1 * 2 ^ E.w + t.2.1 < (G.pcs pc).rows.length * (G.pcs pc).cols.length * 2 ^ E.w := by
    calc t.1 * 2 ^ E.w + t.2.1 < t.1 * 2 ^ E.w + 2 ^ E.w := by omega
      _ = (t.1 + 1) * 2 ^ E.w := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  exact_mod_cast this

omit hS in
/-- `aW ≤ slot·W + key < bW ↔ a ≤ slot < b` for `key < W`. -/
theorem sr2h2r_zrange {a b sl k W : ℕ} (hk : k < W) :
    (a * W ≤ sl * W + k ∧ sl * W + k < b * W) ↔ (a ≤ sl ∧ sl < b) := by
  have hW : 0 < W := lt_of_le_of_lt (Nat.zero_le _) hk
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hc; push Not at hc
      have : (sl + 1) * W ≤ a * W := Nat.mul_le_mul_right _ hc
      nlinarith
    · by_contra hc; push Not at hc
      have : b * W ≤ sl * W := Nat.mul_le_mul_right _ hc
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨le_trans (Nat.mul_le_mul_right _ h1) (Nat.le_add_right _ _), ?_⟩
    have : (sl + 1) * W ≤ b * W := Nat.mul_le_mul_right _ h2
    nlinarith

/-- **Groups in a slot range**: `cOff a ≤ g < cOff b` iff group `g`'s record has slot in
`[a, b)`. -/
theorem sr2h2r_grp_range {g a b : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ G.pcRecs pc)
    (htg : sr2h2rRecZ E.w t = sr2lkrtZl z m g) (hg : g < (sr2lkrtD z m).card) :
    (sr2h2rCOff E.w m z a ≤ g ∧ g < sr2h2rCOff E.w m z b) ↔ (a ≤ t.1 ∧ t.1 < b) := by
  rw [sr2h2r_cOff_le hS hg, ← not_le, sr2h2r_cOff_le hS hg, ← htg, not_le]
  obtain ⟨-, hk, -⟩ := G.sr2h2r_rec_bounds pc ht
  unfold sr2h2rRecZ
  rw [Int.ofNat_le, Int.ofNat_lt]
  exact sr2h2r_zrange hk

/-- **Decoding a group**: its record lies in a cell `(r', j')`; its column is `j'` and its key
is the record's key. -/
theorem sr2h2r_grp_decode (hJ : 0 < (G.pcs pc).cols.length) {g : ℕ}
    (hg : g < (sr2lkrtD z m).card) :
    ∃ (r' : Fin (G.pcs pc).rows.length) (j' : Fin (G.pcs pc).cols.length) (t : ℕ × ℕ × ℕ),
      t ∈ G.pcCellRecs pc r' j' ∧ t ∈ G.pcRecs pc ∧ sr2h2rRecZ E.w t = sr2lkrtZl z m g ∧
      t.1 = r'.val * (G.pcs pc).cols.length + j'.val ∧
      G.grpEI pc m z hJ g = j' ∧ sr2h2rED E.w m z g = (t.2.1 : ZMod (2 ^ E.w)) ∧
      ((t.2.1 : ZMod (2 ^ E.w))).val = t.2.1 := by
  obtain ⟨t, ht, htg⟩ := sr2h2r_grp_rec hS hg
  obtain ⟨r', j', hc⟩ := G.sr2h2r_rec_cell pc ht
  obtain ⟨h1, hk, -⟩ := G.sr2h2r_cell_rec pc hc
  obtain ⟨d1, d2⟩ := sr2h2r_recZ_div hk
  refine ⟨r', j', t, hc, ht, htg, h1, ?_, ?_, ZMod.val_natCast_of_lt hk⟩
  · apply Fin.ext
    simp only [grpEI, ← htg, d1, h1]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j'.isLt]
  · simp only [sr2h2rED, ← htg, d2]

/-- Group `g` lies in row `v` iff its record's row is `v`. -/
theorem sr2h2r_grp_row {g : ℕ} {r' : Fin (G.pcs pc).rows.length}
    {j' : Fin (G.pcs pc).cols.length} {t : ℕ × ℕ × ℕ} (ht : t ∈ G.pcRecs pc)
    (htg : sr2h2rRecZ E.w t = sr2lkrtZl z m g) (hg : g < (sr2lkrtD z m).card)
    (h1 : t.1 = r'.val * (G.pcs pc).cols.length + j'.val) (v : ℕ) :
    (G.grpEOff pc m z v ≤ g ∧ g < G.grpEOff pc m z (v + 1)) ↔ r'.val = v := by
  unfold grpEOff
  rw [sr2h2r_grp_range hS ht htg hg, h1]
  have := j'.isLt
  constructor
  · rintro ⟨a1, a2⟩
    have b1 : v ≤ r'.val := by
      by_contra hc; push Not at hc
      have : (r'.val + 1) * (G.pcs pc).cols.length ≤ v * (G.pcs pc).cols.length :=
        Nat.mul_le_mul_right _ hc
      nlinarith
    have b2 : r'.val ≤ v := by
      by_contra hc; push Not at hc
      have : (v + 1) * (G.pcs pc).cols.length ≤ r'.val * (G.pcs pc).cols.length :=
        Nat.mul_le_mul_right _ hc
      omega
    omega
  · rintro rfl
    constructor <;> nlinarith

/-- **`he_sound`.** -/
theorem sr2h2r_e_sound (hJ : 0 < (G.pcs pc).cols.length) (v : Fin (G.pcs pc).rows.length)
    {g : ℕ} (h1 : G.grpEOff pc m z v.val ≤ g) (h2 : g < G.grpEOff pc m z (v.val + 1)) :
    sr2h2rED E.w m z g ∈ G.pcE pc v (G.grpEI pc m z hJ g) := by
  have hg : g < (sr2lkrtD z m).card := lt_of_lt_of_le h2 (sr2h2r_cOff_le_card hS _)
  obtain ⟨r', j', t, hc, ht, htg, hs, hEI, hED, hval⟩ := sr2h2r_grp_decode hS hJ hg
  have hr : r'.val = v.val := (sr2h2r_grp_row hS ht htg hg hs v.val).1 ⟨h1, h2⟩
  have hrv : r' = v := Fin.ext hr
  subst hrv
  rw [hEI, hED]
  exact (G.sr2h2r_cell_mem pc r' j' _).1 ⟨t, hc, hval.symm⟩

/-- **`he_nodup`.** -/
theorem sr2h2r_e_nodup (hJ : 0 < (G.pcs pc).cols.length) (v : Fin (G.pcs pc).rows.length)
    {g₁ g₂ : ℕ} (a1 : G.grpEOff pc m z v.val ≤ g₁) (a2 : g₁ < G.grpEOff pc m z (v.val + 1))
    (b1 : G.grpEOff pc m z v.val ≤ g₂) (b2 : g₂ < G.grpEOff pc m z (v.val + 1))
    (hI : G.grpEI pc m z hJ g₁ = G.grpEI pc m z hJ g₂) (hD : sr2h2rED E.w m z g₁ = sr2h2rED E.w m z g₂) :
    g₁ = g₂ := by
  have hg₁ : g₁ < (sr2lkrtD z m).card := lt_of_lt_of_le a2 (sr2h2r_cOff_le_card hS _)
  have hg₂ : g₂ < (sr2lkrtD z m).card := lt_of_lt_of_le b2 (sr2h2r_cOff_le_card hS _)
  obtain ⟨r₁, j₁, t₁, -, ht₁, htg₁, hs₁, hEI₁, hED₁, hv₁⟩ := sr2h2r_grp_decode hS hJ hg₁
  obtain ⟨r₂, j₂, t₂, -, ht₂, htg₂, hs₂, hEI₂, hED₂, hv₂⟩ := sr2h2r_grp_decode hS hJ hg₂
  have e1 := (sr2h2r_grp_row hS ht₁ htg₁ hg₁ hs₁ v.val).1 ⟨a1, a2⟩
  have e2 := (sr2h2r_grp_row hS ht₂ htg₂ hg₂ hs₂ v.val).1 ⟨b1, b2⟩
  have ej : j₁ = j₂ := by rw [← hEI₁, ← hEI₂, hI]
  have ek : t₁.2.1 = t₂.2.1 := by rw [← hv₁, ← hv₂, ← hED₁, ← hED₂, hD]
  have ez : sr2lkrtZl z m g₁ = sr2lkrtZl z m g₂ := by
    rw [← htg₁, ← htg₂]; unfold sr2h2rRecZ; rw [hs₁, hs₂, e1, e2, ej, ek]
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact absurd ez (ne_of_lt (sr2lkrt_zl_lt h hg₂))
  · exact absurd ez (ne_of_gt (sr2lkrt_zl_lt h hg₁))

/-- **`he_complete`.** -/
theorem sr2h2r_e_complete (hJ : 0 < (G.pcs pc).cols.length) (v : Fin (G.pcs pc).rows.length)
    (i : Fin (G.pcs pc).cols.length) (d : ZMod (2 ^ E.w)) (hd : d ∈ G.pcE pc v i) :
    ∃ g, G.grpEOff pc m z v.val ≤ g ∧ g < G.grpEOff pc m z (v.val + 1) ∧
      G.grpEI pc m z hJ g = i ∧ sr2h2rED E.w m z g = d := by
  obtain ⟨t, hc, hk⟩ := (G.sr2h2r_cell_mem pc v i d).2 hd
  have ht : t ∈ G.pcRecs pc := by
    rw [← G.sr2h2r_cell_filter pc v i] at hc; exact (Multiset.mem_filter.1 hc).1
  obtain ⟨g, hg, hzg⟩ := sr2lkrt_zl_surj ((sr2h2r_mem_D hS).2 ⟨t, ht, rfl⟩)
  obtain ⟨r', j', t', hc', ht', htg', hs', hEI, hED, hval⟩ := sr2h2r_grp_decode hS hJ hg
  obtain ⟨hs, hkt, -⟩ := G.sr2h2r_cell_rec pc hc
  obtain ⟨hkt', -⟩ := (G.sr2h2r_cell_rec pc hc').2
  have hzz : sr2h2rRecZ E.w t' = sr2h2rRecZ E.w t := by rw [htg', hzg]
  have dd := sr2h2r_recZ_div hkt
  have dd' := sr2h2r_recZ_div hkt'
  rw [hzz] at dd'
  have e1 : t'.1 = t.1 := by rw [← dd'.1, dd.1]
  have e2 : t'.2.1 = t.2.1 := by rw [← dd'.2, dd.2]
  rw [hs', hs] at e1
  obtain ⟨er, ej⟩ := sr2h2r_slot_inj j'.isLt i.isLt e1
  have hrv : r' = v := Fin.ext er
  have hji : j' = i := Fin.ext ej
  subst hrv hji
  refine ⟨g, (sr2h2r_grp_row hS ht' htg' hg hs' r'.val).2 rfl |>.1,
    (sr2h2r_grp_row hS ht' htg' hg hs' r'.val).2 rfl |>.2, hEI, ?_⟩
  rw [hED, e2, hk, ZMod.natCast_zmod_val]

/-- **Cells**: a group in cell range `[cOff (v·J + j), cOff (v·J + j + 1))` has column `j`. -/
theorem sr2h2r_cell_col (hJ : 0 < (G.pcs pc).cols.length) (v : Fin (G.pcs pc).rows.length)
    (j : Fin (G.pcs pc).cols.length) {g : ℕ}
    (h1 : sr2h2rCOff E.w m z (v.val * (G.pcs pc).cols.length + j.val) ≤ g)
    (h2 : g < sr2h2rCOff E.w m z (v.val * (G.pcs pc).cols.length + j.val + 1)) :
    G.grpEI pc m z hJ g = j := by
  have hg : g < (sr2lkrtD z m).card := lt_of_lt_of_le h2 (sr2h2r_cOff_le_card hS _)
  obtain ⟨r', j', t, -, ht, htg, hs, hEI, -⟩ := sr2h2r_grp_decode hS hJ hg
  have := (sr2h2r_grp_range hS ht htg hg).1 ⟨h1, h2⟩
  rw [hs] at this
  have e : r'.val * (G.pcs pc).cols.length + j'.val = v.val * (G.pcs pc).cols.length + j.val := by
    omega
  rw [hEI]; exact Fin.ext (sr2h2r_slot_inj j'.isLt j.isLt e).2

end Facts

end Sr2hp2Geo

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
# Hub redesign planner: pool preimages and sizes from the sorted records (`ModSr2Hub2PlanRGrpP`)

Prefix `sr2h2r`. Math only. Continues `ModSr2Hub2PlanRGrp`:
* `sr2h2r_preO_*`: the group starts `preO g` (offsets of `PRE_OFF`) start at `0`, increase, end
  at `m`, and `preO (g + 1)` is the end of group `g`;
* `sr2h2r_pre_multiset`: the pools of the records of group `g` are `pcPre r' j' d` of its cell
  and key (the `PreMem` clause);
* `sr2h2r_D_le_eOut`: the number of groups is at most `pcEOut` (the `eOut` clause).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2h2r_range_Ico (a b : ℕ) (h : a ≤ b) (f : ℕ → ℤ) :
    (((List.range (b - a)).map fun u => f (a + u) : List ℤ) : Multiset ℤ) =
      (Finset.Ico a b).val.map f := by
  rw [← Multiset.map_coe, ← Multiset.range, ← Finset.range_val, Finset.range_eq_Ico]
  have : Finset.Ico a b = (Finset.Ico 0 (b - a)).map (addLeftEmbedding a) := by
    rw [Finset.map_add_left_Ico]; congr 1; omega
  rw [this, Finset.map_val, Multiset.map_map]
  rfl

section Gen

variable {z : ℕ → ℤ} {m : ℕ}

/-- For a distinct value `u`: `u ≤ zl g ↔ u < zl (g + 1)` (consecutive groups). -/
theorem sr2h2r_le_zl_iff {g : ℕ} (hg : g + 1 < (sr2lkrtD z m).card) {u : ℤ}
    (hu : u ∈ sr2lkrtD z m) : u ≤ sr2lkrtZl z m g ↔ u < sr2lkrtZl z m (g + 1) := by
  obtain ⟨g', hg', rfl⟩ := sr2lkrt_zl_surj hu
  constructor
  · intro h
    rcases Nat.lt_or_ge g' (g + 1) with h1 | h1
    · exact sr2lkrt_zl_lt h1 hg
    · rcases Nat.lt_or_eq_of_le h1 with h2 | rfl
      · exact absurd h (not_le.2 (lt_trans (sr2lkrt_zl_lt (Nat.lt_succ_self g) hg)
          (sr2lkrt_zl_lt h2 hg')))
      · exact absurd h (not_le.2 (sr2lkrt_zl_lt (Nat.lt_succ_self g) hg))
  · intro h
    rcases Nat.lt_or_ge g g' with h1 | h1
    · have : g + 1 ≤ g' := h1
      rcases Nat.lt_or_eq_of_le this with h2 | rfl
      · exact absurd h (not_lt.2 (sr2lkrt_zl_lt h2 hg').le)
      · exact absurd h (lt_irrefl _)
    · rcases Nat.lt_or_eq_of_le h1 with h2 | rfl
      · exact (sr2lkrt_zl_lt h2 (by omega)).le
      · exact le_rfl

/-- Every distinct value is at most the last group's. -/
theorem sr2h2r_le_zl_last {g : ℕ} (hg : g + 1 = (sr2lkrtD z m).card) {u : ℤ}
    (hu : u ∈ sr2lkrtD z m) : u ≤ sr2lkrtZl z m g := by
  obtain ⟨g', hg', rfl⟩ := sr2lkrt_zl_surj hu
  rcases Nat.lt_or_eq_of_le (show g' ≤ g by omega) with h | rfl
  · exact (sr2lkrt_zl_lt h (by omega)).le
  · exact le_rfl

theorem sr2h2r_lecnt_eq_ltcnt {g : ℕ} (hg : g + 1 < (sr2lkrtD z m).card) :
    sr2lkrtLeCnt z m (sr2lkrtZl z m g) = sr2lkrtLtCnt z m (sr2lkrtZl z m (g + 1)) := by
  unfold sr2lkrtLeCnt sr2lkrtLtCnt
  congr 1
  ext i
  simp only [mem_filter, mem_range, and_congr_right_iff]
  intro hi
  exact sr2h2r_le_zl_iff hg (sr2lkrt_mem_D.2 ⟨i, hi, rfl⟩)

theorem sr2h2r_lecnt_last {g : ℕ} (hg : g + 1 = (sr2lkrtD z m).card) :
    sr2lkrtLeCnt z m (sr2lkrtZl z m g) = m := by
  unfold sr2lkrtLeCnt
  rw [filter_true_of_mem fun i hi => sr2h2r_le_zl_last hg
    (sr2lkrt_mem_D.2 ⟨i, mem_range.1 hi, rfl⟩), card_range]

/-- The end of group `g` is the start of group `g + 1`. -/
theorem sr2h2r_preO_succ {g : ℕ} (hg : g < (sr2lkrtD z m).card) :
    sr2h2rPreO m z (g + 1) = sr2lkrtLeCnt z m (sr2lkrtZl z m g) := by
  unfold sr2h2rPreO
  split_ifs with h
  · exact (sr2h2r_lecnt_eq_ltcnt h).symm
  · exact (sr2h2r_lecnt_last (by omega)).symm

theorem sr2h2r_preO_lt {g : ℕ} (hg : g < (sr2lkrtD z m).card) :
    sr2h2rPreO m z g = sr2lkrtLtCnt z m (sr2lkrtZl z m g) := by
  unfold sr2h2rPreO; rw [if_pos hg]

theorem sr2h2r_preO_card : sr2h2rPreO m z (sr2lkrtD z m).card = m := by
  unfold sr2h2rPreO; rw [if_neg (lt_irrefl _)]

theorem sr2h2r_ltcnt_le_lecnt (u : ℤ) : sr2lkrtLtCnt z m u ≤ sr2lkrtLeCnt z m u :=
  card_le_card fun i hi => by
    simp only [mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.le⟩

theorem sr2h2r_preO_mono {g : ℕ} (hg : g < (sr2lkrtD z m).card) :
    sr2h2rPreO m z g ≤ sr2h2rPreO m z (g + 1) := by
  rw [sr2h2r_preO_lt hg, sr2h2r_preO_succ hg]; exact sr2h2r_ltcnt_le_lecnt _

theorem sr2h2r_preO_zero : sr2h2rPreO m z 0 = 0 := by
  unfold sr2h2rPreO
  split_ifs with h
  · unfold sr2lkrtLtCnt
    rw [card_eq_zero, filter_eq_empty_iff]
    intro i hi hlt
    obtain ⟨g', hg', he⟩ := sr2lkrt_zl_surj (z := z) (m := m)
      (sr2lkrt_mem_D.2 ⟨i, mem_range.1 hi, rfl⟩)
    rw [← he] at hlt
    rcases Nat.eq_zero_or_pos g' with h0 | h0
    · subst h0; exact lt_irrefl _ hlt
    · exact absurd hlt (not_lt.2 (sr2lkrt_zl_lt h0 hg').le)
  · have : sr2lkrtD z m = ∅ := by
      rw [← card_eq_zero]; omega
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact h0
    · exact absurd (sr2lkrt_mem_D.2 ⟨0, h0, rfl⟩ : z 0 ∈ sr2lkrtD z m) (by rw [this]; simp)

/-- The records of group `g` are the indices `[preO g, preO (g+1))`. -/
theorem sr2h2r_grp_idx (hz : Sr2lkrtMono z m) {g : ℕ} (hg : g < (sr2lkrtD z m).card) :
    Finset.Ico (sr2h2rPreO m z g) (sr2h2rPreO m z (g + 1)) =
      (range m).filter fun i => z i = sr2lkrtZl z m g := by
  rw [sr2h2r_preO_lt hg, sr2h2r_preO_succ hg]
  ext i
  simp only [mem_Ico, mem_filter, mem_range]
  have hle : sr2lkrtLeCnt z m (sr2lkrtZl z m g) ≤ m := by
    unfold sr2lkrtLeCnt; exact le_trans (card_filter_le _ _) (by simp)
  constructor
  · rintro ⟨h1, h2⟩
    have him : i < m := by omega
    have a1 := (sr2lkrt_le_iff_cnt hz (sr2lkrtZl z m g) him).2 h2
    have a2 : ¬ z i < sr2lkrtZl z m g := fun h => by
      have := (sr2lkrt_lt_iff_cnt hz (sr2lkrtZl z m g) him).1 h; omega
    exact ⟨him, le_antisymm a1 (not_lt.1 a2)⟩
  · rintro ⟨him, he⟩
    refine ⟨?_, (sr2lkrt_le_iff_cnt hz (sr2lkrtZl z m g) him).1 he.le⟩
    by_contra hc; push Not at hc
    have := (sr2lkrt_lt_iff_cnt hz (sr2lkrtZl z m g) him).2 hc
    rw [he] at this; exact lt_irrefl _ this

end Gen

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools} {pc : Fin G.nPc}
  {m : ℕ} {z : ℕ → ℤ} {pl : ℕ → ℕ} (hS : G.Sr2h2rSrt pc m z pl)
include hS

/-- **Pools of a group** (`PreMem`): the pools of the records `[preO g, preO (g+1))` of group `g`
are `pcPre` of its cell and key. -/
theorem sr2h2r_pre_multiset (hJ : 0 < (G.pcs pc).cols.length) {g : ℕ}
    (hg : g < (sr2lkrtD z m).card) (v : Fin (G.pcs pc).rows.length)
    (h1 : G.grpEOff pc m z v.val ≤ g) (h2 : g < G.grpEOff pc m z (v.val + 1)) :
    (((List.range (sr2h2rPreO m z (g + 1) - sr2h2rPreO m z g)).map
        fun u => (pl (sr2h2rPreO m z g + u) : ℤ) : List ℤ) : Multiset ℤ) =
      (G.pcPre pc v (G.grpEI pc m z hJ g) (sr2h2rED E.w m z g)).map fun a => (a.val : ℤ) := by
  classical
  rw [sr2h2r_range_Ico _ _ (sr2h2r_preO_mono hg) (fun i => (pl i : ℤ)),
    sr2h2r_grp_idx hS.mono hg]
  obtain ⟨r', j', t, hc, ht, htg, hs, hEI, hED, hval⟩ := sr2h2r_grp_decode hS hJ hg
  have hr : r'.val = v.val := (sr2h2r_grp_row hS ht htg hg hs v.val).1 ⟨h1, h2⟩
  have hrv : r' = v := Fin.ext hr
  subst hrv
  rw [hEI, hED]
  -- from the permutation: filter by `z = u`, map to pools
  have hperm := congrArg (fun M : Multiset (ℤ × ℕ) =>
    (M.filter fun q => q.1 = sr2lkrtZl z m g).map fun q => (q.2 : ℤ)) hS.perm
  rw [Multiset.filter_coe, Multiset.map_coe, List.filter_map, List.map_map] at hperm
  have eL : (Finset.filter (fun i => z i = sr2lkrtZl z m g) (range m)).val.map
      (fun i => (pl i : ℤ)) =
      ((((List.range m).filter ((fun q : ℤ × ℕ => decide (q.1 = sr2lkrtZl z m g)) ∘
        fun i => (z i, pl i))).map ((fun q : ℤ × ℕ => (q.2 : ℤ)) ∘ fun i => (z i, pl i)) :
        List ℤ) : Multiset ℤ) := by
    rw [Finset.filter_val, Finset.range_val, ← Multiset.coe_range, Multiset.filter_coe,
      Multiset.map_coe]
    rfl
  rw [eL, hperm, Multiset.filter_map, Multiset.map_map]
  -- the records with `recZ = recZ t` are the cell records with key `t.2.1`
  obtain ⟨hs0, hk0, -⟩ := G.sr2h2r_cell_rec pc hc
  have hfilt : (G.pcRecs pc).filter ((fun q : ℤ × ℕ => q.1 = sr2lkrtZl z m g) ∘
      fun t => (sr2h2rRecZ E.w t, t.2.2)) =
      (G.pcCellRecs pc r' j').filter fun t' => t'.2.1 = (t.2.1 : ZMod (2 ^ E.w)).val := by
    rw [← G.sr2h2r_cell_filter pc r' j', Multiset.filter_filter]
    refine Multiset.filter_congr fun t' ht' => ?_
    obtain ⟨-, hk', -⟩ := G.sr2h2r_rec_bounds pc ht'
    simp only [Function.comp, ← htg]
    rw [hval]
    have d1 := sr2h2r_recZ_div (w := E.w) hk'
    have d0 := sr2h2r_recZ_div (w := E.w) hk0
    constructor
    · intro h; rw [h] at d1
      exact ⟨by rw [← d1.2, d0.2], by rw [← d1.1, d0.1, hs0]⟩
    · rintro ⟨e2, e1⟩
      unfold sr2h2rRecZ; rw [e1, e2, hs0]
  rw [hfilt]
  have hcp := congrArg (Multiset.map fun x : ℕ => (x : ℤ)) (G.sr2h2r_cell_pre pc r' j' (t.2.1 : ZMod (2 ^ E.w)))
  simp only [Multiset.map_map] at hcp
  exact hcp

/-- **Size**: the number of groups is at most `pcEOut`. -/
theorem sr2h2r_D_le_eOut : (sr2lkrtD z m).card ≤ G.pcEOut pc := by
  classical
  let S := (Finset.univ : Finset (Fin (G.pcs pc).rows.length × Fin (G.pcs pc).cols.length)).sigma
    fun c => G.pcE pc c.1 c.2
  let f : (Σ _c : Fin (G.pcs pc).rows.length × Fin (G.pcs pc).cols.length,
      ZMod (2 ^ E.w)) → ℤ := fun x =>
    (((x.1.1.val * (G.pcs pc).cols.length + x.1.2.val) * 2 ^ E.w + x.2.val : ℕ) : ℤ)
  have hsub : sr2lkrtD z m ⊆ S.image f := by
    intro u hu
    obtain ⟨t, ht, rfl⟩ := (sr2h2r_mem_D hS).1 hu
    obtain ⟨r', j', hc⟩ := G.sr2h2r_rec_cell pc ht
    obtain ⟨hs0, hk0, -⟩ := G.sr2h2r_cell_rec pc hc
    have hd : (t.2.1 : ZMod (2 ^ E.w)) ∈ G.pcE pc r' j' :=
      (G.sr2h2r_cell_mem pc r' j' _).1 ⟨t, hc, (ZMod.val_natCast_of_lt hk0).symm⟩
    refine mem_image.2 ⟨⟨(r', j'), (t.2.1 : ZMod (2 ^ E.w))⟩, mem_sigma.2 ⟨mem_univ _, hd⟩, ?_⟩
    simp only [f, sr2h2rRecZ, ZMod.val_natCast_of_lt hk0, hs0]
  have hcS : S.card = G.pcEOut pc := by
    simp only [S, card_sigma]
    unfold pcEOut pcRowMass
    rw [Fintype.sum_prod_type]
  calc (sr2lkrtD z m).card ≤ (S.image f).card := card_le_card hsub
    _ ≤ S.card := card_image_le
    _ = _ := hcS

end Sr2hp2Geo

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
# Hub redesign planner: the piece table (`ModSr2Hub2PlanRTab`)

Prefix `sr2h2r`.
It lists, per child row `r'`, the **incidences**
`(j', x)` with `x ∈ pcAct r' j'` as 4 words `(j', D.1, (pcSh x).val, (orig R.2).val)`.

**Header** (17 words at `PT`): `0` R, `1` J, `2` I, `3` tail (0/1), `4` N, `5` f, `6` e, `7` wRed,
`8` s, `9` ROWV, `10` INC_OFF, `11` INC_J, `12` INC_D, `13` INC_SH, `14` INC_POOL, `15` COLS,
`16` SLAB. Arrays: `ROWV[r'] = vRMap r'`, `COLS[j'] = jMap j'`, `SLAB[i'] = iMap i'`; incidence
offsets `INC_OFF[r'] = incOff r'` (`r' ≤ R`), and for row `r'` the incidences
`t ∈ [incOff r', incOff (r'+1))` form, as a multiset, `sr2h2rIncM G pc r'`.

`sr2h2r_incRecs`: the records generated from the incidences (one per donor key of the root
`L` cell, `sr2h2rIncRecs`) are exactly `pcRecs` (`ModSr2Hub2PlanRRec`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)

/-- The incidences of child row `r'`: `(j', D.1, (pcSh x).val, (orig R.2).val)` for every
column `j'` and active layer `x ∈ pcAct r' j'` **with a nonempty donor cell** `L(D.1, jMap j')`
(the others generate no record; with the filter the incidence count is `pcNPre`). -/
def sr2h2rIncM (r' : Fin (G.pcs pc).rows.length) : Multiset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.univ : Finset (Fin (G.pcs pc).cols.length)).val.bind fun j' =>
    (((G.pcAct pc r' j').filter fun x =>
        decide ((rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j')).Nonempty : List G.Lay) :
      Multiset G.Lay).map fun x =>
      (j'.val, x.2.1.val, (G.pcSh pc x).val, (G.base.orig x.1.2).val)

/-- A bind over a filter, when the dropped elements contribute nothing. -/
theorem sr2h2r_filter_bind {α β : Type*} (l : List α) (q : α → Bool) (f : α → Multiset β)
    (h : ∀ x ∈ l, q x = false → f x = 0) :
    ((l.filter q : List α) : Multiset α).bind f = (l : Multiset α).bind f := by
  induction l with
  | nil => rfl
  | cons y t ih =>
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rcases hq : q y with _ | _
    · rw [List.filter_cons_of_neg (by simp [hq]), ht, ← Multiset.cons_coe, Multiset.cons_bind,
        h y List.mem_cons_self hq, zero_add]
    · rw [List.filter_cons_of_pos hq, ← Multiset.cons_coe, ← Multiset.cons_coe,
        Multiset.cons_bind, Multiset.cons_bind, ht]

/-- The records generated from one incidence `(j', v', sh, a)` of row `r'`: one per donor key
`l ∈ root.L (v', jMap j')`. -/
def sr2h2rIncRecs (r' : Fin (G.pcs pc).rows.length) (c : ℕ × ℕ × ℕ × ℕ) :
    Multiset (ℕ × ℕ × ℕ) :=
  if h : c.1 < (G.pcs pc).cols.length ∧ c.2.1 < E.x.n then
    ((rootInstOfListInst E.x E.w).L ⟨c.2.1, h.2⟩ (G.pcJ pc ⟨c.1, h.1⟩)).val.map fun l =>
      (r'.val * (G.pcs pc).cols.length + c.1, (l + (c.2.2.1 : ZMod (2 ^ E.w))).val, c.2.2.2)
  else 0

theorem sr2h2r_univ_bind {α β : Type*} [Fintype α] (f : α → Multiset β) :
    (Finset.univ : Finset α).val.bind f = ∑ a, f a := by
  rw [Multiset.bind, Multiset.join]; rfl

/-- **The records of the incidences are the piece's records.** -/
theorem sr2h2r_incRecs :
    (Finset.univ : Finset (Fin (G.pcs pc).rows.length)).val.bind
        (fun r' => (G.sr2h2rIncM pc r').bind (G.sr2h2rIncRecs pc r')) = G.pcRecs pc := by
  classical
  unfold pcRecs
  rw [sr2h2r_univ_bind, sr2h2r_univ_bind, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r' _ => ?_
  unfold sr2h2rIncM
  rw [Multiset.bind_assoc, sr2h2r_univ_bind]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Multiset.bind_map]
  unfold pcCellRecs
  rw [sr2h2r_filter_bind _ _ _ fun x _ hx => by
    unfold sr2h2rIncRecs
    rw [dif_pos ⟨j'.isLt, x.2.1.isLt⟩]
    have he : (rootInstOfListInst E.x E.w).L x.2.1 (G.pcJ pc j') = ∅ := by
      simpa [Finset.not_nonempty_iff_eq_empty] using hx
    simp only [Fin.eta]
    rw [he]
    rfl]
  refine Multiset.bind_congr fun x _ => ?_
  unfold sr2h2rIncRecs
  rw [dif_pos ⟨j'.isLt, x.2.1.isLt⟩]
  simp only [Fin.eta, ZMod.natCast_zmod_val]

end Sr2hp2Geo

/-- Array addresses and incidence offsets of a piece table. -/
structure Sr2h2rTabAd where
  ROWV : ℕ
  INC_OFF : ℕ
  INC_J : ℕ
  INC_D : ℕ
  INC_SH : ℕ
  INC_POOL : ℕ
  COLS : ℕ
  SLAB : ℕ
  incOff : ℕ → ℕ

/-- **Piece table in memory** at `PT` for merged piece `pc` of `G`, with addresses `a`. -/
structure Sr2h2rTabAt {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (μ : ℕ → ℤ) (PT : ℕ) (a : Sr2h2rTabAd) : Prop where
  hR : μ PT = (G.pcs pc).rows.length
  hJ : μ (PT + 1) = (G.pcs pc).cols.length
  hI : μ (PT + 2) = (G.pcs pc).slab.length
  htail : μ (PT + 3) = if (G.pcs pc).tail then 1 else 0
  hN : μ (PT + 4) = (G.pcs pc).N
  hf : μ (PT + 5) = ((G.pcs pc).f.val : ℕ)
  he : μ (PT + 6) = (G.pcs pc).e
  hwRed : μ (PT + 7) = (G.pcs pc).wRed
  hs : μ (PT + 8) = (G.pcs pc).s
  hhdr : μ (PT + 9) = a.ROWV ∧ μ (PT + 10) = a.INC_OFF ∧ μ (PT + 11) = a.INC_J ∧
    μ (PT + 12) = a.INC_D ∧ μ (PT + 13) = a.INC_SH ∧ μ (PT + 14) = a.INC_POOL ∧ μ (PT + 15) = a.COLS ∧
    μ (PT + 16) = a.SLAB
  hrowv : ∀ r' : Fin (G.pcs pc).rows.length, μ (a.ROWV + r'.val) = (G.pcV pc r').val
  hcols : ∀ j' : Fin (G.pcs pc).cols.length, μ (a.COLS + j'.val) = (G.pcJ pc j').val
  hslab : ∀ i' : Fin (G.pcs pc).slab.length, μ (a.SLAB + i'.val) = (G.pcI pc i').val
  hincOff : ∀ r' ≤ (G.pcs pc).rows.length, μ (a.INC_OFF + r') = a.incOff r'
  /-- Incidence offsets start at `0`. -/
  hinc0 : a.incOff 0 = 0
  hincMono : ∀ r' < (G.pcs pc).rows.length, a.incOff r' ≤ a.incOff (r' + 1)
  hinc : ∀ r' : Fin (G.pcs pc).rows.length,
    (((List.range (a.incOff (r'.val + 1) - a.incOff r'.val)).map fun u =>
        ((μ (a.INC_J + a.incOff r'.val + u)).toNat, (μ (a.INC_D + a.incOff r'.val + u)).toNat,
          (μ (a.INC_SH + a.incOff r'.val + u)).toNat, (μ (a.INC_POOL + a.incOff r'.val + u)).toNat) :
        List (ℕ × ℕ × ℕ × ℕ)) : Multiset (ℕ × ℕ × ℕ × ℕ)) = G.sr2h2rIncM pc r'
  /-- Incidence words are nonnegative (they are naturals). -/
  hincNN : ∀ t < a.incOff (G.pcs pc).rows.length,
    0 ≤ μ (a.INC_J + t) ∧ 0 ≤ μ (a.INC_D + t) ∧ 0 ≤ μ (a.INC_SH + t) ∧ 0 ≤ μ (a.INC_POOL + t)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign planner: the split of the planner RAM (`ModSr2Hub2PlanRSplit`)

Prefix `sr2h2r`. Target `sr2h2f_ram : Sr2hp2Ram sr2hrdD.rg (fun S orig => S.OK2 orig)`
(ModSr2Hub2HubStubs).

```
sr2h2f_ram_done                 (this file, proved)

**Piece materializer** (`Sr2h2rPieceW`). A procedure, args `[CB, PT, FREE, DESC]`:
* `CB` is a context block (`Sr2h2rCtxAt`);
* `PT` is a piece table of merged piece `pc` of a merged geometry `G` (`Sr2h2rTabAt`,
  ModSr2Hub2PlanRTab).

It allocates the piece's arrays in `[FREE, END)` and returns `END ≤ FREE + sr2h2rPcSz`. The arrays
are the merged child CSR (`T_TAB … L_VAL`), `E_COFF`, `PRE_OFF`, `PRE`, `VR_MAP`, `I_MAP`, `I_INV`,
`J_MAP` and `MASK_C`; `MOD_TAB` is the shared table of its `wRed`. It writes the 96-word
descriptor `desc POOL_IN` at `DESC` (scratch base `SCR` from the context block), and changes
nothing else. Afterwards `InMem` of the piece record holds in every memory that agrees on
`[MODT, END)`.
The merged CSR is built by one comparison sort of the piece's records (no `2^w` array per
piece). Time: `sr2h2rPcT`.

**Context block** at `CB` (`Sr2h2rCtxAt`), 17 words: `0` n, `1` q = 2^w, `2` root `L_OFF`, `3` root
`L_VAL`, `4` root `T_TAB`, `5` `T_MASKED`, `6` DENSE, `7` MODT, `8` READ_IDX, `9` SCR, `10` nPools,
`11` ACC_CNT, `12` ACC_SUM, `13` POOL_IN, `14` w, `15` q (= 2^w), `16` DON.
* `DON[v·n + j]` is the key of the root `L` cell `(v, j)` (at most one), or negative if the
  cell is empty (`hdon`; built once by the planner from the root `L` CSR).
* `DENSE[v·n + i]` is the key of the root `E` cell `(v, i)` (a singleton), or negative if the
  cell is empty.
* `MODT[r·q + x] = x mod 2^r` for `r ≤ w`, `x < q`.
* Memory below `TALLY_CTX` is the static `E.μ2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Context block of the piece materializer. -/
structure Sr2h2rCtxAt (E : Sr2PlanEnv) (μ : ℕ → ℤ) (CB DENSE DON MODT SCR nPools POOL_IN : ℕ) :
    Prop where
  hwords : μ CB = E.x.n ∧ μ (CB + 1) = ((2 ^ E.w : ℕ) : ℤ) ∧ μ (CB + 2) = E.csr.L_OFF ∧
    μ (CB + 3) = E.csr.L_VAL ∧ μ (CB + 4) = E.csr.T_TAB ∧ μ (CB + 5) = E.T_MASKED ∧
    μ (CB + 6) = DENSE ∧ μ (CB + 7) = MODT ∧ μ (CB + 8) = E.READ_IDX ∧ μ (CB + 9) = SCR ∧
    μ (CB + 10) = nPools ∧ μ (CB + 11) = E.ctx.ACC_CNT ∧ μ (CB + 12) = E.ctx.ACC_SUM ∧
    μ (CB + 13) = POOL_IN ∧ μ (CB + 14) = E.w ∧ μ (CB + 15) = E.x.q ∧ μ (CB + 16) = DON
  hroot : ∀ a < E.ctx.TALLY_CTX, μ a = E.μ2 a
  hdense : ∀ v i : Fin E.x.n,
    (((rootInstOfListInst E.x E.w).E v i).val.map fun z => (z.val : ℤ)) =
      if 0 ≤ μ (DENSE + v.val * E.x.n + i.val) then {μ (DENSE + v.val * E.x.n + i.val)} else 0
  hmod : ∀ r ≤ E.w, ∀ x < 2 ^ E.w, μ (MODT + r * 2 ^ E.w + x) = ((x % 2 ^ r : ℕ) : ℤ)
  /-- **Dense donor table**: `DON[v·n + j]` is the key of the root `L` cell `(v, j)` (at most one),
  or negative if the cell is empty. -/
  hdon : ∀ v j : Fin E.x.n,
    (((rootInstOfListInst E.x E.w).L v j).val.map fun z => (z.val : ℤ)) =
      if 0 ≤ μ (DON + v.val * E.x.n + j.val) then {μ (DON + v.val * E.x.n + j.val)} else 0

/-- **Piece table in range**: the header and every array of the table end at or below `X`. -/
def Sr2h2rTabIn {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc) (PT : ℕ)
    (a : Sr2h2rTabAd) (X : ℕ) : Prop :=
  PT + 17 ≤ X ∧ a.ROWV + (G.pcs pc).rows.length ≤ X ∧
    a.INC_OFF + (G.pcs pc).rows.length + 1 ≤ X ∧
    a.INC_J + a.incOff (G.pcs pc).rows.length ≤ X ∧
    a.INC_D + a.incOff (G.pcs pc).rows.length ≤ X ∧
    a.INC_SH + a.incOff (G.pcs pc).rows.length ≤ X ∧
    a.INC_POOL + a.incOff (G.pcs pc).rows.length ≤ X ∧
    a.COLS + (G.pcs pc).cols.length ≤ X ∧ a.SLAB + (G.pcs pc).slab.length ≤ X

/-- **Inputs in range** (all bounds below `SCR ≤ lim.space`): the context block, the dense
tables, the root area, the piece table and its arrays; pool ids are words. -/
structure Sr2h2rInSp (E : Sr2PlanEnv) (CB DENSE DON SCR nPools : ℕ) (G : Sr2hp2Geo E nPools)
    (pc : Fin G.nPc) (PT : ℕ) (a : Sr2h2rTabAd) (lim : Limits) : Prop where
  hCB : CB + 17 ≤ SCR
  hDENSE : DENSE + E.x.n * E.x.n ≤ SCR
  hDON : DON + E.x.n * E.x.n ≤ SCR
  hroot : E.ctx.TALLY_CTX ≤ SCR
  htab : Sr2h2rTabIn G pc PT a SCR
  hpools : (nPools : ℤ) ≤ lim.word

/-- Size bound of one materialized piece (`nInc` incidences). -/
def sr2h2rPcSz (nInc R J I n : ℕ) : ℕ :=
  64 * (nInc + R * J + R * I + J * I + R + J + I + n + 1)

/-- Time bound of one materialization. -/
def sr2h2rPcT (nInc R J I n : ℕ) : ℕ :=
  100000 * ((nInc + 1) * (Nat.log 2 nInc + 2) + R * J + R * I + J * I + R + J + I + n + 1)

/-- **The piece materializer library.** `code o` is placed at `o`; procedure `o + entry`
materializes one merged piece (see the module doc). -/
def Sr2h2rPieceW : Prop :=
  ∃ (code : ℕ → List Stmt) (entry : ℕ),
    ∀ (Prog : Program) (o : ℕ), sr2hbAt Prog o (code o) →
    ∀ (lim : Limits) (d : ℕ), Std lim → d + 4 ≤ lim.depth →
    ∀ (N0 kT : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), Sr2PlanEnv.Ok N0 kT planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
      (μ : ℕ → ℤ) (CB DENSE DON MODT SCR POOL_IN PT FREE DESC : ℕ) (a : Sr2h2rTabAd),
      (∀ μ' : ℕ → ℤ, (∀ x, (x < FREE ∨ FREE + sr2h2rPcSz (a.incOff (G.pcs pc).rows.length)
          (G.pcs pc).rows.length (G.pcs pc).cols.length (G.pcs pc).slab.length E.x.n ≤ x) →
          μ' x = μ x) →
        Sr2h2rCtxAt E μ' CB DENSE DON MODT SCR nPools POOL_IN ∧ Sr2h2rTabAt G pc μ' PT a) →
      Sr2h2rInSp E CB DENSE DON SCR nPools G pc PT a lim →
      0 < (G.pcs pc).cols.length →
      FREE + sr2h2rPcSz (a.incOff (G.pcs pc).rows.length) (G.pcs pc).rows.length
        (G.pcs pc).cols.length (G.pcs pc).slab.length E.x.n ≤ SCR →
      SCR ≤ lim.space → DESC + srRootDebitFixedDescStride ≤ FREE →
      MODT + (E.w + 1) * 2 ^ E.w ≤ FREE → DESC + srRootDebitFixedDescStride ≤ MODT →
      (((2 ^ (E.w + 1) + E.x.n * E.x.n * E.x.n + 1 : ℕ) : ℤ)) ≤ lim.word →
      Meets lim Prog (o + entry) d [(CB : ℤ), (PT : ℤ), (FREE : ℤ), (DESC : ℤ)] μ
        (sr2h2rPcT (a.incOff (G.pcs pc).rows.length) (G.pcs pc).rows.length
          (G.pcs pc).cols.length (G.pcs pc).slab.length E.x.n)
        fun r μ' => ∃ (pa : Sr2hp2PcAddr) (END : ℕ), r = END ∧ pa.SCR = SCR ∧
          END ≤ FREE + sr2h2rPcSz (a.incOff (G.pcs pc).rows.length) (G.pcs pc).rows.length
            (G.pcs pc).cols.length (G.pcs pc).slab.length E.x.n ∧
          pa.VR_MAP + (G.pcs pc).rows.length ≤ SCR ∧ pa.I_MAP + (G.pcs pc).slab.length ≤ SCR ∧
          pa.I_INV + E.x.n ≤ SCR ∧ pa.J_MAP + (G.pcs pc).cols.length ≤ SCR ∧
          pa.MASK_C + (G.pcs pc).cols.length * (G.pcs pc).slab.length ≤ SCR ∧
          pa.MOD_TAB + 2 ^ E.w ≤ SCR ∧
          (∀ x, (x < FREE ∨ END ≤ x) → (x < DESC ∨ DESC + srRootDebitFixedDescStride ≤ x) →
            μ' x = μ x) ∧
          ∀ Ad : Sr2hp2Addr E G, Ad.pc pc = pa →
            (∀ j : Fin srRootDebitFixedDescStride,
              μ' (DESC + j.val) = (G.pcRec p Ad pc).desc POOL_IN j) ∧
            ∀ μ'' : ℕ → ℤ, (∀ x, MODT ≤ x → x < END → μ'' x = μ' x) →
              (G.pcRec p Ad pc).InMem μ''

set_option linter.unusedVariables false in
def sr2h2r_pieceW.stmt (_ : Sr2h2rPieceW) :
    Prop := True

set_option linter.unusedVariables false in
def sr2h2r_ram_of_pieceW.stmt (_ :
    Sr2h2rPieceW → Sr2hp2Ram sr2hrdD.rg (fun S orig => S.OK2 orig)) :
    Prop := True


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign planner RAM, given the piece materializer: interfaces (`ModSr2Hub2PlanQStubs`)

Prefix `sr2h2q`. Target `sr2h2r_ram_of_pieceW : Sr2h2rPieceW → Sr2hp2Ram sr2hrdD.rg OK2`
(ModSr2Hub2PlanRSplit). Split:

```
sr2h2r_ram_of_pieceW_done              (ModSr2Hub2PlanQ)
├ sr2h2q_ram_of_lib     L1 assembly    (ModSr2Hub2PlanQAsm): planner library → Sr2hp2RamOut
│                                       (P_plan = P_IP ++ Pc ++ bodies ++ libraries)
└ sr2h2q_lib_of         L2 planner     (ModSr2Hub2PlanQMain): materializer + core → library
  └ sr2h2q_core         STUB: the selection core (`Sr2h2qCoreW`, below)
```

**Planner library** `Sr2h2qPlanLib` (L1/L2 boundary): code `code o` placed at `o`; procedure
`o + entry` is the planner `iPlan` (args `TALLY_CTX, nPools, POOL_IN`, depth `d + 1`, with
`d ≤ E.dp`) with the post of `Sr2hp2RamOut.hPlan` (`Sr2h2qPlanPost`).

**Planner procedure (L2)**, memory layout from `PLAN_SCR`:
`DENSE` (`n²` words), `MODT` (`(w+1)·q`), context block `CB` (16 words), then `BASE`, where the
core starts. Steps:
1. `DENSE := −1`, scatter the root `E` CSR into `DENSE`; `MODT[r·q + x] := x mod 2^r`;
2. call the **core** at `BASE`;
3. write `CB` (`Sr2h2rCtxAt`, `SCR := AUX_END`);
4. for `k < nPc`: `FREE := mat(CB, PTS[k], FREE, RDESC_BASE + 96k)` (from `FREE0`);
5. zero `[RAW_OUT, NPIECES_CELL)`, `NPIECES_CELL := nPc`, return `nBin`.
The layout's image is the final memory, `AUX_END` the core's.

It writes only
from `BASE` on and the bin descriptors, and its tables depend only on the static memory, the
bin descriptors, `[BASE, FREE0)` and `[PEND, AUX_END)` (`Sr2h2qAgree`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The planner post and the planner library -/

/-- The post of `Sr2hp2RamOut.hPlan` (selection clause `Q`). -/
def Sr2h2qPlanPost (rg : Sr2hpRootGeo) (Q : Sr2h2rSelPred rg) (M : ℕ)
    (need_IP : List ℕ → Need) (N0c : ℕ) (needC : List ℕ → Need) (E : Sr2PlanEnv)
    (d nPools POOL_IN : ℕ) (p : ℕ → Fin nPools) (μ : ℕ → ℤ) (rB : ℤ) (μ1 : ℕ → ℤ) : Prop :=
  ∃ (S : Sr2hpySel E rg M) (orig : Fin S.nSub → Fin nPools)
    (Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ)),
    Q S orig ∧ (∀ j : Fin E.x.n, p j.val = orig (S.sub j)) ∧
    (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).POOL_IN = POOL_IN ∧
    rB = ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).nBin : ℤ) ∧
    (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).Placed ∧
    (∀ b, ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).bins b).Ok need_IP d) ∧
    (∀ pc, ((sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).pieces pc).Ok N0c needC d) ∧
    (∀ a, a < sr2hbTallyLo E → (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).img a = μ a) ∧
    Sr2PlanMem E nPools (sr2hbAux E (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).AUX_END
      (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad).img) μ 0 0 μ1

/-- **The planner library**: placed at `o`, procedure `o + entry` is a planner with the post of
`Sr2hp2RamOut.hPlan` (call depth `d + 1`, `d ≤ E.dp`). -/
def Sr2h2qPlanLib (rg : Sr2hpRootGeo) (Q : Sr2h2rSelPred rg) (M : ℕ)
    (need_IP : List ℕ → Need) (N0c : ℕ) (needC : List ℕ → Need) : Prop :=
  ∃ (code : ℕ → List Stmt) (entry N0 kThreshNum CP kP : ℕ) (eP : ℚ)
    (planNeed : List ℕ → Need),
    16 ≤ N0 ∧ 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < kThreshNum ∧ kThreshNum < 90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ∧ PolyNeedN planNeed ∧
    0 ≤ eP ∧ (eP : ℝ) ≤ srCeilExp2 ∧
    ∀ (Prog : Program) (o : ℕ), sr2hbAt Prog o (code o) →
    ∀ (E : Sr2PlanEnv), Sr2PlanEnv.Ok N0 kThreshNum planNeed E →
    ∀ (d nPools POOL_IN : ℕ) (p : ℕ → Fin nPools) (μ : ℕ → ℤ),
      Sr2PlanCallPre E d nPools POOL_IN p μ → d ≤ E.dp →
      Meets E.lim Prog (o + entry) (d + 1)
        [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ)] μ (sr2plBudget CP kP eP E.x.n)
        (fun rB μ1 => Sr2h2qPlanPost rg Q M need_IP N0c needC E d nPools POOL_IN p μ rB μ1)

/-- The hypotheses of `Sr2hp2Ram` that the planner may use (besides the solvers' code). -/
def Sr2h2qHyps : Prop :=
  Sr2PrimaryPriceOK ∧ Sr2RootChargeOK ∧
    (∀ (f : Fin 6) (x : ℚ), srInFamInterval2 f x → srC2 * srFamOrder2 f x < srP2) ∧
    (∀ x : ℚ, 0 ≤ x → x ≤ srTail2 →
      ∃ f : Fin 6, srFamChargedL2 f ≤ x ∧ x ≤ srFamStop2 f ∧ srInFamInterval2 f x ∧
        ∀ g : Fin 6, g < f → srFamStop2 g < x)

/-! ## 2. The core -/

/-- The four word clauses of `Sr2HubLayout2.Placed`. -/
def Sr2h2qWords {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}
    (L : Sr2HubLayout2 E nPools p) : Prop :=
  (∀ q, |(sr2hbRawVal E nPools p (sr2hbOwn E) q).1| ≤ E.lim.word ∧
    |(sr2hbRawVal E nPools p (sr2hbOwn E) q).2| ≤ E.lim.word) ∧
  (∀ q, |(sr2hbSlotVal E nPools L.fgn q).2| ≤ E.lim.word) ∧
  (∀ q, (sr2hbRawVal E nPools p (sr2hbOwn E) q + sr2hbSlotVal E nPools L.fgn q).1 ≤
      E.lim.word ∧
    (sr2hbRawVal E nPools p (sr2hbOwn E) q + sr2hbSlotVal E nPools L.fgn q).2 ≤ E.lim.word) ∧
  (∀ q, (sr2hbDebVal E nPools L.fgn q).2 ≤ E.lim.word)

/-- Address-free facts of one merged piece (the math clauses of `Sr2HubPiece2.Ok` and size
bounds). -/
structure Sr2h2qPcOK {E : Sr2PlanEnv} {nPools : ℕ} (N0c : ℕ) (G : Sr2hp2Geo E nPools)
    (pc : Fin G.nPc) : Prop where
  hJ_pos : 0 < (G.pcs pc).cols.length
  hJn : (G.pcs pc).cols.length ≤ E.x.n
  hRn : (G.pcs pc).rows.length ≤ E.x.n * E.x.n
  hs : (G.pcs pc).s = 1
  hNn : (G.pcs pc).N ≤ E.x.n
  hTailJ : (G.pcs pc).tail = true → (G.pcs pc).cols.length = 1
  hchild : (G.pcs pc).tail = false → N0c ≤ (G.pcs pc).N ∧
    SrChildCallPre2 (G.pcs pc).N (G.pcs pc).f (G.pcs pc).e (G.pcs pc).rows.length
      (G.pcs pc).cols.length (G.pcs pc).slab.length ((G.pcs pc).wRed + (G.pcs pc).s)
      (sr2maInst ((G.pcChild pc).reduce (G.pcs pc).hwRed)
        (fun j' i' => srRootEyMask E.x (G.pcI pc i') (G.pcJ pc j')) (G.pcs pc).s)

/-- The size of the materialized piece `pc` with table addresses `a`. -/
def sr2h2qSz {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (a : Sr2h2rTabAd) : ℕ :=
  sr2h2rPcSz (a.incOff (G.pcs pc).rows.length) (G.pcs pc).rows.length (G.pcs pc).cols.length
    (G.pcs pc).slab.length E.x.n

/-- The materializer time of piece `pc` with table addresses `a`. -/
def sr2h2qT {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (a : Sr2h2rTabAd) : ℕ :=
  sr2h2rPcT (a.incOff (G.pcs pc).rows.length) (G.pcs pc).rows.length (G.pcs pc).cols.length
    (G.pcs pc).slab.length E.x.n

/-- Agreement of `μ'` with `μc` on the core's region: static memory below the tally output, the
bin descriptors, `[BASE, FREE0)` and `[PEND, AUX_END)`. -/
def Sr2h2qAgree (E : Sr2PlanEnv) (BASE FREE0 PEND AUX_END : ℕ) (μc μ' : ℕ → ℤ) : Prop :=
  (∀ a, a < sr2hbTallyLo E → μ' a = μc a) ∧
  (∀ a, E.ctx.BDESC_BASE ≤ a → a < E.ctx.RDESC_BASE → μ' a = μc a) ∧
  (∀ a, BASE ≤ a → a < FREE0 → μ' a = μc a) ∧
  (∀ a, PEND ≤ a → a < AUX_END → μ' a = μc a)

/-- **The core's post**: at memory `μc` (entry memory `μ`, core region from `BASE`). -/
def Sr2h2qCoreOut (rg : Sr2hpRootGeo) (M : ℕ) (need_IP : List ℕ → Need) (N0c : ℕ)
    (aB Tpc : ℕ) (E : Sr2PlanEnv) (d nPools POOL_IN BASE : ℕ) (p : ℕ → Fin nPools)
    (μ μc : ℕ → ℤ) : Prop :=
  ∃ (S : Sr2hpySel E rg M) (orig : Fin S.nSub → Fin nPools)
    (Ab : Sr2hpAddr E (S.geo2 orig S.Fr.ξ).base) (FREE0 PEND PTS : ℕ)
    (PT : Fin (S.geo2 orig S.Fr.ξ).nPc → ℕ) (ta : Fin (S.geo2 orig S.Fr.ξ).nPc → Sr2h2rTabAd),
    S.OK2 orig ∧ (∀ j : Fin E.x.n, p j.val = orig (S.sub j)) ∧ Ab.POOL_IN = POOL_IN ∧
    -- result block at `BASE`, table of piece tables at `PTS`
    μc BASE = ((S.geo2 orig S.Fr.ξ).base.nOuter : ℤ) ∧
    μc (BASE + 1) = ((S.geo2 orig S.Fr.ξ).nPc : ℤ) ∧ μc (BASE + 2) = (PTS : ℤ) ∧
    μc (BASE + 3) = (FREE0 : ℤ) ∧ μc (BASE + 4) = (Ab.AUX_END : ℤ) ∧
    BASE + 5 ≤ PTS ∧ PTS + (S.geo2 orig S.Fr.ξ).nPc ≤ FREE0 ∧
    (∀ k : Fin (S.geo2 orig S.Fr.ξ).nPc, μc (PTS + k.val) = (PT k : ℤ)) ∧
    -- piece region and `AUX_END`
    FREE0 + ∑ k, sr2h2qSz (S.geo2 orig S.Fr.ξ) k (ta k) ≤ PEND ∧ PEND ≤ Ab.AUX_END ∧
    Ab.AUX_END ≤ BASE + aB ∧
    -- frame
    (∀ a, a < BASE → ¬ (E.ctx.BDESC_BASE ≤ a ∧ a < E.ctx.RDESC_BASE) → μc a = μ a) ∧
    -- tables
    (∀ μ', Sr2h2qAgree E BASE FREE0 PEND Ab.AUX_END μc μ' →
      (∀ b, ((S.geo2 orig S.Fr.ξ).base.binRec Ab b).InMem μ') ∧
      ∀ k, Sr2h2rTabAt (S.geo2 orig S.Fr.ξ) k μ' (PT k) (ta k)) ∧
    (∀ k, Sr2h2rTabIn (S.geo2 orig S.Fr.ξ) k (PT k) (ta k) Ab.AUX_END) ∧
    (∀ (b : Fin (S.geo2 orig S.Fr.ξ).base.nOuter) (j : Fin srRootBinDescStride),
      μc (E.ctx.BDESC_BASE + b.val * srRootBinDescStride + j.val) =
        ((S.geo2 orig S.Fr.ξ).base.binRec Ab b).desc j) ∧
    (∀ b, ((S.geo2 orig S.Fr.ξ).base.binRec Ab b).ar.ROW_QUOT = Ab.AUX_END) ∧
    (∀ b, ((S.geo2 orig S.Fr.ξ).base.binRec Ab b).Ok need_IP d) ∧
    -- math
    (S.geo2 orig S.Fr.ξ).base.nOuter ≤ E.x.n * E.x.n ∧
    (S.geo2 orig S.Fr.ξ).nPc ≤ E.x.n * E.x.n ∧
    (∀ k, Sr2h2qPcOK N0c (S.geo2 orig S.Fr.ξ) k) ∧
    (∀ Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ), Sr2h2qWords (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad)) ∧
    ∑ k, sr2h2qT (S.geo2 orig S.Fr.ξ) k (ta k) ≤ Tpc

/-- **The core library** (for one block size `M`, IP need and child threshold): placed at `o`,
procedure `o + entry` (args `TALLY_CTX, nPools, POOL_IN, BASE`, depth `d + 2`) writes the
selection's bins and piece tables from `BASE` on (`Sr2h2qCoreOut`), within its need, `AUX_END`
within `aBnd`, in time `sr2plBudget CQ kQ eQ n`; the piece loop's materializer time is within the
same budget. `kThreshNum = 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001` (`Sel4.OK.hnSub`). -/
def Sr2h2qCoreW (rg : Sr2hpRootGeo) (M : ℕ) (need_IP : List ℕ → Need) (N0c : ℕ) : Prop :=
  ∃ (code : ℕ → List Stmt) (entry N0 CQ kQ : ℕ) (eQ : ℚ) (coreNeed : List ℕ → Need)
    (aBnd : List ℕ → ℕ),
    PolyNeedN coreNeed ∧ (∃ s k : ℕ, ∀ ps, aBnd ps ≤ polyBound s k ps) ∧
    0 ≤ eQ ∧ (eQ : ℝ) ≤ srCeilExp2 ∧
    ∀ (Prog : Program) (o : ℕ), sr2hbAt Prog o (code o) →
    ∀ (planNeed : List ℕ → Need) (E : Sr2PlanEnv), Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (d nPools POOL_IN BASE : ℕ) (p : ℕ → Fin nPools) (μ : ℕ → ℤ),
      Sr2PlanCallPre E d nPools POOL_IN p μ → E.PLAN_SCR ≤ BASE →
      (coreNeed [E.x.n, E.x.q, E.x.K]).Ok E.lim BASE (d + 2) →
      Meets E.lim Prog (o + entry) (d + 2)
        [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ)] μ
        (sr2plBudget CQ kQ eQ E.x.n)
        (fun _ μc => Sr2h2qCoreOut rg M need_IP N0c (aBnd [E.x.n, E.x.q, E.x.K])
          (sr2plBudget CQ kQ eQ E.x.n) E d nPools POOL_IN BASE p μ μc)

set_option linter.unusedVariables false in
/-- **Stub: the selection core** (selection with the merged phase clause, piece tables, bins). -/
def sr2h2q_core.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → ∀ (need_IP : List ℕ → Need), PolyNeedN need_IP →
    ∀ N0c : ℕ, Sr2h2qHyps → Sr2h2qCoreW sr2hrdD.rg M need_IP N0c) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2h2qc`.
The core body is

```
r4 := A(TC, nPools, POOL_IN, BASE)            r5 := B(…, r4)       r6 := C(…, r4, r5)
r7 := D(…, r4..r6)   r8 := E(…, r4..r7)   r9 := F(…, r4..r8)   r10 := G(…, r4..r9);  return 0
```

Stage `X` gets the core's four arguments followed by the ends `R_A, …` of the earlier regions.
It writes its region `[S_X, R_X)`, where `S_A = BASE + 5` and `S_X = R_{X−1}`. It returns
`R_X ≤ S_X + ext`. It keeps all memory below `S_X`; G alone may also write the bin descriptors
and the result block `[BASE, BASE + 5)`. Each region begins with a small header that holds its
addresses. Every stage's data is stated in the stable form `Sr2h2qcLoc`: it holds in each memory
that agrees on the region.

|---|---|---|---|
| A sub-pools | `sr2h2qc_A` | `[nSub, SUB, SRK, ORIG]`: `SUB[j]`, `SRK[j]`, `ORIG[s]` | `Sr2h2qcSub.OK` |
| B digits | `sr2h2qc_B` | `[FR]`: digits `sr2lcDigits φ` | `pe ≤ peB` |
| C frame | `sr2h2qc_C` | `[FRM, DEC, Bd, dims×6]`: `Sr2lcFrameAt` (menu `[F.ent]`), `DEC[c·nMid+m]` | `∀ ξ, S.OK orig`, `max 1 n² ≤ Bd` |
| D labelling | `sr2h2qc_D` | `[EDG, CLS, nb]`: `Sr2lcEdgesAt` of `S.dat.lab` | – |
| E phases | `sr2h2qc_E` | `[PH]`: `Sr2lcPhasesAt` | `Sr2h2sPhase` |
| F piece tables | `sr2h2qc_F` | `[nPc, PTS, FREE0, PEND]`, the tables, reserving `[FREE0, PEND)` | `Σ sz`, `Σ T ≤ T` |
| G bins | `sr2h2qc_G` | result block, bin descriptors, bin arenas `[PEND, AUX_END)` | bins `Ok` |
| math | `sr2h2qc_math` | – | `nOuter, nPc ≤ n²`, `Sr2h2qPcOK`, `Sr2h2qWords` |
| math | `sr2h2qc_edges` | – | `#edges ≤ n²·2^{⌊0.38 log n⌋}` (phase-free; for D, E) |
| math | `sr2h2qc_nOut` | – | `nOut ≤ 2^{⌊0.35 log n⌋}` (phase-free; for G) |

The selection is `A.sel M φ {Fr with ξ := ξ}` (`Sr2h2qcSub.sel`): A gives the sub-pools, B the
digits, C the frame `Fr` (its own `ξ` is irrelevant), E the phases.

Every stage is a library `Sr2h2qcLib X`: code at `o`, entry, threshold `N0`, time
`sr2plBudget C k e n` (`e ≤ 27/10`; stage F: `Sr2h2qcLibF`, `e ≤ srCeilExp2Q`), a polynomial need (given `Ok` at the stage's own start, at
depth `d + 3`) and a polynomial extent bound `ext`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 0. Generic stage library -/

/-- Stage arguments: the core's four arguments, then the earlier region ends. -/
def sr2h2qcArgs (E : Sr2PlanEnv) (nPools POOL_IN BASE : ℕ) (rs : List ℕ) : List ℤ :=
  [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ)] ++ rs.map (fun r : ℕ => (r : ℤ))

/-- A stage's contract at one environment: `Prog i E d nPools POOL_IN BASE p μ0 T ext need`
(`μ0` the core's entry memory, `T` the stage's time, `ext` its extent bound, `need` its need). -/
abbrev Sr2h2qcSpec : Type :=
  Program → ℕ → (E : Sr2PlanEnv) → ℕ → (nPools : ℕ) → ℕ → ℕ → (ℕ → Fin nPools) → (ℕ → ℤ) →
    ℕ → ℕ → Need → Prop

/-- **A stage library**: code at `o`, procedure `o + entry`, meeting `X` with time
`sr2plBudget C k e n`, need `need [n, q, K]` and extent `ext [n, q, K]`. -/
def Sr2h2qcLib (X : Sr2h2qcSpec) : Prop :=
  ∃ (code : ℕ → List Stmt) (entry N0 C k : ℕ) (e : ℚ) (need : List ℕ → Need)
    (ext : List ℕ → ℕ),
    PolyNeedN need ∧ (∃ s k' : ℕ, ∀ ps, ext ps ≤ polyBound s k' ps) ∧ 0 ≤ e ∧ e ≤ 27 / 10 ∧
    ∀ (Prog : Program) (o : ℕ), sr2hbAt Prog o (code o) →
    ∀ (planNeed : List ℕ → Need) (E : Sr2PlanEnv), Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (d nPools POOL_IN BASE : ℕ) (p : ℕ → Fin nPools) (μ0 : ℕ → ℤ),
      Sr2PlanCallPre E d nPools POOL_IN p μ0 → E.PLAN_SCR ≤ BASE →
      X Prog (o + entry) E d nPools POOL_IN BASE p μ0 (sr2plBudget C k e E.x.n)
        (ext [E.x.n, E.x.q, E.x.K]) (need [E.x.n, E.x.q, E.x.K])

/-- **Stage F's library**: as `Sr2h2qcLib`, but with the exponent bound `e ≤ srCeilExp2Q` (the
piece tables and the materializer time `Σ sr2h2qT` are bounded only by the local-steps clause,
`polylog · n^{bill + δ₂}`, not at `27/10`; tail pieces have `R·I ≈ R·n/2`). -/
def Sr2h2qcLibF (X : Sr2h2qcSpec) : Prop :=
  ∃ (code : ℕ → List Stmt) (entry N0 C k : ℕ) (e : ℚ) (need : List ℕ → Need)
    (ext : List ℕ → ℕ),
    PolyNeedN need ∧ (∃ s k' : ℕ, ∀ ps, ext ps ≤ polyBound s k' ps) ∧ 0 ≤ e ∧ e ≤ srCeilExp2Q ∧
    ∀ (Prog : Program) (o : ℕ), sr2hbAt Prog o (code o) →
    ∀ (planNeed : List ℕ → Need) (E : Sr2PlanEnv), Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (d nPools POOL_IN BASE : ℕ) (p : ℕ → Fin nPools) (μ0 : ℕ → ℤ),
      Sr2PlanCallPre E d nPools POOL_IN p μ0 → E.PLAN_SCR ≤ BASE →
      X Prog (o + entry) E d nPools POOL_IN BASE p μ0 (sr2plBudget C k e E.x.n)
        (ext [E.x.n, E.x.q, E.x.K]) (need [E.x.n, E.x.q, E.x.K])

/-- `P` holds at every memory that agrees with `μ` on `[S, R)`. -/
def Sr2h2qcLoc (P : (ℕ → ℤ) → Prop) (μ : ℕ → ℤ) (S R : ℕ) : Prop :=
  ∀ μ'' : ℕ → ℤ, (∀ a, S ≤ a → a < R → μ'' a = μ a) → P μ''

theorem sr2h2qc_loc_keep {P : (ℕ → ℤ) → Prop} {μ μ' : ℕ → ℤ} {S R : ℕ}
    (h : Sr2h2qcLoc P μ S R) (hk : ∀ a, S ≤ a → a < R → μ' a = μ a) : Sr2h2qcLoc P μ' S R :=
  fun μ'' h'' => h μ'' fun a h1 h2 => (h'' a h1 h2).trans (hk a h1 h2)

theorem sr2h2qc_loc_now {P : (ℕ → ℤ) → Prop} {μ : ℕ → ℤ} {S R : ℕ}
    (h : Sr2h2qcLoc P μ S R) : P μ := h μ fun _ _ _ => rfl

/-! ## 1. Stage data and region contents -/

/-- **Sub-pools** (stage A): `sub`, the in-pool rank `srk`, and the input pool of each sub-pool. -/
structure Sr2h2qcSub (E : Sr2PlanEnv) (nPools : ℕ) where
  nSub : ℕ
  sub : Fin E.x.n → Fin nSub
  srk : Fin E.x.n → ℕ
  orig : Fin nSub → Fin nPools
  hn : 0 < E.x.n

/-- The sub-pool clauses of `Sr2hpySel.OK` and the pool compatibility. -/
structure Sr2h2qcSub.OK {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools)
    (p : ℕ → Fin nPools) : Prop where
  hsubdec : ∀ j₁ j₂ : Fin E.x.n, A.sub j₁ = A.sub j₂ → A.srk j₁ = A.srk j₂ → j₁ = j₂
  hrk : ∀ j : Fin E.x.n, A.srk j < sr2hpySL E.x.n
  hpool : ∀ s : Fin A.nSub, (Finset.univ.filter fun j : Fin E.x.n => A.sub j = s).card ≤
    4 * srExpSizeExact (sr2hpcN E.x.n) (1 - srNu2)
  hnSub : A.nSub ≤ 64 * 2 ^ (Nat.log2 E.x.n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)
  horig : ∀ j : Fin E.x.n, p j.val = A.orig (A.sub j)

/-- Frame digits of the root family at sub-pools `A`. -/
abbrev Sr2h2qcDig (M : ℕ) {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools) : Type :=
  Fin (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd → Fin (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).rad

/-- The selection of sub-pools `A`, digits `φ` and frame `Fr`. -/
def Sr2h2qcSub.sel {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools) (M : ℕ)
    (φ : Sr2h2qcDig M A) (Fr : Sr2hpxFr E A.nSub) : Sr2hpySel E sr2hrdD.rg M :=
  ⟨A.nSub, A.sub, A.srk, A.hn, φ, Fr⟩

/-- Region A at `S`: header `[nSub, SUB, SRK, ORIG]`. -/
def Sr2h2qcSubAt {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools) (S : ℕ)
    (μ : ℕ → ℤ) : Prop :=
  ∃ SUB SRK ORIG : ℕ, μ S = (A.nSub : ℤ) ∧ μ (S + 1) = (SUB : ℤ) ∧ μ (S + 2) = (SRK : ℤ) ∧
    μ (S + 3) = (ORIG : ℤ) ∧
    (∀ j : Fin E.x.n, μ (SUB + j.val) = ((A.sub j).val : ℤ)) ∧
    (∀ j : Fin E.x.n, μ (SRK + j.val) = (A.srk j : ℤ)) ∧
    (∀ s : Fin A.nSub, μ (ORIG + s.val) = ((A.orig s).val : ℤ))

/-- Region B at `S`: header `[FR]`, the digits of `φ` at `FR`. -/
def Sr2h2qcDigAt {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools}
    (φ : Sr2h2qcDig M A) (S : ℕ) (μ : ℕ → ℤ) : Prop :=
  ∃ FR : ℕ, μ S = (FR : ℤ) ∧ Sr2lcDigitsAt μ FR (sr2lcDigits φ)

/-- Region C at `S`: header `[FRM, DEC, Bd, BC, AB, AC, ACU, ABU, CU]` (the frame's dims), the frame at `FRM` (menu `[F.ent]`, index `0`),
the decoder `DEC[c·nMid + m] = dec c m` for outer bins `c`. -/
def Sr2h2qcFrmAt {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub) (S : ℕ) (μ : ℕ → ℤ) :
    Prop :=
  ∃ FRM DEC : ℕ, μ S = (FRM : ℤ) ∧ μ (S + 1) = (DEC : ℤ) ∧ μ (S + 2) = (Fr.Bd : ℤ) ∧
    μ (S + 3) = (Fr.F.dims.BC : ℤ) ∧ μ (S + 4) = (Fr.F.dims.AB : ℤ) ∧
    μ (S + 5) = (Fr.F.dims.AC : ℤ) ∧ μ (S + 6) = (Fr.F.dims.ACU : ℤ) ∧
    μ (S + 7) = (Fr.F.dims.ABU : ℤ) ∧ μ (S + 8) = (Fr.F.dims.CU : ℤ) ∧
    Sr2lcFrameAt μ FRM [Fr.F.ent] Fr.F ∧
    ∀ c < Fr.F.nOut, ∀ m : Fin Fr.F.nMid,
      μ (DEC + c * Fr.F.nMid + m.val) = ((Fr.dec c m).val : ℤ)

/-- Region D at `S`: header `[EDG, CLS, nb]`, the edge table of the frame with the labelling's
tuples and the class table `(pop τ, sig τ)` of the selection's labelling. -/
def Sr2h2qcLabAt {E : Sr2PlanEnv} {M : ℕ} (Sl : Sr2hpySel E sr2hrdD.rg M) (S : ℕ)
    (μ : ℕ → ℤ) : Prop :=
  ∃ EDG CLS nb : ℕ, μ S = (EDG : ℤ) ∧ μ (S + 1) = (CLS : ℤ) ∧ μ (S + 2) = (nb : ℤ) ∧
    Sr2lcEdgesAt μ EDG CLS nb (rootInstOfListInst E.x E.w) Sl.sub Sl.Fr.F Sl.dat.lab.etup
      ((List.range Sl.dat.lab.nT).map fun τ => (Sl.dat.lab.pop τ, Sl.dat.lab.sig τ)) ∧
    nb = 1

/-- Region E at `S`: header `[PH]`, the class phases. -/
def Sr2h2qcPhAt {E : Sr2PlanEnv} (nCls : ℕ) (ξ : ℕ → ZMod (2 ^ E.w)) (S : ℕ) (μ : ℕ → ℤ) :
    Prop :=
  ∃ PH : ℕ, μ S = (PH : ℤ) ∧ Sr2lcPhasesAt μ PH nCls ξ

/-- Stage F's data: the table of piece tables, the piece region and the table addresses. -/
structure Sr2h2qcTabD {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) where
  PTS : ℕ
  FREE0 : ℕ
  PEND : ℕ
  PT : Fin G.nPc → ℕ
  ta : Fin G.nPc → Sr2h2rTabAd

/-- Region F at `[S, R)` (memory `μ`, time bound `T` of the materializer loop): header
`[nPc, PTS, FREE0, PEND]`, the table of piece tables, the piece tables (stable on
`[S, FREE0)`), their range, and the reserved piece region `[FREE0, PEND)`. -/
def Sr2h2qcTabsAt {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (Tb : Sr2h2qcTabD G)
    (S R T : ℕ) (μ : ℕ → ℤ) : Prop :=
  μ S = (G.nPc : ℤ) ∧ μ (S + 1) = (Tb.PTS : ℤ) ∧ μ (S + 2) = (Tb.FREE0 : ℤ) ∧
    μ (S + 3) = (Tb.PEND : ℤ) ∧
    S + 4 ≤ Tb.PTS ∧ Tb.PTS + G.nPc ≤ Tb.FREE0 ∧
    (∀ k : Fin G.nPc, μ (Tb.PTS + k.val) = (Tb.PT k : ℤ)) ∧
    (∀ μ' : ℕ → ℤ, (∀ a, S ≤ a → a < Tb.FREE0 → μ' a = μ a) →
      ∀ k, Sr2h2rTabAt G k μ' (Tb.PT k) (Tb.ta k)) ∧
    (∀ k, Sr2h2rTabIn G k (Tb.PT k) (Tb.ta k) Tb.FREE0) ∧
    Tb.FREE0 + ∑ k, sr2h2qSz G k (Tb.ta k) ≤ Tb.PEND ∧ Tb.PEND ≤ R ∧
    ∑ k, sr2h2qT G k (Tb.ta k) ≤ T

/-! ## 2. Stage contexts (the facts after each stage) -/

section Ctx

variable (M : ℕ) (E : Sr2PlanEnv) {nPools : ℕ} (p : ℕ → Fin nPools) (BASE : ℕ)
  (μ0 μ : ℕ → ℤ)

/-- After A. -/
def Sr2h2qcCtxA (RA : ℕ) (A : Sr2h2qcSub E nPools) : Prop :=
  (∀ a < BASE, μ a = μ0 a) ∧ A.OK p ∧ BASE + 5 ≤ RA ∧
    Sr2h2qcLoc (Sr2h2qcSubAt A (BASE + 5)) μ (BASE + 5) RA

/-- After B. -/
def Sr2h2qcCtxB (RA RB : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A) : Prop :=
  Sr2h2qcCtxA E p BASE μ0 μ RA A ∧ RA ≤ RB ∧
    (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).pe (sr2lcDigits φ) ≤
      (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).peB ∧
    Sr2h2qcLoc (Sr2h2qcDigAt φ RA) μ RA RB

/-- After C. -/
def Sr2h2qcCtxC (RA RB RC : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub) : Prop :=
  Sr2h2qcCtxB M E p BASE μ0 μ RA RB A φ ∧ RB ≤ RC ∧
    (∀ ξ : ℕ → ZMod (2 ^ E.w), (A.sel M φ { Fr with ξ := ξ }).OK A.orig) ∧
    (1 ≤ Fr.Bd ∧ E.x.n * E.x.n ≤ Fr.Bd) ∧
    Sr2h2qcLoc (Sr2h2qcFrmAt Fr RB) μ RB RC

/-- After D. -/
def Sr2h2qcCtxD (RA RB RC RD : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub) : Prop :=
  Sr2h2qcCtxC M E p BASE μ0 μ RA RB RC A φ Fr ∧ RC ≤ RD ∧
    Sr2h2qcLoc (Sr2h2qcLabAt (A.sel M φ Fr) RC) μ RC RD

/-- After E. -/
def Sr2h2qcCtxE (RA RB RC RD RE : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub) (ξ : ℕ → ZMod (2 ^ E.w)) : Prop :=
  Sr2h2qcCtxD M E p BASE μ0 μ RA RB RC RD A φ Fr ∧ RD ≤ RE ∧
    Sr2h2sPhase (A.sel M φ { Fr with ξ := ξ }) A.orig ∧
    Sr2h2qcLoc (Sr2h2qcPhAt Fr.F.nCls ξ RD) μ RD RE

/-- After F (`T`: the bound on the materializer loop's time). -/
def Sr2h2qcCtxF (T RA RB RC RD RE RF : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub) (ξ : ℕ → ZMod (2 ^ E.w))
    (Tb : Sr2h2qcTabD ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ)) : Prop :=
  Sr2h2qcCtxE M E p BASE μ0 μ RA RB RC RD RE A φ Fr ξ ∧ RE ≤ RF ∧
    Sr2h2qcTabsAt ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ) Tb RE RF T μ

end Ctx

/-- The common post shape of stages A–F: return `R ∈ [S, S + ext]`, keep memory below `S`. -/
def Sr2h2qcRet (S ext : ℕ) (μ : ℕ → ℤ) (r : ℤ) (μ' : ℕ → ℤ) (R : ℕ) : Prop :=
  r = (R : ℤ) ∧ S ≤ R ∧ R ≤ S + ext ∧ ∀ a < S, μ' a = μ a

/-! ## 3. The stage contracts -/

/-- **Stage A, sub-pools.** -/
def Sr2h2qcSpecA : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ μ : ℕ → ℤ, (∀ a < BASE, μ a = μ0 a) → nd.Ok E.lim (BASE + 5) (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE []) μ T fun r μ' =>
      ∃ RA : ℕ, Sr2h2qcRet (BASE + 5) ext μ r μ' RA ∧
        ∃ A : Sr2h2qcSub E nPools, A.OK p ∧ Sr2h2qcLoc (Sr2h2qcSubAt A (BASE + 5)) μ' (BASE + 5) RA

/-- **Stage B, the digits** (root estimator `pe ≤ peB`). -/
def Sr2h2qcSpecB (M : ℕ) : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (RA : ℕ) (A : Sr2h2qcSub E nPools), Sr2h2qcCtxA E p BASE μ0 μ RA A →
    nd.Ok E.lim RA (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA]) μ T fun r μ' =>
      ∃ RB : ℕ, Sr2h2qcRet RA ext μ r μ' RB ∧ ∃ φ : Sr2h2qcDig M A,
        (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).pe (sr2lcDigits φ) ≤
          (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).peB ∧
        Sr2h2qcLoc (Sr2h2qcDigAt φ RA) μ' RA RB

/-- **Stage C, the frame** (frame, decoder, coefficient bound; the selection rule `OK`). -/
def Sr2h2qcSpecC (M : ℕ) : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (RA RB : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A),
    Sr2h2qcCtxB M E p BASE μ0 μ RA RB A φ → nd.Ok E.lim RB (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB]) μ T fun r μ' =>
      ∃ RC : ℕ, Sr2h2qcRet RB ext μ r μ' RC ∧ ∃ Fr : Sr2hpxFr E A.nSub,
        (∀ ξ : ℕ → ZMod (2 ^ E.w), (A.sel M φ { Fr with ξ := ξ }).OK A.orig) ∧
        (1 ≤ Fr.Bd ∧ E.x.n * E.x.n ≤ Fr.Bd) ∧
        Sr2h2qcLoc (Sr2h2qcFrmAt Fr RB) μ' RB RC

/-- **Stage D, the labelling tables** (edges with tuples, tuple classes). -/
def Sr2h2qcSpecD (M : ℕ) : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (RA RB RC : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub),
    Sr2h2qcCtxC M E p BASE μ0 μ RA RB RC A φ Fr → nd.Ok E.lim RC (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC]) μ T fun r μ' =>
      ∃ RD : ℕ, Sr2h2qcRet RC ext μ r μ' RD ∧
        Sr2h2qcLoc (Sr2h2qcLabAt (A.sel M φ Fr) RC) μ' RC RD

/-- **Stage E, the phases** (pessimistic estimator: the merged phase clause). -/
def Sr2h2qcSpecE (M : ℕ) : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (RA RB RC RD : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub),
    Sr2h2qcCtxD M E p BASE μ0 μ RA RB RC RD A φ Fr → nd.Ok E.lim RD (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD]) μ T
      fun r μ' =>
      ∃ RE : ℕ, Sr2h2qcRet RD ext μ r μ' RE ∧ ∃ ξ : ℕ → ZMod (2 ^ E.w),
        Sr2h2sPhase (A.sel M φ { Fr with ξ := ξ }) A.orig ∧
        Sr2h2qcLoc (Sr2h2qcPhAt Fr.F.nCls ξ RD) μ' RD RE

/-- **Stage F, the piece tables** of the canonical merged pieces (`wRed` by `sr2hpcPar`). -/
def Sr2h2qcSpecF (M : ℕ) : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (RA RB RC RD RE : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub) (ξ : ℕ → ZMod (2 ^ E.w)),
    Sr2h2qcCtxE M E p BASE μ0 μ RA RB RC RD RE A φ Fr ξ → nd.Ok E.lim RE (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE]) μ T
      fun r μ' =>
      ∃ RF : ℕ, Sr2h2qcRet RE ext μ r μ' RF ∧
        ∃ Tb : Sr2h2qcTabD ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ),
          Sr2h2qcTabsAt ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ) Tb RE RF T μ'

/-- Stage G's output: the bin addresses, the result block, the bins. -/
def Sr2h2qcBinsOut (need_IP : List ℕ → Need) (E : Sr2PlanEnv) (d : ℕ) {nPools : ℕ}
    (G : Sr2hp2Geo E nPools) (Tb : Sr2h2qcTabD G) (POOL_IN BASE R : ℕ) (μ' : ℕ → ℤ) : Prop :=
  ∃ Ab : Sr2hpAddr E G.base, Ab.POOL_IN = POOL_IN ∧
    μ' BASE = (G.base.nOuter : ℤ) ∧ μ' (BASE + 1) = (G.nPc : ℤ) ∧ μ' (BASE + 2) = (Tb.PTS : ℤ) ∧
    μ' (BASE + 3) = (Tb.FREE0 : ℤ) ∧ μ' (BASE + 4) = (Ab.AUX_END : ℤ) ∧
    Tb.PEND ≤ Ab.AUX_END ∧ Ab.AUX_END ≤ R ∧
    (∀ μ'', Sr2h2qAgree E BASE Tb.FREE0 Tb.PEND Ab.AUX_END μ' μ'' →
      ∀ b, (G.base.binRec Ab b).InMem μ'') ∧
    (∀ (b : Fin G.base.nOuter) (j : Fin srRootBinDescStride),
      μ' (E.ctx.BDESC_BASE + b.val * srRootBinDescStride + j.val) = (G.base.binRec Ab b).desc j) ∧
    (∀ b, (G.base.binRec Ab b).ar.ROW_QUOT = Ab.AUX_END) ∧
    (∀ b, (G.base.binRec Ab b).Ok need_IP d)

/-- **Stage G, the bins** (bin arenas from `PEND`, bin descriptors, the result block). It keeps
memory below `RF` except the bin descriptors and the result block. -/
def Sr2h2qcSpecG (M : ℕ) (need_IP : List ℕ → Need) : Sr2h2qcSpec :=
  fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (TF RA RB RC RD RE RF : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub) (ξ : ℕ → ZMod (2 ^ E.w))
    (Tb : Sr2h2qcTabD ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ)),
    Sr2h2qcCtxF M E p BASE μ0 μ TF RA RB RC RD RE RF A φ Fr ξ Tb → nd.Ok E.lim RF (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF]) μ T
      fun r μ' =>
      ∃ RG : ℕ, r = (RG : ℤ) ∧ RF ≤ RG ∧ RG ≤ RF + ext ∧
        (∀ a < RF, ¬ (E.ctx.BDESC_BASE ≤ a ∧ a < E.ctx.RDESC_BASE) →
          ¬ (BASE ≤ a ∧ a < BASE + 5) → μ' a = μ a) ∧
        Sr2h2qcBinsOut need_IP E d ((A.sel M φ { Fr with ξ := ξ }).geo2 A.orig ξ) Tb POOL_IN
          BASE RG μ'

set_option linter.unusedVariables false in
/-- **Stub: stage A**, the sub-pools (chunks of `2^{⌊p log₂ n⌋}` names of each input pool). -/
def sr2h2qc_A.stmt (_ : Sr2h2qcLib Sr2h2qcSpecA) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub: stage B**, the root digits (greedy on the 6 root tests' estimators). -/
def sr2h2qc_B.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qcSpecB M)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub: stage C**, the frame of the digits (writers `sr2lkrfw`, `sr2lkrft`). -/
def sr2h2qc_C.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qcSpecC M)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub: stage D**, the labelling tables. -/
def sr2h2qc_D.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qcSpecD M)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub: stage E**, the phases. -/
def sr2h2qc_E.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qcSpecE M)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub: stage F**, the piece tables (with `hinc0`; `wRed` by `sr2hpcPar`). -/
def sr2h2qc_F.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLibF (Sr2h2qcSpecF M)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub: stage G**, the bins. -/
def sr2h2qc_G.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → ∀ need_IP : List ℕ → Need, PolyNeedN need_IP →
    Sr2h2qcLib (Sr2h2qcSpecG M need_IP)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub: the math facts** of a selection with the merged rule: counts, the address-free piece
facts and the word bounds. -/
def sr2h2qc_math.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → ∀ N0c : ℕ, Sr2h2qHyps → ∃ N1 : ℕ,
    ∀ (N0 : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (S : Sr2hpySel E sr2hrdD.rg M)
      (orig : Fin S.nSub → Fin nPools), S.OK2 orig → (∀ j : Fin E.x.n, p j.val = orig (S.sub j)) →
      (E.x.n : ℤ) ^ 6 ≤ E.lim.word →
      ∀ Ad : Sr2hp2Addr E (S.geo2 orig S.Fr.ξ),
      (S.geo2 orig S.Fr.ξ).base.nOuter ≤ E.x.n * E.x.n ∧
      (S.geo2 orig S.Fr.ξ).nPc ≤ E.x.n * E.x.n ∧
      (∀ k, Sr2h2qPcOK N0c (S.geo2 orig S.Fr.ξ) k) ∧
      Sr2h2qWords (sr2hp2Layout p (S.geo2 orig S.Fr.ξ) Ad)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub: the edge count** of a frame selected by the (frame-only) rule: at most
`C·n^{2.38}` frame edges. Phase-free, so stages D and E may use it during their runs. -/
def sr2h2qc_edges.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 : ℕ,
    ∀ (N0 : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (S : Sr2hpySel E sr2hrdD.rg M) (orig : Fin S.nSub → Fin nPools), S.OK orig →
      (sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F).card ≤
        E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub: the outer bin count** of a frame selected by the (frame-only) rule: at most
`2^{⌊0.35·log₂ n⌋}` (test 3: about `n^{0.3433}`). Phase-free, for stage G's time. -/
def sr2h2qc_nOut.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 : ℕ,
    ∀ (N0 : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (S : Sr2hpySel E sr2hrdD.rg M) (orig : Fin S.nSub → Fin nPools), S.OK orig →
      S.Fr.F.nOut ≤ 2 ^ (Nat.log2 E.x.n * 35 / 100)) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2h2qcc`.
`ModSr2Hub2PlanQCoreC` composes them into `sr2h2qc_C_done`.

* **Frame** `sr2h2qcc_fr`, spec `Sr2h2qccSpecFr`. It writes the six entry dimensions
  `BC, AB, AC, ACU, ABU, CU` at `RB + 3 … RB + 8` (header words of region C) and the root frame
  `sr2h2qccF M A φ = (dat φ).frame sub` (`Sr2lcFrameAt`, menu `[F.ent]`) at `RB + 9`, and returns
  the end `R1`. The data is `dat = sr2hreDat e inv (sr2lagDat lay M π' …)`, with
  `lay = sr2hrdLay M n`, `π' j' = j' % nSub` on `numJ' = SL·nSub`, `e j = srk j·nSub + sub j`.
  So BIN/ROW/PCL/Φ and the header are those of the affine frame of `lay` at `π'`, and
  `MID[v·n + j] = MID'[v·numJ' + e j]`. The generic affine wFrame top lemma (agreed with
  a1d89f72b9678eee6, lay-generic, point data `sr2lakptCore_meets` from a773cac273f047a2e (after a2f7f68160bd8145f)) gives
  `MID'`. Inputs in memory: the digits (region B), `SUB`, `SRK` (region A), the tally context.
* **Decoder** `sr2h2qcc_dec`, spec `Sr2h2qccSpecDec`. It writes
  `DEC[c·nMid + m] = sr2h2qccDec M A φ c m` at `R1`, for `c < nOut`.
  All stores to one cell write the
  same name (`Sr2lcFrameOK.func`), so the result is the canonical `sr2h2qccDec`.
* **Math** `sr2h2qcc_math`: the dimension clauses `hI`, `hRP`, `hMP` of `Sr2hpySel.OK` at
  selected digits. Everything else in `OK` is proved in ModSr2Hub2PlanQCoreC from existing lemmas.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Defs

variable (M : ℕ) {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)

/-- The root frame datum at sub-pools `A` and digits `φ`. -/
noncomputable abbrev sr2h2qccDat : Sr2lakDat E.x.n E.x.n A.nSub :=
  (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).dat φ

/-- **The root frame** at sub-pools `A` and digits `φ`. -/
noncomputable abbrev sr2h2qccF : Sr2lcFrame E.x.n E.x.n A.nSub :=
  (sr2h2qccDat M A φ).frame A.sub

/-- **The canonical decoder**: some enabled name of outer bin `c` and middle `m`, else `0`. -/
noncomputable def sr2h2qccDec (c : ℕ) (m : Fin (sr2h2qccF M A φ).nMid) : Fin E.x.n := by
  classical
  exact if h : ∃ v : Fin E.x.n, ∃ j : Fin E.x.n, ((rootInstOfListInst E.x E.w).L v j).Nonempty ∧
      ((sr2h2qccF M A φ).bin (v, A.sub j)).val /
        (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t = c ∧ (sr2h2qccF M A φ).mid v j = m
    then Classical.choose (Classical.choose_spec h) else ⟨0, A.hn⟩

end Defs

/-- The coefficient bound of the root products: `n²`. -/
def sr2h2qccBd (n : ℕ) : ℕ := n * n

/-- The frame region at `S`: the six dimensions `BC, AB, AC, ACU, ABU, CU` at `S … S + 5`, then
the frame at `S + 6`. -/
def Sr2h2qccFrAt {numR numJ nP : ℕ} (F : Sr2lcFrame numR numJ nP) (S : ℕ) (μ : ℕ → ℤ) : Prop :=
  μ S = (F.dims.BC : ℤ) ∧ μ (S + 1) = (F.dims.AB : ℤ) ∧ μ (S + 2) = (F.dims.AC : ℤ) ∧
    μ (S + 3) = (F.dims.ACU : ℤ) ∧ μ (S + 4) = (F.dims.ABU : ℤ) ∧ μ (S + 5) = (F.dims.CU : ℤ) ∧
    Sr2lcFrameAt μ (S + 6) [F.ent] F

/-- The decoder table at `S`. -/
def Sr2h2qccDecAt (M : ℕ) {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools)
    (φ : Sr2h2qcDig M A) (S : ℕ) (μ : ℕ → ℤ) : Prop :=
  ∀ c < (sr2h2qccF M A φ).nOut, ∀ m : Fin (sr2h2qccF M A φ).nMid,
    μ (S + c * (sr2h2qccF M A φ).nMid + m.val) = ((sr2h2qccDec M A φ c m).val : ℤ)

/-- **Sub-stage C1, the frame**: args `[TC, nPools, POOL_IN, BASE, RA, RB]`; it writes the
frame in `[RB + 3, R1)` and keeps all memory below `RB + 3` (the header cells included). -/
def Sr2h2qccSpecFr (M : ℕ) : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (RA RB : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A),
    Sr2h2qcCtxB M E p BASE μ0 μ RA RB A φ → nd.Ok E.lim (RB + 3) (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB]) μ T fun r μ' =>
      ∃ R1 : ℕ, Sr2h2qcRet (RB + 3) ext μ r μ' R1 ∧
        Sr2h2qcLoc (Sr2h2qccFrAt (sr2h2qccF M A φ) (RB + 3)) μ' (RB + 3) R1

/-- **Sub-stage C2, the decoder**: args `[TC, nPools, POOL_IN, BASE, RA, RB, R1]`; it writes the
decoder table in `[R1, R2)` and keeps all memory below `R1`. -/
def Sr2h2qccSpecDec (M : ℕ) : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (RA RB R1 : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A),
    Sr2h2qcCtxB M E p BASE μ0 μ RA RB A φ → RB + 3 ≤ R1 →
    Sr2h2qcLoc (Sr2h2qccFrAt (sr2h2qccF M A φ) (RB + 3)) μ (RB + 3) R1 →
    nd.Ok E.lim R1 (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, R1]) μ T fun r μ' =>
      ∃ R2 : ℕ, Sr2h2qcRet R1 ext μ r μ' R2 ∧ Sr2h2qcLoc (Sr2h2qccDecAt M A φ R1) μ' R1 R2

set_option linter.unusedVariables false in
/-- **Stub: sub-stage C1**, the root frame (generic affine wFrame at `sr2hrdLay`, `π'`, then the
`MID` composition with `e`). -/
def sr2h2qcc_fr.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qccSpecFr M)) :
    Prop := True


set_option linter.unusedVariables false in
/-- **Stub (math): the dimension clauses** of `Sr2hpySel.OK` at selected digits. -/
def sr2h2qcc_math.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → ∀ (N0 : ℕ) (planNeed : List ℕ → Need)
    (E : Sr2PlanEnv), Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (p : ℕ → Fin nPools) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A), A.OK p →
    (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).pe (sr2lcDigits φ) ≤
      (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).peB →
    E.x.n ≤ (incMixDims (sr2h2qccDat M A φ).ent.1 (sr2h2qccDat M A φ).ent.2).BC ^
        (sr2h2qccDat M A φ).t ∧
      (sr2h2qccDat M A φ).pts.nRP ≤
        (incMixDims (sr2h2qccDat M A φ).ent.1 (sr2h2qccDat M A φ).ent.2).AC ^
          (sr2h2qccDat M A φ).t ∧
      (sr2h2qccDat M A φ).pts.nMP ≤
        (incMixDims (sr2h2qccDat M A φ).ent.1 (sr2h2qccDat M A φ).ent.2).AB ^
          (sr2h2qccDat M A φ).t) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2h2qcd`. Stage D (`sr2h2qc_D`) = the sub-stage `sr2h2qcd_ed` (spec `Sr2h2qcdSpecEd`)
plus the header store `M[RC] := RC + 3` (ModSr2Hub2PlanQCoreD).

**The sub-stage is the affine wEdges computation at the root.** The root labelling is the affine
labelling pulled back along `e` (`sr2hreLab`). Its tuple index depends on the name only through its
pool (`sr2lagLab.etup` reads `π x.2.1`), so it is the affine labelling
`sr2lagLab φ sub v₀ j₀` on the hub names with `π = sub` (`sr2h2qcd_etup_eq`, by `sr2hre_P_E`). `nT`, `pop` and
`sig` agree by `rfl` (`nb = lay.nTy = 1`). The frame's `bin` and `row` are also those of
`(sr2lagDat lay M sub …).frame sub` (`rfl`). So the sub-stage is the generic
affine wEdges body (design G: writer `Sr2lkrgSpec` over the frame tables of region C, the etup
pass `sr2lkrgEt_goal` with the affine etup callback, the class table `sr2lake4Cls`). It runs at
`lay = sr2hrdLay M n`, `numR = numJ = n`, `nP = nSub`, `π = sub` (the `SUB` table of region A),
with the root CSR `L_OFF`.

Sub-stage contract: args `[TC, nPools, POOL_IN, BASE, RA, RB, RC]`. It writes `[RC + 1, R1)`:
`M[RC+1] = CLS`, `M[RC+2] = 1`, the edge table at `RC + 3` and the class table at `CLS`. It keeps
all memory below `RC + 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Defs

variable (M : ℕ) {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)

/-- The affine labelling of the root layout on the hub names, `π = sub`. -/
noncomputable abbrev sr2h2qcdLab : Sr2lvtLab E.x.n E.x.n A.nSub :=
  sr2lagLab (φ : Sr2lakDig (sr2hrdLay M E.x.n)) A.sub ⟨0, A.hn⟩ ⟨0, A.hn⟩

/-- The class list `(pop τ, sig τ)` of a labelling. -/
def sr2h2qcdCls {numR numJ nP : ℕ} (L : Sr2lvtLab numR numJ nP) : List (ℕ × List ℕ) :=
  (List.range L.nT).map fun τ => (L.pop τ, L.sig τ)

theorem sr2h2qcd_cls_congr {numR numJ nP : ℕ} {L L' : Sr2lvtLab numR numJ nP} (h1 : L.nT = L'.nT)
    (h2 : L.pop = L'.pop) (h3 : L.sig = L'.sig) : sr2h2qcdCls L = sr2h2qcdCls L' := by
  unfold sr2h2qcdCls; rw [h1, h2, h3]

theorem sr2h2qcd_nT_eq : (sr2h2qccDat M A φ).lab.nT = (sr2h2qcdLab M A φ).nT := rfl

theorem sr2h2qcd_pop_eq : (sr2h2qccDat M A φ).lab.pop = (sr2h2qcdLab M A φ).pop := rfl

theorem sr2h2qcd_sig_eq : (sr2h2qccDat M A φ).lab.sig = (sr2h2qcdLab M A φ).sig := rfl

/-- The root tuple index is the affine one at `π = sub` (the pool of `e j` is `sub j`). -/
theorem sr2h2qcd_etup_eq :
    (sr2h2qccDat M A φ).lab.etup = (sr2h2qcdLab M A φ).etup := by
  funext x
  show (sr2lagLab (φ : Sr2lakDig (sr2hrdLay M E.x.n)) (sr2hreP (SL := sr2hpySL E.x.n)) ⟨0, A.hn⟩
      (sr2hreE (sr2hpySL_pos E.x.n) A.sub A.srk ⟨0, A.hn⟩)).etup
      (sr2hreEdge (sr2hreE (sr2hpySL_pos E.x.n) A.sub A.srk) x) = (sr2h2qcdLab M A φ).etup x
  simp only [sr2h2qcdLab, sr2lagLab, sr2hreEdge]
  rw [sr2hre_P_E]

theorem sr2h2qcd_cls_eq :
    sr2h2qcdCls (sr2h2qccDat M A φ).lab = sr2h2qcdCls (sr2h2qcdLab M A φ) :=
  sr2h2qcd_cls_congr (sr2h2qcd_nT_eq M A φ) (sr2h2qcd_pop_eq M A φ) (sr2h2qcd_sig_eq M A φ)

end Defs

/-- The sub-stage's region at `RC`: `CLS` at `RC + 1`, `nb = 1` at `RC + 2`, the edge table at
`RC + 3` (affine tuple index, root frame), the class table at `CLS`. -/
def Sr2h2qcdEdAt (M : ℕ) {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools)
    (φ : Sr2h2qcDig M A) (RC : ℕ) (μ : ℕ → ℤ) : Prop :=
  ∃ CLS : ℕ, μ (RC + 1) = (CLS : ℤ) ∧ μ (RC + 2) = 1 ∧
    Sr2lcEdgesAt μ (RC + 3) CLS 1 (rootInstOfListInst E.x E.w) A.sub (sr2h2qccF M A φ)
      (sr2h2qcdLab M A φ).etup (sr2h2qcdCls (sr2h2qcdLab M A φ))

/-- **Sub-stage D1, the edge and class tables.** -/
def Sr2h2qcdSpecEd (M : ℕ) : Sr2h2qcSpec := fun Prog i E d nPools POOL_IN BASE p μ0 T ext nd =>
  ∀ (μ : ℕ → ℤ) (RA RB RC : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (Fr : Sr2hpxFr E A.nSub),
    Sr2h2qcCtxC M E p BASE μ0 μ RA RB RC A φ Fr → nd.Ok E.lim (RC + 1) (d + 3) →
    Meets E.lim Prog i (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC]) μ T fun r μ' =>
      ∃ R1 : ℕ, Sr2h2qcRet (RC + 1) ext μ r μ' R1 ∧
        Sr2h2qcLoc (Sr2h2qcdEdAt M A φ RC) μ' (RC + 1) R1

set_option linter.unusedVariables false in
/-- **Stub: sub-stage D1**, the root's affine wEdges tables (generic design-G body). -/
def sr2h2qcd_ed.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qcdSpecEd M)) :
    Prop := True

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
# Hub planner core, stage D1 (root wEdges): the root bridges (`ModSr2Hub2PlanQCoreDEdBr`)

Prefix `sr2h2qdb`. Pure bridges for `sr2h2qcd_ed` (ModSr2Hub2PlanQCoreDS):
* `sr2h2qdb_cls`: the class list of the affine tuples `sr2lake4Cls φ` is `sr2h2qcdCls` of the
  affine labelling (through `sr2lake6_cls_bridge`);
* `sr2h2qdb_EL_len`: `|sr2lkrgEL| = |sr2lcEdges|` (the writer's edge list has no duplicates);
* `sr2h2qdb_copy`: the edge and class tables survive a copy of the edge table to `D` (the class
  table stays where it is);
* `sr2h2qdb_frame_tabs`: the BIN/ROW tables of region C's frame in the core's form.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The class list of the affine tuples is the `(pop, sig)` list of the affine labelling. -/
theorem sr2h2qdb_cls {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    (rd : Sr2lcRd numI w) (v₀ : Fin numR) (j₀ : Fin numJ) :
    sr2lake4Cls φ = sr2h2qcdCls (sr2lagLab φ π v₀ j₀) := by
  rw [← sr2lake6_cls_bridge φ inst π F rd (fun _ => 0) v₀ j₀]
  unfold sr2lvtTups sr2h2qcdCls
  rw [List.map_map]
  rfl

/-- At the root: `sr2lake4Cls φ = sr2h2qcdCls (sr2h2qcdLab M A φ)`. -/
theorem sr2h2qdb_cls_root (M : ℕ) {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools)
    (φ : Sr2h2qcDig M A) :
    sr2lake4Cls (φ : Sr2lakDig (sr2hrdLay M E.x.n)) = sr2h2qcdCls (sr2h2qcdLab M A φ) :=
  sr2h2qdb_cls _ (rootInstOfListInst E.x E.w) A.sub (sr2h2qccF M A φ)
    ⟨fun _ => 0, fun _ => ⟨0, A.hn⟩, fun _ => 0⟩ ⟨0, A.hn⟩ ⟨0, A.hn⟩

/-- The root layout has one type. -/
theorem sr2h2qdb_nTy (M n : ℕ) : (sr2hrdLay M n).nTy = 1 := rfl

/-- The writer's edge list has the length of the frame's edge set. -/
theorem sr2h2qdb_EL_len {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) :
    (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length =
      (sr2lcEdges inst π F).card := by
  rw [← sr2lkrg_EL_toFinset inst π F, List.toFinset_card_of_nodup (sr2lkrg_EL_nodup _ _ _ _)]

/-- **Copy of the edge table**: if `μ'` holds the `1 + 5·|lst|` words of the edge table of `μ`
at `D` and agrees with `μ` on the class table, then the tables are stored at `(D, CLS)`. -/
theorem sr2h2qdb_copy {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} {etup : Sr2lcEdge numR numJ nP → ℕ}
    {cls : List (ℕ × List ℕ)} {μ μ' : ℕ → ℤ} {S D CLS nb nE : ℕ}
    (h : Sr2lcEdgesAt μ S CLS nb inst π F etup cls) (hnE : μ S = (nE : ℤ))
    (hcp : ∀ i < 1 + 5 * nE, μ' (D + i) = μ (S + i))
    (hcl : ∀ a, CLS ≤ a → a < CLS + 1 + (1 + nb) * cls.length → μ' a = μ a) :
    Sr2lcEdgesAt μ' D CLS nb inst π F etup cls := by
  obtain ⟨lst, hnd, hfs, h0, hq, hc0, hcτ⟩ := h
  have hlen : lst.length = nE := by rw [h0] at hnE; exact_mod_cast hnE
  refine ⟨lst, hnd, hfs, ?_, fun q hq' => ?_, ?_, fun τ hτ => ?_⟩
  · have := hcp 0 (by omega); simp only [Nat.add_zero] at this; rw [this, h0]
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hq q hq'
    have e : ∀ r < 5, μ' (D + 1 + 5 * q + r) = μ (S + 1 + 5 * q + r) := fun r hr => by
      have := hcp (1 + 5 * q + r) (by omega)
      simpa only [Nat.add_assoc] using this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := e 0 (by norm_num); simp only [Nat.add_zero] at this; rw [this, a1]
    · rw [e 1 (by norm_num), a2]
    · rw [e 2 (by norm_num), a3]
    · rw [e 3 (by norm_num), a4]
    · rw [e 4 (by norm_num), a5]
  · rw [hcl CLS le_rfl (by omega), hc0]
  · obtain ⟨b1, b2, b3⟩ := hcτ τ hτ
    have hm : (1 + nb) * τ + (1 + nb) ≤ (1 + nb) * cls.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hτ
    refine ⟨?_, b2, fun r hr => ?_⟩
    · rw [hcl _ (by omega) (by omega), b1]
    · rw [hcl _ (by omega) (by rw [b2] at hr; omega), b3 r hr]

/-- The BIN/ROW tables of a stored frame, in the writer's form `BIN + (v·nP + a)`. -/
theorem sr2h2qdb_frame_tabs {numR numJ nP : ℕ} {μ : ℕ → ℤ} {FRM : ℕ}
    {menu : List (List IncFactor × ℕ)} {F : Sr2lcFrame numR numJ nP}
    (h : Sr2lcFrameAt μ FRM menu F) :
    ∃ BIN ROW : ℕ, μ (FRM + 5) = (BIN : ℤ) ∧ μ (FRM + 6) = (ROW : ℤ) ∧
      (∀ (v : Fin numR) (a : Fin nP), μ (BIN + (v.val * nP + a.val)) = ((F.bin (v, a)).val : ℤ)) ∧
      (∀ (v : Fin numR) (a : Fin nP), μ (ROW + (v.val * nP + a.val)) = ((F.row (v, a)).val : ℤ)) := by
  obtain ⟨-, BIN, ROW, -, -, -, -, -, -, -, -, -, h5, h6, -, -, -, -, -, -, hb, hr, -, -⟩ := h
  exact ⟨BIN, ROW, h5, h6, fun v a => by rw [← Nat.add_assoc]; exact hb v a,
    fun v a => by rw [← Nat.add_assoc]; exact hr v a⟩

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
# Hub planner core, stage D1: region containment (`ModSr2Hub2PlanQCoreDEdLoc`)

Prefix `sr2h2qdl`. A stable region fact `Sr2h2qcLoc P μ S R` forces every cell that `P` reads as a
natural number into `[S, R)`: otherwise set that cell to `-1` (**`sr2h2qdl_mem`**). Applied to
region C (`Sr2h2qcFrmAt`): the frame header `FRM`, its words `BIN`/`ROW` and the BIN/ROW tables
lie in `[RB, RC)` (**`sr2h2qdl_frm`**).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **A cell read as a natural number lies in the region.** -/
theorem sr2h2qdl_mem {P : (ℕ → ℤ) → Prop} {μ : ℕ → ℤ} {S R a : ℕ} (h : Sr2h2qcLoc P μ S R)
    (hP : ∀ μ'' : ℕ → ℤ, (∀ b, S ≤ b → b < R → μ'' b = μ b) → P μ'' → 0 ≤ μ'' a) :
    S ≤ a ∧ a < R := by
  by_contra hc
  have hag : ∀ b, S ≤ b → b < R → Function.update μ a (-1) b = μ b := fun b h1 h2 =>
    Function.update_of_ne (by omega) _ _
  have := hP _ hag (h _ hag)
  simp at this

/-- **Region C's frame lies in the region**: header, BIN/ROW words and tables. -/
theorem sr2h2qdl_frm {E : Sr2PlanEnv} {nSub : ℕ} {Fr : Sr2hpxFr E nSub} {μ : ℕ → ℤ}
    {RB RC : ℕ} (hC : Sr2h2qcLoc (Sr2h2qcFrmAt Fr RB) μ RB RC) (hn : 0 < E.x.n)
    (hs : 0 < nSub) :
    ∃ FRM BIN ROW : ℕ, μ RB = (FRM : ℤ) ∧ μ (FRM + 5) = (BIN : ℤ) ∧ μ (FRM + 6) = (ROW : ℤ) ∧
      RB < RC ∧ FRM + 7 ≤ RC ∧ RB ≤ BIN ∧ BIN + E.x.n * nSub ≤ RC ∧ RB ≤ ROW ∧
      ROW + E.x.n * nSub ≤ RC ∧
      ∀ μ'' : ℕ → ℤ, (∀ b, RB ≤ b → b < RC → μ'' b = μ b) →
        (∀ (v : Fin E.x.n) (a : Fin nSub),
          μ'' (BIN + (v.val * nSub + a.val)) = ((Fr.F.bin (v, a)).val : ℤ)) ∧
        (∀ (v : Fin E.x.n) (a : Fin nSub),
          μ'' (ROW + (v.val * nSub + a.val)) = ((Fr.F.row (v, a)).val : ℤ)) := by
  obtain ⟨FRM, -, e0, -⟩ := sr2h2qc_loc_now hC
  -- every agreeing memory has its frame at `FRM`
  have hF : ∀ μ'' : ℕ → ℤ, (∀ b, RB ≤ b → b < RC → μ'' b = μ b) → RB < RC →
      Sr2lcFrameAt μ'' FRM [Fr.F.ent] Fr.F := by
    intro μ'' hag hlt
    obtain ⟨FRM', -, e0', -, -, -, -, -, -, -, -, hfa, -⟩ := hC μ'' hag
    have : (FRM' : ℤ) = FRM := by rw [← e0', ← e0, hag RB le_rfl hlt]
    have : FRM' = FRM := by exact_mod_cast this
    subst this
    exact hfa
  have hRB : RB ≤ RB ∧ RB < RC := sr2h2qdl_mem hC fun μ'' _ h => by
    obtain ⟨FRM', -, e0', -⟩ := h
    rw [e0']; positivity
  obtain ⟨-, BIN, ROW, -, -, -, -, -, -, -, -, -, h5, h6, -, -, -, -, -, -, -, -, -, -⟩ :=
    hF μ (fun _ _ _ => rfl) hRB.2
  have m5 := sr2h2qdl_mem (a := FRM + 5) hC fun μ'' hag _ => by
    obtain ⟨-, BIN', -, -, -, -, -, -, -, -, -, -, h5', -⟩ := hF μ'' hag hRB.2
    rw [h5']; positivity
  have m6 := sr2h2qdl_mem (a := FRM + 6) hC fun μ'' hag _ => by
    obtain ⟨-, -, ROW', -, -, -, -, -, -, -, -, -, -, h6', -⟩ := hF μ'' hag hRB.2
    rw [h6']; positivity
  -- the tables of an agreeing memory sit at `BIN`, `ROW`
  have hT : ∀ μ'' : ℕ → ℤ, (∀ b, RB ≤ b → b < RC → μ'' b = μ b) →
      (∀ (v : Fin E.x.n) (a : Fin nSub),
        μ'' (BIN + (v.val * nSub + a.val)) = ((Fr.F.bin (v, a)).val : ℤ)) ∧
      (∀ (v : Fin E.x.n) (a : Fin nSub),
        μ'' (ROW + (v.val * nSub + a.val)) = ((Fr.F.row (v, a)).val : ℤ)) := by
    intro μ'' hag
    obtain ⟨-, BIN', ROW', -, -, -, -, -, -, -, -, -, h5', h6', -, -, -, -, -, -, hb, hr, -, -⟩ :=
      hF μ'' hag hRB.2
    have eB : (BIN' : ℤ) = BIN := by rw [← h5', ← h5, hag _ m5.1 m5.2]
    have eR : (ROW' : ℤ) = ROW := by rw [← h6', ← h6, hag _ m6.1 m6.2]
    have eB' : BIN' = BIN := by exact_mod_cast eB
    have eR' : ROW' = ROW := by exact_mod_cast eR
    subst eB' eR'
    exact ⟨fun v a => by rw [← Nat.add_assoc]; exact hb v a,
      fun v a => by rw [← Nat.add_assoc]; exact hr v a⟩
  have hlast : (E.x.n - 1) * nSub + (nSub - 1) + 1 = E.x.n * nSub := by
    have key : ∀ N S : ℕ, 0 < N → 0 < S → (N - 1) * S + (S - 1) + 1 = N * S := by
      intro N S hN hS
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      obtain ⟨l, rfl⟩ : ∃ l, S = l + 1 := ⟨S - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    exact key _ _ hn hs
  have mB0 := sr2h2qdl_mem (a := BIN + (0 * nSub + 0)) hC fun μ'' hag _ => by
    rw [(hT μ'' hag).1 ⟨0, hn⟩ ⟨0, hs⟩]; positivity
  have mB1 := sr2h2qdl_mem (a := BIN + ((E.x.n - 1) * nSub + (nSub - 1))) hC fun μ'' hag _ => by
    rw [(hT μ'' hag).1 ⟨E.x.n - 1, by omega⟩ ⟨nSub - 1, by omega⟩]; positivity
  have mR0 := sr2h2qdl_mem (a := ROW + (0 * nSub + 0)) hC fun μ'' hag _ => by
    rw [(hT μ'' hag).2 ⟨0, hn⟩ ⟨0, hs⟩]; positivity
  have mR1 := sr2h2qdl_mem (a := ROW + ((E.x.n - 1) * nSub + (nSub - 1))) hC fun μ'' hag _ => by
    rw [(hT μ'' hag).2 ⟨E.x.n - 1, by omega⟩ ⟨nSub - 1, by omega⟩]; positivity
  simp only [Nat.zero_mul, Nat.add_zero] at mB0 mR0
  exact ⟨FRM, BIN, ROW, e0, h5, h6, hRB.2, by omega, mB0.1, by omega, mR0.1, by omega, hT⟩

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
# Hub planner core, stage D1: regions A and B contained (`ModSr2Hub2PlanQCoreDEdCx`)

Prefix `sr2h2qdx`. Same trick as `sr2h2qdl_frm` (ModSr2Hub2PlanQCoreDEdLoc).
* **`sr2h2qdx_sub`**: region A: `nSub` at `S`, `SUB` at `S + 1`, the table `SUB[j] = sub j` in
  `[S, R)`, valid at every memory that agrees on the region.
* **`sr2h2qdx_dig`**: region B: `FR` at `S`, the digits `sr2lcDigits φ` at `FR` in `[S, R)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qdx_sub {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools} {μ : ℕ → ℤ}
    {S R : ℕ} (hA : Sr2h2qcLoc (Sr2h2qcSubAt A S) μ S R) :
    ∃ SUB : ℕ, μ S = (A.nSub : ℤ) ∧ μ (S + 1) = (SUB : ℤ) ∧ S + 1 < R ∧ S ≤ SUB ∧
      SUB + E.x.n ≤ R ∧
      ∀ μ'' : ℕ → ℤ, (∀ b, S ≤ b → b < R → μ'' b = μ b) →
        ∀ j : Fin E.x.n, μ'' (SUB + j.val) = ((A.sub j).val : ℤ) := by
  have hn := A.hn
  obtain ⟨SUB0, -, -, e0, e1, -⟩ := sr2h2qc_loc_now hA
  have m1 := sr2h2qdl_mem hA (a := S + 1) fun μ'' hag _ => by
    obtain ⟨SUB', -, -, -, e1', -⟩ := hA μ'' hag
    rw [e1']; positivity
  have hT : ∀ μ'' : ℕ → ℤ, (∀ b, S ≤ b → b < R → μ'' b = μ b) →
      ∀ j : Fin E.x.n, μ'' (SUB0 + j.val) = ((A.sub j).val : ℤ) := by
    intro μ'' hag j
    obtain ⟨SUB', -, -, -, e1', -, -, tb, -⟩ := hA μ'' hag
    have : (SUB' : ℤ) = SUB0 := by rw [← e1', ← e1, hag _ m1.1 m1.2]
    have h' : SUB' = SUB0 := by exact_mod_cast this
    subst h'
    exact tb j
  have hlast := Nat.sub_add_cancel hn
  have mS := sr2h2qdl_mem hA (a := S) fun μ'' hag _ => by
    obtain ⟨-, -, -, e0', -⟩ := hA μ'' hag
    rw [e0']; positivity
  have m0 := sr2h2qdl_mem hA (a := SUB0 + 0) fun μ'' hag _ => by
    rw [hT μ'' hag ⟨0, hn⟩]; positivity
  have m1' := sr2h2qdl_mem hA (a := SUB0 + (E.x.n - 1)) fun μ'' hag _ => by
    rw [hT μ'' hag ⟨E.x.n - 1, by omega⟩]; positivity
  exact ⟨SUB0, e0, e1, m1.2, by omega, by omega, hT⟩

theorem sr2h2qdx_dig {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {μ : ℕ → ℤ} {S R : ℕ} (hB : Sr2h2qcLoc (Sr2h2qcDigAt φ S) μ S R)
    (hnd : 0 < (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd) :
    ∃ FR : ℕ, μ S = (FR : ℤ) ∧ S < R ∧ FR + (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd ≤ R ∧
      ∀ μ'' : ℕ → ℤ, (∀ b, S ≤ b → b < R → μ'' b = μ b) → Sr2lcDigitsAt μ'' FR (sr2lcDigits φ) := by
  obtain ⟨FR, e0, -⟩ := sr2h2qc_loc_now hB
  have mS := sr2h2qdl_mem hB (a := S) fun μ'' hag _ => by
    obtain ⟨FR', e0', -⟩ := hB μ'' hag
    rw [e0']; positivity
  have hT : ∀ μ'' : ℕ → ℤ, (∀ b, S ≤ b → b < R → μ'' b = μ b) →
      Sr2lcDigitsAt μ'' FR (sr2lcDigits φ) := by
    intro μ'' hag
    obtain ⟨FR', e0', hd⟩ := hB μ'' hag
    have : (FR' : ℤ) = FR := by rw [← e0', ← e0, hag _ mS.1 mS.2]
    have h' : FR' = FR := by exact_mod_cast this
    subst h'
    exact hd
  have hl : (sr2lcDigits φ).length = (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd := by
    simp [sr2lcDigits]
  have m1 := sr2h2qdl_mem hB (a := FR + ((sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd - 1))
    fun μ'' hag _ => by
      have := hT μ'' hag ((sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd - 1) (by omega)
      rw [this]; positivity
  exact ⟨FR, e0, mS.2, by omega, hT⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage D1 (root wEdges): the body (`ModSr2Hub2PlanQCoreDEdH`)

Prefix `sr2h2qd`. The body of `sr2h2qcd_ed`, args `[TC, nPools, POOL_IN, BASE, RA, RB, RC]`:

```
n := M[TC+7]; nSub := M[BASE+5]; SUB := M[BASE+6]; FR := M[RA]; FRM := M[RB];
BIN := M[FRM+5]; ROW := M[FRM+6]; LOFF := M[TC+16]
EB := n·n·2^{⌊log₂ n·38/100⌋}                      -- the edge bound (sr2h2qc_edges_done)
LAY := RC + 4 + 5·EB                               -- above the edge zone [RC+3, RC+4+5·EB)
PTS := lay(n, nSub, LAY)                           -- root record (sr2h2qcB_lay), LAY at LAY
REL := pts(n, nSub, n, SUB, FR, LAY, PTS)          -- point data, CX/CK
O'  := rel(FR, LAY, REL)                           -- REL/GT tables
CXP := PTS + 3 + 2·n·nSub + n·n + 2·n·nSub·nB;  CKP := CXP + n·nSub·dX
END := core(n, n, nSub, BIN, ROW, LOFF, SUB, LAY, 1, CXP, CKP, REL, RC+1, O', EB)
copy(O', RC+3, 1 + 5·M[O']);  M[RC+2] := 1;  return END
```

The core writes `CLS` to `RC + 1` itself and keeps its class table at `CLS ≥ O'`. Only the
edge table is copied down to `RC + 3` (`sr2h2qdb_copy`).

Locals: `0..6` args, `7 n, 8 nSub, 9 SUB, 10 FR, 11 FRM, 12 BIN, 13 ROW, 14 LOFF, 15 EB, 16 LAY,
17 PTS, 18 REL, 19 O', 20 nB, 21 dX, 22 CXP, 23 CKP, 24 END, 25 junk`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Procedure indices of the body. -/
structure Sr2h2qdIx where
  iLog : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLay : ℕ
  iPts : ℕ
  iRel : ℕ
  iCore : ℕ
  iCp : ℕ

/-- **The body.** -/
def sr2h2qdBody (x : Sr2h2qdIx) : Stmt :=
  .set 7 (M (v 0 +' k 7)) ;; .set 8 (M (v 3 +' k 5)) ;; .set 9 (M (v 3 +' k 6)) ;;
  .set 10 (M (v 4)) ;; .set 11 (M (v 5)) ;; .set 12 (M (v 11 +' k 5)) ;;
  .set 13 (M (v 11 +' k 6)) ;; .set 14 (M (v 0 +' k 16)) ;;
  .call x.iLog [v 7] 15 ;; .call x.iDiv [v 15 *' k 38, k 100] 15 ;; .call x.iPow [v 15] 15 ;;
  .set 15 (v 7 *' v 7 *' v 15) ;;
  .set 16 (v 6 +' k 4 +' k 5 *' v 15) ;;
  .call x.iLay [v 7, v 8, v 16] 17 ;;
  .call x.iPts [v 7, v 8, v 7, v 9, v 10, v 16, v 17] 18 ;;
  .call x.iRel [v 10, v 16, v 18] 19 ;;
  .set 20 (M (v 16)) ;; .set 21 (M (v 16 +' k 1)) ;;
  .set 22 (v 17 +' k 3 +' k 2 *' (v 7 *' v 8) +' v 7 *' v 7 +' k 2 *' (v 7 *' v 8 *' v 20)) ;;
  .set 23 (v 22 +' v 7 *' v 8 *' v 21) ;;
  .call x.iCore [v 7, v 7, v 8, v 12, v 13, v 14, v 9, v 16, k 1, v 22, v 23, v 18, v 6 +' k 1,
    v 19, v 15] 24 ;;
  .call x.iCp [v 19, v 6 +' k 3, k 1 +' k 5 *' M (v 19)] 25 ;;
  .store (v 6 +' k 2) (k 1) ;;
  .set 0 (v 24)

/-- The edge bound `n²·2^{⌊log₂ n·38/100⌋}`. -/
def sr2h2qdEB (n : ℕ) : ℕ := n * n * 2 ^ (Nat.log2 n * 38 / 100)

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
# Hub planner core, stage D1 (root wEdges): the body run (`ModSr2Hub2PlanQCoreDEdM`)

Prefix `sr2h2qd`. **`sr2h2qd_body_meets`**: the body `sr2h2qdBody` meets the stage-D1 post,
given the procedures as call facts. The callee facts are stated for every memory that agrees with
the entry memory below `RC + 1` (where all inputs live) and holds the earlier outputs; the root
instantiation (layout writer `sr2h2qcB_lay`, point data `Sr2lakptCoreSpec`, REL `sr2lake5l_core`,
core `Sr2h2qdCoreE`) is done elsewhere.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The first two words of the layout record: `nB`, `dX`. -/
theorem sr2h2qd_seg_nB {μ : ℕ → ℤ} {LAY : ℕ} {lay : Sr2lakLay} (h : Seg μ LAY (sr2lakqLay lay)) :
    μ LAY = (lay.nB : ℤ) ∧ μ (LAY + 1) = (lay.dX : ℤ) := by
  have h0 := h 0 (by simp [sr2lakqLay, sr2lakqHdr])
  have h1 := h 1 (by simp [sr2lakqLay, sr2lakqHdr])
  simp only [Nat.add_zero] at h0
  refine ⟨h0.trans ?_, h1.trans ?_⟩ <;> simp [sr2lakqLay, sr2lakqHdr]

/-- The body time. -/
def sr2h2qdT (n TL TP TR TCo : ℕ) : ℕ :=
  TL + TP + TR + TCo + srLog2Steps n + srDivNatSteps (Nat.log2 n * 38) 100 +
    (30 * (Nat.log2 n * 38 / 100) + 30) + sr2crCopySteps (1 + 5 * sr2h2qdEB n) + 1000

/-- The post of the body: return `END`, keep memory below `RC + 1`, and the region. -/
def Sr2h2qdPost {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (etup : Sr2lcEdge numR numJ nP → ℕ)
    (cls : List (ℕ × List ℕ)) (nb RC O Bd : ℕ) (μ : ℕ → ℤ) (r : ℤ) (μ' : ℕ → ℤ) : Prop :=
  ∃ END : ℕ, r = (END : ℤ) ∧ O < END ∧ END ≤ O + Bd ∧ (∀ a < RC + 1, μ' a = μ a) ∧
    Sr2h2qcLoc (fun μ'' => ∃ CLS : ℕ, μ'' (RC + 1) = (CLS : ℤ) ∧ μ'' (RC + 2) = 1 ∧
      Sr2lcEdgesAt μ'' (RC + 3) CLS nb inst π F etup cls) μ' (RC + 1) END

set_option maxHeartbeats 4000000 in
/-- **The body run.** `LA = RC + 4 + 5·EB`, `PT = LA + LR`, `RL` the point-data end, `O` the REL
end. -/
theorem sr2h2qd_body_meets {lim : Limits} {P : Program} {p d : ℕ} {x : Sr2h2qdIx}
    (hp : P[p]? = some (sr2h2qdBody x))
    (hlog : P[x.iLog]? = some srLog2Body) (hdiv : P[x.iDiv]? = some srDivNatBody)
    (hpow : P[x.iPow]? = some paPow2Body) (hcp : P[x.iCp]? = some sr2crCopyBody)
    {TC nPools POOL_IN BASE RA RB RC : ℕ} {μ : ℕ → ℤ}
    {n nSub SUB FR FRM BIN ROW LOFF : ℕ}
    (h7 : μ (TC + 7) = (n : ℤ)) (h8 : μ (BASE + 5) = (nSub : ℤ)) (h9 : μ (BASE + 6) = (SUB : ℤ))
    (h10 : μ RA = (FR : ℤ)) (h11 : μ RB = (FRM : ℤ)) (h12 : μ (FRM + 5) = (BIN : ℤ))
    (h13 : μ (FRM + 6) = (ROW : ℤ)) (h14 : μ (TC + 16) = (LOFF : ℤ))
    (hTC : TC + 17 ≤ RC + 1) (hBA : BASE + 7 ≤ RC + 1) (hRA : RA < RC + 1) (hRB : RB < RC + 1)
    (hFRM : FRM + 7 ≤ RC + 1) (hn : 1 ≤ n)
    {lay : Sr2lakLay} (hnTy : lay.nTy = 1) {numI w : ℕ} {inst : SrListInst n numI n w}
    {π : Fin n → Fin nSub} {F : Sr2lcFrame n n nSub} {φ : Sr2lakDig lay}
    {etup : Sr2lcEdge n n nSub → ℕ} {cls : List (ℕ × List ℕ)}
    (hEBc : (sr2lcEdges inst π F).card ≤ sr2h2qdEB n)
    {LR TL TP TR TCo Bd : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 ≤ lim.depth)
    (hW : ((2 ^ (Nat.log2 n * 38 / 100) + Nat.log2 n * 38 + 2 * n + 200 : ℕ) : ℤ) ≤ lim.word)
    {EB LA RL O : ℕ} (hEB : sr2h2qdEB n = EB) (hLA : RC + 4 + 5 * EB = LA)
    (hRL : sr2lakptEnd2 (LA + LR) n nSub n lay.nB lay.dX lay.dZ = RL)
    (hO : sr2lake4RelEnd lay RL = O) (hLR : (sr2lakqLay lay).length ≤ LR)
    (hsp : O + 1 + 5 * EB ≤ lim.space)
    (hLay : ∀ μ1 : ℕ → ℤ, Meets lim P x.iLay (d + 1) [(n : ℤ), (nSub : ℤ), (LA : ℤ)] μ1 TL
      (fun r μ' => r = ((LA + LR : ℕ) : ℤ) ∧ Seg μ' LA (sr2lakqLay lay) ∧
        ∀ a < LA, μ' a = μ1 a))
    (hPts : ∀ μ4 : ℕ → ℤ, (∀ a < RC + 1, μ4 a = μ a) → Seg μ4 LA (sr2lakqLay lay) →
      Meets lim P x.iPts (d + 1) (sr2lakptArgs n nSub n SUB FR LA (LA + LR)) μ4 TP
        (fun r μ' => r = (RL : ℤ) ∧ Sr2lakptAt μ' (LA + LR) lay φ n π ∧
          ∀ a < LA + LR, μ' a = μ4 a))
    (hRel : ∀ μ4 μ5 : ℕ → ℤ, (∀ a < RC + 1, μ4 a = μ a) → Seg μ4 LA (sr2lakqLay lay) →
      (∀ a < LA + LR, μ5 a = μ4 a) →
      Meets lim P x.iRel (d + 1) (sr2lake4RelArgs FR LA RL) μ5 TR
        (fun r μ' => r = (O : ℤ) ∧ Sr2lake4RelAt μ' RL φ ∧ ∀ a < RL, μ' a = μ5 a))
    (hCore : ∀ μ4 μ5 μ6 : ℕ → ℤ, (∀ a < RC + 1, μ4 a = μ a) → Seg μ4 LA (sr2lakqLay lay) →
      (∀ a < LA + LR, μ5 a = μ4 a) → Sr2lakptAt μ5 (LA + LR) lay φ n π →
      (∀ a < RL, μ6 a = μ5 a) → Sr2lake4RelAt μ6 RL φ →
      Meets lim P x.iCore (d + 1)
        (sr2lake6CoreArgs n n nSub BIN ROW LOFF SUB LA lay.nTy
          (sr2lakptCXP (LA + LR) n nSub n lay.nB) (sr2lakptCKP (LA + LR) n nSub n lay.nB lay.dX)
          RL (RC + 1) O EB) μ6 TCo
        (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' (RC + 1) = (CLS : ℤ) ∧
          O + 1 + 5 * (sr2lcEdges inst π F).card ≤ CLS ∧ CLS ≤ END ∧ END ≤ O + Bd ∧
          Sr2lcEdgesLoc μ' O CLS lay.nTy END inst π F etup cls ∧
          ∀ a < O, a ≠ RC + 1 → μ' a = μ6 a)) :
    Meets lim P p d [(TC : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ), (RA : ℤ), (RB : ℤ),
        (RC : ℤ)] μ (sr2h2qdT n TL TP TR TCo) (Sr2h2qdPost inst π F etup cls lay.nTy RC O Bd μ) := by
  rw [hEB] at hEBc
  have hEBv : n * n * 2 ^ (Nat.log2 n * 38 / 100) = EB := by rw [← hEB]; rfl
  have hRLle : LA + LR ≤ RL := by rw [← hRL]; unfold sr2lakptEnd2 sr2lakptEnd; omega
  have hOle : RL ≤ O := by rw [← hO]; unfold sr2lake4RelEnd; omega
  have hsw0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hEBz : ((n : ℤ) * (n : ℤ) * ((2 ^ (Nat.log2 n * 38 / 100) : ℕ) : ℤ)) = (EB : ℤ) := by
    rw [← hEBv]; push_cast; ring
  have hEBz' : ((n : ℤ) * (n : ℤ) * (2 : ℤ) ^ (Nat.log2 n * 38 / 100)) = (EB : ℤ) := by
    rw [← hEBv]; push_cast; ring
  have hEBp : EB ≤ lim.space := by omega
  have hL : Nat.log2 n ≤ n := Nat.log2_le_self n
  have hWn : ∀ z : ℕ, z ≤ 2 ^ (Nat.log2 n * 38 / 100) + Nat.log2 n * 38 + 2 * n + 200 →
      (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hW
  have he : Nat.log2 n * 38 / 100 ≤ Nat.log2 n * 38 := Nat.div_le_self _ _
  have hP0 : 0 < 2 ^ (Nat.log2 n * 38 / 100) := Nat.two_pow_pos _
  have hnn : ((n : ℤ) * (n : ℤ)) ≤ (EB : ℤ) := by
    have : n * n ≤ EB := by rw [← hEBv]; exact Nat.le_mul_of_pos_right _ hP0
    exact_mod_cast this
  have hnn0 : (0 : ℤ) ≤ (n : ℤ) * (n : ℤ) := by positivity
  have h7' : μ ((TC : ℤ) + 7).toNat = (n : ℤ) := by rw [show ((TC : ℤ) + 7).toNat = TC + 7 by omega]; exact h7
  have h8' : μ ((BASE : ℤ) + 5).toNat = (nSub : ℤ) := by rw [show ((BASE : ℤ) + 5).toNat = BASE + 5 by omega]; exact h8
  have h9' : μ ((BASE : ℤ) + 6).toNat = (SUB : ℤ) := by rw [show ((BASE : ℤ) + 6).toNat = BASE + 6 by omega]; exact h9
  have h10' : μ (RA : ℤ).toNat = (FR : ℤ) := by rw [Int.toNat_natCast]; exact h10
  have h11' : μ (RB : ℤ).toNat = (FRM : ℤ) := by rw [Int.toNat_natCast]; exact h11
  have h12' : μ ((FRM : ℤ) + 5).toNat = (BIN : ℤ) := by rw [show ((FRM : ℤ) + 5).toNat = FRM + 5 by omega]; exact h12
  have h13' : μ ((FRM : ℤ) + 6).toNat = (ROW : ℤ) := by rw [show ((FRM : ℤ) + 6).toNat = FRM + 6 by omega]; exact h13
  have h14' : μ ((TC : ℤ) + 16).toNat = (LOFF : ℤ) := by rw [show ((TC : ℤ) + 16).toNat = TC + 16 by omega]; exact h14
  refine Meets.of_body hp ?_
  unfold sr2h2qdBody sr2h2qdT
  rw [hEB]
  light_set (n : ℤ) using h7'
  light_set (nSub : ℤ) using h8'
  light_set (SUB : ℤ) using h9'
  light_set (FR : ℤ) using h10'
  light_set (FRM : ℤ) using h11'
  light_set (BIN : ℤ) using h12'
  light_set (ROW : ℤ) using h13'
  light_set (LOFF : ℤ) using h14'
  light_call (srLog2_meets (μ := μ) hlog hn (hWn _ (by omega))) with r1 μ1 ⟨hμ1, rfl⟩
  subst μ1
  light_call (srDivNat_meets (μ := μ) (a := Nat.log2 n * 38) (b := 100) hdiv (by norm_num)
    (hWn _ (by omega))) with r2 μ2 ⟨hμ2, rfl⟩
  subst μ2
  light_call (paPow2_meets hpow μ (e := Nat.log2 n * 38 / 100)
    (hWn _ (by omega))) with r3 μ3 ⟨rfl, hμ3⟩
  subst μ3
  light_set (EB : ℤ) using hEBz, hEBz'
  light_set (LA : ℤ)
  have hseg_len : 28 ≤ (sr2lakqLay lay).length := by simp [sr2lakqLay, sr2lakqHdr]
  -- the layout record
  light_call (hLay μ) with r4 μ4 ⟨rfl, hseg4, hk4⟩
  have hag4 : ∀ a < RC + 1, μ4 a = μ a := fun a ha => hk4 a (by omega)
  -- the point data
  light_call (hPts μ4 hag4 hseg4) using sr2lakptArgs with r5 μ5 ⟨rfl, hpt5, hk5⟩
  -- REL
  light_call (hRel μ4 μ5 hag4 hseg4 hk5) using sr2lake4RelArgs with r6 μ6 ⟨rfl, hrel6, hk6⟩
  have hsg := sr2h2qd_seg_nB hseg4
  have hnB6 : μ6 LA = (lay.nB : ℤ) := by
    rw [hk6 _ (by omega), hk5 _ (by omega)]; exact hsg.1
  have hdX6 : μ6 (LA + 1) = (lay.dX : ℤ) := by
    rw [hk6 _ (by omega), hk5 _ (by omega)]; exact hsg.2
  light_set (lay.nB : ℤ)
  light_set (lay.dX : ℤ)
  -- CXP, CKP
  obtain ⟨A1, hA1⟩ : ∃ A, n * nSub = A := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A, n * n = A := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A, A1 * lay.nB = A := ⟨_, rfl⟩
  obtain ⟨A4, hA4⟩ : ∃ A, A1 * lay.dX = A := ⟨_, rfl⟩
  obtain ⟨A5, hA5⟩ : ∃ A, A1 * lay.dZ = A := ⟨_, rfl⟩
  have zA1 : (n : ℤ) * (nSub : ℤ) = (A1 : ℤ) := by rw [← hA1]; push_cast; ring
  have zA2 : (n : ℤ) * (n : ℤ) = (A2 : ℤ) := by rw [← hA2]; push_cast; ring
  have zA3 : (n : ℤ) * (nSub : ℤ) * (lay.nB : ℤ) = (A3 : ℤ) := by
    rw [← hA3, ← hA1]; push_cast; ring
  have zA4 : (n : ℤ) * (nSub : ℤ) * (lay.dX : ℤ) = (A4 : ℤ) := by
    rw [← hA4, ← hA1]; push_cast; ring
  have hCXP : sr2lakptCXP (LA + LR) n nSub n lay.nB = LA + LR + 3 + 2 * A1 + A2 + 2 * A3 := by
    unfold sr2lakptCXP sr2lakptEnd; rw [hA1, hA2, hA3]
  have hCKP : sr2lakptCKP (LA + LR) n nSub n lay.nB lay.dX =
      LA + LR + 3 + 2 * A1 + A2 + 2 * A3 + A4 := by
    unfold sr2lakptCKP sr2lakptEnd; rw [hA1, hA2, hA3, hA4]
  have hRLv : RL = LA + LR + 3 + 2 * A1 + A2 + 2 * A3 + A4 + A5 := by
    rw [← hRL]; unfold sr2lakptEnd2 sr2lakptEnd; rw [hA1, hA2, hA3, hA4, hA5]
  light_set ((sr2lakptCXP (LA + LR) n nSub n lay.nB : ℕ) : ℤ)
  light_set ((sr2lakptCKP (LA + LR) n nSub n lay.nB lay.dX : ℕ) : ℤ)
  -- the core
  light_call (hCore μ4 μ5 μ6 hag4 hseg4 hk5 hpt5 hk6 hrel6) using sr2lake6CoreArgs, hnTy with
    r7 μ7 ⟨CLS, END, rfl, hcl7, hOC, hCE, hEb, hloc7, hk7⟩
  obtain ⟨lst, hnd, hfs, h0, -⟩ := hloc7 μ7 (fun _ _ _ => rfl)
  have hlc : lst.length = (sr2lcEdges inst π F).card := by
    rw [← List.toFinset_card_of_nodup hnd, hfs]
  -- copy the edge table down to `RC + 3`
  light_call ((sr2crCopy_meets hcp (SRC := O) (DST := RC + 3) (n := 1 + 5 * lst.length) (μ := μ7)
    (by omega) (by omega) (Or.inr (by omega)) hsw).mono_time
    (show sr2crCopySteps (1 + 5 * lst.length) ≤ sr2crCopySteps (1 + 5 * EB) by
      unfold sr2crCopySteps; omega)) with r8 μ8 ⟨-, rfl⟩
  light_store (RC + 2) (1 : ℤ)
  light_set (END : ℤ)
  rw [hlc] at h0
  dsimp only
  refine ⟨END, ?_, by omega, hEb, fun a ha => ?_, fun μ'' hag => ?_⟩
  · simp [frame, setLocal]
  · rw [Function.update_of_ne (by omega), wrote_rest (Or.inl (by omega)),
      hk7 a (by omega) (by omega), hk6 a (by omega), hk5 a (by omega), hk4 a (by omega)]
  refine ⟨CLS, ?_, ?_, ?_⟩
  · rw [hag (RC + 1) (by omega) (by omega), Function.update_of_ne (by omega),
      wrote_rest (Or.inl (by omega)), hcl7]
  · rw [hag (RC + 2) (by omega) (by omega), Function.update_self]
  refine sr2h2qdb_copy (μ := μ'') (S := O) (nE := (sr2lcEdges inst π F).card)
    (hloc7 μ'' fun a h1 h2 => ?_) ?_ (fun i hi => ?_) (fun _ _ _ => rfl)
  · rw [hag a (by omega) h2, Function.update_of_ne (by omega), wrote_rest (Or.inr (by omega))]
  · rw [hag O (by omega) (by omega), Function.update_of_ne (by omega),
      wrote_rest (Or.inr (by omega)), h0]
  · rw [hag (RC + 3 + i) (by omega) (by omega), Function.update_of_ne (by omega),
      wrote_done (by omega), hag (O + i) (by omega) (by omega), Function.update_of_ne (by omega),
      wrote_rest (Or.inr (by omega))]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2h2qcB`. Target: `sr2h2qc_B_done : type_of% @sr2h2qc_B` (ModSr2Hub2PlanQCoreStubs).

## Method (main-approved)
Stage B's post only needs `rg.pe (digits φ) ≤ rg.peB`, and at full digits `rg.pe = ⌊potT⌋`
(`sr2hrm_pe_full`, `Dn = 1`) does not involve `sr2hrdD.U`. So the RAM runs the greedy argmin on
its **own** potential (ModSr2Hub2PlanQCoreBMath, `sr2h2qcBPot`):

`Pot pre = Σ_{p<2} meanQ(cls_p, pre)/Th_p + 9·meanQ(PI, pre) + (1 + K(1 + meanQ(X, pre)))/θ₃`,
`K = NInvS·2^{17 mF}/17^{dX}`, `θ₃ = 1 + 2K = sr2hrdTh3`.

* tests 4/5 (tail, child) are identically `0` (`sr2hrl_tail_zero` for `log₂ n ≥ 10^10 M`,
  `sr2hrj_child_zero` under `Sr2hrmPool`);
* test 2 is the affine PI test, test 3 is bounded pointwise by Burnside through the affine X test
  (`sr2hrno_reps_le`); both procedures are lay-generic (`sr2lakqep_pi_meets`, `sr2lakqep_x_meets`);
* tests 0/1 are the class tests at constant `u` (`sr2h2qcBu`).

The RAM value is `sr2h2qcBPeV = sr2lnkreVal 1 5 (sr2h2qcBF …) 4 = min ⌊Pot⌋ 5` (integer
numerators over prefix-independent denominators). `Pot([]) ≤ 4`, and the greedy argmin keeps
`PeV ≤ PeV [] ≤ 4`, whence `potT < 5` and `rg.pe ≤ 4 ≤ 6 = rg.peB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Root quantities -/

section Root

variable (M n : ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nP)

/-- The class-test powers: `u = powers.1` (main, `p = 0`), `powers.2` (pure). -/
def sr2h2qcBu (p : ℕ) : ℕ → ℚ :=
  fun _ => if p = 0 then srCert2Primary.powers.1 else srCert2Primary.powers.2

/-- The class test `p` at the root layout, generic instance and pool map. -/
noncomputable def sr2h2qcBCls (p : ℕ) : Sr2lakDig (sr2hrdLay M n) → ℚ :=
  sr2lattCls (sr2h2qcBu p) (sr2lattW (sr2hrdLay M n) inst π) p

/-- Class test denominator `max 1 μ_tot · 2^Emax · Π_β BDen β`. -/
noncomputable def sr2h2qcBCDen (p : ℕ) : ℕ :=
  sr2lakqCDen (sr2hrdLay M n) (sr2h2qcBu p) (max 1 (sr2lattMuTot inst))

/-- Class test numerator `⌊meanQ(cls_p, pre) · CDen⌋₊`. -/
noncomputable def sr2h2qcBValC (p : ℕ) (pre : List ℕ) : ℕ :=
  sr2lakqA (sr2h2qcBCls M n inst π p) (sr2h2qcBCDen M n inst p) pre

/-- The scalars after the layout record:
`[NInvS, 2^{17 mF}, 17^{dX}, 17^{RHO}, (17·2^17)^{mF}]`. -/
noncomputable def sr2h2qcBSc (nP : ℕ) : List ℕ :=
  [sr2lagNInvS (sr2hrdLay M n) nP, 2 ^ (17 * (sr2hrdLay M n).mF), 17 ^ (sr2hrdLay M n).dX,
    sr2lakqIDen (sr2hrdLay M n), sr2lakqXDen (sr2hrdLay M n)]

/-- **The root record**: the layout record `sr2lakqLay` (header at `+0`, block records at
`+28 + 18β`), then the five scalars `sr2h2qcBSc` at `+|sr2lakqLay|`. -/
noncomputable def sr2h2qcBRec (nP : ℕ) : List ℤ :=
  sr2lakqLay (sr2hrdLay M n) ++ (sr2h2qcBSc M n nP).map fun x : ℕ => (x : ℤ)

/-- **The four fractions** of the potential (numerator, denominator), at prefix `pre`:
`0, 1`: class `A_p(pre) / max 1 A_p([])`; `2`: `9·AI / 17^RHO`; `3`: the test-3 estimator
`(17^dX·XD + NI·P·(XD + AX)) / ((17^dX + 2·NI·P)·XD)` with `P = 2^{17 mF}`. -/
noncomputable def sr2h2qcBF (pre : List ℕ) : ℕ → ℕ × ℕ
  | 0 => (sr2h2qcBValC M n inst π 0 pre, max 1 (sr2h2qcBValC M n inst π 0 []))
  | 1 => (sr2h2qcBValC M n inst π 1 pre, max 1 (sr2h2qcBValC M n inst π 1 []))
  | 2 => (9 * sr2lakqiF (sr2hrdLay M n) pre, sr2lakqIDen (sr2hrdLay M n))
  | _ => (17 ^ (sr2hrdLay M n).dX * sr2lakqXDen (sr2hrdLay M n) +
        sr2lagNInvS (sr2hrdLay M n) nP * 2 ^ (17 * (sr2hrdLay M n).mF) *
          (sr2lakqXDen (sr2hrdLay M n) + sr2lakqxF (sr2hrdLay M n) pre),
      (17 ^ (sr2hrdLay M n).dX + 2 * sr2lagNInvS (sr2hrdLay M n) nP *
          2 ^ (17 * (sr2hrdLay M n).mF)) * sr2lakqXDen (sr2hrdLay M n))

/-- **The RAM estimator value** `min ⌊Σ_{i<4} num_i/den_i⌋ 5`. -/
noncomputable def sr2h2qcBPeV (pre : List ℕ) : ℕ :=
  sr2lnkreVal 1 5 (sr2h2qcBF M n inst π pre) 4

end Root

/-! ## 2. The math package (proved in ModSr2Hub2PlanQCoreBMath) -/

/-- **Math facts of stage B** at block size `M`: for `n ≥ N1`, sub-pools within the pool bound,
the greedy step, the initial bound `PeV [] ≤ 4`, the conclusion `pe ≤ peB` from `PeV ≤ 4`, the
size bound `nd·(NTb + 1) ≤ n²`, and the radix as a constant of `M`. -/
def Sr2h2qcBMathP (M : ℕ) : Prop :=
  ∃ N1 : ℕ, ∀ (N0 : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nSub : ℕ) (sub : Fin E.x.n → Fin nSub) (srk : Fin E.x.n → ℕ) (hn : 0 < E.x.n),
      Sr2hrmPool E sub →
      (∀ pre : List ℕ, pre.length < sr2lagND (sr2hrdLay M E.x.n) →
        (∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M E.x.n)) →
        ∃ d < sr2lagRad (sr2hrdLay M E.x.n),
          sr2h2qcBPeV M E.x.n (rootInstOfListInst E.x E.w) sub (pre ++ [d]) ≤
            sr2h2qcBPeV M E.x.n (rootInstOfListInst E.x E.w) sub pre) ∧
      sr2h2qcBPeV M E.x.n (rootInstOfListInst E.x E.w) sub [] ≤ 4 ∧
      (∀ φ : Sr2lakDig (sr2hrdLay M E.x.n),
        sr2h2qcBPeV M E.x.n (rootInstOfListInst E.x E.w) sub (sr2lcDigits φ) ≤ 4 →
        (sr2hrdD.rg M E nSub sub srk hn).pe (sr2lcDigits φ) ≤
          (sr2hrdD.rg M E nSub sub srk hn).peB) ∧
      sr2lagND (sr2hrdLay M E.x.n) * (sr2lagNTb (sr2hrdLay M E.x.n) + 1) ≤
        (Nat.log2 E.x.n + 1) ^ 2 * E.x.n ^ 2 ∧
      sr2lagRad (sr2hrdLay M E.x.n) = 272 * Nat.factorial (max (sr2hrtTy M).nF (sr2hrtTy M).nO)

/-! ## 3. Procedure contracts -/

/-- **Layout-record writer** at `i` (constants `C k`, need `need [n, nP]`): args `[n, nP, OUT]`,
writes `sr2h2qcBRec M n nP` at `OUT`, returns its end, keeps memory below `OUT`. -/
def Sr2h2qcBLaySpec (M : ℕ) (Prog : Program) (i C k : ℕ) (need : List ℕ → Need) : Prop :=
  ∀ (lim : Limits) (d n nP OUT : ℕ) (μ : ℕ → ℤ), 0 < n → (need [n, nP]).Ok lim OUT d →
    Meets lim Prog i d [(n : ℤ), (nP : ℤ), (OUT : ℤ)] μ (C * (n + nP + 1) * (Nat.log2 n + 1) ^ k)
      fun r μ' => r = ((OUT + (sr2h2qcBRec M n nP).length : ℕ) : ℤ) ∧
        Seg μ' OUT (sr2h2qcBRec M n nP) ∧ ∀ a < OUT, μ' a = μ a

/-- **Mass-table writer** at `i`: args `[n, nP, numR, numJ, L_OFF, SUB, LAY, OUT]`, with a list
CSR of `inst` (its `L` offsets below `OUT`), the pool map `π` at `SUB`, the root record at `LAY`;
writes `sr2lakqMass (sr2hrdLay M n) inst π` at `OUT`, returns its end, keeps memory below
`OUT`. -/
def Sr2h2qcBMassSpec (M : ℕ) (Prog : Program) (i C k : ℕ) (need : List ℕ → Need) : Prop :=
  ∀ (lim : Limits) (d n : ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (μ : ℕ → ℤ) (csr : SrListCsr inst μ) (SUB LAY OUT : ℕ), 0 < n →
    csr.L_OFF + numR * numJ + 1 ≤ OUT →
    (∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ)) →
    (∀ j : Fin numJ, μ (SUB + j.val) = ((π j).val : ℤ)) → SUB + numJ ≤ OUT →
    Seg μ LAY (sr2h2qcBRec M n nP) → LAY + (sr2h2qcBRec M n nP).length ≤ OUT →
    (need [n, nP, numR, numI, numJ, 2 ^ w]).Ok lim OUT d →
    Meets lim Prog i d [(n : ℤ), (nP : ℤ), (numR : ℤ), (numJ : ℤ), (csr.L_OFF : ℤ), (SUB : ℤ),
        (LAY : ℤ), (OUT : ℤ)] μ
      (C * (numR * numJ + numR + n + nP + (sr2hrdLay M n).labS * (sr2hrdLay M n).labT + 1) *
        (Nat.log2 n + 1) ^ k)
      fun r μ' => r = ((OUT + (sr2lakqMass (sr2hrdLay M n) inst π).length : ℕ) : ℤ) ∧
        Seg μ' OUT (sr2lakqMass (sr2hrdLay M n) inst π) ∧ ∀ a < OUT, μ' a = μ a

/-- The common frame of the prefix procedures (class tests, potential): args
`[|pre|, FR, LAY, MT, SC]`, digits at `FR`, root record at `LAY`, mass table at `MT`, all below
`SC`; scratch from `SC`. The procedure returns `val pre` and keeps memory below `SC`. -/
def Sr2h2qcBPreSpec (M : ℕ) (Prog : Program) (i C k : ℕ) (need : List ℕ → Need)
    (val : (n : ℕ) → {numR numI numJ w nP : ℕ} → SrListInst numR numI numJ w →
      (Fin numJ → Fin nP) → List ℕ → ℕ) : Prop :=
  ∀ (lim : Limits) (dp n : ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (pre : List ℕ) (μ : ℕ → ℤ) (FR LAY MT SC : ℕ), 0 < n →
    pre.length ≤ sr2lagND (sr2hrdLay M n) → (∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n)) →
    Sr2lcDigitsAt μ FR pre → FR + pre.length ≤ SC →
    Seg μ LAY (sr2h2qcBRec M n nP) → LAY + (sr2h2qcBRec M n nP).length ≤ SC →
    Seg μ MT (sr2lakqMass (sr2hrdLay M n) inst π) →
    MT + (sr2lakqMass (sr2hrdLay M n) inst π).length ≤ SC →
    (need [n, nP, numR, numI, numJ, 2 ^ w]).Ok lim SC dp →
    Meets lim Prog i dp [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] μ
      (C * (sr2lagNTb (sr2hrdLay M n) + 1) * (Nat.log2 n + 1) ^ k)
      fun res μ' => res = (val n inst π pre : ℤ) ∧ ∀ a < SC, μ' a = μ a

/-- **A library** of contract `S`: relocatable code `code o` at `o`, entry `o + entry`, constants
`C k` and a polynomial need. -/
def Sr2h2qcBLib (S : Program → ℕ → ℕ → ℕ → (List ℕ → Need) → Prop) : Prop :=
  ∃ (code : ℕ → List Stmt) (entry C k : ℕ) (need : List ℕ → Need), PolyNeedN need ∧
    ∀ (Prog : Program) (o : ℕ), sr2hbAt Prog o (code o) → S Prog (o + entry) C k need

set_option linter.unusedVariables false in
/-- **Stub (aa958e00e283c2ae8): the layout-record writer.** -/
def sr2h2qcB_lay.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcBLib (Sr2h2qcBLaySpec M)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub (aa958e00e283c2ae8): the mass-table writer.** -/
def sr2h2qcB_mass.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcBLib (Sr2h2qcBMassSpec M)) :
    Prop := True

set_option linter.unusedVariables false in
def sr2h2qcB_cls.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M → ∀ p < 2,
    Sr2h2qcBLib fun Prog i C k need =>
      Sr2h2qcBPreSpec M Prog i C k need fun n _ _ _ _ _ inst π pre =>
        sr2h2qcBValC M n inst π p pre) :
    Prop := True

set_option linter.unusedVariables false in
def sr2h2qcB_clsInt.stmt (_ : ∀ (M n : ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (p : ℕ), p < 2 →
    ∀ pre : List ℕ, pre.length ≤ sr2lagND (sr2hrdLay M n) →
      (∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n)) →
      ((sr2h2qcBValC M n inst π p pre : ℕ) : ℚ) =
        sr2lakrMeanQ (sr2h2qcBCls M n inst π p) pre * (sr2h2qcBCDen M n inst p : ℚ)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub (ae4ad159fe237538b): the potential procedure**, value `sr2h2qcBPeV`. -/
def sr2h2qcB_pe.stmt (_ : ∀ M : ℕ, 10 ^ 98 ≤ M →
    Sr2h2qcBLib fun Prog i C k need =>
      Sr2h2qcBPreSpec M Prog i C k need fun n _ _ _ _ _ inst π pre =>
        sr2h2qcBPeV M n inst π pre) :
    Prop := True

set_option linter.unusedVariables false in
/-- **Stub (ae4ad159fe237538b): the stage top** (greedy loop on `sr2h2qcB_pe`, the writers,
and the region `[RA, RB)`), from the math package and the libraries. -/
def sr2h2qcB_top.stmt (_ : (∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcBMathP M) →
    (∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcBLib (Sr2h2qcBLaySpec M)) →
    (∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcBLib (Sr2h2qcBMassSpec M)) →
    (∀ M : ℕ, 10 ^ 98 ≤ M →
      Sr2h2qcBLib fun Prog i C k need =>
        Sr2h2qcBPreSpec M Prog i C k need fun n _ _ _ _ _ inst π pre =>
          sr2h2qcBPeV M n inst π pre) →
    ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qcSpecB M)) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage D1: the root instances of the generic callees (`ModSr2Hub2PlanQCoreDEdR`)

Prefix `sr2h2qdr`. The three affine generic results (point data `Sr2lakptCoreSpec`, REL
`sr2lake5l_core`, wEdges core `Sr2lake6CoreSpecE`) instantiated at the root layout
`sr2hrdLay M n`, `numR = numJ = n`, in the form that `sr2h2qd_body_meets` consumes. The need is a
function of `[n]` (the sub-pool count is bounded, `nSub ≤ 64 n`) and the time is
`sr2plBudget C k (27/10) n`. Each is a `Sr2h2qcBLib`-shaped library (code, entry, constants,
polynomial need). These are the places where the generic results and the root time/need bounds
(open math) are plugged in.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Point data at the root** (args `[n, nSub, n, POOL, FR, LAY, O]`). -/
def Sr2h2qdrPts (M : ℕ) (Prog : Program) (i C k : ℕ) (need : List ℕ → Need) : Prop :=
  ∀ (lim : Limits) (d n nSub : ℕ) (φ : Sr2lakDig (sr2hrdLay M n)) (π : Fin n → Fin nSub)
    (μ : ℕ → ℤ) (POOL FR LAY O : ℕ), 0 < n → nSub ≤ 64 * n →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) → FR + sr2lagND (sr2hrdLay M n) ≤ O →
    Seg μ LAY (sr2lakqLay (sr2hrdLay M n)) →
    LAY + (sr2lakqLay (sr2hrdLay M n)).length ≤ O →
    (∀ j : Fin n, μ (POOL + j.val) = ((π j).val : ℤ)) → POOL + n ≤ O →
    (need [n]).Ok lim O d →
    Meets lim Prog i d (sr2lakptArgs n nSub n POOL FR LAY O) μ (sr2plBudget C k (27 / 10) n)
      (fun r μ' => r = (sr2lakptEnd2 O n nSub n (sr2hrdLay M n).nB (sr2hrdLay M n).dX
          (sr2hrdLay M n).dZ : ℤ) ∧ Sr2lakptAt μ' O (sr2hrdLay M n) φ n π ∧ ∀ a < O, μ' a = μ a)

/-- **REL at the root** (args `[FR, LAY, O]`). -/
def Sr2h2qdrRel (M : ℕ) (Prog : Program) (i C k : ℕ) (need : List ℕ → Need) : Prop :=
  ∀ (lim : Limits) (d n : ℕ) (φ : Sr2lakDig (sr2hrdLay M n)) (μ : ℕ → ℤ) (FR LAY O : ℕ),
    0 < n → Sr2lcDigitsAt μ FR (sr2lcDigits φ) → FR + sr2lagND (sr2hrdLay M n) ≤ O →
    Seg μ LAY (sr2lakqLay (sr2hrdLay M n)) →
    LAY + (sr2lakqLay (sr2hrdLay M n)).length ≤ O → (need [n]).Ok lim O d →
    Meets lim Prog i d (sr2lake4RelArgs FR LAY O) μ (sr2plBudget C k (27 / 10) n)
      (fun r μ' => r = (sr2lake4RelEnd (sr2hrdLay M n) O : ℤ) ∧ Sr2lake4RelAt μ' O φ ∧
        ∀ a < O, μ' a = μ a)

/-- **The wEdges core at the root** (args `sr2lake6CoreArgs`, `EB = sr2h2qdEB n`), output inside
`[O, O + bnd n nSub)`. -/
def Sr2h2qdrCore (M : ℕ) (bnd : ℕ → ℕ → ℕ) (Prog : Program) (i C k : ℕ)
    (need : List ℕ → Need) : Prop :=
  ∀ (lim : Limits) (d n nSub : ℕ) {numI w : ℕ} (inst : SrListInst n numI n w)
    (π : Fin n → Fin nSub) (F : Sr2lcFrame n n nSub) (φ : Sr2lakDig (sr2hrdLay M n))
    (v₀ j₀ : Fin n) (μ : ℕ → ℤ) (BIN ROW LOFF POOL LAY CXP CKP REL OUTC O : ℕ),
    nSub ≤ 64 * n →
    (∀ (v : Fin n) (a : Fin nSub), μ (BIN + (v.val * nSub + a.val)) = ((F.bin (v, a)).val : ℤ)) →
    (∀ (v : Fin n) (a : Fin nSub), μ (ROW + (v.val * nSub + a.val)) = ((F.row (v, a)).val : ℤ)) →
    (∀ (v' j : Fin n), (inst.L v' j).Nonempty ↔
      μ (LOFF + (v'.val * n + j.val)) < μ (LOFF + (v'.val * n + j.val + 1))) →
    (∀ j : Fin n, μ (POOL + j.val) = ((π j).val : ℤ)) →
    (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length ≤
      sr2h2qdEB n →
    Seg μ LAY (sr2lakqLay (sr2hrdLay M n)) →
    (∀ (v : Fin n) (a : Fin nSub) (i : Fin (sr2hrdLay M n).dX),
      μ (CXP + (v.val * nSub + a.val) * (sr2hrdLay M n).dX + i.val) =
        ((sr2lagCX φ (sr2lagU φ v.val a.val) i).val : ℤ)) →
    (∀ (v : Fin n) (a : Fin nSub) (i : Fin (sr2hrdLay M n).dZ),
      μ (CKP + (v.val * nSub + a.val) * (sr2hrdLay M n).dZ + i.val) =
        ((sr2lagCK φ (sr2lagU φ v.val a.val) (sr2lagV φ v.val a.val) i).val : ℤ)) →
    Sr2lake4RelAt μ REL φ →
    BIN + n * nSub ≤ O → ROW + n * nSub ≤ O → LOFF + n * n + 1 ≤ O → POOL + n ≤ O →
    LAY + (sr2lakqLay (sr2hrdLay M n)).length ≤ O →
    CXP + n * nSub * (sr2hrdLay M n).dX ≤ O → CKP + n * nSub * (sr2hrdLay M n).dZ ≤ O →
    sr2lake4RelEnd (sr2hrdLay M n) REL ≤ O → OUTC < O → 0 < n →
    (need [n]).Ok lim O d →
    Meets lim Prog i d (sr2lake6CoreArgs n n nSub BIN ROW LOFF POOL LAY (sr2hrdLay M n).nTy CXP CKP
      REL OUTC O (sr2h2qdEB n)) μ (sr2plBudget C k (27 / 10) n)
      (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧
        O + 1 + 5 * (sr2lcEdges inst π F).card ≤ CLS ∧ CLS ≤ END ∧ END ≤ O + bnd n nSub ∧
        Sr2lcEdgesLoc μ' O CLS (sr2hrdLay M n).nTy END inst π F
          (sr2lagLab φ π v₀ j₀).etup (sr2lake4Cls φ) ∧
        ∀ a < O, a ≠ OUTC → μ' a = μ a)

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
# Hub planner core, stage B: facts about the root layout (`ModSr2Hub2PlanQCoreBLayF`)

Prefix `sr2h2qcBf`. The root layout `sr2hrdLay M n` has one type `τ = sr2hrtTy M` and
`nB = sr2hplNB M n ≤ log₂ n + 1` blocks, so every section total is `nB · (field of τ)`. Here:
the totals, the label ranges, polynomial bounds in `n` (`Sr2lakrvPB`), and a generic
polynomial-need lemma for needs in `[n, nP, numR, numI, numJ, 2^w]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Lay

variable (M n : ℕ)

/-- The root type. -/
noncomputable abbrev sr2h2qcBfTy : Sr2lakTy := sr2hrtTy M

theorem sr2h2qcBf_nB : (sr2hrdLay M n).nB = sr2hplNB M n := rfl

theorem sr2h2qcBf_nB_le (hM : 0 < M) : sr2hplNB M n ≤ Nat.log2 n + 1 :=
  sr2hpl_nB_le_log hM n

theorem sr2h2qcBf_tot (f : Sr2lakTy → ℕ) :
    (sr2hrdLay M n).tot f = sr2hplNB M n * f (sr2hrtTy M) :=
  sr2hpl_tot _ _ _ _ _ f

/-- The label exponent sum of the type. -/
noncomputable def sr2h2qcBfA : ℕ :=
  (sr2hrtTy M).ap + (sr2hrtTy M).sp + (sr2hrtTy M).rl + (sr2hrtTy M).tp + (sr2hrtTy M).rt

/-- The width sum of the unused / omitted / fixed fields of the type. -/
noncomputable def sr2h2qcBfW : ℕ :=
  (sr2hrtTy M).uS + (sr2hrtTy M).oS + (sr2hrtTy M).fS + (sr2hrtTy M).uT + (sr2hrtTy M).oT +
    (sr2hrtTy M).fT

theorem sr2h2qcBf_xS_xT :
    (sr2hrdLay M n).US + (sr2hrdLay M n).OS + (sr2hrdLay M n).FS + ((sr2hrdLay M n).UT +
      (sr2hrdLay M n).OT + (sr2hrdLay M n).FT) = sr2hplNB M n * sr2h2qcBfW M := by
  unfold Sr2lakLay.US Sr2lakLay.OS Sr2lakLay.FS Sr2lakLay.UT Sr2lakLay.OT Sr2lakLay.FT
  simp only [sr2h2qcBf_tot, sr2h2qcBfW]
  ring

theorem sr2h2qcBf_labS_pos : 1 ≤ (sr2hrdLay M n).labS := by
  unfold Sr2lakLay.labS; show 0 < _; positivity

theorem sr2h2qcBf_labT_pos : 1 ≤ (sr2hrdLay M n).labT := by
  unfold Sr2lakLay.labT; show 0 < _; positivity

/-- `labS · labT ≤ 2^{5 A nB}`. -/
theorem sr2h2qcBf_lab_le :
    (sr2hrdLay M n).labS * (sr2hrdLay M n).labT ≤ 2 ^ (5 * sr2h2qcBfA M * sr2hplNB M n) := by
  unfold Sr2lakLay.labS Sr2lakLay.labT Sr2lakLay.AP Sr2lakLay.SP Sr2lakLay.RL Sr2lakLay.TP
    Sr2lakLay.RT
  simp only [sr2h2qcBf_tot]
  have h17 : 17 ^ (sr2hplNB M n * (sr2hrtTy M).sp) ≤ 2 ^ (5 * (sr2hplNB M n * (sr2hrtTy M).sp)) := by
    rw [pow_mul (2 : ℕ) 5]; exact Nat.pow_le_pow_left (show 17 ≤ 2 ^ 5 by norm_num) _
  calc 2 ^ (sr2hplNB M n * (sr2hrtTy M).ap) * 17 ^ (sr2hplNB M n * (sr2hrtTy M).sp) *
        2 ^ (sr2hplNB M n * (sr2hrtTy M).rl) *
        (2 ^ (sr2hplNB M n * (sr2hrtTy M).tp) * 2 ^ (sr2hplNB M n * (sr2hrtTy M).rt))
      ≤ 2 ^ (sr2hplNB M n * (sr2hrtTy M).ap) * 2 ^ (5 * (sr2hplNB M n * (sr2hrtTy M).sp)) *
        2 ^ (sr2hplNB M n * (sr2hrtTy M).rl) *
        (2 ^ (sr2hplNB M n * (sr2hrtTy M).tp) * 2 ^ (sr2hplNB M n * (sr2hrtTy M).rt)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h17))
    _ = 2 ^ (sr2hplNB M n * ((sr2hrtTy M).ap + 5 * (sr2hrtTy M).sp + (sr2hrtTy M).rl +
          (sr2hrtTy M).tp + (sr2hrtTy M).rt)) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    _ ≤ _ := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [show 5 * sr2h2qcBfA M * sr2hplNB M n = sr2hplNB M n * (5 * sr2h2qcBfA M) by ring]
        exact Nat.mul_le_mul_left _ (by unfold sr2h2qcBfA; omega)

theorem sr2h2qcBf_labS_le :
    (sr2hrdLay M n).labS ≤ (sr2hrdLay M n).labS * (sr2hrdLay M n).labT :=
  Nat.le_mul_of_pos_right _ (sr2h2qcBf_labT_pos M n)

theorem sr2h2qcBf_labT_le :
    (sr2hrdLay M n).labT ≤ (sr2hrdLay M n).labS * (sr2hrdLay M n).labT :=
  Nat.le_mul_of_pos_left _ (sr2h2qcBf_labS_pos M n)

/-- `2^{c nB} ≤ 2^{c (log₂ n + 1)}`. -/
theorem sr2h2qcBf_pow_nB (hM : 0 < M) (c : ℕ) :
    2 ^ (c * sr2hplNB M n) ≤ 2 ^ (c * (Nat.log2 n + 1)) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (sr2h2qcBf_nB_le M n hM))

end Lay

/-! ## Polynomial bounds in `n` -/

theorem sr2h2qcBf_lab_pb {M : ℕ} (hM : 0 < M) :
    Sr2lakrvPB fun n => (sr2hrdLay M n).labS * (sr2hrdLay M n).labT :=
  sr2lakrv_pb_mono (sr2lakrv_pb_exp (5 * sr2h2qcBfA M)) fun n =>
    (sr2h2qcBf_lab_le M n).trans (sr2h2qcBf_pow_nB M n hM _)

theorem sr2h2qcBf_nB_pb {M : ℕ} (hM : 0 < M) (c : ℕ) :
    Sr2lakrvPB fun n => c * sr2hplNB M n :=
  sr2lakrv_pb_mono (sr2lakrv_pb_mul (sr2lakrv_pb_const c) sr2lakrv_pb_log) fun n =>
    Nat.mul_le_mul_left _ (sr2h2qcBf_nB_le M n hM)

/-! ## A polynomial need in `[n, nP, numR, numI, numJ, 2^w]` -/

/-- A need bounded by `ps₂ ps₄ ps₅ + 2 (ps₁ + ps₂ + ps₄) + f ps₀` (`f` polynomial), depth `≤ D`. -/
theorem sr2h2qcBf_polyN {need : List ℕ → Need} {f : ℕ → ℕ} (hf : Sr2lakrvPB f) (D : ℕ)
    (h : ∀ ps, (need ps).word ≤ ps.getD 2 0 * ps.getD 4 0 * ps.getD 5 0 +
        2 * (ps.getD 1 0 + ps.getD 2 0 + ps.getD 4 0) + f (ps.getD 0 0) ∧
      (need ps).cells ≤ ps.getD 2 0 * ps.getD 4 0 * ps.getD 5 0 +
        2 * (ps.getD 1 0 + ps.getD 2 0 + ps.getD 4 0) + f (ps.getD 0 0) ∧
      (need ps).depth ≤ D) : PolyNeedN need := by
  obtain ⟨A, e, hA⟩ := hf
  refine ⟨A + D + 9, e + 3, fun ps => ?_⟩
  have h0 := sr2lakrv_getD_le_prod ps 0
  have h1 := sr2lakrv_getD_le_prod ps 1
  have h2 := sr2lakrv_getD_le_prod ps 2
  have h4 := sr2lakrv_getD_le_prod ps 4
  have h5 := sr2lakrv_getD_le_prod ps 5
  set P := (ps.map (· + 1)).prod with hP
  have hP1 : 1 ≤ P := by omega
  have hpe : P ^ e ≤ P ^ (e + 3) := Nat.pow_le_pow_right hP1 (by omega)
  have hp1 : P ≤ P ^ (e + 3) := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ (e + 3) := Nat.pow_le_pow_right hP1 (by omega)
  have hp3 : P * P * P ≤ P ^ (e + 3) := by
    calc P * P * P = P ^ 3 := by ring
      _ ≤ P ^ (e + 3) := Nat.pow_le_pow_right hP1 (by omega)
  have hprod : ps.getD 2 0 * ps.getD 4 0 * ps.getD 5 0 ≤ P * P * P :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have hfN : f (ps.getD 0 0) ≤ A * P ^ (e + 3) :=
    (hA _).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h0 e).trans hpe))
  have hA2 : A + D + 9 ≤ 2 ^ (A + D + 9) := Nat.lt_two_pow_self.le
  set Q := P ^ (e + 3)
  have key : ps.getD 2 0 * ps.getD 4 0 * ps.getD 5 0 +
      2 * (ps.getD 1 0 + ps.getD 2 0 + ps.getD 4 0) + f (ps.getD 0 0) + D ≤
      2 ^ (A + D + 9) * Q := by
    have hDQ : D ≤ D * Q := Nat.le_mul_of_pos_right _ (by omega)
    calc _ ≤ (A + D + 9) * Q := by
          have : (A + D + 9) * Q = A * Q + D * Q + 9 * Q := by ring
          rw [this]; omega
      _ ≤ 2 ^ (A + D + 9) * Q := Nat.mul_le_mul_right _ hA2
  have hpb : polyBound (A + D + 9) (e + 3) ps = 2 ^ (A + D + 9) * Q := rfl
  obtain ⟨hw, hc, hd⟩ := h ps
  rw [hpb]
  exact ⟨by omega, by omega, by omega⟩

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
# `sr2lake2_fr` (D): the constant `Kc` of `(L, n)` (`ModSr2LayAffineKindRamFrDoneH8`)

Prefix `sr2lakrfdH`. `sr2lakrfdHKc lay …` is a sum of the constants of the type tables; it depends
on the layout only through `nTy` and `tys` (`sr2lakrfdH_Kc_const`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2lakrfdH_dv_le (Rs : List Sr2IncRec) (Ab : List ℕ) (k r : ℕ) :
    sr2lakrfyDv Rs Ab k r ≤ sr2lkrfrM Rs + 1 + Ab.sum := by
  have hA : ∀ f : Sr2IncRec → ℕ, (Rs.map f ∈ sr2lkrfrAll Rs) →
      ∀ y ∈ Rs.map f, y ≤ sr2lkrfrM Rs := fun f hf y hy => (sr2lkrfr_le_M Rs hf).1 y hy
  have hRec : ∀ f : Sr2IncRec → ℕ, (Rs.map f ∈ sr2lkrfrAll Rs) → f sr2lakrfyR0 = 1 →
      f (sr2lakrfyRec Rs r) ≤ sr2lkrfrM Rs + 1 := by
    intro f hf h0
    unfold sr2lakrfyRec
    by_cases hr : r < Rs.length
    · rw [List.getD_eq_getElem _ _ hr]
      have := hA f hf (f Rs[r]) (List.mem_map_of_mem (List.getElem_mem hr))
      omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp only [Option.getD_none]; omega
  unfold sr2lakrfyDv
  match k with
  | 0 =>
    have := hRec (·.A) (by simp [sr2lkrfrAll, sr2lkrfrTA]) rfl
    simp only at this ⊢; omega
  | 1 =>
    have := hRec (·.B) (by simp [sr2lkrfrAll, sr2lkrfrTB]) rfl
    simp only at this ⊢; omega
  | k + 2 =>
    simp only
    by_cases hr : r < Ab.length
    · rw [List.getD_eq_getElem _ _ hr]
      have := List.le_sum_of_mem (List.getElem_mem hr)
      omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp only [Option.getD_none]; omega

/-- The constant. -/
noncomputable def sr2lakrfdHKc (lay : Sr2lakLay) (M SM Bk Rr RI MDm Bi mi GG : ℕ) : ℕ :=
  (lay.nTy + 1) * SM +
  (sr2lnkrexDep (sr2lakrfgERC SM lay) + 5) + (sr2lnkrexDep sr2lakrfyEGrc + 5) +
  (sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
    (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 0) + 5) +
  (sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
    (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 1) + 5) +
  (sr2lnkrexDep (sr2lakrfyE (sr2lakrfyRsA lay SM) (sr2lakrfyY0A lay SM)
    (sr2lakrfyK0A lay SM) (sr2lakrfyAbA lay SM) 2) + 5) +
  (sr2lnkrexDep (sr2lakrfhEGd (sr2lakrfhTD lay M SM) (lay.nTy * SM)) + 5) +
  (sr2lnkrexDep sr2lakrfhEHd + 5) +
  (sr2lnkrexDep (sr2lakrfhEPhi (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM)) + 5) +
  (sr2lnkrexDep (sr2lakrfiE SM Bi mi GG) + 5) +
  ((sr2lakrfyAbA lay SM).sum + (sr2lakrfyAbA lay SM).length) +
  ((sr2lakrfyY0A lay SM).sum + (sr2lakrfyY0A lay SM).length) +
  ((sr2lakrfyK0A lay SM).sum + (sr2lakrfyK0A lay SM).length) +
  sr2lakrfdHSY lay + sr2lakrfdHSK lay + Bk + sr2lkrfrM (sr2lakrfyRsA lay SM) +
  sr2lkrfphM (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) + Rr + RI +
  ((sr2lakrfhTD lay M SM).sum + (sr2lakrfhTD lay M SM).length) + MDm ^ 3 + MDm +
  (sr2lkrfrM (sr2lakrfyRsA lay SM) + 1 + (sr2lakrfyAbA lay SM).sum) ^ Bk + 100

/-- The constant does not depend on `η, N, es`. -/
theorem sr2lakrfdH_Kc_const (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)
    (M SM Bk Rr RI MDm Bi mi GG : ℕ) :
    sr2lakrfdHKc (sr2lakLay L n η N es) M SM Bk Rr RI MDm Bi mi GG =
      sr2lakrfdHKc (sr2lakLay L n 0 0 []) M SM Bk Rr RI MDm Bi mi GG := rfl

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage C: the selection rule of the frame (`ModSr2Hub2PlanQCoreCOk`)

Prefix `sr2h2qcc`. `sr2h2qccFr M A φ hA hbin` is the frame record of stage C: the root frame
`sr2h2qccF`, the canonical decoder `sr2h2qccDec`, the bound `Bd = n²` and phases `0`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Ok

variable {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}

/-- The frame record of stage C. -/
noncomputable def sr2h2qccFr (M : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A)
    (hA : 0 < (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t)
    (hbin : (sr2h2qccF M A φ).nBin ≤
      (sr2h2qccF M A φ).nOut * (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t) :
    Sr2hpxFr E A.nSub where
  F := sr2h2qccF M A φ
  dec := sr2h2qccDec M A φ
  ξ := fun _ => 0
  Bd := sr2h2qccBd E.x.n
  hA := hA
  hbin := hbin

theorem sr2h2qcc_bd_le (n : ℕ) : sr2h2qccBd n ≤ 2 ^ (2 * (Nat.log2 n + 1)) := by
  have h : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  unfold sr2h2qccBd
  rw [show 2 * (Nat.log2 n + 1) = (Nat.log2 n + 1) + (Nat.log2 n + 1) by ring, pow_add]
  exact Nat.mul_le_mul h.le h.le

theorem sr2h2qcc_bd_ge (n : ℕ) (hn : 0 < n) : 1 ≤ sr2h2qccBd n ∧ n * n ≤ sr2h2qccBd n :=
  ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), le_rfl⟩

/-- The pulled-back labelling is pair-level. -/
theorem sr2h2qcc_pair (M : ℕ) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A) :
    Sr2lakEtupPair A.sub (sr2h2qccDat M A φ).lab := by
  intro x y h1 h2 h3
  have he : ∀ j, sr2hreP (SL := sr2hpySL E.x.n)
      (sr2hreE (sr2hpySL_pos E.x.n) A.sub A.srk j) = A.sub j :=
    sr2hre_P_E (sr2hpySL_pos E.x.n) A.sub A.srk
  have hπ : sr2hreP (SL := sr2hpySL E.x.n) (sr2hreE (sr2hpySL_pos E.x.n) A.sub A.srk x.2.1) =
      sr2hreP (SL := sr2hpySL E.x.n) (sr2hreE (sr2hpySL_pos E.x.n) A.sub A.srk y.2.1) := by
    rw [he, he, h2]
  exact sr2lag_etupPair (φ : Sr2lakDig (sr2hrdLay M E.x.n)) (sr2hreP (SL := sr2hpySL E.x.n))
    ⟨0, A.hn⟩ (sr2hreE (sr2hpySL_pos E.x.n) A.sub A.srk ⟨0, A.hn⟩) (sr2hreEdge (sr2hreE (sr2hpySL_pos E.x.n) A.sub A.srk) x)
    (sr2hreEdge (sr2hreE (sr2hpySL_pos E.x.n) A.sub A.srk) y) h1 hπ h3

/-- **The frame is sound** (`sr2lakf_ok`) given the dimension clauses. -/
theorem sr2h2qcc_frameOK (hM : 10 ^ 98 ≤ M) (hAok : A.OK p)
    (hI : E.x.n ≤ (incMixDims (sr2h2qccDat M A φ).ent.1 (sr2h2qccDat M A φ).ent.2).BC ^
        (sr2h2qccDat M A φ).t)
    (hRP : (sr2h2qccDat M A φ).pts.nRP ≤
        (incMixDims (sr2h2qccDat M A φ).ent.1 (sr2h2qccDat M A φ).ent.2).AC ^
          (sr2h2qccDat M A φ).t)
    (hMP : (sr2h2qccDat M A φ).pts.nMP ≤
        (incMixDims (sr2h2qccDat M A φ).ent.1 (sr2h2qccDat M A φ).ent.2).AB ^
          (sr2h2qccDat M A φ).t) :
    Sr2lcFrameOK [(sr2h2qccF M A φ).ent] (rootInstOfListInst E.x E.w) A.sub
      (sr2h2qccF M A φ) :=
  sr2lakf_ok (List.mem_singleton_self _) hI hRP hMP
    (sr2lag_locOK (sr2hrp_layOK hM E.x.n) (φ : Sr2lakDig (sr2hrdLay M E.x.n)))
    (sr2hrd_ptsOK (sr2hrtRecC_done M hM) A.hn hAok.hsubdec hAok.hrk
      (φ : Sr2lakDig (sr2hrdLay M E.x.n)))

/-- The canonical decoder decodes every enabled donor. -/
theorem sr2h2qcc_dec_ok
    (hF : Sr2lcFrameOK [(sr2h2qccF M A φ).ent] (rootInstOfListInst E.x E.w) A.sub
      (sr2h2qccF M A φ)) (v j : Fin E.x.n)
    (hne : ((rootInstOfListInst E.x E.w).L v j).Nonempty) :
    sr2h2qccDec M A φ (((sr2h2qccF M A φ).bin (v, A.sub j)).val /
      (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t) ((sr2h2qccF M A φ).mid v j) = j := by
  classical
  have hP : ∃ v' : Fin E.x.n, ∃ j' : Fin E.x.n,
      ((rootInstOfListInst E.x E.w).L v' j').Nonempty ∧
      ((sr2h2qccF M A φ).bin (v', A.sub j')).val /
        (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t =
        ((sr2h2qccF M A φ).bin (v, A.sub j)).val /
          (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t ∧
      (sr2h2qccF M A φ).mid v' j' = (sr2h2qccF M A φ).mid v j := ⟨v, j, hne, rfl, rfl⟩
  unfold sr2h2qccDec
  rw [dite_cond_eq_true (eq_true hP)]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (Classical.choose_spec hP)
  exact hF.func _ _ _ _ h1 hne h2 h3

/-- **The selection rule at stage C's frame.** -/
theorem sr2h2qcc_ok (hM : 10 ^ 98 ≤ M) {p : ℕ → Fin nPools} (hAok : A.OK p)
    (hpe : (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).pe (sr2lcDigits φ) ≤
      (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).peB)
    (hI : E.x.n ≤ (incMixDims (sr2h2qccDat M A φ).ent.1 (sr2h2qccDat M A φ).ent.2).BC ^
        (sr2h2qccDat M A φ).t)
    (hRP : (sr2h2qccDat M A φ).pts.nRP ≤
        (incMixDims (sr2h2qccDat M A φ).ent.1 (sr2h2qccDat M A φ).ent.2).AC ^
          (sr2h2qccDat M A φ).t)
    (hMP : (sr2h2qccDat M A φ).pts.nMP ≤
        (incMixDims (sr2h2qccDat M A φ).ent.1 (sr2h2qccDat M A φ).ent.2).AB ^
          (sr2h2qccDat M A φ).t)
    (hA : 0 < (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t)
    (hbin : (sr2h2qccF M A φ).nBin ≤
      (sr2h2qccF M A φ).nOut * (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t)
    (ξ : ℕ → ZMod (2 ^ E.w)) :
    (A.sel M φ { sr2h2qccFr M A φ hA hbin with ξ := ξ }).OK A.orig := by
  have hF := sr2h2qcc_frameOK (p := p) hM hAok hI hRP hMP
  refine
    { pe := hpe
      ent := sr2hpl_ent (by omega) (sr2hrt_fac M) (sr2hpl_menu M) (sr2hrt_nO_le M)
        (sr2hrt_apt_le M) (φ : Sr2lakDig (sr2hrdLay M E.x.n))
      frame := rfl
      hI := hI
      hRP := hRP
      hMP := hMP
      hloc := sr2lag_locOK (sr2hrp_layOK hM E.x.n) (φ : Sr2lakDig (sr2hrdLay M E.x.n))
      hpts := sr2hrd_ptsOK (sr2hrtRecC_done M hM) A.hn hAok.hsubdec hAok.hrk
        (φ : Sr2lakDig (sr2hrdLay M E.x.n))
      hsubdec := hAok.hsubdec
      hrk := hAok.hrk
      hpool := hAok.hpool
      hnSub := hAok.hnSub
      hpair := sr2h2qcc_pair M A φ
      hdec := fun v j hne => sr2h2qcc_dec_ok hF v j hne
      hBd := sr2h2qcc_bd_le E.x.n }

end Ok

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage C: the dimension clauses at the root (`ModSr2Hub2PlanQCoreCMath`)

Prefix `sr2h2qccm`.

* `sr2h2qccm_hI`: `n ≤ BC^t` (the root entry is `sr2hbRootEnt M ks` with `log₂ n + 1 ≤ M·t·Σks`).
* `sr2h2qccm_hMP`: `nMP ≤ AB^t`. The rates are balanced exactly
  (`w − m = p + (y − v_y) − (x_f − (k − y − t − z))`); the slack is the width spare
  `(M − bw)·rate ≥ 10.3` bits per block against `≤ 7.7` bits of rounding.
* `sr2h2qccm_func`: the frame is functional (`Sr2lcFrameOK.func`) at every φ, without
  `hRP`/`hMP` (only `hloc`, `hpts`).

The ledger's row-prefix rate is
exactly `uT`-rate `+ (ρ − z)` (both differences are exactly `10⁻⁸`); the floors exceed the spare
`(M − bw)(l − r) ≈ 16.5` bits. Also, for every `M`, `n` with `bw·nB < log₂ n < M·nB` fails (the
overflow `n / tgtW ≈ 2^{nB(M − bw)}`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

section Setup

variable {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}

/-- The root entry is `sr2hbRootEnt M ks` with the block-count window. -/
theorem sr2h2qccm_ent (hM : 10 ^ 98 ≤ M) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A) :
    ∃ ks : List ℕ, (sr2h2qccDat M A φ).ent = sr2hbRootEnt M ks ∧
      Nat.log2 E.x.n + 1 ≤ M * ((sr2h2qccDat M A φ).t * ks.sum) ∧
      (sr2h2qccDat M A φ).t = sr2hplT M E.x.n ∧
      sr2hplNB M E.x.n ≤ (sr2h2qccDat M A φ).t * ks.sum := by
  obtain ⟨ks, he, -, -, hlog, -, hnB, -⟩ := sr2hpl_ent' (by omega) (sr2hrt_fac M) (sr2hpl_menu M)
    (sr2hrt_nO_le M) (sr2hrt_apt_le M) (φ : Sr2lakDig (sr2hrdLay M E.x.n))
  exact ⟨ks, he, hlog, rfl, hnB⟩

/-- The six entry dims to the power `t`. -/
theorem sr2h2qccm_dims (ks : List ℕ) (t : ℕ) :
    (incMixDims (sr2hbRootEnt M ks).1 (sr2hbRootEnt M ks).2).BC ^ t =
        (2 ^ M) ^ (ks.sum * t) ∧
      (incMixDims (sr2hbRootEnt M ks).1 (sr2hbRootEnt M ks).2).AB ^ t =
        (2 ^ ⌊(M : ℚ) * (sr2hplA.w - sr2hplA.m)⌋₊) ^ (ks.sum * t) ∧
      (incMixDims (sr2hbRootEnt M ks).1 (sr2hbRootEnt M ks).2).AC ^ t =
        (2 ^ ⌊(M : ℚ) * (sr2hplA.l - sr2hplA.r)⌋₊) ^ (ks.sum * t) := by
  rw [(sr2hr_rootEnt_dims (sr2hpl_menu M) ks).1]
  obtain ⟨h1, h2, h3, -, -, -⟩ := sr2hr_powdims (ShareDims.ofAxes sr2hplA M) ks.sum t
  exact ⟨h1, h2, h3⟩

/-- **`hI`, generic**: `n ≤ (2^M)^T` from `log₂ n + 1 ≤ M·T`. -/
theorem sr2h2qccm_hI_gen {M n T : ℕ} (hL : Nat.log2 n + 1 ≤ M * T) : n ≤ (2 ^ M) ^ T := by
  rw [← pow_mul]
  exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right two_pos hL)

/-- **`hI`**: `n ≤ BC^t`. -/
theorem sr2h2qccm_hI (hM : 10 ^ 98 ≤ M) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A) :
    E.x.n ≤ (incMixDims (sr2h2qccDat M A φ).ent.1 (sr2h2qccDat M A φ).ent.2).BC ^
      (sr2h2qccDat M A φ).t := by
  obtain ⟨ks, he, hlog, -, -⟩ := sr2h2qccm_ent hM A φ
  rw [he, (sr2h2qccm_dims ks _).1]
  exact sr2h2qccm_hI_gen (by rw [Nat.mul_comm ks.sum]; exact hlog)

end Setup

/-! ## `hMP` -/

section MP

variable (M : ℕ)

/-- The `W` of the four rates entering the label width. -/
theorem sr2h2qccm_W_lt (bw : ℕ) {q : ℚ} (_hq : 0 ≤ q) : (bw : ℚ) * q < sr2lakrW bw q + 1 :=
  Nat.lt_floor_add_one _

/-- `nJ ≥ dX` at every width `bw` (`x_f ≥ k − y − t − z`). -/
theorem sr2h2qccm_nJ_ge_gen (bw : ℕ) :
    sr2lakrDX srCert2Primary.aff bw ≤ sr2lakrNJ srCert2Primary.aff bw := by
  show Nat.log 17 (2 ^ sr2lakrW bw (srCert2Primary.aff.k - srCert2Primary.aff.y -
      srCert2Primary.aff.t - srCert2Primary.aff.z)) ≤
    Nat.log 17 (2 ^ sr2lakrW bw srCert2Primary.aff.xf)
  refine Nat.log_mono_right (Nat.pow_le_pow_right two_pos (sr2hrnn_W_mono _ ?_))
  norm_num [srCert2Primary]

/-- `nJ ≥ dX` per root block. -/
theorem sr2h2qccm_nJ_ge : sr2hrtDXb M ≤ (sr2hrtTy M).nJ := sr2h2qccm_nJ_ge_gen _

/-- `sp + dX = nJ` per root block. -/
theorem sr2h2qccm_sp_add : (sr2hrtTy M).sp + sr2hrtDXb M = (sr2hrtTy M).nJ := by
  have := sr2h2qccm_nJ_ge M
  show sr2lakrNJ srCert2Primary.aff (sr2hrtBw M) - sr2lakrDX srCert2Primary.aff (sr2hrtBw M) +
    sr2lakrDX srCert2Primary.aff (sr2hrtBw M) = sr2lakrNJ srCert2Primary.aff (sr2hrtBw M)
  exact Nat.sub_add_cancel this

/-- The label-spare rate `ρ = y − v_y − x_f + (k − y − t − z)`. -/
def sr2h2qccmRho : ℚ :=
  srCert2Primary.aff.y - srCert2Primary.aff.vy - srCert2Primary.aff.xf +
    (srCert2Primary.aff.k - srCert2Primary.aff.y - srCert2Primary.aff.t - srCert2Primary.aff.z)

theorem sr2h2qccm_rho_eq : sr2h2qccmRho = 11987794884886861 / 40000000000000000000 := by
  norm_num [sr2h2qccmRho, srCert2Primary]

/-- The spare label bits of the root template at width `bw` (its `rl` field). -/
def sr2h2qccmRl (bw : ℕ) : ℕ :=
  sr2lakrW bw srCert2Primary.aff.y - sr2lakrW bw srCert2Primary.aff.vy -
    Nat.clog 2 (17 ^ (sr2lakrNJ srCert2Primary.aff bw - sr2lakrDX srCert2Primary.aff bw))


/-- **The spare label bits per block, at every width `bw`**: `rl < bw·ρ + 6`. -/
theorem sr2h2qccm_rl_lt_gen (bw : ℕ) : (sr2h2qccmRl bw : ℚ) < bw * sr2h2qccmRho + 6 := by
  set a := srCert2Primary.aff
  set sp := sr2lakrNJ a bw - sr2lakrDX a bw
  set c := Nat.clog 2 (17 ^ sp)
  have hrl : sr2h2qccmRl bw = sr2lakrW bw a.y - sr2lakrW bw a.vy - c := rfl
  have hsp : sp + sr2lakrDX a bw = sr2lakrNJ a bw := Nat.sub_add_cancel (sr2h2qccm_nJ_ge_gen bw)
  have h1 : 2 ^ sr2lakrW bw a.xf < 17 ^ (sr2lakrNJ a bw + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 17 ^ sr2lakrDX a bw ≤ 2 ^ sr2lakrW bw (a.k - a.y - a.t - a.z) :=
    Nat.pow_log_le_self 17 (by positivity)
  have h3 : 17 ^ sp ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) _
  have h4 : 2 ^ sr2lakrW bw a.xf < 2 ^ (5 + c + sr2lakrW bw (a.k - a.y - a.t - a.z)) := by
    calc 2 ^ sr2lakrW bw a.xf < 17 ^ (sr2lakrNJ a bw + 1) := h1
      _ = 17 * 17 ^ sp * 17 ^ sr2lakrDX a bw := by rw [← hsp, pow_succ, pow_add]; ring
      _ ≤ 32 * 2 ^ c * 2 ^ sr2lakrW bw (a.k - a.y - a.t - a.z) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h3) h2
      _ = 2 ^ (5 + c + sr2lakrW bw (a.k - a.y - a.t - a.z)) := by rw [pow_add, pow_add]; norm_num
  have h5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h4
  have hρ := sr2h2qccm_rho_eq
  have hb : (0 : ℚ) ≤ bw := Nat.cast_nonneg _
  have hpos : (0 : ℚ) < bw * sr2h2qccmRho + 6 := by rw [hρ]; positivity
  rcases Nat.eq_zero_or_pos (sr2h2qccmRl bw) with h0 | h0
  · rw [h0]; simpa using hpos
  · have e' : ((sr2h2qccmRl bw : ℕ) : ℚ) + sr2lakrW bw a.vy + sr2lakrW bw a.xf ≤
        sr2lakrW bw a.y + sr2lakrW bw (a.k - a.y - a.t - a.z) + 4 := by
      have : sr2h2qccmRl bw + sr2lakrW bw a.vy + sr2lakrW bw a.xf ≤
          sr2lakrW bw a.y + sr2lakrW bw (a.k - a.y - a.t - a.z) + 4 := by omega
      exact_mod_cast this
    have f1 := sr2hrnn_W_le bw (q := a.y) (by norm_num [a, srCert2Primary])
    have f2 := sr2hrnn_W_le bw (q := a.k - a.y - a.t - a.z) (by norm_num [a, srCert2Primary])
    have f3 := sr2h2qccm_W_lt bw (q := a.vy) (by norm_num [a, srCert2Primary])
    have f4 := sr2h2qccm_W_lt bw (q := a.xf) (by norm_num [a, srCert2Primary])
    unfold sr2h2qccmRho
    nlinarith

/-- **The spare label bits per root block**: `rl < bw·ρ + 6`. -/
theorem sr2h2qccm_rl_lt : ((sr2hrtTy M).rl : ℚ) < sr2hrtBw M * sr2h2qccmRho + 6 :=
  sr2h2qccm_rl_lt_gen _

end MP

section MP2

variable {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}

theorem sr2h2qccm_NU (M n : ℕ) : sr2lagNU (lay := sr2hrdLay M n) = 0 := by
  unfold sr2lagNU Sr2lakLay.SP Sr2lakLay.JT
  rw [sr2hpl_tot, sr2hpl_tot]
  show sr2hplNB M n * sr2hrtDXb M + sr2hplNB M n * (sr2hrtTy M).sp -
    sr2hplNB M n * (sr2hrtTy M).nJ = 0
  rw [← Nat.mul_add, Nat.add_comm, sr2h2qccm_sp_add]
  simp

theorem sr2h2qccm_DKW (M n : ℕ) : sr2lagDKW (sr2hrdLay M n) = 1 := by
  unfold sr2lagDKW
  exact Finset.prod_eq_one fun β _ => by
    show (if (sr2hrtTy M).dense then _ else 1) = 1
    rw [sr2hrt_dense]; rfl

theorem sr2h2qccm_RL (M n : ℕ) : (sr2hrdLay M n).RL = sr2hplNB M n * (sr2hrtTy M).rl := by
  unfold Sr2lakLay.RL; exact sr2hpl_tot _ _ _ _ _ _

theorem sr2h2qccm_nSub_pos (A : Sr2h2qcSub E nPools) : 0 < A.nSub :=
  lt_of_le_of_lt (Nat.zero_le _) (A.sub ⟨0, A.hn⟩).isLt

/-- `nMP = max 1 ((SL + 1)·2^{nB·rl})` at the root. -/
theorem sr2h2qccm_nMP_eq (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A) :
    (sr2h2qccDat M A φ).pts.nMP =
      max 1 ((sr2hpySL E.x.n + 1) * 2 ^ (sr2hplNB M E.x.n * (sr2hrtTy M).rl)) := by
  have e : (sr2h2qccDat M A φ).pts.nMP = max 1 ((sr2hpySL E.x.n * A.nSub / A.nSub + 1) *
      (2 ^ (sr2hrdLay M E.x.n).RL * 17 ^ sr2lagNU (lay := sr2hrdLay M E.x.n) *
        sr2lagDKW (sr2hrdLay M E.x.n))) := rfl
  rw [e, sr2h2qccm_NU, sr2h2qccm_DKW, sr2h2qccm_RL, Nat.mul_div_cancel _ (sr2h2qccm_nSub_pos A)]
  simp

/-- **The exponent inequality behind `hMP`, generic** in the block length `M`, the width
`bw ≤ M`, the block count `nB ≤ T` (`T = t·Σks`) and the spare bits `rl < bw·ρ + 6`, given the
width spare `(M − bw)·ρ ≥ 8` and `L + 1 ≤ M·T`. Nothing here depends on how `nB`, `bw` or the
bound on `M` are chosen. -/
theorem sr2h2qccm_mp_gen {M bw L T nB rl : ℕ} (hbw : bw ≤ M)
    (hspare : (8 : ℚ) ≤ ((M - bw : ℕ) : ℚ) * sr2h2qccmRho)
    (hL : L + 1 ≤ M * T) (hnB : nB ≤ T) (hrl : (rl : ℚ) < bw * sr2h2qccmRho + 6) :
    1 + L * 799647887 / 2500000000 + nB * rl ≤
      ⌊(M : ℚ) * (sr2hplA.w - sr2hplA.m)⌋₊ * T := by
  have hT : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h] at hL; omega
    · exact h
  rw [sr2h2qccm_rho_eq] at hrl hspare
  have ha : (M : ℚ) * (sr2hplA.w - sr2hplA.m) < ⌊(M : ℚ) * (sr2hplA.w - sr2hplA.m)⌋₊ + 1 :=
    Nat.lt_floor_add_one _
  obtain ⟨-, hw, -, hm, -⟩ := sr2hrnn_A_fields
  rw [hw, hm] at ha
  have hdiv : ((L * 799647887 / 2500000000 : ℕ) : ℚ) ≤ L * 799647887 / 2500000000 := by
    have := Nat.cast_div_le (α := ℚ) (m := L * 799647887) (n := 2500000000); push_cast at this
    exact this
  rw [Nat.cast_sub hbw] at hspare
  have hLq : (L : ℚ) + 1 ≤ M * T := by exact_mod_cast hL
  have hnBq : (nB : ℚ) ≤ T := by exact_mod_cast hnB
  have hTq : (1 : ℚ) ≤ T := by exact_mod_cast hT
  have hrl0 : (0 : ℚ) ≤ rl := Nat.cast_nonneg _
  have goal : ((1 + L * 799647887 / 2500000000 + nB * rl : ℕ) : ℚ) ≤
      ((⌊(M : ℚ) * (30468428252380774861 / 40000000000000000000 - 1103879641593493 / 2500000000000000)⌋₊ * T :
        ℕ) : ℚ) := by
    push_cast
    set a : ℚ :=
      (⌊(M : ℚ) * (30468428252380774861 / 40000000000000000000 - 1103879641593493 / 2500000000000000)⌋₊ : ℚ)
    set r : ℚ := (rl : ℚ)
    have h1 : (nB : ℚ) * r ≤ T * r := mul_le_mul_of_nonneg_right hnBq hrl0
    have h2 : (T : ℚ) * r ≤ T * (bw * (11987794884886861 / 40000000000000000000) + 6) :=
      mul_le_mul_of_nonneg_left hrl.le (by linarith)
    have h3 : (T : ℚ) * ((M - bw) * (11987794884886861 / 40000000000000000000) - 7) ≥ 1 * 1 :=
      mul_le_mul hTq (by linarith) (by norm_num) (by linarith)
    have h4 : a * T ≥ ((M : ℚ) * (30468428252380774861 / 40000000000000000000 -
        1103879641593493 / 2500000000000000) - 1) * T :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  rw [hw, hm]
  exact_mod_cast goal

/-- The width spare from `M − bw ≥ 10^5` (true for `bw = M − ⌊M/10^8⌋`, `M ≥ 10^12`, and for
`bw = M − ⌊M/10^93⌋`, `M ≥ 10^98`). -/
theorem sr2h2qccm_spare_gen {M bw : ℕ} (h : 10 ^ 5 ≤ M - bw) :
    (8 : ℚ) ≤ ((M - bw : ℕ) : ℚ) * sr2h2qccmRho := by
  have hd : (10 ^ 5 : ℚ) ≤ ((M - bw : ℕ) : ℚ) := by exact_mod_cast h
  rw [sr2h2qccm_rho_eq]
  nlinarith

/-- The width spare of the root as defined now (F1): `bw = M − ⌊M/10^93⌋`, `M ≥ 10^98`. -/
theorem sr2h2qccm_spare (hM : 10 ^ 98 ≤ M) :
    (8 : ℚ) ≤ ((M - sr2hrtBw M : ℕ) : ℚ) * sr2h2qccmRho := by
  refine sr2h2qccm_spare_gen ?_
  have e : M - sr2hrtBw M = M / 10 ^ 93 := by
    unfold sr2hrtBw sr2hplBw; have := Nat.div_le_self M (10 ^ 93); omega
  rw [e, Nat.le_div_iff_mul_le (by norm_num)]; omega

/-- **`hMP`, generic**: `max 1 ((SL + 1)·2^{nB·rl}) ≤ (2^{⌊M(w − m)⌋})^T`. -/
theorem sr2h2qccm_hMP_gen {M bw n T nB rl : ℕ} (hbw : bw ≤ M)
    (hspare : (8 : ℚ) ≤ ((M - bw : ℕ) : ℚ) * sr2h2qccmRho)
    (hL : Nat.log2 n + 1 ≤ M * T) (hnB : nB ≤ T) (hrl : (rl : ℚ) < bw * sr2h2qccmRho + 6) :
    max 1 ((sr2hpySL n + 1) * 2 ^ (nB * rl)) ≤
      (2 ^ ⌊(M : ℚ) * (sr2hplA.w - sr2hplA.m)⌋₊) ^ T := by
  have hSL : sr2hpySL n + 1 ≤ 2 ^ (1 + Nat.log2 n * 799647887 / 2500000000) := by
    unfold sr2hpySL
    rw [pow_add]
    have := Nat.one_le_two_pow (n := Nat.log2 n * 799647887 / 2500000000)
    omega
  have hexp := sr2h2qccm_mp_gen hbw hspare hL hnB hrl
  rw [← pow_mul]
  refine max_le (Nat.one_le_pow _ _ (by positivity)) ?_
  calc (sr2hpySL n + 1) * 2 ^ (nB * rl)
      ≤ 2 ^ (1 + Nat.log2 n * 799647887 / 2500000000) * 2 ^ (nB * rl) :=
        Nat.mul_le_mul_right _ hSL
    _ = 2 ^ (1 + Nat.log2 n * 799647887 / 2500000000 + nB * rl) := by rw [← pow_add]
    _ ≤ 2 ^ (⌊(M : ℚ) * (sr2hplA.w - sr2hplA.m)⌋₊ * T) := Nat.pow_le_pow_right two_pos hexp

/-- **`hMP`**: `nMP ≤ AB^t` (F1 widths; `10^98 ≤ M` for the width spare). -/
theorem sr2h2qccm_hMP (hM : 10 ^ 98 ≤ M) (A : Sr2h2qcSub E nPools) (φ : Sr2h2qcDig M A) :
    (sr2h2qccDat M A φ).pts.nMP ≤
      (incMixDims (sr2h2qccDat M A φ).ent.1 (sr2h2qccDat M A φ).ent.2).AB ^
        (sr2h2qccDat M A φ).t := by
  obtain ⟨ks, he, hlog, -, hnB⟩ := sr2h2qccm_ent (by omega) A φ
  rw [sr2h2qccm_nMP_eq, he, (sr2h2qccm_dims ks _).2.1]
  refine sr2h2qccm_hMP_gen (Nat.sub_le _ _) (sr2h2qccm_spare (by omega))
    (by rw [Nat.mul_comm ks.sum]; exact hlog) (by rw [Nat.mul_comm ks.sum]; exact hnB)
    (sr2h2qccm_rl_lt M)

end MP2

/-! ## Functionality of the frame (without the size clauses) -/

section Func



variable {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}



end Func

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
# Hub planner core, stage B: the layout writer's math (`ModSr2Hub2PlanQCoreBLayV`)

Prefix `sr2h2qcBl`. For the root layout `sr2hrdLay M n` (one type, `nB` blocks):
* the shape `Sr2lakrflShape` read by the affine writer `sr2lakrfl_meets` (`nb = 1`);
* the scalars `sr2h2qcBSc` as the values of `sr2h2qcBsBody` (`sr2h2qcBl_sc`);
* the record length `28 + 18 nB + 5`, the size `Sz = nB·K + 2`;
* the need of the writer and its polynomial bound.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Lay

variable (M n nP : ℕ)

/-- `uS + oS + fS + ap + rl` of the root type (the exponent of `srcW` besides `17^sp`). -/
noncomputable def sr2h2qcBlA : ℕ :=
  (sr2hrtTy M).uS + (sr2hrtTy M).oS + (sr2hrtTy M).fS + (sr2hrtTy M).ap + (sr2hrtTy M).rl

/-- The scalar values from `sr2h2qcBsBody` at the root constants. -/
noncomputable abbrev sr2h2qcBlVals : List ℕ :=
  sr2h2qcBsVals (sr2h2qcBlA M) (sr2hrtTy M).sp (sr2hrtTy M).uS (17 * (sr2hrtTy M).nF)
    (sr2hrtDXb M) (sr2hrtTy M).rho (sr2hrtTy M).nF nP (sr2hplNB M n)

theorem sr2h2qcBl_sc : sr2h2qcBlVals M n nP = sr2h2qcBSc M n nP := by
  have hsrc : (sr2hrdLay M n).srcW =
      2 ^ (sr2h2qcBlA M * sr2hplNB M n) * 17 ^ ((sr2hrtTy M).sp * sr2hplNB M n) := by
    unfold Sr2lakLay.srcW Sr2lakLay.labS Sr2lakLay.US Sr2lakLay.OS Sr2lakLay.FS Sr2lakLay.AP
      Sr2lakLay.SP Sr2lakLay.RL
    simp only [sr2h2qcBf_tot]
    rw [show sr2h2qcBlA M * sr2hplNB M n = sr2hplNB M n * (sr2hrtTy M).uS +
      sr2hplNB M n * (sr2hrtTy M).oS + sr2hplNB M n * (sr2hrtTy M).fS +
      sr2hplNB M n * (sr2hrtTy M).ap + sr2hplNB M n * (sr2hrtTy M).rl by unfold sr2h2qcBlA; ring]
    rw [pow_add, pow_add, pow_add, pow_add, mul_comm (sr2hrtTy M).sp]
    ring
  have hUS : (sr2hrdLay M n).US = (sr2hrtTy M).uS * sr2hplNB M n := by
    unfold Sr2lakLay.US; rw [sr2h2qcBf_tot, mul_comm]
  have hmF : (sr2hrdLay M n).mF = (sr2hrtTy M).nF * sr2hplNB M n := by
    unfold Sr2lakLay.mF; rw [sr2h2qcBf_tot, mul_comm]
  have hRHO : (sr2hrdLay M n).RHO = (sr2hrtTy M).rho * sr2hplNB M n := by
    unfold Sr2lakLay.RHO; rw [sr2h2qcBf_tot, mul_comm]
  have hdX : (sr2hrdLay M n).dX = sr2hrtDXb M * sr2hplNB M n := by
    show sr2hplNB M n * sr2hrtDXb M = _; rw [mul_comm]
  unfold sr2h2qcBlVals sr2h2qcBsVals sr2h2qcBSc sr2lagNInvS sr2lakqIDen sr2lakqXDen
  rw [hsrc, hUS, hmF, hRHO, hdX]
  simp only [List.cons.injEq, and_true]
  refine ⟨trivial, ?_, trivial, trivial, ?_⟩
  · rw [mul_assoc]
  · rw [mul_pow, ← pow_mul, mul_assoc]

/-- The shape of the root layout, for the writer with one type. -/
theorem sr2h2qcBl_shape :
    Sr2lakrflShape (sr2hrdLay M n) 1 (fun _ => sr2hplNB M n) (fun _ => sr2hrtDXb M)
      (fun _ => sr2hrtDZb M) where
  nB := by simp [sr2h2qcBf_nB]
  blk := fun β _ => by
    show 0 = _
    have hall : ∀ y ∈ sr2lkrflXs (fun _ => sr2hplNB M n) 1, y = 0 := fun y hy => by
      have := sr2lakrfl_xs_mem hy; omega
    rcases Nat.lt_or_ge β (sr2lkrflXs (fun _ => sr2hplNB M n) 1).length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact (hall _ (List.getElem_mem h)).symm
    · rw [List.getD_eq_default _ _ h]
  dX := by
    show sr2hplNB M n * sr2hrtDXb M = _
    simp [sr2h2qcBf_nB, sum_const, mul_comm]
  dZ := by
    show sr2hplNB M n * sr2hrtDZb M = _
    simp [sr2h2qcBf_nB, sum_const, mul_comm]

theorem sr2h2qcBl_lay_len : (sr2lakqLay (sr2hrdLay M n)).length = 28 + 18 * sr2hplNB M n :=
  sr2lakrfl_lay_len _

theorem sr2h2qcBl_rec_len :
    (sr2h2qcBRec M n nP).length = 28 + 18 * sr2hplNB M n + 5 := by
  simp [sr2h2qcBRec, sr2h2qcBSc, sr2h2qcBl_lay_len]

/-- The size constant `1 + dXb + dZb + nF + nO + rho + ap + sp + rl + tp + rt`. -/
noncomputable def sr2h2qcBlK : ℕ :=
  1 + sr2hrtDXb M + sr2hrtDZb M + (sr2hrtTy M).nF + (sr2hrtTy M).nO + (sr2hrtTy M).rho +
    (sr2hrtTy M).ap + (sr2hrtTy M).sp + (sr2hrtTy M).rl + (sr2hrtTy M).tp + (sr2hrtTy M).rt

theorem sr2h2qcBl_sz : sr2lakqSz (sr2hrdLay M n) = sr2hplNB M n * sr2h2qcBlK M + 2 := by
  unfold sr2lakqSz Sr2lakLay.mF Sr2lakLay.mO Sr2lakLay.RHO Sr2lakLay.AP Sr2lakLay.SP
    Sr2lakLay.RL Sr2lakLay.TP Sr2lakLay.RT
  simp only [sr2h2qcBf_tot]
  have h1 : (sr2hrdLay M n).nB = sr2hplNB M n := rfl
  have h2 : (sr2hrdLay M n).dX = sr2hplNB M n * sr2hrtDXb M := rfl
  have h3 : (sr2hrdLay M n).dZ = sr2hplNB M n * sr2hrtDZb M := rfl
  rw [h1, h2, h3]
  unfold sr2h2qcBlK
  ring

/-- The type-table constant. -/
noncomputable def sr2h2qcBlCt : ℕ :=
  (sr2lakrflTC 1 (fun _ => sr2hrtTy M) (fun _ => sr2hrtDXb M) (fun _ => sr2hrtDZb M)).sum

theorem sr2h2qcBl_ct : ∀ x < 1, ∀ q < 21,
    (sr2lakrflRowOf (sr2hrdLay M n) (fun _ => sr2hrtDXb M) (fun _ => sr2hrtDZb M) x).getD q 0 ≤
      sr2h2qcBlCt M := by
  intro x hx q hq
  have hl : 21 * x + q < (sr2lakrflTC 1 (fun _ => sr2hrtTy M) (fun _ => sr2hrtDXb M)
      (fun _ => sr2hrtDZb M)).length := by rw [sr2lakrflTC_length]; omega
  have := sr2lakrflTC_get (fun _ => sr2hrtTy M) (fun _ => sr2hrtDXb M) (fun _ => sr2hrtDZb M)
    hx hq hl
  change (sr2lakrflRow (sr2hrtTy M) x (sr2hrtDXb M) (sr2hrtDZb M)).getD q 0 ≤ _
  rw [← this]
  exact List.le_sum_of_mem (List.getElem_mem hl)

end Lay

/-! ## The need -/

/-- The word bound `Wb` of the writer's header. -/
noncomputable def sr2h2qcBlWb (M n : ℕ) : ℕ :=
  sr2lakrfleWb (sr2hplNB M n * sr2h2qcBlCt M) (sr2hplNB M n) (sr2h2qcBlCt M)

/-- The scalar word bound. -/
noncomputable abbrev sr2h2qcBlSW (M n nP : ℕ) : ℕ :=
  sr2h2qcBsW (sr2h2qcBlA M) (sr2hrtTy M).sp (sr2hrtTy M).uS (17 * (sr2hrtTy M).nF)
    (sr2hrtDXb M) (sr2hrtTy M).rho (sr2hrtTy M).nF nP (sr2hplNB M n)

/-- **The need** in `[n, nP]`. -/
noncomputable def sr2h2qcBlNeed (M : ℕ) (ps : List ℕ) : Need :=
  ⟨sr2h2qcBlSW M (ps.getD 0 0) (ps.getD 1 0) + 2 * sr2h2qcBlWb M (ps.getD 0 0) +
      2 * ps.getD 0 0 + 2 * M + 100 * sr2hplNB M (ps.getD 0 0) + 300,
    60 * sr2hplNB M (ps.getD 0 0) + 200, 4⟩

/-- The scalar word bound is linear in `nP`. -/
theorem sr2h2qcBl_SW_le (a s u f x ρ g nP b : ℕ) :
    sr2h2qcBsW a s u f x ρ g nP b ≤ (sr2h2qcBsW a s u f x ρ g 0 b + 1) * (nP + 1) := by
  unfold sr2h2qcBsW
  simp only [Nat.zero_div, zero_add, add_zero, mul_one]
  have hq : nP / (2 ^ (a * b) * 17 ^ (s * b)) ≤ nP := Nat.div_le_self _ _
  generalize nP / (2 ^ (a * b) * 17 ^ (s * b)) = q at hq
  generalize 2 ^ (a * b) * 17 ^ (s * b) = AB
  generalize 17 ^ (g * b) * 2 ^ (f * b) = GF
  generalize 2 ^ (a * b) = A1
  generalize 17 ^ (s * b) = B1
  generalize 2 ^ (u * b) = C
  generalize 2 ^ (f * b) = F
  generalize 17 ^ (x * b) = X
  generalize 17 ^ (ρ * b) = R
  generalize 17 ^ (g * b) = G
  generalize (a + s + u + f + x + ρ + g + 1) * (b + 1) = Z
  generalize hS : AB + A1 + B1 + C + C + F + X + R + GF + G + Z + 100 = S
  have h1 : C * (q + 1) ≤ C * nP + C := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have h2 : C * nP + nP ≤ S * nP := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have e : (S + 1) * (nP + 1) = S * nP + S + nP + 1 := by ring
  rw [e]
  omega

/-- `2^{c b}` and `17^{c b}` are below `2^{5 K b}` for `c ≤ K`. -/
theorem sr2h2qcBl_pow_le {c K b : ℕ} (h : c ≤ K) :
    2 ^ (c * b) ≤ 2 ^ (5 * K * b) ∧ 17 ^ (c * b) ≤ 2 ^ (5 * K * b) := by
  have h1 : c * b ≤ 5 * K * b := Nat.mul_le_mul_right _ (by omega)
  have h2 : 5 * (c * b) ≤ 5 * K * b := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Nat.pow_le_pow_right (by norm_num) h1, ?_⟩
  calc 17 ^ (c * b) ≤ (2 ^ 5) ^ (c * b) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (5 * (c * b)) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2

/-- The scalar word bound at `nP = 0`, by one exponential. -/
theorem sr2h2qcBl_SW0_le (a s u f x ρ g b : ℕ) :
    sr2h2qcBsW a s u f x ρ g 0 b ≤
      2 * (2 ^ (5 * (a + s + u + f + x + ρ + g) * b)) ^ 2 +
        8 * 2 ^ (5 * (a + s + u + f + x + ρ + g) * b) + (a + s + u + f + x + ρ + g + 1) * (b + 1) +
        100 := by
  unfold sr2h2qcBsW
  simp only [Nat.zero_div, zero_add, mul_one]
  obtain ⟨ha, -⟩ := sr2h2qcBl_pow_le (c := a) (K := a + s + u + f + x + ρ + g) (b := b) (by omega)
  obtain ⟨-, hs⟩ := sr2h2qcBl_pow_le (c := s) (K := a + s + u + f + x + ρ + g) (b := b) (by omega)
  obtain ⟨hu, -⟩ := sr2h2qcBl_pow_le (c := u) (K := a + s + u + f + x + ρ + g) (b := b) (by omega)
  obtain ⟨hf, -⟩ := sr2h2qcBl_pow_le (c := f) (K := a + s + u + f + x + ρ + g) (b := b) (by omega)
  obtain ⟨-, hx⟩ := sr2h2qcBl_pow_le (c := x) (K := a + s + u + f + x + ρ + g) (b := b) (by omega)
  obtain ⟨-, hρ⟩ := sr2h2qcBl_pow_le (c := ρ) (K := a + s + u + f + x + ρ + g) (b := b) (by omega)
  obtain ⟨-, hg⟩ := sr2h2qcBl_pow_le (c := g) (K := a + s + u + f + x + ρ + g) (b := b) (by omega)
  generalize 2 ^ (5 * (a + s + u + f + x + ρ + g) * b) = E at ha hs hu hf hx hρ hg ⊢
  have p1 := Nat.mul_le_mul ha hs
  have p2 := Nat.mul_le_mul hg hf
  rw [sq]
  omega

theorem sr2h2qcBl_need_poly {M : ℕ} (hM : 0 < M) : PolyNeedN (sr2h2qcBlNeed M) := by
  set K := sr2h2qcBlA M + (sr2hrtTy M).sp + (sr2hrtTy M).uS + 17 * (sr2hrtTy M).nF +
    sr2hrtDXb M + (sr2hrtTy M).rho + (sr2hrtTy M).nF with hK
  set Ct := sr2h2qcBlCt M
  have hE : Sr2lakrvPB fun n => 2 ^ (5 * K * sr2hplNB M n) :=
    sr2lakrv_pb_mono (sr2lakrv_pb_exp (5 * K)) fun n => sr2h2qcBf_pow_nB M n hM _
  have hE7 : Sr2lakrvPB fun n => 2 ^ (7 * (sr2hplNB M n * Ct)) :=
    sr2lakrv_pb_mono (sr2lakrv_pb_exp (7 * Ct)) fun n => by
      rw [show 7 * (sr2hplNB M n * Ct) = 7 * Ct * sr2hplNB M n by ring]
      exact sr2h2qcBf_pow_nB M n hM _
  have hb := sr2h2qcBf_nB_pb hM 1
  simp only [one_mul] at hb
  have hb1 : Sr2lakrvPB fun n => sr2hplNB M n + 1 := sr2lakrv_pb_add hb (sr2lakrv_pb_const 1)
  have hSW0 : Sr2lakrvPB fun n => sr2h2qcBsW (sr2h2qcBlA M) (sr2hrtTy M).sp (sr2hrtTy M).uS
      (17 * (sr2hrtTy M).nF) (sr2hrtDXb M) (sr2hrtTy M).rho (sr2hrtTy M).nF 0 (sr2hplNB M n) :=
    sr2lakrv_pb_mono (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add
      (sr2lakrv_pb_mul (sr2lakrv_pb_const 2) (sr2lakrv_pb_pow hE 2))
      (sr2lakrv_pb_mul (sr2lakrv_pb_const 8) hE))
      (sr2lakrv_pb_mul (sr2lakrv_pb_const (K + 1)) hb1)) (sr2lakrv_pb_const 100))
      fun n => sr2h2qcBl_SW0_le _ _ _ _ _ _ _ _
  have hWb : Sr2lakrvPB fun n => sr2h2qcBlWb M n := by
    unfold sr2h2qcBlWb sr2lakrfleWb
    exact sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_mul
      (sr2lakrv_pb_mul (sr2lakrv_pb_const 16) (sr2lakrv_pb_pow (sr2lakrv_pb_add
        (sr2lakrv_pb_mul hb (sr2lakrv_pb_const Ct)) (sr2lakrv_pb_const 1)) 2)) hE7) hb)
      (sr2lakrv_pb_const Ct)) (sr2lakrv_pb_const 272)
  have hF : Sr2lakrvPB fun n =>
      (sr2h2qcBsW (sr2h2qcBlA M) (sr2hrtTy M).sp (sr2hrtTy M).uS (17 * (sr2hrtTy M).nF)
        (sr2hrtDXb M) (sr2hrtTy M).rho (sr2hrtTy M).nF 0 (sr2hplNB M n) + 1) +
      2 * sr2h2qcBlWb M n + 2 * n + 2 * M + 100 * sr2hplNB M n + 300 :=
    sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add
      (sr2lakrv_pb_add hSW0 (sr2lakrv_pb_const 1))
      (sr2lakrv_pb_mul (sr2lakrv_pb_const 2) hWb))
      (sr2lakrv_pb_mono (sr2lakrv_pb_mul (sr2lakrv_pb_const 2) sr2lakrv_pb_id) fun n => by omega))
      (sr2lakrv_pb_const _)) (sr2lakrv_pb_mul (sr2lakrv_pb_const 100) hb)) (sr2lakrv_pb_const 300)
  obtain ⟨A, e, hA⟩ := hF
  refine ⟨A + 7, e + 1, fun ps => ?_⟩
  have h0 := sr2lakrv_getD_le_prod ps 0
  have h1 := sr2lakrv_getD_le_prod ps 1
  set P := (ps.map (· + 1)).prod with hP
  have hP1 : 1 ≤ P := by omega
  have hFn := hA (ps.getD 0 0)
  have hpe : (ps.getD 0 0 + 1) ^ e ≤ P ^ e := Nat.pow_le_pow_left h0 e
  beta_reduce at hFn
  have hSW := sr2h2qcBl_SW_le (sr2h2qcBlA M) (sr2hrtTy M).sp (sr2hrtTy M).uS
    (17 * (sr2hrtTy M).nF) (sr2hrtDXb M) (sr2hrtTy M).rho (sr2hrtTy M).nF (ps.getD 1 0)
    (sr2hplNB M (ps.getD 0 0))
  generalize sr2h2qcBsW (sr2h2qcBlA M) (sr2hrtTy M).sp (sr2hrtTy M).uS (17 * (sr2hrtTy M).nF)
    (sr2hrtDXb M) (sr2hrtTy M).rho (sr2hrtTy M).nF 0 (sr2hplNB M (ps.getD 0 0)) = S0 at hFn hSW
  have hpb : polyBound (A + 7) (e + 1) ps = 2 * (2 ^ (A + 6) * P ^ (e + 1)) := by
    show 2 ^ (A + 7) * P ^ (e + 1) = _; ring
  rw [hpb]
  have hA2 : A + 6 ≤ 2 ^ (A + 6) := Nat.lt_two_pow_self.le
  have hPe : P ^ (e + 1) = P ^ e * P := pow_succ _ _
  have hPe1 : 1 ≤ P ^ e := Nat.one_le_pow _ _ hP1
  set G := (S0 + 1) + 2 * sr2h2qcBlWb M (ps.getD 0 0) + 2 * ps.getD 0 0 + 2 * M +
    100 * sr2hplNB M (ps.getD 0 0) + 300 with hG
  have hGle : G ≤ A * P ^ e := hFn.trans (Nat.mul_le_mul_left _ hpe)
  have hkey : G * P ≤ 2 ^ (A + 6) * P ^ (e + 1) := by
    rw [hPe, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (hGle.trans (Nat.mul_le_mul_right _ (by omega)))
  have hGP : G ≤ G * P := Nat.le_mul_of_pos_right _ hP1
  have hnB := sr2h2qcBf_nB_le M (ps.getD 0 0) hM
  refine ⟨?_, ?_, ?_⟩
  · show sr2h2qcBlSW M (ps.getD 0 0) (ps.getD 1 0) + _ + _ + _ + _ + _ ≤ _
    have : (S0 + 1) * (ps.getD 1 0 + 1) ≤ (S0 + 1) * P := Nat.mul_le_mul_left _ h1
    have : (S0 + 1) * P ≤ G * P := Nat.mul_le_mul_right _ (by omega)
    have : (2 * sr2h2qcBlWb M (ps.getD 0 0) + 2 * ps.getD 0 0 + 2 * M +
      100 * sr2hplNB M (ps.getD 0 0) + 300) ≤ G * P := by omega
    have hSW' : sr2h2qcBlSW M (ps.getD 0 0) (ps.getD 1 0) ≤ (S0 + 1) * (ps.getD 1 0 + 1) := hSW
    omega
  · show 60 * sr2hplNB M (ps.getD 0 0) + 200 ≤ _
    have : 60 * sr2hplNB M (ps.getD 0 0) + 200 ≤ G := by omega
    omega
  · show 4 ≤ _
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
# Hub planner core, stage B: the root-record writer (`ModSr2Hub2PlanQCoreBLayM`)

Prefix `sr2h2qcBl`. The writer `sr2h2qcBlBody`, args `[n, nP, OUT]`:

```
L := log2 n;  nB := (L + M) / M;  OUT[0] := nB;  LEN := 28 + 18 nB
layw(OUT, OUT + LEN, OUT + 2 LEN)      -- the affine writer `sr2lakrflBody` (nb = 1): record at OUT + LEN
copy(OUT + LEN, OUT, LEN)              -- the record to OUT
scal(nP, nB, OUT + LEN)                -- the five scalars (ModSr2Hub2PlanQCoreBLayS)
return OUT + LEN + 5
```

The block count is read from `OUT[0]`, below the temporary record (`sr2lakrfl_meets` needs
`NS < LAY`); the copy then overwrites it.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The writer. Locals `0 n, 1 nP, 2 OUT, 3 L, 4 nB, 5 LEN, 6 junk`. -/
def sr2h2qcBlBody (M iLog iDiv iLay iCp iSc : ℕ) : Stmt :=
  .call iLog [v 0] 3 ;;
  .call iDiv [v 3 +' k (sr2hplBw M), k (sr2hplBw M)] 4 ;;
  .store (v 2) (v 4) ;;
  .set 5 (k 28 +' k 18 *' v 4) ;;
  .call iLay [v 2, v 2 +' v 5, v 2 +' v 5 +' v 5] 6 ;;
  .call iCp [v 2 +' v 5, v 2, v 5] 6 ;;
  .call iSc [v 1, v 4, v 2 +' v 5] 6 ;;
  .set 0 (v 2 +' v 5 +' k 5)

/-- **The code** (14 procedures). -/
noncomputable def sr2h2qcBlCode (M o : ℕ) : List Stmt :=
  [sr2h2qcBlBody M (o + 10) (o + 11) (o + 1) (o + 12) (o + 13),
    sr2lakrflBody 1 (o + 2) (o + 3) (o + 4) (o + 5) (o + 6) (o + 7),
    sr2lkrcBody (sr2lakrflTC 1 (fun _ => sr2hrtTy M) (fun _ => sr2hrtDXb M)
      (fun _ => sr2hrtDZb M)),
    sr2lkrflXBody, sr2lkrflGBody, sr2lkrflSBody, sr2lkrflMBody,
    sr2lakrflHBody (o + 8) (o + 9), paPow2Body, a1sKPow17Body, srLog2Body, srDivNatBody,
    sr2crCopyBody,
    sr2h2qcBsBody (sr2h2qcBlA M) (sr2hrtTy M).sp (sr2hrtTy M).uS (17 * (sr2hrtTy M).nF)
      (sr2hrtDXb M) (sr2hrtTy M).rho (sr2hrtTy M).nF (o + 8) (o + 9) (o + 11)]

/-- The exact time. -/
noncomputable def sr2h2qcBlT (M n nP : ℕ) : ℕ :=
  srLog2Steps n + srDivNatSteps (Nat.log2 n + sr2hplBw M) (sr2hplBw M) +
    sr2lakrflT 1 (sr2hplNB M n) (sr2hrdLay M n) + sr2crCopySteps (28 + 18 * sr2hplNB M n) +
    sr2h2qcBsT (sr2h2qcBlA M) (sr2hrtTy M).sp (sr2hrtTy M).uS (17 * (sr2hrtTy M).nF)
      (sr2hrtDXb M) (sr2hrtTy M).rho (sr2hrtTy M).nF nP (sr2hplNB M n) + 300

theorem sr2h2qcBl_rec_left (M n nP i : ℕ) (h : i < (sr2h2qcBRec M n nP).length)
    (h1 : i < (sr2lakqLay (sr2hrdLay M n)).length) :
    (sr2h2qcBRec M n nP)[i] = (sr2lakqLay (sr2hrdLay M n))[i] := by
  simp [sr2h2qcBRec, List.getElem_append, h1]

theorem sr2h2qcBl_rec_right (M n nP i : ℕ) (h : i < (sr2h2qcBRec M n nP).length)
    (h1 : ¬ i < (sr2lakqLay (sr2hrdLay M n)).length) (h2 : i - (sr2lakqLay (sr2hrdLay M n)).length <
      ((sr2h2qcBSc M n nP).map fun x : ℕ => (x : ℤ)).length) :
    (sr2h2qcBRec M n nP)[i] =
      ((sr2h2qcBSc M n nP).map fun x : ℕ => (x : ℤ))[i - (sr2lakqLay (sr2hrdLay M n)).length] := by
  simp [sr2h2qcBRec, List.getElem_append, h1]

section Meets

variable {M : ℕ} {Prog : Program} {o : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The writer meets** at the exact time `sr2h2qcBlT`. -/
theorem sr2h2qcBl_meets (hM : 0 < M) (hAt : sr2hbAt Prog o (sr2h2qcBlCode M o)) (lim : Limits)
    (d n nP OUT : ℕ) (μ : ℕ → ℤ) (hn : 0 < n) (hok : (sr2h2qcBlNeed M [n, nP]).Ok lim OUT d) :
    Meets lim Prog o d [(n : ℤ), (nP : ℤ), (OUT : ℤ)] μ (sr2h2qcBlT M n nP)
      fun r μ' => r = ((OUT + (sr2h2qcBRec M n nP).length : ℕ) : ℤ) ∧
        Seg μ' OUT (sr2h2qcBRec M n nP) ∧ ∀ a < OUT, μ' a = μ a := by
  have hp0 : Prog[o]? = some (sr2h2qcBlBody M (o + 10) (o + 11) (o + 1) (o + 12) (o + 13)) := by
    simpa [sr2h2qcBlCode] using hAt 0 (by simp [sr2h2qcBlCode])
  have hp1 : Prog[o + 1]? = some (sr2lakrflBody 1 (o + 2) (o + 3) (o + 4) (o + 5) (o + 6) (o + 7)) := by
    simpa [sr2h2qcBlCode] using hAt 1 (by simp [sr2h2qcBlCode])
  have hp2 : Prog[o + 2]? = some (sr2lkrcBody (sr2lakrflTC 1 (fun _ => sr2hrtTy M) (fun _ => sr2hrtDXb M)
      (fun _ => sr2hrtDZb M))) := by
    simpa [sr2h2qcBlCode] using hAt 2 (by simp [sr2h2qcBlCode])
  have hp3 : Prog[o + 3]? = some (sr2lkrflXBody) := by
    simpa [sr2h2qcBlCode] using hAt 3 (by simp [sr2h2qcBlCode])
  have hp4 : Prog[o + 4]? = some (sr2lkrflGBody) := by
    simpa [sr2h2qcBlCode] using hAt 4 (by simp [sr2h2qcBlCode])
  have hp5 : Prog[o + 5]? = some (sr2lkrflSBody) := by
    simpa [sr2h2qcBlCode] using hAt 5 (by simp [sr2h2qcBlCode])
  have hp6 : Prog[o + 6]? = some (sr2lkrflMBody) := by
    simpa [sr2h2qcBlCode] using hAt 6 (by simp [sr2h2qcBlCode])
  have hp7 : Prog[o + 7]? = some (sr2lakrflHBody (o + 8) (o + 9)) := by
    simpa [sr2h2qcBlCode] using hAt 7 (by simp [sr2h2qcBlCode])
  have hp8 : Prog[o + 8]? = some (paPow2Body) := by
    simpa [sr2h2qcBlCode] using hAt 8 (by simp [sr2h2qcBlCode])
  have hp9 : Prog[o + 9]? = some (a1sKPow17Body) := by
    simpa [sr2h2qcBlCode] using hAt 9 (by simp [sr2h2qcBlCode])
  have hp10 : Prog[o + 10]? = some (srLog2Body) := by
    simpa [sr2h2qcBlCode] using hAt 10 (by simp [sr2h2qcBlCode])
  have hp11 : Prog[o + 11]? = some (srDivNatBody) := by
    simpa [sr2h2qcBlCode] using hAt 11 (by simp [sr2h2qcBlCode])
  have hp12 : Prog[o + 12]? = some (sr2crCopyBody) := by
    simpa [sr2h2qcBlCode] using hAt 12 (by simp [sr2h2qcBlCode])
  have hp13 : Prog[o + 13]? = some (sr2h2qcBsBody (sr2h2qcBlA M) (sr2hrtTy M).sp (sr2hrtTy M).uS (17 * (sr2hrtTy M).nF)
      (sr2hrtDXb M) (sr2hrtTy M).rho (sr2hrtTy M).nF (o + 8) (o + 9) (o + 11)) := by
    simpa [sr2h2qcBlCode] using hAt 13 (by simp [sr2h2qcBlCode])
  obtain ⟨hw, hcl, hsw, hdp⟩ := hok
  simp only [sr2h2qcBlNeed, List.getD_cons_succ, List.getD_cons_zero] at hw hcl hdp
  unfold sr2h2qcBlT
  generalize hTL : sr2lakrflT 1 (sr2hplNB M n) (sr2hrdLay M n) = TL
  generalize hTC : sr2crCopySteps (28 + 18 * sr2hplNB M n) = TC
  generalize hTS : sr2h2qcBsT (sr2h2qcBlA M) (sr2hrtTy M).sp (sr2hrtTy M).uS
    (17 * (sr2hrtTy M).nF) (sr2hrtDXb M) (sr2hrtTy M).rho (sr2hrtTy M).nF nP (sr2hplNB M n) = TS
  generalize hTG : srLog2Steps n = TG
  generalize hTD : srDivNatSteps (Nat.log2 n + sr2hplBw M) (sr2hplBw M) = TD
  obtain ⟨b, hb⟩ : ∃ b, sr2hplNB M n = b := ⟨_, rfl⟩
  have hnBl : (sr2hrdLay M n).nB = b := hb
  have hswS : (sr2h2qcBlSW M n nP : ℤ) = (sr2h2qcBsW (sr2h2qcBlA M) (sr2hrtTy M).sp
      (sr2hrtTy M).uS (17 * (sr2hrtTy M).nF) (sr2hrtDXb M) (sr2hrtTy M).rho (sr2hrtTy M).nF nP b :
      ℕ) := by rw [← hb]
  rw [hb] at hTL hTC hTS hw hcl
  have hsh := sr2h2qcBl_shape M n
  have hCt := sr2h2qcBl_ct M n
  rw [hb] at hsh
  have hWb := sr2lakrfle_hdr_le hsh hCt
  rw [hnBl] at hWb
  have hWbe : sr2lakrfleWb (b * sr2h2qcBlCt M) b (sr2h2qcBlCt M) = sr2h2qcBlWb M n := by
    rw [← hb]; rfl
  rw [hWbe] at hWb
  have hCtW : sr2h2qcBlCt M ≤ sr2h2qcBlWb M n := by
    unfold sr2h2qcBlWb sr2lakrfleWb; omega
  have hlen := sr2h2qcBl_lay_len M n
  have hrl := sr2h2qcBl_rec_len M n nP
  rw [hb] at hlen hrl
  have hL : Nat.log2 n ≤ n := Nat.log2_le_self n
  have hW : ∀ z : ℕ, z ≤ sr2h2qcBlSW M n nP + 2 * sr2h2qcBlWb M n + 2 * n + 2 * M + 100 * b +
      300 → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hbe : (Nat.log2 n + sr2hplBw M) / sr2hplBw M = b := hb
  have hbwM : sr2hplBw M ≤ M := sr2hpl_bw_le M
  refine Meets.of_body hp0 ?_
  unfold sr2h2qcBlBody
  -- L := log2 n
  light_call ((srLog2_meets hp10 hn (hW _ (by omega))).mono_time (le_of_eq hTG)) with r1 μ1 ⟨hμ1, rfl⟩
  subst μ1
  -- nB
  light_call ((srDivNat_meets hp11 (a := Nat.log2 n + sr2hplBw M) (b := sr2hplBw M) (sr2hpl_bw_pos hM) (hW _ (by omega))).mono_time
    (le_of_eq hTD))
    with r2 μ2 ⟨hμ2, rfl⟩
  subst μ2
  rw [hbe]
  -- OUT[0] := nB
  light_store OUT (b : ℤ)
  light_set ((28 + 18 * b : ℕ) : ℤ)
  -- the affine writer, record at OUT + LEN
  have hns : ∀ j < 1, Function.update μ OUT (b : ℤ) (OUT + j) = (((fun _ => b) j : ℕ) : ℤ) := by
    intro j hj
    obtain rfl : j = 0 := by omega
    simp
  have hlw := sr2lakrfl_meets (lim := lim) (P := Prog) (p := o + 1) (d := d + 1) hp1 hsh hp2 hp3
    hp4 hp5 hp6 hp7 hp8 hp9 (μ := Function.update μ OUT (b : ℤ)) (NS := OUT)
    (lay := sr2hrdLay M n) (LAY := OUT + (28 + 18 * b)) (SC := OUT + (28 + 18 * b) + (28 + 18 * b))
    (B := b)
    (Wb := sr2h2qcBlWb M n) hns (fun _ _ => le_rfl) hWb
    (fun x hx => (List.le_sum_of_mem hx).trans hCtW) (hW _ (by omega)) (by omega)
    (by rw [hnBl]; omega) (by rw [hnBl]; omega) hsw (by omega)
  light_call (hlw.mono_time (le_of_eq hTL)) with r4 μ4 ⟨hseg4, hk4⟩
  -- copy to OUT
  light_call ((sr2crCopy_meets hp12 (SRC := OUT + (28 + 18 * b)) (DST := OUT) (n := 28 + 18 * b)
    (μ := μ4) (by omega) (by omega) (Or.inr le_rfl) hsw).mono_time (le_of_eq hTC)) with r5 μ5 ⟨-, rfl⟩
  -- the scalars
  light_call ((sr2h2qcBs_meets hp13 hp8 hp9 hp11 (μ := _) (nP := nP) (b := b)
    (DST := OUT + (28 + 18 * b)) (hswS ▸ hW (sr2h2qcBlSW M n nP) (by omega)) (by omega) hsw (by omega)).mono_time
    (le_of_eq hTS)) with r6 μ6 ⟨hseg6, hk6⟩
  light_set ((OUT + (28 + 18 * b) + 5 : ℕ) : ℤ)
  dsimp only
  refine ⟨?_, fun i hi => ?_, fun a ha => ?_⟩
  · simp only [frame, setLocal, List.getD_cons_zero, hrl]; push_cast; ring
  · rw [hrl] at hi
    by_cases hi' : i < 28 + 18 * b
    · have e1 := hk6 (OUT + i) (Or.inl (by omega))
      rw [e1, wrote_done hi']
      have e2 := hseg4 i (by rw [hlen]; exact hi')
      rw [e2]
      rw [sr2h2qcBl_rec_left M n nP i _ (by rw [hlen]; exact hi')]
    · have hj : i - (28 + 18 * b) < 5 := by omega
      have e1 := hseg6 (i - (28 + 18 * b)) (by simp [sr2h2qcBsVals]; omega)
      rw [show OUT + (28 + 18 * b) + (i - (28 + 18 * b)) = OUT + i by omega] at e1
      rw [e1]
      have e3 : sr2h2qcBsVals (sr2h2qcBlA M) (sr2hrtTy M).sp (sr2hrtTy M).uS
          (17 * (sr2hrtTy M).nF) (sr2hrtDXb M) (sr2hrtTy M).rho (sr2hrtTy M).nF nP b =
          sr2h2qcBSc M n nP := by rw [← hb]; exact sr2h2qcBl_sc M n nP
      rw [sr2h2qcBl_rec_right M n nP i _ (by rw [hlen]; exact hi') (by simp [sr2h2qcBSc]; omega)]
      simp only [List.getElem_map, ← e3, hlen]
  · rw [hk6 a (Or.inl (by omega)), wrote_rest (Or.inl ha), hk4 a (by omega),
      Function.update_of_ne (by omega)]

end Meets

/-! ## Time and the contract -/

/-- The scalar constant sum. -/
noncomputable def sr2h2qcBlS (M : ℕ) : ℕ :=
  sr2h2qcBlA M + (sr2hrtTy M).sp + (sr2hrtTy M).uS + 17 * (sr2hrtTy M).nF + sr2hrtDXb M +
    (sr2hrtTy M).rho + (sr2hrtTy M).nF

/-- The time constant. -/
noncomputable def sr2h2qcBlC (M : ℕ) : ℕ := 3200 * sr2h2qcBlK M + 30 * sr2h2qcBlS M + 9000

theorem sr2h2qcBl_T_le {M : ℕ} (hM : 0 < M) (n nP : ℕ) :
    sr2h2qcBlT M n nP ≤ sr2h2qcBlC M * (n + nP + 1) * (Nat.log2 n + 1) ^ 1 := by
  have hT1 := sr2lakrfle_T_le 1 (sr2hrdLay M n)
  have hnBl : (sr2hrdLay M n).nB = sr2hplNB M n := rfl
  rw [hnBl, sr2h2qcBl_sz] at hT1
  have hnB := sr2h2qcBf_nB_le M n hM
  have hbe : (Nat.log2 n + sr2hplBw M) / sr2hplBw M = sr2hplNB M n := rfl
  have hS : sr2h2qcBsT (sr2h2qcBlA M) (sr2hrtTy M).sp (sr2hrtTy M).uS (17 * (sr2hrtTy M).nF)
      (sr2hrtDXb M) (sr2hrtTy M).rho (sr2hrtTy M).nF nP (sr2hplNB M n) ≤
      30 * (sr2h2qcBlS M * sr2hplNB M n) + 30 * nP + 800 := by
    unfold sr2h2qcBsT sr2h2qcBlS
    have := Nat.div_le_self nP (2 ^ (sr2h2qcBlA M * sr2hplNB M n) *
      17 ^ ((sr2hrtTy M).sp * sr2hplNB M n))
    have e : (sr2h2qcBlA M + (sr2hrtTy M).sp + (sr2hrtTy M).uS + 17 * (sr2hrtTy M).nF +
        sr2hrtDXb M + (sr2hrtTy M).rho + (sr2hrtTy M).nF) * sr2hplNB M n =
      sr2h2qcBlA M * sr2hplNB M n + (sr2hrtTy M).sp * sr2hplNB M n +
        (sr2hrtTy M).uS * sr2hplNB M n + 17 * (sr2hrtTy M).nF * sr2hplNB M n +
        sr2hrtDXb M * sr2hplNB M n + (sr2hrtTy M).rho * sr2hplNB M n +
        (sr2hrtTy M).nF * sr2hplNB M n := by ring
    rw [e]
    omega
  unfold sr2h2qcBlT srLog2Steps srDivNatSteps sr2crCopySteps sr2h2qcBlC
  rw [hbe]
  generalize sr2h2qcBsT (sr2h2qcBlA M) (sr2hrtTy M).sp (sr2hrtTy M).uS (17 * (sr2hrtTy M).nF)
      (sr2hrtDXb M) (sr2hrtTy M).rho (sr2hrtTy M).nF nP (sr2hplNB M n) = TS at hS ⊢
  generalize sr2lakrflT 1 (sr2hplNB M n) (sr2hrdLay M n) = TL at hT1 ⊢
  generalize sr2h2qcBlK M = K at hT1 ⊢
  generalize sr2h2qcBlS M = S at hS ⊢
  generalize sr2hplNB M n = b at hT1 hS hnB ⊢
  generalize Nat.log2 n = L at hnB ⊢
  rw [pow_one]
  generalize hY : (n + nP + 1) * (L + 1) = Y
  have hY1 : L + 1 ≤ Y := by rw [← hY]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hY2 : nP ≤ Y := by
    rw [← hY]; exact le_trans (by omega) (Nat.le_mul_of_pos_right (n + nP + 1) (by omega))
  have hKb : b * K ≤ K * Y := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hSb : S * b ≤ S * Y := Nat.mul_le_mul_left _ (by omega)
  have e : (3200 * K + 30 * S + 9000) * (n + nP + 1) * (L + 1) =
      3200 * (K * Y) + 30 * (S * Y) + 9000 * Y := by rw [← hY]; ring
  rw [e]
  have e2 : (3000 + 200 * 1) * (b * K + 2) = 3200 * (b * K) + 6400 := by ring
  rw [e2] at hT1
  omega

/-- **The root-record writer.** -/
theorem sr2h2qcB_lay_done : stub_pi% @sr2h2qcB_lay.stmt := by
  intro M hM
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) hM
  refine ⟨sr2h2qcBlCode M, 0, sr2h2qcBlC M, 1, sr2h2qcBlNeed M, sr2h2qcBl_need_poly hM0,
    fun Prog o hAt => ?_⟩
  intro lim d n nP OUT μ hn hok
  exact (sr2h2qcBl_meets hM0 hAt lim d n nP OUT μ hn hok).mono_time (sr2h2qcBl_T_le hM0 n nP)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage D1: call-fact adapters (`ModSr2Hub2PlanQCoreDEdA`)

Prefix `sr2h2qda`. **`sr2h2qda_lay`**: the layout writer `Sr2h2qcBLaySpec` gives the call fact
`hLay` of `sr2h2qd_body_meets` (at `lay = sr2hrdLay M n`, `LR = |sr2h2qcBRec M n nSub|`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The record `sr2lakqLay lay` is a prefix of the root record. -/
theorem sr2h2qda_seg_prefix {μ : ℕ → ℤ} {a : ℕ} (M n nP : ℕ)
    (h : Seg μ a (sr2h2qcBRec M n nP)) : Seg μ a (sr2lakqLay (sr2hrdLay M n)) := by
  intro i hi
  have hl : i < (sr2h2qcBRec M n nP).length := by simp [sr2h2qcBRec]; omega
  rw [h i hl, sr2h2qcBl_rec_left M n nP i hl hi]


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
# Hub planner core: assembly toolkit (`ModSr2Hub2PlanQCoreLib`)

Prefix `sr2h2qc`. The core body `sr2h2qcBody` (seven stage calls), code placement
(`sr2h2qcCat`, `sr2h2qc_cat_at`), the call step `sr2h2qc_stepThen/Last`, budget and need
arithmetic, and the stage-context keep lemmas.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Code -/

/-- A stage call: `x_m := i(x_0, …, x_{m−1})`. -/
def sr2h2qcCall (i m : ℕ) : Stmt := .call i ((List.range m).map v) m

/-- **The core body**: the seven stage calls. -/
def sr2h2qcBody (iA iB iC iD iE iF iG : ℕ) : Stmt :=
  sr2h2qcCall iA 4 ;; (sr2h2qcCall iB 5 ;; (sr2h2qcCall iC 6 ;; (sr2h2qcCall iD 7 ;;
    (sr2h2qcCall iE 8 ;; (sr2h2qcCall iF 9 ;; sr2h2qcCall iG 10)))))

/-- Concatenation of placed codes. -/
def sr2h2qcCat : List (ℕ → List Stmt) → ℕ → List Stmt
  | [], _ => []
  | c :: cs, o => c o ++ sr2h2qcCat cs (o + (c o).length)

/-- Offset of the `i`-th placed code. -/
def sr2h2qcOff : List (ℕ → List Stmt) → ℕ → ℕ → ℕ
  | [], o, _ => o
  | _ :: _, o, 0 => o
  | c :: cs, o, i + 1 => sr2h2qcOff cs (o + (c o).length) i

theorem sr2h2qc_at_left {Prog : Program} {o : ℕ} {l1 l2 : List Stmt}
    (h : sr2hbAt Prog o (l1 ++ l2)) : sr2hbAt Prog o l1 := by
  intro j hj
  rw [h j (by simp; omega), List.getElem_append_left hj]

theorem sr2h2qc_at_right {Prog : Program} {o : ℕ} {l1 l2 : List Stmt}
    (h : sr2hbAt Prog o (l1 ++ l2)) : sr2hbAt Prog (o + l1.length) l2 := by
  intro j hj
  have := h (l1.length + j) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this]
  simp

theorem sr2h2qc_cat_at {Prog : Program} : ∀ (cs : List (ℕ → List Stmt)) (o i : ℕ)
    (hi : i < cs.length), sr2hbAt Prog o (sr2h2qcCat cs o) →
    sr2hbAt Prog (sr2h2qcOff cs o i) ((cs.get ⟨i, hi⟩) (sr2h2qcOff cs o i))
  | [], _, _, hi, _ => absurd hi (by simp)
  | _ :: _, _, 0, _, h => sr2h2qc_at_left h
  | _ :: cs, _, i + 1, hi, h =>
    sr2h2qc_cat_at cs _ i (by simp at hi; omega) (sr2h2qc_at_right h)

/-- The core code at `o`: the body, then the seven stage codes. -/
def sr2h2qcCode (cs : List (ℕ → List Stmt)) (es : List ℕ) (o : ℕ) : List Stmt :=
  [sr2h2qcBody (sr2h2qcOff cs (o + 1) 0 + es.getD 0 0) (sr2h2qcOff cs (o + 1) 1 + es.getD 1 0)
    (sr2h2qcOff cs (o + 1) 2 + es.getD 2 0) (sr2h2qcOff cs (o + 1) 3 + es.getD 3 0)
    (sr2h2qcOff cs (o + 1) 4 + es.getD 4 0) (sr2h2qcOff cs (o + 1) 5 + es.getD 5 0)
    (sr2h2qcOff cs (o + 1) 6 + es.getD 6 0)] ++ sr2h2qcCat cs (o + 1)

theorem sr2h2qc_code_body {Prog : Program} {o : ℕ} {cs : List (ℕ → List Stmt)} {es : List ℕ}
    (h : sr2hbAt Prog o (sr2h2qcCode cs es o)) :
    Prog[o]? = some (sr2h2qcBody (sr2h2qcOff cs (o + 1) 0 + es.getD 0 0)
      (sr2h2qcOff cs (o + 1) 1 + es.getD 1 0) (sr2h2qcOff cs (o + 1) 2 + es.getD 2 0)
      (sr2h2qcOff cs (o + 1) 3 + es.getD 3 0) (sr2h2qcOff cs (o + 1) 4 + es.getD 4 0)
      (sr2h2qcOff cs (o + 1) 5 + es.getD 5 0) (sr2h2qcOff cs (o + 1) 6 + es.getD 6 0)) := by
  have := h 0 (by simp [sr2h2qcCode])
  simpa [sr2h2qcCode] using this

theorem sr2h2qc_code_stage {Prog : Program} {o : ℕ} {cs : List (ℕ → List Stmt)} {es : List ℕ}
    (h : sr2hbAt Prog o (sr2h2qcCode cs es o)) (i : ℕ) (hi : i < cs.length) :
    sr2hbAt Prog (sr2h2qcOff cs (o + 1) i) ((cs.get ⟨i, hi⟩) (sr2h2qcOff cs (o + 1) i)) :=
  sr2h2qc_cat_at cs (o + 1) i hi (by
    have := sr2h2qc_at_right h
    simpa using this)

/-! ## 2. The call step -/

theorem sr2h2qc_vals (l : List ℤ) (μ : ℕ → ℤ) :
    ((List.range l.length).map v).map (·.val ⟨frame l, μ⟩) = l := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp [frame, Expr.val, List.getElem?_eq_getElem h2]

theorem sr2h2qc_cost (m : ℕ) : (((List.range m).map v).map Expr.cost).sum = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih]
    simp [Expr.cost]

theorem sr2h2qc_frame_snoc (l : List ℤ) (r : ℤ) :
    Function.update (frame l) l.length r = frame (l ++ [r]) := by
  funext j
  rcases lt_trichotomy j l.length with h | rfl | h
  · rw [Function.update_of_ne (by omega)]
    simp only [frame, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · simp [frame]
  · rw [Function.update_of_ne (by omega)]
    simp only [frame, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem sr2h2qc_args_snoc (E : Sr2PlanEnv) (nPools POOL_IN BASE : ℕ) (rs : List ℕ) (R : ℕ) :
    sr2h2qcArgs E nPools POOL_IN BASE rs ++ [(R : ℤ)] =
      sr2h2qcArgs E nPools POOL_IN BASE (rs ++ [R]) := by
  simp [sr2h2qcArgs]

theorem sr2h2qc_args_len (E : Sr2PlanEnv) (nPools POOL_IN BASE : ℕ) (rs : List ℕ) :
    (sr2h2qcArgs E nPools POOL_IN BASE rs).length = 4 + rs.length := by
  simp [sr2h2qcArgs]; omega

/-- **One stage call, then the rest.** -/
theorem sr2h2qc_stepThen {lim : Limits} {P : Program} {d i : ℕ} {L : List ℤ} {μ : ℕ → ℤ}
    {T T' : ℕ} {R : ℤ → (ℕ → ℤ) → Prop} {s : Stmt} {Q : State → Prop}
    (hp : Meets lim P i (d + 1) L μ T' R)
    (h : ∀ r μ', R r μ' → Ends lim P d s ⟨frame (L ++ [r]), μ'⟩ (T - (L.length + 2 + T')) Q)
    (hd : d < lim.depth) (hT : L.length + 2 + T' ≤ T) :
    Ends lim P d (sr2h2qcCall i L.length ;; s) ⟨frame L, μ⟩ T Q := by
  unfold sr2h2qcCall
  refine Ends.callThen hp (fun r μ' hr => ?_) ⟨fun e he => ?_, sr2h2qc_vals L μ⟩ hd
    (by rw [sr2h2qc_cost]; exact hT)
  · rw [sr2h2qc_cost, sr2h2qc_frame_snoc]
    exact h r μ' hr
  · simp only [List.mem_map, List.mem_range] at he
    obtain ⟨j, -, rfl⟩ := he
    trivial

/-- **The last stage call.** -/
theorem sr2h2qc_stepLast {lim : Limits} {P : Program} {d i : ℕ} {L : List ℤ} {μ : ℕ → ℤ}
    {T T' : ℕ} {R : ℤ → (ℕ → ℤ) → Prop} {Q : State → Prop}
    (hp : Meets lim P i (d + 1) L μ T' R)
    (h : ∀ r μ', R r μ' → Q ⟨frame (L ++ [r]), μ'⟩)
    (hd : d < lim.depth) (hT : L.length + 2 + T' ≤ T) :
    Ends lim P d (sr2h2qcCall i L.length) ⟨frame L, μ⟩ T Q := by
  unfold sr2h2qcCall
  refine Ends.callLast hp (fun r μ' hr => ?_) ⟨fun e he => ?_, sr2h2qc_vals L μ⟩ hd
    (by rw [sr2h2qc_cost]; exact hT)
  · rw [sr2h2qc_frame_snoc]
    exact h r μ' hr
  · simp only [List.mem_map, List.mem_range] at he
    obtain ⟨j, -, rfl⟩ := he
    trivial

/-! ## 3. Budget, need and polynomial bounds -/

theorem sr2h2qc_pb_one (s k : ℕ) (ps : List ℕ) : 1 ≤ polyBound s k ps := by
  unfold polyBound
  have h1 : 1 ≤ (ps.map (· + 1)).prod := by
    apply List.one_le_prod_of_one_le
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; omega
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity)
    (by have := Nat.one_le_pow k _ h1; omega))

theorem sr2h2qc_pb_mono {s s' k k' : ℕ} (hs : s ≤ s') (hk : k ≤ k') (ps : List ℕ) :
    polyBound s k ps ≤ polyBound s' k' ps := by
  unfold polyBound
  have h1 : 1 ≤ (ps.map (· + 1)).prod := by
    apply List.one_le_prod_of_one_le
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; omega
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hs) (Nat.pow_le_pow_right h1 hk)

theorem sr2h2qc_pb_add (s j k : ℕ) (ps : List ℕ) :
    polyBound (s + j) k ps = 2 ^ j * polyBound s k ps := by
  unfold polyBound; rw [pow_add]; ring

theorem sr2h2qc_bud_add (a b k : ℕ) (e : ℚ) (n : ℕ) :
    sr2plBudget (a + b) k e n = sr2plBudget a k e n + sr2plBudget b k e n := by
  unfold sr2plBudget; ring

theorem sr2h2qc_bud_mono {C k k' : ℕ} {e e' : ℚ} (n : ℕ) (hk : k ≤ k') (he : 0 ≤ e)
    (hee : e ≤ e') : sr2plBudget C k e n ≤ sr2plBudget C k' e' n := by
  unfold sr2plBudget
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk))
    (srExpSizeExact_mono n he hee)

theorem sr2h2qc_bud_const (C k : ℕ) (e : ℚ) (n : ℕ) : C ≤ sr2plBudget C k e n := by
  unfold sr2plBudget
  have h1 : 1 ≤ (Nat.log2 n + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ srExpSizeExact n e := Nat.one_le_two_pow
  calc C = C * 1 * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2

/-- A stage's need from the core's need. -/
theorem sr2h2qc_needOk {nd cn : Need} {lim : Limits} {BASE R d : ℕ}
    (h : cn.Ok lim BASE (d + 2)) (hw : nd.word ≤ cn.word) (hc : R + nd.cells ≤ BASE + cn.cells)
    (hd : nd.depth + 1 ≤ cn.depth) : nd.Ok lim R (d + 3) :=
  h.mono hw hc (by omega)

/-! ## 4. Keeping the stage contexts -/

section Keep

variable {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} {BASE : ℕ}
  {μ0 μ μ' : ℕ → ℤ}

theorem sr2h2qc_ctxA_keep {RA : ℕ} {A : Sr2h2qcSub E nPools}
    (h : Sr2h2qcCtxA E p BASE μ0 μ RA A) (hk : ∀ a < RA, μ' a = μ a) :
    Sr2h2qcCtxA E p BASE μ0 μ' RA A :=
  ⟨fun a ha => (hk a (by have := h.2.2.1; omega)).trans (h.1 a ha), h.2.1, h.2.2.1,
    sr2h2qc_loc_keep h.2.2.2 fun a _ h2 => hk a h2⟩

theorem sr2h2qc_ctxB_keep {RA RB : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}
    (h : Sr2h2qcCtxB M E p BASE μ0 μ RA RB A φ) (hk : ∀ a < RB, μ' a = μ a) :
    Sr2h2qcCtxB M E p BASE μ0 μ' RA RB A φ :=
  ⟨sr2h2qc_ctxA_keep h.1 fun a ha => hk a (by have := h.2.1; omega), h.2.1, h.2.2.1,
    sr2h2qc_loc_keep h.2.2.2 fun a _ h2 => hk a h2⟩

theorem sr2h2qc_ctxC_keep {RA RB RC : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}
    {Fr : Sr2hpxFr E A.nSub}
    (h : Sr2h2qcCtxC M E p BASE μ0 μ RA RB RC A φ Fr) (hk : ∀ a < RC, μ' a = μ a) :
    Sr2h2qcCtxC M E p BASE μ0 μ' RA RB RC A φ Fr :=
  ⟨sr2h2qc_ctxB_keep h.1 fun a ha => hk a (by have := h.2.1; omega), h.2.1, h.2.2.1,
    h.2.2.2.1, sr2h2qc_loc_keep h.2.2.2.2 fun a _ h2 => hk a h2⟩

theorem sr2h2qc_ctxD_keep {RA RB RC RD : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}
    {Fr : Sr2hpxFr E A.nSub}
    (h : Sr2h2qcCtxD M E p BASE μ0 μ RA RB RC RD A φ Fr) (hk : ∀ a < RD, μ' a = μ a) :
    Sr2h2qcCtxD M E p BASE μ0 μ' RA RB RC RD A φ Fr :=
  ⟨sr2h2qc_ctxC_keep h.1 fun a ha => hk a (by have := h.2.1; omega), h.2.1,
    sr2h2qc_loc_keep h.2.2 fun a _ h2 => hk a h2⟩

theorem sr2h2qc_ctxE_keep {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}
    {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)}
    (h : Sr2h2qcCtxE M E p BASE μ0 μ RA RB RC RD RE A φ Fr ξ) (hk : ∀ a < RE, μ' a = μ a) :
    Sr2h2qcCtxE M E p BASE μ0 μ' RA RB RC RD RE A φ Fr ξ :=
  ⟨sr2h2qc_ctxD_keep h.1 fun a ha => hk a (by have := h.2.1; omega), h.2.1, h.2.2.1,
    sr2h2qc_loc_keep h.2.2.2 fun a _ h2 => hk a h2⟩

/-- The base chain: every context gives `RA ≤ RE` and `BASE + 5 ≤ RA`. -/
theorem sr2h2qc_ctxE_le {RA RB RC RD RE : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}
    {Fr : Sr2hpxFr E A.nSub} {ξ : ℕ → ZMod (2 ^ E.w)}
    (h : Sr2h2qcCtxE M E p BASE μ0 μ RA RB RC RD RE A φ Fr ξ) :
    BASE + 5 ≤ RA ∧ RA ≤ RB ∧ RB ≤ RC ∧ RC ≤ RD ∧ RD ≤ RE :=
  ⟨h.1.1.1.1.2.2.1, h.1.1.1.2.1, h.1.1.2.1, h.1.2.1, h.2.1⟩

end Keep

theorem sr2h2qc_tabIn_mono {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools}
    {pc : Fin G.nPc} {PT : ℕ} {a : Sr2h2rTabAd} {X Y : ℕ} (h : Sr2h2rTabIn G pc PT a X)
    (hXY : X ≤ Y) : Sr2h2rTabIn G pc PT a Y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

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
Nested item 3 (tuples), glue. Prefix `sr2lnktd`.

* `Sr2lnktdRestAt`: the three fields of `Sr2lnkxTupAt` that are still open (`cand`, `child_G`,
  `sizes`), copied verbatim from ModSr2LayNestedKindDoneOK.
  Proved here: the tuple count
  (`sr2lnkti_tupCnt_of` + `sr2lnkt_trips_len_le`), `lab_ok`, `pop_lt`, `sig_len`, `sig_le`
  (`K0 ≥ Kt·Cs`) and `child_R` (`N0 ≥ 2^(K b′)`, `2^M`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Rest

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (η : ℚ) (C0 : ℝ) (K0 : ℕ)
  {numR numJ w nP : ℕ} (fam : Sr2lcFam numR numJ w nP)

/-- **The open fields of the tuple bundle** (copied from `Sr2lnkxTupAt`). -/
structure Sr2lnktdRestAt (lab : (Fin fam.nd → Fin fam.rad) → Sr2ltmLab numR numJ fam.nPv) :
    Prop where
  cand : ∀ φ, ∀ τ (hτ : τ < (fam.tups φ sr2lcξ0).length),
    (((fam.tups φ sr2lcξ0)[τ]).ti.capA * ((fam.tups φ sr2lcξ0)[τ]).lMass : ℝ) ≤
      sr2lcPow C0 K0 N (sr2LSlack / 4 + η) *
        sr2stOmega N (sr2stChild S L N es ((fam.tups φ sr2lcξ0)[τ]).sig
          ((fam.tups φ sr2lcξ0)[τ]).pop false) ((fam.tups φ sr2lcξ0)[τ])
  child_G : ∀ φ ξ, ∀ c ∈ fam.tups φ ξ,
    (sr2stChild S L N es c.sig c.pop false).G ≤ (sr2stChild S L N es c.sig c.pop false).B ∧
      (sr2stChild S L N es c.sig c.pop false).G ≤ (sr2stChild S L N es c.sig c.pop false).A
  sizes : ∀ φ ξ, ∀ c ∈ fam.tups φ ξ,
    let cs := sr2stChild S L N es c.sig c.pop false
    c.cI ≤ srExpSizeExact N (cs.A - cs.X + sr2LSlack / 4 + η) ∧
      c.cJ ≤ srExpSizeExact N (cs.B - cs.G + sr2LSlack / 4 + η) ∧
      c.ti.capA ≤ srExpSizeExact N (cs.A + sr2LSlack / 4 + η)

end Rest

theorem sr2lnktd_pow_mono {C C' : ℝ} {K K' N : ℕ} (hC : 0 ≤ C) (hCC : C ≤ C') (hKK : K ≤ K')
    (hN : 1 ≤ N) (r : ℚ) : sr2lcPow C K N r ≤ sr2lcPow C' K' N r := by
  unfold sr2lcPow
  have hl : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h1 : (Real.log (N : ℝ) + 1) ^ K ≤ (Real.log (N : ℝ) + 1) ^ K' :=
    pow_le_pow_right₀ (by linarith) hKK
  have h2 : (0 : ℝ) ≤ (N : ℝ) ^ ((r : ℚ) : ℝ) := by positivity
  have h3 : (0 : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ K := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul hCC h1 h3 (hC.trans hCC)) h2

def Sr2lnktdRest (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc) : Prop :=
  ∀ η : ℚ, 0 < η → η ≤ sr2lnkEmax L → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 0 ≤ C0 ∧
    ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      Sr2lnktdRestAt S L N es (sr2lnkwKeta L * η) C0 K0
        (sr2lnkFamOf hk hL nc om (sr2lnkiLab hk hL nc om) (sr2lnkiEst hk hL nc S om)
          (sr2lnkhT S) η N es inst π (Sr2lcRd.ofCsr csr))
        (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr))

theorem sr2lnktd_tup_of (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (nc : ℕ)
    (hnc : 0 < nc) (om : Sr2lnkxOm L nc) (HR : Sr2lnktdRest S L hk hL nc om) :
    Sr2lnkwTupCnt hk hL nc om (sr2lnkiLab hk hL nc om) (sr2lnkiEst hk hL nc S om) ∧
    ∀ η : ℚ, 0 < η → η ≤ sr2lnkEmax L → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 0 ≤ C0 ∧
      ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
        N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
        Sr2lnkxTupAt S L N es (sr2lnkwKeta L * η) C0 K0 inst π
          (sr2lnkFamOf hk hL nc om (sr2lnkiLab hk hL nc om) (sr2lnkiEst hk hL nc S om)
            (sr2lnkhT S) η N es inst π (Sr2lcRd.ofCsr csr))
          (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)) := by
  refine ⟨sr2lnkti_tupCnt_of hk hL nc hset hnc om _ _
    (fun _ _ _ _ _ _ _ _ inst π _ _ => sr2lnkt_trips_len_le _ _ _ _ inst _ _), ?_⟩
  intro η hη hηm
  obtain ⟨N1, C1, K1, hN1, hC1, h1⟩ := HR η hη hηm
  set Kt := sr2lnkvKt L η * sr2lnktaCs L nc
  refine ⟨max N1 (max (2 ^ (sr2lnkK L * sr2lnkBp L nc)) (2 ^ sr2lnktrM L nc)), C1, max K1 Kt,
    le_max_of_le_left hN1, hC1,
    fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre => ?_⟩
  have hNa : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hNK : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNM : 2 ^ sr2lnktrM L nc ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN1' : 1 ≤ N := le_trans hN1 hNa
  have hK1 : K1 ≤ max K1 Kt := le_max_left _ _
  have hKt : Kt ≤ max K1 Kt := le_max_right _ _
  have H := h1 lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hNa hpre
  have hdom := hpre.dom
  exact {
    lab_ok := fun φ => sr2lnkti_lab_ok hk hL nc hnc om hη.le hNK hdom inst π
      hpre.pool.2.2.2.2.2.1 hpre.pool.2.1 φ
    cand := fun φ τ hτ => (H.cand φ τ hτ).trans (mul_le_mul_of_nonneg_right
      (sr2lnktd_pow_mono hC1 le_rfl hK1 hN1' _) (by unfold sr2stOmega; positivity))
    pop_lt := fun φ ξ c hc => sr2lnkti_pop_lt _ _ _ _ _ _ _ _ (sr2lnkti_np_pos hk hL) ξ hc
    sig_len := fun φ ξ c hc => sr2lnkta_sig_len L _ nc _ η N es om _ _ inst _ _ _ ξ hc
    sig_le := fun φ ξ c hc σ hσ =>
      (sr2lnkta_sig_le hk hL (sr2lnkp_caps hk hL nc) hnc hη.le hNK hdom om _ _ inst _ _ _ ξ hc
        hσ).trans (Nat.mul_le_mul_right _ hKt)
    child_R := fun φ ξ c hc => sr2lnktr_child_R hk hL hset hF hnc hη hηm hNK hNM hdom c.sig c.pop
      (sr2lnktr_sig_sum_inst L _ nc _ η N es om _ _
        (sr2lnkt_yOf_ok (t := sr2lnksT L nc η N es) (fun g => sr2lnkt_split_hZ hk hL
          (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om g) _) inst _ _ _ ξ hc)
    child_G := H.child_G
    sizes := H.sizes }

theorem sr2lnktd_rest (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (nc : ℕ)
    (hnc : 0 < nc) (om : Sr2lnkxOm L nc) (hom : Sr2lnkxOmOK L nc om) :
    Sr2lnktdRest S L hk hL nc om := by
  intro η hη hηm
  obtain ⟨NA, hNA1, hNA⟩ := sr2lnkts_big hη (sr2lnktsMA L nc η)
  obtain ⟨NJ, hNJ1, hNJ⟩ := sr2lnkts_big hη (sr2lnktjMJ L nc η)
  refine ⟨max (max NA NJ) (max (2 ^ (sr2lnkK L * sr2lnkBp L nc)) (2 ^ sr2lnktrM L nc)), 1, 0,
    le_max_of_le_left (le_max_of_le_left hNA1), zero_le_one,
    fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre => ?_⟩
  have hNa : NA ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNj : NJ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNK : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNM : 2 ^ sr2lnktrM L nc ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := le_trans hNA1 hNa
  have hdom := hpre.dom
  have hpool := hpre.pool
  have hLr := sr2lnkq_Lr hk hL nc hη.le hNK
  have hlt := sr2lnks_nP_lt hk hL (sr2lnkp_caps hk hL nc) hnc hη.le hdom hLr om
    hpool.2.2.2.2.2.1
  have hPv : sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP =
      (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).PA
        (sr2lnksT L nc η N es) := max_eq_right hlt.le
  have hPA : 0 < (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).PA
      (sr2lnksT L nc η N es) := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hAI : ∀ φ ξ, ∀ c ∈ (sr2lnkFamOf hk hL nc om (sr2lnkiLab hk hL nc om) (sr2lnkiEst hk hL nc S om) (sr2lnkhT S) η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ,
      c.cI ≤ srExpSizeExact N ((sr2stChild S L N es c.sig c.pop false).A -
        (sr2stChild S L N es c.sig c.pop false).X + sr2LSlack / 4 + sr2lnkwKeta L * η) ∧
      c.ti.capA ≤ srExpSizeExact N ((sr2stChild S L N es c.sig c.pop false).A +
        sr2LSlack / 4 + sr2lnkwKeta L * η) := fun φ ξ c hc =>
    sr2lnkts_AI hk hL hset hF hnc hη hNK hdom om (hNA N hNa) csr hpre.size
      ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp
        (sr2lnksT L nc η N es) φ)
      (fun j => (Fin.castLE (le_max_left _ _) (π j) :
        Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP)))
      (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)
      ξ hc
  have hcs0 : ∀ φ ξ, ∀ c ∈ (sr2lnkFamOf hk hL nc om (sr2lnkiLab hk hL nc om)
      (sr2lnkiEst hk hL nc S om) (sr2lnkhT S) η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ,
      0 ≤ (sr2stChild S L N es c.sig c.pop false).A := by
    intro φ ξ c hc
    have h2 := (sr2lnktg_child_G hk hL hset hF hnc hη hηm hNK hNM hdom om hom φ inst _ _ _ ξ hc).2
    have hGe : (sr2stChild S L N es c.sig c.pop false).G =
        (S.st (es.map (srExchRate N))).G + srExchRate N c.sig.sum := rfl
    obtain ⟨_, _, _, hinv⟩ := hset _ hdom
    have := hinv.G_nonneg
    have : 0 ≤ srExchRate N c.sig.sum := by unfold srExchRate; positivity
    linarith
  have hKe0 : (0 : ℚ) ≤ sr2lnkwKeta L * η := by positivity
  exact {
    cand := fun φ τ hτ => by
      have hc := List.getElem_mem hτ
      have h := (hAI φ sr2lcξ0 _ hc).2
      rw [add_assoc] at h
      have := sr2lnkts_cand hN1 le_rfl 0 _ _
        (by have := hcs0 φ sr2lcξ0 _ hc; have := sr2LSlack_pos; linarith)
        (by have := sr2LSlack_pos; linarith) h
      push_cast at this
      exact this
    child_G := fun φ ξ c hc =>
      sr2lnktg_child_G hk hL hset hF hnc hη hηm hNK hNM hdom om hom φ inst _ _ _ ξ hc
    sizes := fun φ ξ c hc => by
      obtain ⟨hI, hA⟩ := hAI φ ξ c hc
      refine ⟨hI, ?_, hA⟩
      exact sr2lnktj_cJ hk hL hset hF hnc hη hηm hNK hNM hdom om hom φ inst _ _ _ hPv hPA
        hpool.2.2.1 hpool.2.2.2.2.2.2.1 hpool.2.2.2.2.2.2.2 (hNJ N hNj) ξ hc }

theorem sr2lnkr_tup_done (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (nc : ℕ)
    (hnc : 0 < nc) (om : Sr2lnkxOm L nc) (hom : Sr2lnkxOmOK L nc om) :
    Sr2lnkwTupCnt hk hL nc om (sr2lnkiLab hk hL nc om) (sr2lnkiEst hk hL nc S om) ∧
    ∀ η : ℚ, 0 < η → η ≤ sr2lnkEmax L → ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 0 ≤ C0 ∧
      ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
        N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
        Sr2lnkxTupAt S L N es (sr2lnkwKeta L * η) C0 K0 inst π
          (sr2lnkFamOf hk hL nc om (sr2lnkiLab hk hL nc om) (sr2lnkiEst hk hL nc S om)
            (sr2lnkhT S) η N es inst π (Sr2lcRd.ofCsr csr))
          (sr2lnkiLab hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)) :=
  sr2lnktd_tup_of S L hk hL hset hF nc hnc om (sr2lnktd_rest S L hk hL hset hF nc hnc om hom)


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
# Shared-rows 2.8532298: layout core, phase bound (`ModSr2LayCorePhaseBound`)

`sr2lc_phase_bound_done`: the phase inequality of `Sr2TupOK` at slack `4η`, for any `b, wc`, from
good class phases (`Sr2lcPhaseGood`). Group the tuples by class `(pop, sig)`. In a class the test
order `q`, the weights `N^{-b}` and the tests are common, so
* the first terms give `nT · Σ cand / 2^{w−1} ≤ nT · numR · capA · capB · N^{k+η} / 2^{w−1}`,
  which is at most `N^{F+k−w+4η}` up to constants and polylogs (`hS` bounds `2^{-w}` by
  `N^{-wo}`);
* the second terms give `nT · Σ_τ Σ_α N^{-b} cand_τ ≤ nT · N^η Σ ω N^{-b}`.
The number of tests `nT = #classes · (w + 1)` is polylogarithmic.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- A list sum bounded index by index by a range sum. -/
theorem sr2lcPh_listsum_le {β : Type*} (l : List β) (f : β → ℝ) (g : ℕ → ℝ)
    (h : ∀ τ (hτ : τ < l.length), f l[τ] ≤ g τ) :
    (l.map f).sum ≤ ∑ τ ∈ range l.length, g τ := by
  rw [← Fin.sum_univ_fun_getElem, Finset.sum_range]
  exact Finset.sum_le_sum fun i _ => h i i.2

/-- A list sum equal index by index to a range sum. -/
theorem sr2lcPh_listsum_eq {β : Type*} (l : List β) (f : β → ℝ) (g : ℕ → ℝ)
    (h : ∀ τ (hτ : τ < l.length), f l[τ] = g τ) :
    (l.map f).sum = ∑ τ ∈ range l.length, g τ := by
  rw [← Fin.sum_univ_fun_getElem, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => h i i.2


/-- The test order of class `κ`: `min w ⌊log₂ N · wc⌋`. -/
def sr2lcPhJ (N w : ℕ) (es : List ℕ) (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (κ : ℕ × List ℕ) : ℕ :=
  min w (srDyadicExpExact (Nat.log2 N) (wc κ.1 N es κ.2))

theorem sr2lcPhJ_le (N w : ℕ) (es : List ℕ) (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ)
    (κ : ℕ × List ℕ) : sr2lcPhJ N w es wc κ ≤ w := Nat.min_le_left _ _

/-- The weight `Σ_α N^{-b_{κα}}` of class `κ`. -/
noncomputable def sr2lcPhG (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (b : ℕ → ℕ → List ℚ → ℚ)
    (κ : ℕ × List ℕ) : ℝ :=
  ((List.range (L.na κ.1)).map fun α =>
    (N : ℝ) ^ (-((b κ.1 α (es.map (srExchRate N)) + L.usig N κ.1 α κ.2 : ℚ) : ℝ))).sum

theorem sr2lcPhG_nonneg (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (b : ℕ → ℕ → List ℚ → ℚ)
    (κ : ℕ × List ℕ) : 0 ≤ sr2lcPhG L N es b κ := by
  unfold sr2lcPhG
  apply List.sum_nonneg
  simp only [List.mem_map]
  rintro _ ⟨α, _, rfl⟩
  positivity

/-- One tuple's left side, in class form. -/
theorem sr2lcPh_phi (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (N : ℕ) (es : List ℕ) {numR numJ w nP : ℕ}
    (c : Sr2Tup numR numJ w nP) :
    (c.redI (w - 1) (Nat.sub_le _ _) : ℝ) +
        ((List.range (L.na c.pop)).map fun α =>
          ((2 ^ (min w (srDyadicExpExact (Nat.log2 N) (wc c.pop N es c.sig))) : ℕ) : ℝ) *
            (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) : ℝ)) *
            (c.redI (min w (srDyadicExpExact (Nat.log2 N) (wc c.pop N es c.sig)))
              (Nat.min_le_left _ _) : ℝ)).sum =
      (c.redI (w - 1) (Nat.sub_le _ _) : ℝ) +
        ((2 ^ sr2lcPhJ N w es wc (c.pop, c.sig) : ℕ) : ℝ) * sr2lcPhG L N es b (c.pop, c.sig) *
          (c.redI (sr2lcPhJ N w es wc (c.pop, c.sig)) (sr2lcPhJ_le _ _ _ _ _) : ℝ) := by
  simp only [List.sum_map_mul_right, List.sum_map_mul_left, sr2lcPhG, sr2lcPhJ]

/-- One tuple's weighted work, in class form. -/
theorem sr2lcPh_psi (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ) (N : ℕ)
    (es : List ℕ) {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) :
    ((List.range (L.na c.pop)).map fun α =>
        sr2stOmega N (sr2stChild S L N es c.sig c.pop false) c *
          (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) : ℝ))).sum =
      sr2stOmega N (sr2stChild S L N es c.sig c.pop false) c * sr2lcPhG L N es b (c.pop, c.sig) := by
  simp only [List.sum_map_mul_left, sr2lcPhG]

theorem sr2lcPh_omega_nonneg {numR numJ w nP : ℕ} (N : ℕ) (cs : Sr2Lists)
    (c : Sr2Tup numR numJ w nP) : 0 ≤ sr2stOmega N cs c := by
  unfold sr2stOmega; positivity

set_option maxHeartbeats 1000000 in
theorem sr2lc_phase_bound_done : stub_pi% @sr2lc_phase_bound.stmt := by
  intro S L C0 K0 hS
  obtain ⟨W, hW⟩ := hS
  refine ⟨2 * (L.np : ℝ) * (2 * ((K0 : ℝ) + 1)) ^ L.nb * (6 + 2 * (⌈W⌉₊ : ℝ)) * max C0 0 *
    2 ^ (⌈W⌉₊ + 2), K0 + L.nb + 1, ?_⟩
  intro b wc menu η lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE fam φ ξ hη hN hpre
    hfam hpe hgood
  have hinc := hfam.inc φ hpe ξ
  have hcand := hfam.cand φ hpe
  have hpop := hfam.pop_lt φ hpe sr2lcξ0
  have hsigl := hfam.sig_len φ hpe sr2lcξ0
  have hsigle := hfam.sig_le φ hpe sr2lcξ0
  have hetup := hfam.etup_lt φ hpe
  have hkey := hfam.keycls φ hpe
  have hsh := hfam.shape φ hpe ξ
  clear hfam
  dsimp only
  generalize fam.tups φ ξ = sys at *
  generalize fam.tups φ sr2lcξ0 = sys0 at *
  generalize fam.pv π = πv at *
  generalize fam.frame φ = Fr at *
  generalize fam.etup φ = et at *
  set rd := Sr2lcRd.ofCsr csr with hrd
  set cls := sys0.map (fun c => (c.pop, c.sig)) with hcls
  set n := sys0.length with hn
  have hclen : cls.length = n := by simp [cls, n]
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by positivity
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1r
  set P := Real.log (N : ℝ) + 1 with hP
  have hP1 : 1 ≤ P := by linarith
  set Wn := ⌈W⌉₊ with hWn
  set C0' := max C0 0 with hC0'
  have hC0'0 : 0 ≤ C0' := le_max_right _ _
  obtain ⟨hR0, hA0, hB0, hwW⟩ := hW _ hpre.dom
  have hwo : S.w (es.map (srExchRate N)) ≤ (Wn : ℚ) := hwW.trans (Nat.le_ceil W)
  -- shapes of the tuples at `ξ` and at `ξ0`
  have hlen : sys.length = n := by simpa using congrArg List.length hsh
  have hcomp : ∀ τ (h1 : τ < sys.length) (h0 : τ < n), sys[τ].pop = sys0[τ].pop ∧
      sys[τ].sig = sys0[τ].sig ∧ sys[τ].cR = sys0[τ].cR ∧ sys[τ].lMass = sys0[τ].lMass := by
    intro τ h1 h0
    have := congrArg (fun l => l[τ]?) hsh
    simp only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h0,
      Option.map_some, Option.some.injEq, sr2lcShape, Prod.mk.injEq] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.2.2.2⟩
  have hκ : ∀ τ (h0 : τ < n), cls[τ]?.getD (0, []) = (sys0[τ].pop, sys0[τ].sig) := by
    intro τ h0
    simp [cls, List.getElem?_map, List.getElem?_eq_getElem h0]
  -- Step A: each tuple's left side is at most its class-form incidence bound
  refine le_trans (sr2lcPh_listsum_le sys _ (fun τ =>
    (sr2lcInc inst πv Fr rd ξ et τ (w - 1) (Nat.sub_le _ _) : ℝ) +
      ((2 ^ sr2lcPhJ N w es wc (cls[τ]?.getD (0, [])) : ℕ) : ℝ) *
        sr2lcPhG L N es b (cls[τ]?.getD (0, [])) *
        (sr2lcInc inst πv Fr rd ξ et τ (sr2lcPhJ N w es wc (cls[τ]?.getD (0, [])))
          (sr2lcPhJ_le _ _ _ _ _) : ℝ)) ?_) ?_
  · intro τ h1
    rw [sr2lcPh_phi]
    have h0 : τ < n := hlen ▸ h1
    obtain ⟨hp, hs, -, -⟩ := hcomp τ h1 h0
    rw [hκ τ h0, ← hp, ← hs]
    apply add_le_add
    · exact_mod_cast hinc τ h1 (w - 1) _
    · apply mul_le_mul_of_nonneg_left (by exact_mod_cast hinc τ h1 _ _)
      exact mul_nonneg (by positivity) (sr2lcPhG_nonneg _ _ _ _ _)
  rw [hlen, Finset.sum_add_distrib]
  -- the number of tests
  set nTr : ℝ := 2 * (cls.dedup.length : ℝ) * ((w : ℝ) + 1) with hnTr
  have hnT0 : 0 ≤ nTr := by positivity
  -- Step B: class regrouping of the two kinds of tests
  have hB1 : ∑ τ ∈ range n, (sr2lcInc inst πv Fr rd ξ et τ (w - 1) (Nat.sub_le _ _) : ℝ) * 2 ^ (w - 1) ≤
      ∑ τ ∈ range n, nTr * (sr2lcCand inst πv Fr rd et τ : ℝ) := by
    have := sr2lcPh_regroup cls
      (fun _ τ => (sr2lcInc inst πv Fr rd ξ et τ (w - 1) (Nat.sub_le _ _) : ℝ) * 2 ^ (w - 1))
      (fun _ τ => nTr * (sr2lcCand inst πv Fr rd et τ : ℝ)) ?_
    · rwa [hclen] at this
    · intro κ' hκ'
      have h := hgood κ' hκ' (w - 1) (Nat.sub_le _ _)
      push_cast at h
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact h
  have hB2 : ∑ τ ∈ range n, ((2 ^ sr2lcPhJ N w es wc (cls[τ]?.getD (0, [])) : ℕ) : ℝ) *
        sr2lcPhG L N es b (cls[τ]?.getD (0, [])) *
        (sr2lcInc inst πv Fr rd ξ et τ (sr2lcPhJ N w es wc (cls[τ]?.getD (0, [])))
          (sr2lcPhJ_le _ _ _ _ _) : ℝ) ≤
      ∑ τ ∈ range n, nTr * sr2lcPhG L N es b (cls[τ]?.getD (0, [])) *
        (sr2lcCand inst πv Fr rd et τ : ℝ) := by
    have := sr2lcPh_regroup cls
      (fun κ' τ => ((2 ^ sr2lcPhJ N w es wc κ' : ℕ) : ℝ) * sr2lcPhG L N es b κ' *
        (sr2lcInc inst πv Fr rd ξ et τ (sr2lcPhJ N w es wc κ') (sr2lcPhJ_le _ _ _ _ _) : ℝ))
      (fun κ' τ => nTr * sr2lcPhG L N es b κ' * (sr2lcCand inst πv Fr rd et τ : ℝ)) ?_
    · rwa [hclen] at this
    · intro κ' hκ'
      have h := hgood κ' hκ' (sr2lcPhJ N w es wc κ') (sr2lcPhJ_le _ _ _ _ _)
      push_cast at h
      calc ∑ τ ∈ sr2lcClsIdx cls κ', ((2 ^ sr2lcPhJ N w es wc κ' : ℕ) : ℝ) * sr2lcPhG L N es b κ' *
            (sr2lcInc inst πv Fr rd ξ et τ (sr2lcPhJ N w es wc κ') (sr2lcPhJ_le _ _ _ _ _) : ℝ)
          = sr2lcPhG L N es b κ' * ((∑ τ ∈ sr2lcClsIdx cls κ',
              (sr2lcInc inst πv Fr rd ξ et τ (sr2lcPhJ N w es wc κ') (sr2lcPhJ_le _ _ _ _ _) : ℝ)) *
              2 ^ sr2lcPhJ N w es wc κ') := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => ?_
            push_cast; ring
        _ ≤ sr2lcPhG L N es b κ' * (nTr * ∑ τ ∈ sr2lcClsIdx cls κ', (sr2lcCand inst πv Fr rd et τ : ℝ)) :=
            mul_le_mul_of_nonneg_left h (sr2lcPhG_nonneg _ _ _ _ _)
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => ?_
            ring
  -- Step C1: total candidates from the edges and key classes
  set Kc : ℝ := C0' * P ^ K0 *
    (N : ℝ) ^ (((L.k (es.map (srExchRate N)) + sr2LSlack / 4 + η : ℚ)) : ℝ) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hcs : ∑ τ ∈ range n, (sr2lcCand inst πv Fr rd et τ : ℝ) ≤
      (numR : ℝ) * inst.capB * inst.capA * Kc := by
    rw [← Nat.cast_sum]
    unfold sr2lcCand
    rw [sr2lcPh_candsum _ et n _ hetup]
    refine sr2lcPh_edgesum inst πv Fr (fun v => rd.eOff (v + 1) - rd.eOff v) Kc hKc0 ?_ ?_
    · intro D
      refine (hkey D).trans ?_
      unfold sr2lcPow
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (by positivity)
    · intro v
      exact sr2lcPh_reads csr v
  -- Step C2: candidates of one tuple against its work
  set Kη : ℝ := C0' * P ^ K0 * (N : ℝ) ^ ((sr2LSlack / 4 + η : ℚ) : ℝ) with hKη
  set ωo : ℕ → ℝ := fun τ => (sys0[τ]?).elim 0
    (fun c => sr2stOmega N (sr2stChild S L N es c.sig c.pop false) c) with hωo
  have hc2 : ∑ τ ∈ range n, nTr * sr2lcPhG L N es b (cls[τ]?.getD (0, [])) *
        (sr2lcCand inst πv Fr rd et τ : ℝ) ≤
      nTr * Kη * ∑ τ ∈ range n, sr2lcPhG L N es b (cls[τ]?.getD (0, [])) * ωo τ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ hτ => ?_
    have h0 : τ < n := Finset.mem_range.mp hτ
    have hω : ωo τ = sr2stOmega N (sr2stChild S L N es sys0[τ].sig sys0[τ].pop false) sys0[τ] := by
      simp only [ωo, List.getElem?_eq_getElem h0, Option.elim]
    have hc := hcand τ h0
    have hc' : (sr2lcCand inst πv Fr rd et τ : ℝ) ≤ Kη * ωo τ := by
      refine hc.trans ?_
      rw [hω]
      unfold sr2lcPow
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by positivity)) (by positivity)) (sr2lcPh_omega_nonneg _ _ _)
    have hG := sr2lcPhG_nonneg L N es b (cls[τ]?.getD (0, []))
    calc nTr * sr2lcPhG L N es b (cls[τ]?.getD (0, [])) * (sr2lcCand inst πv Fr rd et τ : ℝ)
        ≤ nTr * sr2lcPhG L N es b (cls[τ]?.getD (0, [])) * (Kη * ωo τ) :=
          mul_le_mul_of_nonneg_left hc' (mul_nonneg hnT0 hG)
      _ = _ := by ring
  -- the right-hand tuple sum in class form
  have hR : ((sys.map fun c =>
        ((List.range (L.na c.pop)).map fun α =>
          sr2stOmega N (sr2stChild S L N es c.sig c.pop false) c *
            (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) :
              ℝ))).sum).sum) =
      ∑ τ ∈ range n, sr2lcPhG L N es b (cls[τ]?.getD (0, [])) * ωo τ := by
    rw [← hlen]
    apply sr2lcPh_listsum_eq
    intro τ h1
    rw [sr2lcPh_psi]
    have h0 : τ < n := hlen ▸ h1
    obtain ⟨hp, hs, hcR, hlm⟩ := hcomp τ h1 h0
    have hω : ωo τ = sr2stOmega N (sr2stChild S L N es sys0[τ].sig sys0[τ].pop false) sys0[τ] := by
      simp only [ωo, List.getElem?_eq_getElem h0, Option.elim]
    rw [hκ τ h0, hω, hp, hs]
    unfold sr2stOmega
    rw [hcR, hlm]
    ring
  rw [hR]
  have hSg0 : 0 ≤ ∑ τ ∈ range n, sr2lcPhG L N es b (cls[τ]?.getD (0, [])) * ωo τ := by
    refine Finset.sum_nonneg fun τ _ => mul_nonneg (sr2lcPhG_nonneg _ _ _ _ _) ?_
    simp only [ωo]
    cases sys0[τ]? with
    | none => simp
    | some c => exact sr2lcPh_omega_nonneg _ _ _
  -- Step D: the number of tests is polylogarithmic
  have hnT : nTr ≤ 2 * (L.np : ℝ) * (2 * ((K0 : ℝ) + 1)) ^ L.nb * (6 + 2 * (Wn : ℝ)) *
      P ^ (L.nb + 1) := by
    have hcl : cls.dedup.length ≤ L.np * (K0 * (Nat.log2 N + 1) + 1) ^ L.nb := by
      apply sr2lcPh_ncls
      intro κ' hκ'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hκ'
      exact ⟨hpop c hc, hsigl c hc, hsigle c hc⟩
    have hM : ((K0 * (Nat.log2 N + 1) + 1 : ℕ) : ℝ) ≤ 2 * ((K0 : ℝ) + 1) * P := by
      have := sr2lcPh_log2_le hN1
      push_cast
      have hK0 : (0 : ℝ) ≤ K0 := by positivity
      nlinarith
    have hw1 := sr2lcPh_w_le hN1 hpre.ord hwo
    have hcl' : (cls.dedup.length : ℝ) ≤ (L.np : ℝ) * (2 * ((K0 : ℝ) + 1) * P) ^ L.nb := by
      refine (Nat.cast_le.mpr hcl).trans ?_
      push_cast
      gcongr
      exact_mod_cast hM
    calc nTr = 2 * (cls.dedup.length : ℝ) * ((w : ℝ) + 1) := rfl
      _ ≤ 2 * ((L.np : ℝ) * (2 * ((K0 : ℝ) + 1) * P) ^ L.nb) * ((6 + 2 * (Wn : ℝ)) * P) := by
          gcongr
      _ = _ := by rw [mul_pow, pow_succ]; ring
  -- Step E: the first tests against `N^{F+k-w+4η}`
  set X : ℝ := (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) + L.k (es.map (srExchRate N)) +
      sr2LSlack / 4 - S.w (es.map (srExchRate N)) : ℚ) : ℝ)) with hX
  set N4' : ℝ := (N : ℝ) ^ (((sr2LSlack / 4 + 4 * η : ℚ)) : ℝ) with hN4'
  set N4 : ℝ := (N : ℝ) ^ (((4 * η : ℚ)) : ℝ) with hN4
  have hX0 : 0 ≤ X := by positivity
  have hN40 : 0 ≤ N4 := by positivity
  have hσ0 : (0 : ℚ) ≤ sr2LSlack := by sr2_slack
  have hN44 : N4 ≤ N4' := Real.rpow_le_rpow_of_exponent_le hN1r (by
    exact_mod_cast (show 4 * η ≤ sr2LSlack / 4 + 4 * η by linarith))
  have hη0 : (0 : ℚ) ≤ η := hη.le
  have hsize := hpre.size
  have hnR := sr2lcPh_size_le hN1 (by linarith : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).R + η)
    hsize.1
  have hcA := sr2lcPh_size_le hN1 (by linarith : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).A + η)
    hsize.2.2.2.1
  have hcB := sr2lcPh_size_le hN1 (by linarith : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).B + η)
    hsize.2.2.2.2
  have hwo2 := sr2lcPh_pow_wo hN1 hpre.ord hwo
  have hexp : (N : ℝ) ^ ((((S.st (es.map (srExchRate N))).R + η : ℚ)) : ℝ) *
      (N : ℝ) ^ ((((S.st (es.map (srExchRate N))).B + η : ℚ)) : ℝ) *
      (N : ℝ) ^ ((((S.st (es.map (srExchRate N))).A + η : ℚ)) : ℝ) *
      (N : ℝ) ^ (((L.k (es.map (srExchRate N)) + sr2LSlack / 4 + η : ℚ)) : ℝ) =
      N4 * X * (N : ℝ) ^ ((S.w (es.map (srExchRate N)) : ℚ) : ℝ) := by
    simp only [N4, X, ← Real.rpow_add hNpos]
    congr 1
    simp only [sr2fsF]
    push_cast
    ring
  have h2w : (2 : ℝ) ^ w ≤ 2 * 2 ^ (w - 1) := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; norm_num
    · rw [← pow_succ', Nat.sub_add_cancel h]
  have h2w0 : (0 : ℝ) < 2 ^ (w - 1) := by positivity
  have hfirst : ∑ τ ∈ range n, (sr2lcInc inst πv Fr rd ξ et τ (w - 1) (Nat.sub_le _ _) : ℝ) ≤
      nTr * (C0' * P ^ K0 * 2 ^ (Wn + 2) * N4 * X) := by
    have h1 : (∑ τ ∈ range n, (sr2lcInc inst πv Fr rd ξ et τ (w - 1) (Nat.sub_le _ _) : ℝ)) *
        2 ^ (w - 1) ≤ nTr * ((numR : ℝ) * inst.capB * inst.capA * Kc) := by
      rw [Finset.sum_mul]
      refine hB1.trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hcs hnT0
    have h2 : (numR : ℝ) * inst.capB * inst.capA * Kc ≤
        C0' * P ^ K0 * 2 ^ (Wn + 2) * N4 * X * 2 ^ (w - 1) := by
      have hprod : (numR : ℝ) * inst.capB * inst.capA ≤
          (N : ℝ) ^ ((((S.st (es.map (srExchRate N))).R + η : ℚ)) : ℝ) *
            (N : ℝ) ^ ((((S.st (es.map (srExchRate N))).B + η : ℚ)) : ℝ) *
            (N : ℝ) ^ ((((S.st (es.map (srExchRate N))).A + η : ℚ)) : ℝ) := by
        gcongr
      calc (numR : ℝ) * inst.capB * inst.capA * Kc
          ≤ (N : ℝ) ^ ((((S.st (es.map (srExchRate N))).R + η : ℚ)) : ℝ) *
            (N : ℝ) ^ ((((S.st (es.map (srExchRate N))).B + η : ℚ)) : ℝ) *
            (N : ℝ) ^ ((((S.st (es.map (srExchRate N))).A + η : ℚ)) : ℝ) * Kc :=
            mul_le_mul_of_nonneg_right hprod hKc0
        _ = C0' * P ^ K0 * (N4 * X * (N : ℝ) ^ ((S.w (es.map (srExchRate N)) : ℚ) : ℝ)) := by
            rw [← hexp, hKc]; ring
        _ ≤ C0' * P ^ K0 * (N4 * X * ((2 : ℝ) ^ (Wn + 1) * (2 * 2 ^ (w - 1)))) := by
            gcongr
            exact hwo2.trans (mul_le_mul_of_nonneg_left h2w (by positivity))
        _ = C0' * P ^ K0 * 2 ^ (Wn + 2) * N4 * X * 2 ^ (w - 1) := by ring
    have h3 : (∑ τ ∈ range n, (sr2lcInc inst πv Fr rd ξ et τ (w - 1) (Nat.sub_le _ _) : ℝ)) *
        2 ^ (w - 1) ≤ nTr * (C0' * P ^ K0 * 2 ^ (Wn + 2) * N4 * X) * 2 ^ (w - 1) := by
      refine h1.trans ?_
      calc nTr * ((numR : ℝ) * inst.capB * inst.capA * Kc)
          ≤ nTr * (C0' * P ^ K0 * 2 ^ (Wn + 2) * N4 * X * 2 ^ (w - 1)) :=
            mul_le_mul_of_nonneg_left h2 hnT0
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 h2w0
  -- final assembly
  have hNη : (N : ℝ) ^ ((sr2LSlack / 4 + η : ℚ) : ℝ) ≤ N4' := by
    apply Real.rpow_le_rpow_of_exponent_le hN1r
    push_cast
    have : (0 : ℝ) ≤ η := by exact_mod_cast hη0
    linarith
  have hKη : Kη ≤ C0' * P ^ K0 * 2 ^ (Wn + 2) * N4' := by
    have h4 : (1 : ℝ) ≤ 2 ^ (Wn + 2) := one_le_pow₀ (by norm_num)
    calc Kη = C0' * P ^ K0 * (N : ℝ) ^ ((sr2LSlack / 4 + η : ℚ) : ℝ) := rfl
      _ ≤ C0' * P ^ K0 * N4' := by gcongr
      _ ≤ C0' * P ^ K0 * 2 ^ (Wn + 2) * N4' := by
          have : 0 ≤ C0' * P ^ K0 * N4' := by positivity
          nlinarith
  have hfirst' : ∑ τ ∈ range n, (sr2lcInc inst πv Fr rd ξ et τ (w - 1) (Nat.sub_le _ _) : ℝ) ≤
      nTr * (C0' * P ^ K0 * 2 ^ (Wn + 2) * N4' * X) := by
    refine hfirst.trans (mul_le_mul_of_nonneg_left ?_ hnT0)
    have : 0 ≤ C0' * P ^ K0 * 2 ^ (Wn + 2) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN44 this) hX0
  set Q : ℝ := C0' * P ^ K0 * 2 ^ (Wn + 2) * N4' with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set Sg := ∑ τ ∈ range n, sr2lcPhG L N es b (cls[τ]?.getD (0, [])) * ωo τ
  clear_value Sg Q N4' N4 X Kη Kc ωo nTr C0' Wn P
  have hstep1 := add_le_add hfirst' (hB2.trans hc2)
  refine le_trans hstep1 ?_
  have hstep2 : nTr * (Q * X) + nTr * Kη * Sg ≤ nTr * (Q * (X + Sg)) := by
    have : nTr * Kη * Sg ≤ nTr * Q * Sg :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKη hnT0) hSg0
    calc nTr * (Q * X) + nTr * Kη * Sg ≤ nTr * (Q * X) + nTr * Q * Sg := add_le_add le_rfl this
      _ = nTr * (Q * (X + Sg)) := by ring
  refine le_trans hstep2 ?_
  refine le_trans (mul_le_mul_of_nonneg_right hnT (mul_nonneg hQ0 (add_nonneg hX0 hSg0))) (le_of_eq ?_)
  rw [hQ, pow_add, pow_add]
  ring

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign: glue `sr2pl_planner_done2` (`ModSr2Hub2Parts`)
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

section Vals
variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}

/-- Debit totals of merged pieces in terms of the slot value of their debits. -/
lemma sr2hb2_pieceTot {n : ℕ} (pcs : Fin n → Sr2HubPiece2 E nPools p) (q : Fin (E.R * nPools)) :
    (∑ pc, (pcs pc).val) q =
      ((sr2hbSlotVal E nPools (∑ pc, (pcs pc).deb) q).1,
        (sr2hbSlotVal E nPools (∑ pc, (pcs pc).deb) q).2 +
          (sr2hbSlotVal E nPools (∑ pc, (pcs pc).deb) q).1) := by
  rw [sr2hbSlotVal_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [Sr2HubPiece2.val, sr2hbDebVal]
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_add_distrib]

end Vals


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# R5 piece library: the accumulator's sums are `Sr2HubPiece.val` (`ModSr2HubPieceSem`)

`sr2hp_acc_eq_val`: if the records `0 … sols.length − 1` list the masked full child solutions
`srListSolsMasked pc.child pc.childMask` without repetition, `rd c` is the read of the receiver
cell of record `c` (`Sr2HubPiece.readOf`, unique under `hu`), `av c = aOf v`, `jm c = jMap i`,
then the count and debit sum that `sr2hpAcc_ends` adds at slot `q` are the two components of
`pc.val q`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A sum over record indices `c < l.length` of a function of `l[c]` is the sum over `l`. -/
lemma sr2hps_sum_range_list {α : Type*} {M : Type*} [AddCommMonoid M] (h : α → M) :
    ∀ (l : List α) (f : ℕ → M), (∀ c (hc : c < l.length), f c = h l[c]) →
      ∑ c ∈ Finset.range l.length, f c = (l.map h).sum
  | [], _, _ => by simp
  | a :: t, f, hf => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    congr 1
    · exact hf 0 (by simp)
    · exact sr2hps_sum_range_list h t (fun c => f (c + 1))
        (fun c hc => by rw [hf (c + 1) (by simp; omega)]; rfl)

namespace Sr2HubPiece

variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} (pc : Sr2HubPiece E nPools p)



end Sr2HubPiece

/-! ## Reads: uniqueness and the read index -/

/-- Reads are unique per cell (from the read index `hridx`). -/
lemma sr2hp_reads_unique {N0 kThreshNum : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hE : E.Ok N0 kThreshNum planNeed) :
    ∀ r₁ r₂ : Fin E.R, E.readBlk r₁ = E.readBlk r₂ → E.readI r₁ = E.readI r₂ → r₁ = r₂ := by
  intro r₁ r₂ hb hi
  have h1 := hE.hridx r₁; have h2 := hE.hridx r₂
  rw [hb, hi] at h1
  exact Fin.ext (by exact_mod_cast h1.symm.trans h2)


end APSPResearch.Modular.SharedRows

end
end

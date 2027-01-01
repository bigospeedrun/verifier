module

public meta import Submission.M4
public import Submission.M47
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

/-! A fixed outer RAM loop over runtime selector batches. -/

namespace APSPResearch

open EndStatement

def selectorBatchRowRegs : List ℤ := [20,55,56,57,58,59,60,61,62,63,64]

def selectorBatchRelayOps (regs : List ℤ) : List SelectorRegisterOp :=
  regs.flatMap fun cell => [.load cell 77, .add 77 77 80]

/-- Copy one row into the fixed tile mailbox, advancing the persistent cursor
in cell 77. The eleven row words are metadata pointer, then cells 55–64. -/
def selectorBatchRowRelay : List Instr :=
  (selectorBatchRelayOps selectorBatchRowRegs).map SelectorRegisterOp.instr

@[simp] theorem selectorBatchRowRelay_length : selectorBatchRowRelay.length = 22 := rfl






/-- After the relay, form the negative of the selected request count before
choosing whether to run the rectangular evaluator. -/
def selectorBatchTestOps : List SelectorRegisterOp := [.sub 31 31 31,.sub 31 31 60]



def selectorBatchHead (e : ℕ) : List Instr :=
  [.bltz 78 (e+2), .bltz 79 (e+1078)]

def selectorBatchBranch (e : ℕ) : List Instr :=
  [.bltz 31 (e+28), .bltz 79 (e+1076)]

def selectorBatchTail (e : ℕ) : List Instr :=
  [.add 78 78 80, .bltz 79 e]

/-- The outer fixed loop. Cells 77–80 hold its cursor, negative remaining
count, negative jump flag, and unit. A host must reserve or borrow these
cells, in addition to the selector tile's cells below 77. -/
def selectorTileBatchDispatch (e : ℕ) : List Instr :=
  [selectorBatchHead e, selectorBatchRowRelay, selectorBatchTestOps.map SelectorRegisterOp.instr,
    selectorBatchBranch e, selectorTileRuntimeBatchScatter (e+28), selectorBatchTail e].flatten

@[simp] theorem selectorTileBatchDispatch_length (e : ℕ) :
    (selectorTileBatchDispatch e).length = 1078 := by
  simp [selectorTileBatchDispatch,selectorBatchHead,selectorBatchTestOps,selectorBatchBranch,selectorBatchTail]




/-- The two fields of a loaded row, plus the cursor and every non-mailbox
cell, are available to the per-batch continuation. -/
structure SelectorTileBatchRowReady {w : ℕ} (m ready : ℤ → BitVec w) (p : ℤ) : Prop where
  cursor : ready 77 = BitVec.ofInt w (p+11)
  metadata : ready 20 = m p
  mailbox : ∀ k : Fin 10, ready (55+k.val) = m (p+k.val+1)
  frame : ∀ z : ℤ, z ≠ 77 → z ≠ 20 → z ≠ 31 → (z < 55 ∨ 65 ≤ z) → ready z = m z



















namespace SelectorTileRuntimeScatter


end SelectorTileRuntimeScatter

/-- Control words after consuming a prefix of the descriptor list. -/
structure SelectorTileBatchDispatchCursor {w : ℕ} (m : ℤ → BitVec w)
    (base : ℤ) (total j : ℕ) : Prop where
  cursor : m 77 = BitVec.ofInt w (base+11*(j : ℤ))
  remaining : m 78 = BitVec.ofInt w ((j : ℤ)-total)
  jump : (m 79).toInt < 0
  unit : m 80 = 1






/-- Runtime descriptor in the packed dispatch table. The last word points
just past the independent scatter descriptor. -/
def selectorTileBatchRowWords {w : ℕ} {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    (metadata ids offsets tile scatterEnd : ℤ) : List ℤ :=
  [metadata,ids,offsets,tile,b.requests,b.results,b.count,d.divisor,d.bits,d.table,scatterEnd]

@[simp] theorem selectorTileBatchRowWords_length {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (metadata ids offsets tile scatterEnd : ℤ) :
    (selectorTileBatchRowWords b metadata ids offsets tile scatterEnd).length = 11 := rfl




def selectorBatchDispatchInitOps (baseCell countCell : ℤ) : List SelectorRegisterOp :=
  [.sub 79 79 79, .sub 78 79 countCell, .add 77 baseCell 79, .sub 79 79 80]

/-- Initialize the dispatcher from caller cells holding its descriptor base
and positive row count. The caller cells can be chosen at any fixed
addresses outside the four dispatch control words. -/
def selectorTileBatchDispatchInit (baseCell countCell : ℤ) : List Instr :=
  [.one 80] ++ (selectorBatchDispatchInitOps baseCell countCell).map SelectorRegisterOp.instr

@[simp] theorem selectorTileBatchDispatchInit_length (baseCell countCell : ℤ) :
    (selectorTileBatchDispatchInit baseCell countCell).length = 5 := rfl


end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

/-! Concrete packed selector jobs for the runtime batch dispatcher. -/

namespace APSPResearch

open EndStatement

/-- Data and placement certificate for one job. A single dispatcher accepts
jobs with different tile shapes, formulae, depths, and division tables. -/
structure SelectorTileScheduledJob (w : ℕ) where
  p : SelectorTileArena
  h : p.Fits w
  F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank
  d : SelectorTileBatchReadDivisor w
  b : SelectorTileBatch d
  inputL : ℕ → ℤ
  inputR : ℕ → ℤ
  A : Matrix (Fin p.depth → Fin p.rows) (Fin p.depth → Fin p.inner) ℤ
  B : Matrix (Fin p.depth → Fin p.inner) (Fin p.depth → Fin p.cols) ℤ
  rows : ℕ → (Fin p.depth → Fin p.rows)
  cols : ℕ → (Fin p.depth → Fin p.cols)
  ids : ℤ
  offsets : ℤ
  tile : ℤ
  request : ℕ → ℤ
  offset : ℕ → ℤ
  state : b.state = 65
  reqEnd : b.requests+b.count ≤ (p.start : ℤ)
  arenaLower : 81 ≤ p.start
  idsLower : 81 ≤ ids
  idsEnd : ids+b.count < (2 : ℤ)^(w-1)
  idsApart : ids+b.count ≤ b.requests ∨ b.requests+b.count ≤ ids
  offsetsAddr : ∀ j < b.count, 81 ≤ offsets+request j ∧ offsets+request j < (2 : ℤ)^(w-1) ∧
    (offsets+request j < b.requests ∨ b.requests+b.count ≤ offsets+request j)
  gatherSource : ∀ j < b.count, b.source j = tile+offset j
  scale : (d.divisor : ℤ) = F.scale^p.depth
  source : ∀ a : ℕ, a < b.count →
    b.source a = selectorTraceAddress (p.rows*p.cols) p.rank p.depth p.outputWork
      (finFunctionFinEquiv (fun s => finProdFinEquiv (rows a s,cols a s)))
  value : ∀ a : ℕ, a < b.count → b.value a = (A*B) (rows a) (cols a)
  packL : ∀ x : Fin p.depth → Fin p.leftWidth,
    inputL (p.leftInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inl x)
  packR : ∀ x : Fin p.depth → Fin p.rightWidth,
    inputR (p.rightInput+(finFunctionFinEquiv x).val) = selectorTraceReadMatrices A B (Sum.inr x)
  scatter : SelectorTileRuntimeScatter b p.start ids request
  scatterLower : 81 ≤ scatter.desc
  controls : ∀ z : ℤ, 77 ≤ z → z ≤ 80 → b.RuntimeCallerCell p.start z
  targetsApart : ∀ j < b.count, scatter.base+request j < 77 ∨ 80 < scatter.base+request j

namespace SelectorTileScheduledJob

variable {w : ℕ}

/-- The complete per-job descriptor in the packed outer table. -/
def rowWords (J : SelectorTileScheduledJob w) : List ℤ :=
  selectorTileBatchRowWords J.b J.p.metadata.start J.ids J.offsets J.tile (J.scatter.desc+6)

def fuel (J : SelectorTileScheduledJob w) : ℕ :=
  J.p.runtimeCoreFuel J.h J.F+(16*J.d.bits+52)*J.b.count+73


/-- Packed job inputs in memory. The low mailbox is produced by the relay,
so it need not contain this job's fields beforehand. -/
structure Prepared (J : SelectorTileScheduledJob w) (m : ℤ → BitVec w) (row : ℤ) : Prop where
  descriptor : SelectorMetadataLoaded m row J.rowWords
  metadata : SelectorMetadataLoaded m J.p.metadata.start (J.p.packedMetadata J.h)
  coefL : ∀ (i : Fin J.p.rank) (j : Fin J.p.leftWidth),
    m ((J.p.leftCoef:ℤ)+i.val*J.p.leftWidth+j.val) =
      BitVec.ofInt w (J.F.formula.leftWeight i (finProdFinEquiv.symm j))
  coefR : ∀ (i : Fin J.p.rank) (j : Fin J.p.rightWidth),
    m ((J.p.rightCoef:ℤ)+i.val*J.p.rightWidth+j.val) =
      BitVec.ofInt w (J.F.formula.rightWeight i (finProdFinEquiv.symm j))
  coefO : ∀ (i : Fin J.p.outWidth) (j : Fin J.p.rank),
    m ((J.p.outCoef:ℤ)+i.val*J.p.rank+j.val) =
      BitVec.ofInt w (J.F.formula.outputWeight (finProdFinEquiv.symm i) j)
  inputL : (J.p.leftPhase J.h).InputReady J.inputL m
  inputR : (J.p.rightPhase J.h).InputReady J.inputR m
  ids : ∀ j < J.b.count, m (J.ids+j) = BitVec.ofInt w (J.request j)
  offsets : ∀ j < J.b.count, m (J.offsets+J.request j) = BitVec.ofInt w (J.offset j)
  scatterIds : m J.scatter.desc = BitVec.ofInt w J.ids
  scatterResults : m (J.scatter.desc+1) = BitVec.ofInt w J.b.results
  scatterBase : m (J.scatter.desc+2) = BitVec.ofInt w J.scatter.base
  scatterCount : m (J.scatter.desc+3) = BitVec.ofInt w (-(J.b.count : ℤ))
  scatterJump : m (J.scatter.desc+4) = BitVec.ofInt w (-1)
  scatterUnit : m (J.scatter.desc+5) = BitVec.ofInt w 1





/-- Exact immutable addresses used to establish the next scheduled job.
The relay's mailbox and all tile scratch areas are outside this predicate. -/
inductive ReadCell (J : SelectorTileScheduledJob w) (row : ℤ) : ℤ → Prop where
  | descriptor (i : Fin J.rowWords.length) : ReadCell J row (row+i.val)
  | metadata (i : Fin (J.p.packedMetadata J.h).length) :
      ReadCell J row ((J.p.metadata.start : ℤ)+i.val)
  | coefL (i : Fin J.p.rank) (j : Fin J.p.leftWidth) :
      ReadCell J row ((J.p.leftCoef:ℤ)+i.val*J.p.leftWidth+j.val)
  | coefR (i : Fin J.p.rank) (j : Fin J.p.rightWidth) :
      ReadCell J row ((J.p.rightCoef:ℤ)+i.val*J.p.rightWidth+j.val)
  | coefO (i : Fin J.p.outWidth) (j : Fin J.p.rank) :
      ReadCell J row ((J.p.outCoef:ℤ)+i.val*J.p.rank+j.val)
  | inputL (x : ℕ) (hx : (J.p.leftPhase J.h).footprint.readable x) : ReadCell J row x
  | inputR (x : ℕ) (hx : (J.p.rightPhase J.h).footprint.readable x) : ReadCell J row x
  | ids (j : ℕ) (hj : j < J.b.count) : ReadCell J row (J.ids+j)
  | offsets (j : ℕ) (hj : j < J.b.count) : ReadCell J row (J.offsets+J.request j)
  | scatter (k : Fin 6) : ReadCell J row (J.scatter.desc+k.val)





end SelectorTileScheduledJob


/-- Placement assumptions are shared across an entire packed schedule. A
future job's immutable cells must survive each earlier nonempty tile.
Tracked caller cells receive the sum of the per-job contributions. -/
structure SelectorTileScheduledLayout {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (base : ℤ) (total : ℕ) (tracked : Set ℤ) : Prop where
  baseLower : 81 ≤ base
  tableTop : base+11*(total : ℤ) < (2 : ℤ)^(w-1)
  futureHigh : ∀ j < total, ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z → 81 ≤ z
  futureProtected : ∀ i j : ℕ, i < j → j < total → (jobs i).b.count ≠ 0 →
    ∀ z, (jobs j).ReadCell (base+11*(j : ℤ)) z →
      (jobs i).b.RuntimeCallerCell (jobs i).p.start z ∧
      ∀ k < (jobs i).b.count, z ≠ (jobs i).scatter.base+(jobs i).request k
  trackedHigh : ∀ z ∈ tracked, 81 ≤ z
  trackedProtected : ∀ j < total, (jobs j).b.count ≠ 0 →
    ∀ z ∈ tracked, (jobs j).b.RuntimeCallerCell (jobs j).p.start z



/-- Bootstrap and run the packed schedule directly from the caller's base and
row-count words. -/
def selectorTileScheduledDispatch (entry : ℕ) (baseCell countCell : ℤ) : List Instr :=
  selectorTileBatchDispatchInit baseCell countCell ++ selectorTileBatchDispatch (entry+5)

@[simp] theorem selectorTileScheduledDispatch_length (entry : ℕ) (baseCell countCell : ℤ) :
    (selectorTileScheduledDispatch entry baseCell countCell).length = 1083 := by
  simp [selectorTileScheduledDispatch]


end APSPResearch

end
end

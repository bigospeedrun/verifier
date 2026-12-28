module

public meta import Submission.M4
public import Submission.M44
public import Submission.M45
public import Submission.M46
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

open EndStatement



/-- Runtime launch from a metadata row and request mailbox. Its instruction
operands do not depend on the arena, descriptor addresses or request count. -/
def selectorTileRuntimeBatch (entry : ℕ) : List Instr :=
  [selectorTileDispatchRelay, selectorTilePrepareAndGather (entry+26),
    selectorRectangularTileBatchRead (entry+57) selectorRuntimeTileDispatch 65].flatten

theorem selectorTileRuntimeBatch_length (entry : ℕ) :
    (selectorTileRuntimeBatch entry).length = 1015 := by
  simp [selectorTileRuntimeBatch,selectorRectangularTileBatchRead]

def SelectorTileArena.runtimeCoreFuel {w : ℕ} (p : SelectorTileArena) (h : p.Fits w)
    (F : ScaledIntegerSelectorFormula p.rows p.inner p.cols p.rank) : ℕ :=
  (p.leftPhase h).fuel (fun t j => F.formula.leftWeight t (finProdFinEquiv.symm j)) +
  (p.rightPhase h).fuel (fun t j => F.formula.rightWeight t (finProdFinEquiv.symm j)) +
  (10*p.rank^p.depth+9) +
  (p.outputPhase h).fuel (fun j t => F.formula.outputWeight (finProdFinEquiv.symm j) t)




end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

/-! Execute one rectangular selector batch and accumulate its requested
matrix entries in caller result cells. -/

namespace APSPResearch

open EndStatement

/-- A caller cell untouched by the runtime setup, tile, and selected reads. -/
def SelectorTileBatch.RuntimeCallerCell {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (arenaStart : ℕ) (z : ℤ) : Prop :=
  55 ≤ z ∧ z < arenaStart ∧ d.Protected z ∧ (z < 65 ∨ 77 ≤ z) ∧
    (z < b.requests ∨ b.requests+b.count ≤ z) ∧
    (z < b.results ∨ b.results+b.count ≤ z)

/-- Geometry for accumulating a single batch outside its tile workspace and
temporary arrays. IDs are allowed to repeat. -/
structure SelectorTileRuntimeScatter {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (arenaStart : ℕ) (ids : ℤ) (request : ℕ → ℤ) where
  desc : ℤ
  base : ℤ
  mailbox : b.RuntimeCallerCell arenaStart 64
  descriptor : ∀ k : ℕ, k < 6 → b.RuntimeCallerCell arenaStart (desc+k)
  idsProtected : ∀ k : ℕ, k < b.count → b.RuntimeCallerCell arenaStart (ids+k)
  targetProtected : ∀ k : ℕ, k < b.count → b.RuntimeCallerCell arenaStart (base+request k)
  apartIds : ∀ k : ℕ, k < b.count →
    base+request k < ids ∨ ids+b.count ≤ base+request k

/-- Scatter descriptor words and mailbox pointer in caller memory. -/
structure SelectorTileRuntimeScatter.Loaded {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    {b : SelectorTileBatch d} {arenaStart : ℕ} {ids : ℤ} {request : ℕ → ℤ}
    (s : SelectorTileRuntimeScatter b arenaStart ids request) (m : ℤ → BitVec w) : Prop where
  mailbox : m 64 = BitVec.ofInt w (s.desc+6)
  ids : m s.desc = BitVec.ofInt w ids
  results : m (s.desc+1) = BitVec.ofInt w b.results
  base : m (s.desc+2) = BitVec.ofInt w s.base
  count : m (s.desc+3) = BitVec.ofInt w (-(b.count : ℤ))
  jump : m (s.desc+4) = BitVec.ofInt w (-1)
  unit : m (s.desc+5) = BitVec.ofInt w 1

/-- The fixed program initializes the tile and gather at runtime, computes
the tile once, decodes its selected entries, and scatters their contributions. -/
def selectorTileRuntimeBatchScatter (entry : ℕ) : List Instr :=
  selectorTileRuntimeBatch entry ++ selectorMailboxScatter (entry+1015)

@[simp] theorem selectorTileRuntimeBatchScatter_length (entry : ℕ) :
    (selectorTileRuntimeBatchScatter entry).length = 1048 := by
  simp [selectorTileRuntimeBatchScatter,selectorTileRuntimeBatch_length,
    selectorMailboxScatter,selectorLoadAndScatter,selectorScatterLoadDescriptor,selectorScatterLoadRegisters]



/-- When a later launch's caller cells are outside the current scatter targets,
the entire runtime batch preserves them. -/
theorem SelectorTileRuntimeScatter.frame {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    {b : SelectorTileBatch d} {arenaStart : ℕ} {ids : ℤ} {request value : ℕ → ℤ}
    (s : SelectorTileRuntimeScatter b arenaStart ids request) {m next : ℤ → BitVec w}
    (h : ∀ z : ℤ, b.RuntimeCallerCell arenaStart z →
      next z = m z + BitVec.ofInt w
        (∑ j ∈ Finset.range b.count, if z = s.base+request j then value j else 0))
    (z : ℤ) (hz : b.RuntimeCallerCell arenaStart z)
    (hNotTarget : ∀ j < b.count, z ≠ s.base+request j) : next z = m z := by
  rw [h z hz]
  have hzSum : (∑ j ∈ Finset.range b.count, if z = s.base+request j then value j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact if_neg (hNotTarget j (Finset.mem_range.mp hj))
  simp [hzSum]



end APSPResearch

end
end

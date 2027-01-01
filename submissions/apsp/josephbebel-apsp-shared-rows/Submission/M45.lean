module

public meta import Submission.M4
public import Submission.M43
public import Submission.M44
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- Fixed caller cells for a tile whose metadata row is selected at runtime. -/
def selectorRuntimeTileDispatch : SelectorTileDispatch := ⟨46,47,49,48⟩

def selectorRelayConstants : List SelectorRegisterOp :=
  [.add 2 1 1, .add 3 2 1, .add 3 3 3,
   .add 2 2 2, .add 2 2 2, .add 2 2 2, .sub 2 2 1]

def selectorRelayPointerReads : List SelectorRegisterOp :=
  [.add 20 20 2, .load 47 20, .add 20 20 2, .add 20 20 3, .load 48 20]

def selectorRelayPointers : List SelectorRegisterOp :=
  [.load 46 20] ++ selectorRelayConstants ++ selectorRelayPointerReads

def selectorRelayProducts : List ℤ := [54,53,52,51,50,49]

/-- Load all fixed dispatch cells from the runtime metadata row in register
20. The metadata row is read-only. -/
def selectorTileDispatchRelay : List EndStatement.Instr :=
  [.one 1] ++ selectorRelayPointers.map SelectorRegisterOp.instr ++ selectorStackPopWords selectorRelayProducts

@[simp] theorem selectorTileDispatchRelay_length : selectorTileDispatchRelay.length = 26 := by
  simp [selectorTileDispatchRelay,selectorRelayPointers,selectorRelayConstants,selectorRelayPointerReads,selectorRelayProducts]





/-- The target dispatch cells are exactly the three pointers and the six
pointwise words from the selected metadata row. -/
structure SelectorTileDispatchRelayed {w : ℕ} (next initial : ℤ → BitVec w) (p : ℤ) : Prop where
  left : next 46 = initial p
  right : next 47 = initial (p+15)
  output : next 48 = initial (p+36)
  products : ∀ i : Fin 6, next (49+i.val) = initial (p+30+i.val)





end APSPResearch

end
end

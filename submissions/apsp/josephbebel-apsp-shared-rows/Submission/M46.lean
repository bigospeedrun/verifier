module

public import Submission.M25
public import Submission.M35
public meta import Submission.M4
public import Submission.M44
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch





/-- Gather one pointer using the request cursor, offset table base, tile
base, and destination cursor in registers 10 through 13. -/
def selectorGatherReadWord : List EndStatement.Instr :=
  [.load 18 10, .add 18 11 18, .load 18 18, .add 18 12 18, .store 13 18]


/-- Registers 14, 15, and 19 hold the negative remaining count, a
negative jump flag, and one. Advance both cursors after each gathered word. -/
def selectorGatherReadLoop (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 14 (entry+2), .bltz 15 (entry+11)] ++ selectorGatherReadWord ++
    [.add 10 10 19, .add 13 13 19, .add 14 14 19, .bltz 15 entry]

@[simp] theorem selectorGatherReadLoop_length (entry : ℕ) :
    (selectorGatherReadLoop entry).length = 11 := rfl











/-- Add one decoded contribution to its original request accumulator.
Registers 10, 11, and 12 hold the sorted ID cursor, value cursor, and
accumulator base. -/
def selectorScatterAddWord : List EndStatement.Instr :=
  [.load 18 10, .add 18 12 18, .load 16 18, .load 17 11, .add 16 16 17, .store 18 16]


/-- Walk the sorted ID and decoded value lists in lockstep, adding each
contribution to the current accumulator. -/
def selectorScatterAddLoop (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 14 (entry+2), .bltz 15 (entry+12)] ++ selectorScatterAddWord ++
    [.add 10 10 19, .add 11 11 19, .add 14 14 19, .bltz 15 entry]

@[simp] theorem selectorScatterAddLoop_length (entry : ℕ) :
    (selectorScatterAddLoop entry).length = 12 := rfl






def selectorLoadAndScatter (entry : ℕ) : List EndStatement.Instr :=
  selectorScatterLoadDescriptor ++ selectorScatterAddLoop (entry+12)


/-- The scatter mailbox at address 64 holds the past-the-end descriptor
pointer. Reload it after the tile reuses the machine's stack cursor. -/
def selectorScatterMailbox : List EndStatement.Instr :=
  [.one 20] ++ List.replicate 6 (.add 20 20 20) ++ [.load 20 20, .one 1]

@[simp] theorem selectorScatterMailbox_length : selectorScatterMailbox.length = 9 := rfl


def selectorMailboxScatter (entry : ℕ) : List EndStatement.Instr :=
  selectorScatterMailbox ++ selectorLoadAndScatter (entry+9)







end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

/-! Materialize the fixed reader and gather state from a compact caller mailbox. -/

namespace APSPResearch

open EndStatement

/-- Runtime inputs in caller cells 55 through 63. Cell 64 remains the
independent scatter descriptor pointer. -/
structure SelectorTileBatchMailbox {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (ids offsets tile : ℤ) (m : ℤ → BitVec w) : Prop where
  ids : m 55 = BitVec.ofInt w ids
  offsets : m 56 = BitVec.ofInt w offsets
  tile : m 57 = BitVec.ofInt w tile
  requests : m 58 = BitVec.ofInt w b.requests
  results : m 59 = BitVec.ofInt w b.results
  count : m 60 = BitVec.ofInt w b.count
  divisor : m 61 = BitVec.ofInt w d.divisor
  bits : m 62 = BitVec.ofInt w d.bits
  table : m 63 = BitVec.ofInt w d.table

/-- Initialized reader header and reusable division descriptor, before its
request pointers have been gathered. -/
structure SelectorTileBatchHeader {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (m : ℤ → BitVec w) : Prop where
  reqPtr : m b.state = BitVec.ofInt w b.requests
  outPtr : m (b.state+1) = BitVec.ofInt w b.results
  counter : m (b.state+2) = BitVec.ofInt w (-(b.count : ℤ))
  unit : m (b.state+3) = 1
  jump : (m (b.state+4)).toInt < 0
  division : d.Ready b.state m


def selectorTileBatchSetupOps : List SelectorRegisterOp :=
  [.sub 70 70 70, .sub 69 70 68,
   .add 65 58 70, .add 66 59 70, .sub 67 70 60, .add 71 70 70,
   .add 72 61 70, .sub 73 70 62, .add 74 68 70,
   .add 75 63 62, .sub 75 75 68, .add 76 69 70]

/-- Initialize batch state 65–76, including the division table's last address,
from the actual runtime count, divisor, bit count, and table base. -/
def selectorTileBatchSetup : List Instr :=
  [.one 68] ++ selectorTileBatchSetupOps.map SelectorRegisterOp.instr

@[simp] theorem selectorTileBatchSetup_length : selectorTileBatchSetup.length = 13 := rfl


def selectorTileGatherSetupOps : List SelectorRegisterOp :=
  [.add 10 55 70, .add 11 56 70, .add 12 57 70, .add 13 65 70,
   .add 14 67 70, .add 15 69 70, .add 19 68 70]

/-- Load the gather's loop registers from the mailbox and initialized reader. -/
def selectorTileGatherSetup : List Instr :=
  selectorTileGatherSetupOps.map SelectorRegisterOp.instr

@[simp] theorem selectorTileGatherSetup_length : selectorTileGatherSetup.length = 7 := rfl


/-- Values in the fixed gather registers at loop entry. -/
structure SelectorTileGatherHeader {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) (ids offsets tile : ℤ) (m : ℤ → BitVec w) : Prop where
  ids : m 10 = BitVec.ofInt w ids
  offsets : m 11 = BitVec.ofInt w offsets
  tile : m 12 = BitVec.ofInt w tile
  requests : m 13 = BitVec.ofInt w b.requests
  count : m 14 = BitVec.ofInt w (-(b.count : ℤ))
  jump : (m 15).toInt < 0
  unit : m 19 = BitVec.ofInt w 1




/-- The compact setup consumes the mailbox and initializes both caller and gather
registers. Inputs and the independent scatter mailbox are preserved. -/
def selectorTilePrepareBatch : List Instr := selectorTileBatchSetup ++ selectorTileGatherSetup

@[simp] theorem selectorTilePrepareBatch_length : selectorTilePrepareBatch.length = 20 := rfl


/-- Initialize the batch and gather all source addresses into its request array. -/
def selectorTilePrepareAndGather (entry : ℕ) : List Instr :=
  selectorTilePrepareBatch ++ selectorGatherReadLoop (entry+20)

@[simp] theorem selectorTilePrepareAndGather_length (entry : ℕ) :
    (selectorTilePrepareAndGather entry).length = 31 := rfl


end APSPResearch

end
end

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Fintype.Option
public import Submission.M19
public import Submission.M20
public import Submission.M25
public import Submission.M60
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/Diagonal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/TensorGrouping.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/ConcreteSpectrum.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SubsetPriceOrdinary.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/RawPriceTransport.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/TriangleAPFormat.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/TriangleAPDiagonal.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/TensorGroupCompose.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/EndpointPrices.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/FiniteBound.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/FinitePlacementDiameter.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SpectralNormalization.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SubsetNormalizedPoint.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/FinitePlacementNormalization.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/PriceMetricQuotient.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/FinitePriceSpace.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/Nodes.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/GeodesicExtensionTower.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/ContractionPrice.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/ExtensionStar.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/ExtensionGenerator.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/ExtensionPower.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/ComparisonStates.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/ComparisonBound.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/GroundFieldComparison.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SpectralExtension.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteTensor/IntervalGenerators.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/ContractNonzero.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/ContractSum.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/DiagonalContraction.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

/-!
# The code of a whole program

`compileProgram P p0 dec` is the program of the word RAM that runs procedure p0 of the light
program P.  With dec = false it accepts at the end of the run; with dec = true it accepts if the
result of the procedure is positive and rejects if not.  It has five parts:

| position | part |
|---|---|
| 0 | `headCode`: the numbers 1, 0, -1, and a jump to the start-up code |
| `mainPos` | `mainCode`: the outermost statement `mainStmt p0`, then the verdict (`tailCode`) |
| `firstBody` | `bodiesCode`: the bodies of the procedures, each with its return sequence |
| `dispPos` | the dispatcher for the positions below `dispPos` |
| `3 * dispPos` | `startCode`: the pool, the outermost frame, and a jump back to `mainPos` |

The start-up code comes last so that no position in the rest of the code depends on its length.

The number `frameSize` of local variables of every frame is read off the text of P: it is the width
of the text.  The pool holds the numbers up to `dispPos`: every position to return to, and with them
the smaller numbers that the code needs (`two_mul_frameSize_add_le_dispPos`).

The facts proved here are about positions only: each part is where the table says
(`codeAt_headCode`, …, `codeAt_startCode`), and every body is at its entry (`codeAt_bodies`).
-/

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

open EndStatement (Instr)

/-! ## The number read off the text -/

/-- The number of local variables of every frame: the width of the text, and at least 3 for the
outermost frame. -/
def frameSize (P : Program) : ℕ := max 3 (maxOf Stmt.width P)

/-- The outermost frame has room for the result and the two arguments. -/
theorem three_le_frameSize (P : Program) : 3 ≤ frameSize P := le_max_left _ _

/-- Every body fits into a frame. -/
theorem width_le_frameSize {P : Program} {b : Stmt} (hb : b ∈ P) : b.width ≤ frameSize P :=
  (maxOf_le_iff.1 le_rfl b hb).trans (le_max_right _ _)

/-! ## The parts of the code -/

/-- The outermost statement: procedure p0 is called on the local variables 1 and 2 of the outermost
frame, and its result goes to local variable 0. -/
def _root_.Light.mainStmt (p0 : ℕ) : Stmt := .call p0 [.var 1, .var 2] 0

/-- What follows the outermost statement, from position pos on: the result, which is local
variable 0 of the outermost frame, goes to the cell `cRESULT`; then the machine accepts, or, if dec
is set, it accepts if the result is positive and rejects if not. -/
def tailCode (dec : Bool) (pos : ℕ) : List Instr :=
  .add cRESULT (cStack mainFrame) cZERO ::
    (if dec then [.sub cD cZERO (cStack mainFrame), .bltz cD (pos + 4), .reject, .accept]
      else [.accept])

/-- The position of the outermost statement: after the four instructions of `headCode`. -/
def mainPos : ℕ := 4

/-- The position of the code that follows the outermost statement. -/
def tailPos (F : ℕ) : ℕ := mainPos + (mainStmt 0).size F

/-- The position of the first body: after the outermost statement and what follows it. -/
def firstBody (F : ℕ) (dec : Bool) : ℕ := tailPos F + (tailCode dec 0).length

/-- The positions of the bodies, the first of them at pos.  A body is followed by the return
sequence. -/
def entries (F : ℕ) : List Stmt → ℕ → List ℕ
  | [], _ => []
  | b :: bs, pos => pos :: entries F bs (pos + b.size F + epilogueSize)

/-- The position after the bodies, the first of them at pos. -/
def endPos (F : ℕ) : List Stmt → ℕ → ℕ
  | [], pos => pos
  | b :: bs, pos => endPos F bs (pos + b.size F + epilogueSize)

/-- The position after the last body, which is the position of the dispatcher.  It is also the
largest number in the pool. -/
def dispPos (P : Program) (dec : Bool) : ℕ := endPos (frameSize P) P (firstBody (frameSize P) dec)

/-- What the code of the statements of P needs to know about the whole code. -/
def codeLayout (P : Program) (dec : Bool) : CodeLayout :=
  ⟨frameSize P, entries (frameSize P) P (firstBody (frameSize P) dec), dispPos P dec⟩

/-- The bodies with their return sequences, the first of them at pos. -/
def bodiesCode (G : CodeLayout) : List Stmt → ℕ → List Instr
  | [], _ => []
  | b :: bs, pos =>
    (compileStmt G b pos ++ epilogue G) ++ bodiesCode G bs (pos + b.size G.F + epilogueSize)

/-- The first three instructions: the numbers 1, 0, -1. -/
def headStraight : List Instr := [.one cONE, .sub cZERO cONE cONE, .sub cNEG cZERO cONE]

/-- The code that fills the pool with the numbers 0, …, N. -/
def poolCode (N : ℕ) : List Instr :=
  .sub (cPool 0) cONE cONE :: (List.range N).map fun n => .add (cPool (n + 1)) (cPool n) cONE

/-- The code that puts zeros into the local variables of the outermost frame. -/
def zeroCode (F : ℕ) : List Instr :=
  (List.range F).map fun x => .sub (cStack (mainFrame + x)) cONE cONE

/-- The code that sets up the outermost frame: FP, zeros in its local variables, and then the two
arguments in its local variables 1 and 2. -/
def frameCode (F : ℕ) : List Instr :=
  .sub cFP cZERO (cPool (2 * mainFrame)) ::
    (zeroCode F ++
      [.add (cStack (mainFrame + 1)) cARG1 cZERO, .add (cStack (mainFrame + 2)) cARG2 cZERO])

/-- The start-up code without its last jump. -/
def startStraight (F N : ℕ) : List Instr := poolCode N ++ frameCode F

/-- The first part: the numbers 1, 0, -1, and the jump to the start-up code. -/
def headCode (P : Program) (dec : Bool) : List Instr :=
  headStraight ++ [.bltz cNEG (3 * dispPos P dec)]

/-- The second part: the outermost statement and the verdict. -/
def mainCode (P : Program) (p0 : ℕ) (dec : Bool) : List Instr :=
  compileStmt (codeLayout P dec) (mainStmt p0) mainPos ++ tailCode dec (tailPos (frameSize P))

/-- The last part: the start-up code and the jump back to the outermost statement. -/
def startCode (P : Program) (dec : Bool) : List Instr :=
  startStraight (frameSize P) (dispPos P dec) ++ [.bltz cNEG mainPos]

/-- **The code of a program.**  With dec = false the machine accepts at the end of the run; with
dec = true it accepts if the result of procedure p0 is positive and rejects if not. -/
def _root_.Light.compileProgram (P : Program) (p0 : ℕ) (dec : Bool) : List Instr :=
  headCode P dec ++ mainCode P p0 dec ++ bodiesCode (codeLayout P dec) P
      (firstBody (frameSize P) dec) ++
    dispatcher (dispPos P dec) ++ startCode P dec

/-! ## Lengths and positions -/

private theorem le_endPos (F : ℕ) : ∀ (bs : List Stmt) (pos : ℕ), pos ≤ endPos F bs pos
  | [], _ => le_rfl
  | b :: bs, pos => le_trans (by omega) (le_endPos F bs (pos + b.size F + epilogueSize))

/-- The length of the outermost statement. -/
theorem size_mainStmt (p0 F : ℕ) : (mainStmt p0).size F = 2 * F + 11 := by
  simp +arith [mainStmt, Stmt.size, callSize, argsSize, Expr.size]

/-- The outermost statement uses the local variables 0, 1, 2. -/
theorem width_mainStmt (p0 : ℕ) : (mainStmt p0).width = 3 := rfl

private theorem length_tailCode (dec : Bool) (pos : ℕ) :
    (tailCode dec pos).length = if dec then 5 else 2 := by
  cases dec <;> rfl

/-- The dispatcher comes after four instructions, the 2 F + 11 instructions of the outermost
statement and at least two for the verdict.  So the pool also holds the distance 2 (F + 1) between
two frames and the number 2 · `mainFrame` from which the start-up code forms the first frame
pointer, and it reaches further down than the 2 F + 1 temporaries. -/
theorem two_mul_frameSize_add_le_dispPos (P : Program) (dec : Bool) :
    2 * frameSize P + 17 ≤ dispPos P dec := by
  have : firstBody (frameSize P) dec ≤ dispPos P dec := le_endPos _ _ _
  have htail : 2 ≤ if dec then 5 else 2 := by split_ifs <;> omega
  simp only [firstBody, tailPos, mainPos, size_mainStmt, length_tailCode] at this
  omega

private theorem length_bodiesCode (G : CodeLayout) :
    ∀ (bs : List Stmt) (pos : ℕ), pos + (bodiesCode G bs pos).length = endPos G.F bs pos
  | [], _ => rfl
  | b :: bs, pos => by
    have ih := length_bodiesCode G bs (pos + b.size G.F + epilogueSize)
    simp only [bodiesCode, endPos, List.length_append, length_compileStmt, length_epilogue]
    omega

section parts

variable (P : Program) (p0 : ℕ) (dec : Bool)

private theorem length_through_mainCode :
    (headCode P dec ++ mainCode P p0 dec).length = firstBody (frameSize P) dec := by
  simp only [headCode, headStraight, mainCode, List.length_append, length_compileStmt,
    size_mainStmt, length_tailCode, firstBody, tailPos, mainPos, codeLayout, List.length_cons,
    List.length_nil]
  omega

private theorem length_through_bodiesCode :
    (headCode P dec ++ mainCode P p0 dec ++
      bodiesCode (codeLayout P dec) P (firstBody (frameSize P) dec)).length = dispPos P dec := by
  rw [List.length_append, length_through_mainCode]
  exact length_bodiesCode (codeLayout P dec) P _

private theorem length_through_dispatcher :
    (headCode P dec ++ mainCode P p0 dec ++
      bodiesCode (codeLayout P dec) P (firstBody (frameSize P) dec) ++
      dispatcher (dispPos P dec)).length = 3 * dispPos P dec := by
  rw [List.length_append, length_through_bodiesCode, length_dispatcher]
  omega

/-- The first part is at position 0. -/
theorem codeAt_headCode : CodeAt (compileProgram P p0 dec) 0 (headCode P dec) :=
  (codeAt_self _).left.left.left.left

private theorem codeAt_mainCode : CodeAt (compileProgram P p0 dec) mainPos (mainCode P p0 dec) :=
  (codeAt_self _).left.left.left.right

/-- The outermost statement is at `mainPos`. -/
theorem codeAt_mainStmt :
    CodeAt (compileProgram P p0 dec) mainPos
      (compileStmt (codeLayout P dec) (mainStmt p0) mainPos) :=
  (codeAt_mainCode P p0 dec).left

/-- The code for the verdict follows the outermost statement. -/
theorem codeAt_tailCode :
    CodeAt (compileProgram P p0 dec) (tailPos (frameSize P))
      (tailCode dec (tailPos (frameSize P))) :=
  (codeAt_mainCode P p0 dec).right.cast_pos (by
    simp only [length_compileStmt, size_mainStmt, tailPos, codeLayout])

/-- The bodies begin at `firstBody`. -/
theorem codeAt_bodiesCode :
    CodeAt (compileProgram P p0 dec) (firstBody (frameSize P) dec)
      (bodiesCode (codeLayout P dec) P (firstBody (frameSize P) dec)) :=
  (codeAt_self _).left.left.right.cast_pos (by rw [length_through_mainCode, Nat.zero_add])

/-- The dispatcher is at `dispPos`. -/
theorem codeAt_dispatcher_dispPos :
    CodeAt (compileProgram P p0 dec) (dispPos P dec) (dispatcher (dispPos P dec)) :=
  (codeAt_self _).left.right.cast_pos (by rw [length_through_bodiesCode, Nat.zero_add])

/-- The start-up code follows the dispatcher. -/
theorem codeAt_startCode :
    CodeAt (compileProgram P p0 dec) (3 * dispPos P dec) (startCode P dec) :=
  (codeAt_self _).right.cast_pos (by rw [length_through_dispatcher, Nat.zero_add])

end parts

/-- Every body is at its entry, followed by the return sequence, and ends at or before the position
after the bodies. -/
theorem codeAt_bodies {code : List Instr} (G : CodeLayout) :
    ∀ (bs : List Stmt) (pos : ℕ), CodeAt code pos (bodiesCode G bs pos) →
      ∀ (p : ℕ) (b : Stmt), bs[p]? = some b → ∃ e, (entries G.F bs pos)[p]? = some e ∧
        CodeAt code e (compileStmt G b e ++ epilogue G) ∧
        e + b.size G.F + epilogueSize ≤ endPos G.F bs pos
  | [], _, _, p, b, h => by simp at h
  | b₀ :: bs, pos, hc, 0, b, h => by
    obtain rfl : b₀ = b := by simpa using h
    exact ⟨pos, rfl, hc.left, le_endPos _ _ _⟩
  | b₀ :: bs, pos, hc, p + 1, b, h =>
    codeAt_bodies G bs _
      (hc.right.cast_pos (by
        rw [List.length_append, length_compileStmt, length_epilogue, Nat.add_assoc])) p b
      (by simpa using h)

end Light.Compiler

end
end

section

/-!
# The start-up code

A compiled program may start on any memory: nothing is assumed about the cells below -2.  Its first
three instructions and its start-up code write everything that the compiled statements rely on.
`startMem F N m` is the memory in which the outermost statement starts, if the run starts in m.

* `rel_startMem`: it represents the state in which the local variables 1 and 2 hold the two
  arguments (the contents of the cells -1 and -2) and all other local variables hold 0.
* `agreeOutside_startMem`: it differs from m only in the registers for 1, 0, -1, in the pool, in FP
  and in the outermost frame.
* `steps_start`: the machine gets from position 0 to the outermost statement in N + F + 9 steps.

The code has three pieces: the numbers 1, 0, -1 (`headStraight`), the pool (`poolCode`), the
outermost frame (`frameCode`).  There is no store among them, so the cells that a piece may change
are read off its text (`agreeOutside_effects`).  What a piece writes is found by running it: the two
loops unrolled in the code are inductions (`effects_poolCode`, `effects_zeroCode`).
-/

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

variable {W : ℕ} {F N : ℕ} {m : ℤ → BitVec W}

/-! ## The numbers 1, 0, -1 -/

private theorem effects_headStraight (m : ℤ → BitVec W) :
    effects headStraight m =
      Function.update (Function.update (Function.update m cONE (wd W 1)) cZERO (wd W 0)) cNEG
        (wd W (-1)) := by
  simp only [headStraight, effects_cons, effects_nil]
  rw [effect_one, effect_sub cZERO (by cell_read) (by cell_read),
    effect_sub cNEG (by cell_read) (by cell_read)]
  rfl

/-- The three registers after the first three instructions. -/
private theorem effects_headStraight_consts (m : ℤ → BitVec W) :
    effects headStraight m cONE = wd W 1 ∧ effects headStraight m cZERO = wd W 0 ∧
      effects headStraight m cNEG = wd W (-1) := by
  rw [effects_headStraight]
  refine ⟨?_, ?_, ?_⟩ <;> cell_read

/-! ## The pool -/

private theorem poolCode_succ (N : ℕ) :
    poolCode (N + 1) = poolCode N ++ [.add (cPool (N + 1)) (cPool N) cONE] := by
  simp [poolCode, List.range_succ]

private theorem agreeOutside_poolCode (N : ℕ) (m : ℤ → BitVec W) :
    AgreeOutside (Pool N) m (effects (poolCode N) m) := by
  refine agreeOutside_effects (l := poolCode N)
    (List.forall_mem_cons.2 ⟨?_, List.forall_mem_map.2 fun n hn => ?_⟩) m
  · show cPool 0 ∈ Pool N
    cells
  · have := List.mem_range.1 hn
    show cPool (n + 1) ∈ Pool N
    cells

/-- After `poolCode N` the pool holds the numbers 0, …, N. -/
private theorem effects_poolCode (hone : m cONE = wd W 1) (N : ℕ) :
    ∀ n ≤ N, effects (poolCode N) m (cPool n) = wd W n := by
  induction N with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    simp only [poolCode, List.range_zero, List.map_nil, effects_cons, effects_nil]
    rw [effect_sub _ hone hone, Function.update_self]
    rfl
  | succ N ih =>
    intro n hn
    rw [poolCode_succ, effects_append, effects_cons, effects_nil,
      effect_add _ (ih N le_rfl) ((agreeOutside_poolCode N m).read (by cells) hone)]
    obtain rfl | hlt := hn.eq_or_lt
    · rw [Function.update_self]
      push_cast
      rfl
    · rw [Function.update_of_ne (by cells), ih n (by omega)]

/-- The memory after the first three instructions and the code for the pool. -/
private def poolMem (N : ℕ) (m : ℤ → BitVec W) : ℤ → BitVec W :=
  effects (poolCode N) (effects headStraight m)

private theorem agreeOutside_poolMem (N : ℕ) (m : ℤ → BitVec W) :
    AgreeOutside (Constants N) m (poolMem N m) := by
  refine AgreeOutside.trans_union ?_ (agreeOutside_poolCode N _)
  rw [effects_headStraight]
  exact (((AgreeOutside.refl _ m).update (by simp) _).update (by simp) _).update (by simp) _

/-- The code for the pool leaves the numbers 1, 0, -1 in their registers. -/
private theorem poolMem_consts (N : ℕ) (m : ℤ → BitVec W) :
    poolMem N m cONE = wd W 1 ∧ poolMem N m cZERO = wd W 0 ∧ poolMem N m cNEG = wd W (-1) := by
  obtain ⟨one, zero, neg⟩ := effects_headStraight_consts m
  have keep := agreeOutside_poolCode N (effects headStraight m)
  exact ⟨keep.read (by cells) one, keep.read (by cells) zero, keep.read (by cells) neg⟩

private theorem poolMem_pool (m : ℤ → BitVec W) {n : ℕ} (hn : n ≤ N) :
    poolMem N m (cPool n) = wd W n :=
  effects_poolCode (effects_headStraight_consts m).1 N n hn

/-! ## The outermost frame -/

private theorem zeroCode_succ (F : ℕ) :
    zeroCode (F + 1) = zeroCode F ++ [.sub (cStack (mainFrame + F)) cONE cONE] := by
  simp [zeroCode, List.range_succ]

/-- The instructions of `zeroCode` write into the outermost frame. -/
private theorem writesIn_zeroCode (F : ℕ) : ∀ i ∈ zeroCode F, WritesIn (MainFrame F) i :=
  List.forall_mem_map.2 fun x hx => by
    have := List.mem_range.1 hx
    show cStack (mainFrame + x) ∈ MainFrame F
    cells

/-- The local variables of the outermost frame hold zeros. -/
private theorem effects_zeroCode (hone : m cONE = wd W 1) (F : ℕ) :
    ∀ x < F, effects (zeroCode F) m (cStack (mainFrame + x)) = wd W 0 := by
  induction F with
  | zero => exact fun x hx => absurd hx x.not_lt_zero
  | succ F ih =>
    intro x hx
    have hone' := (agreeOutside_effects (writesIn_zeroCode F) m).read (by cells) hone
    rw [zeroCode_succ, effects_append, effects_cons, effects_nil, effect_sub _ hone' hone']
    obtain rfl | hlt := (Nat.lt_succ_iff.1 hx).eq_or_lt
    · rw [Function.update_self]
      rfl
    · rw [Function.update_of_ne (by cells), ih x hlt]

private theorem agreeOutside_frameCode (h3 : 3 ≤ F) (m : ℤ → BitVec W) :
    AgreeOutside ({cFP} ∪ MainFrame F) m (effects (frameCode F) m) := by
  refine agreeOutside_effects (l := frameCode F) (List.forall_mem_cons.2 ⟨?_,
    List.forall_mem_append.2 ⟨fun i hi => ?_, List.forall_mem_cons.2 ⟨?_,
      List.forall_mem_singleton.2 ?_⟩⟩⟩) m
  · -- FP := 0 - 2 mainFrame
    exact Or.inl rfl
  · -- the zeros
    exact (writesIn_zeroCode F i hi).mono Set.subset_union_right
  · -- local variable 1 := the first argument
    show cStack (mainFrame + 1) ∈ _
    cells
  · -- local variable 2 := the second argument
    show cStack (mainFrame + 2) ∈ _
    cells

/-- The code for the outermost frame: FP, then zeros, then the two arguments. -/
private theorem effects_frameCode {i j : ℤ} (hzero : m cZERO = wd W 0)
    (hpool : m (cPool (2 * mainFrame)) = wd W (2 * mainFrame : ℕ)) (hi : m cARG1 = wd W i)
    (hj : m cARG2 = wd W j) (F : ℕ) :
    effects (frameCode F) m =
      Function.update (Function.update
        (effects (zeroCode F) (Function.update m cFP (wd W (cStack mainFrame))))
        (cStack (mainFrame + 1)) (wd W i)) (cStack (mainFrame + 2)) (wd W j) := by
  -- what the last two instructions read has not been written since the beginning
  have read (a : ℤ) (ha : a ∉ MainFrame F) (hfp : a ≠ cFP) :
      effects (zeroCode F) (Function.update m cFP (wd W (cStack mainFrame))) a = m a :=
    ((agreeOutside_effects (writesIn_zeroCode F) _).cell ha).trans (Function.update_of_ne hfp _ _)
  have zero := (read cZERO (by cells) (by cells)).trans hzero
  have arg1 := (read cARG1 (by cells) (by cells)).trans hi
  have arg2 := (read cARG2 (by cells) (by cells)).trans hj
  simp only [frameCode, effects_cons, effects_append, effects_nil]
  -- FP := 0 - 2 mainFrame
  rw [effect_sub cFP hzero hpool, show (0 : ℤ) - (2 * mainFrame : ℕ) = cStack mainFrame from rfl]
  -- after the zeros: local variable 1 := the first argument + 0
  rw [effect_add _ arg1 zero, add_zero]
  -- local variable 2 := the second argument + 0
  rw [effect_add _ (by cell_read using arg2) (by cell_read using zero), add_zero]

/-! ## The memory in which the outermost statement starts -/

/-- The memory after the first three instructions and the start-up code. -/
def startMem (F N : ℕ) (m : ℤ → BitVec W) : ℤ → BitVec W :=
  effects (startStraight F N) (effects headStraight m)

private theorem startMem_eq (F N : ℕ) (m : ℤ → BitVec W) :
    startMem F N m = effects (frameCode F) (poolMem N m) := effects_append _ _ _

/-- The start-up code changes only the registers for 1, 0, -1, the pool, FP and the outermost
frame. -/
theorem agreeOutside_startMem (h3 : 3 ≤ F) (N : ℕ) (m : ℤ → BitVec W) :
    AgreeOutside (Constants N ∪ ({cFP} ∪ MainFrame F)) m (startMem F N m) :=
  startMem_eq F N m ▸ (agreeOutside_poolMem N m).trans_union (agreeOutside_frameCode h3 _)

/-- After the start-up code the memory represents the state in which the outermost statement
starts: the local variables 1 and 2 hold the two arguments, all others 0.  Nothing is assumed about
the cells below -2 of the initial memory. -/
theorem rel_startMem (Z : Sizes W) (h3 : 3 ≤ Z.F) (hpool : 2 * mainFrame ≤ Z.disp) {μ : ℕ → ℤ}
    {i j : ℤ} (hm : ∀ a < Z.lim.space, m (a : ℤ) = wd W (μ a)) (hi : m cARG1 = wd W i)
    (hj : m cARG2 = wd W j) :
    Rel Z ⟨frame [0, i, j], μ⟩ mainFrame (startMem Z.F Z.disp m) := by
  obtain ⟨one, zero, neg⟩ := poolMem_consts Z.disp m
  have keep₁ := agreeOutside_poolMem Z.disp m
  have keep₂ := agreeOutside_frameCode h3 (poolMem Z.disp m)
  have written := effects_frameCode zero (poolMem_pool m hpool) (keep₁.read (by cells) hi)
    (keep₁.read (by cells) hj) Z.F
  have zeros (x : ℕ) (hx : x < Z.F) (h1 : x ≠ 1) (h2 : x ≠ 2) :
      effects (frameCode Z.F) (poolMem Z.disp m) (cStack (mainFrame + x)) = wd W 0 := by
    rw [written, Function.update_of_ne (by cells), Function.update_of_ne (by cells)]
    exact effects_zeroCode (by cell_read using one) Z.F x hx
  rw [startMem_eq]
  exact {
    one := keep₂.read (by cells) one
    zero := keep₂.read (by cells) zero
    neg := keep₂.read (by cells) neg
    pool := fun n hn => keep₂.read (by cells) (poolMem_pool m hn)
    fp := by
      rw [written, Function.update_of_ne (by cells), Function.update_of_ne (by cells),
        (agreeOutside_effects (writesIn_zeroCode Z.F) _).cell (by cells), Function.update_self]
    loc := fun x hx => match x with
      | 0 => zeros 0 hx (by omega) (by omega)
      | 1 => by rw [written, Function.update_of_ne (by cells)]; exact Function.update_self ..
      | 2 => by rw [written]; exact Function.update_self ..
      | x + 3 => zeros (x + 3) hx (by omega) (by omega)
    mem := fun a ha => keep₂.read (by cells) (keep₁.read (by cells) (hm a ha)) }

/-! ## The run from the first instruction to the outermost statement -/

private theorem straight_headStraight : ∀ i ∈ headStraight, Straight i := by
  simp [headStraight, Straight]

private theorem straight_startStraight (F N : ℕ) : ∀ i ∈ startStraight F N, Straight i := by
  simp [startStraight, poolCode, frameCode, zeroCode, Straight, or_imp, forall_and]

private theorem length_startStraight (F N : ℕ) : (startStraight F N).length = N + F + 4 := by
  simp +arith [startStraight, poolCode, frameCode, zeroCode]

/-- From the first instruction to the outermost statement. -/
theorem steps_start (P : Program) (p0 : ℕ) (dec : Bool) (hneg : InRange W (-1))
    (m : ℤ → BitVec W) :
    Steps (compileProgram P p0 dec) (dispPos P dec + frameSize P + 9) ⟨0, m⟩
      ⟨mainPos, startMem (frameSize P) (dispPos P dec) m⟩ := by
  have head := codeAt_headCode P p0 dec
  have start := codeAt_startCode P p0 dec
  obtain ⟨-, -, neg₀⟩ := effects_headStraight_consts m
  obtain ⟨-, -, neg⟩ := poolMem_consts (dispPos P dec) m
  have neg₁ : startMem (frameSize P) (dispPos P dec) m cNEG = wd W (-1) := by
    rw [startMem_eq, (agreeOutside_frameCode (three_le_frameSize P) _).cell (by cells), neg]
  -- 1, 0, -1; jump to the start-up code; the start-up code; jump back
  refine ((((steps_straight _ 0 m head.left straight_headStraight).trans
    (steps_jump head.right neg₀ hneg)).trans
    (steps_straight _ _ _ start.left (straight_startStraight _ _))).trans
    (steps_jump start.right neg₁ hneg)).cast_count ?_
  rw [length_startStraight, show headStraight.length = 3 from rfl]
  omega

end Light.Compiler

end
end

section

/-!
# The compiler is correct on whole programs

`compileProgram_correct`: if the call of procedure p0 of the light program P ends after c
steps, the compiled program gives its verdict within `ramSteps P dec c` = c₀ + K c steps, where c₀
and K depend on the text of P (and on dec) only.  If the memory of the machine held the memory of
the light program and the two arguments before (`Input`), it holds the final memory afterwards, with
the result in the cell -3 (`Outcome`).

The run of the machine has three parts.

1. The start-up code (`steps_start`) leads to a memory that represents the first state
   (`rel_startMem`).
2. The outermost statement is the call of p0.  The compiled program satisfies what the simulation
   theorem assumes (`setting`, `start_mainStmt`), so `sim` gives a run of at most K c steps to a
   memory that represents the last state.
3. The code that follows copies the result to the cell -3 and gives the verdict (`steps_tail`).

Each part comes with the set of cells that it may change.  The cells below `-lowCell` and the cells
from `lim.space` on are in none of the three sets (`not_mem_of_far`), and neither are the cells -1
and -2.

The notions of the compiler and of its proof are in the namespace `Light.Compiler`.  The statements
about programs name four of them, which are in `Light`: `compileProgram`, `mainStmt`, `verdictOf`,
`ramSteps`.  The passage to the notions of the word RAM also uses `compileProgram_correct` with
`Fits`, `Holds`, `Input` and `Outcome`, the cells `cARG1`, `cARG2`, `cRESULT`, and the numbers
`startCost`, `stepsPerStep`, `dispPos`, `frameSize`, `stackCells`, `lowCell`.
-/

@[expose] public section

open ThreeSumApsp.WordRam

namespace Light.Compiler

open EndStatement (Instr exec)

variable {W : ℕ}

/-! ## The verdict -/

/-- The verdict: accept, or, if dec is set, accept exactly if the result is positive. -/
def _root_.Light.verdictOf (dec : Bool) (r : ℤ) : Bool := !dec || decide (0 < r)

/-- What the code that follows the outermost statement leaves, if it starts in the memory m and the
result is r: the machine is about to give the verdict, the cell `cRESULT` holds the result, and only
that cell and the register D have changed. -/
private structure Verdict (code : List Instr) (dec : Bool) (r : ℤ) (m : ℤ → BitVec W)
    (cfg : Cfg W) : Prop where
  verdict : step code cfg = .inr (verdictOf dec r)
  result : cfg.mem cRESULT = wd W r
  agree : AgreeOutside {cRESULT, cD} m cfg.mem

/-- The code that follows the outermost statement gets there in at most three steps. -/
private theorem steps_tail {code : List Instr} {pos : ℕ} {dec : Bool}
    (hcode : CodeAt code pos (tailCode dec pos)) {m : ℤ → BitVec W} {r : ℤ}
    (hres : m (cStack mainFrame) = wd W r) (hzero : m cZERO = wd W 0) (hr : InRange W (-r)) :
    ∃ (n : ℕ) (cfg : Cfg W), n ≤ 3 ∧ Steps code n ⟨pos, m⟩ cfg ∧ Verdict code dec r m cfg := by
  -- the cell for the result := the result
  have copy : Steps code 1 ⟨pos, m⟩ ⟨pos + 1, Function.update m cRESULT (wd W r)⟩ :=
    add_zero r ▸ steps_add hcode hres hzero
  cases dec with
  | false =>
    -- accept
    have read : Function.update m cRESULT (wd W r) cRESULT = wd W r := Function.update_self ..
    exact ⟨1, _, by omega, copy, step_accept hcode.tail.head, read,
      (AgreeOutside.refl _ m).update (by simp) _⟩
  | true =>
    have rest : CodeAt code (pos + 1)
      [.sub cD cZERO (cStack mainFrame), .bltz cD (pos + 4), .reject, .accept] := hcode.tail
    -- D := 0 - the result; go to accept if D < 0; reject
    have run := (copy.trans (steps_sub rest (by cell_read using hzero)
      (by cell_read using hres))).trans
      (steps_bltz rest.tail (Function.update_self ..) (by rwa [zero_sub]))
    have keep : AgreeOutside {cRESULT, cD} m
        (Function.update (Function.update m cRESULT (wd W r)) cD (wd W (0 - r))) :=
      ((AgreeOutside.refl _ m).update (by simp) _).update (by simp) _
    have read : Function.update (Function.update m cRESULT (wd W r)) cD (wd W (0 - r)) cRESULT =
        wd W r := by
      cell_read
    by_cases hpos : 0 < r
    · rw [if_pos (by omega)] at run
      exact ⟨3, _, le_rfl, run,
        (step_accept rest.tail.tail.tail.head).trans (by simp [verdictOf, hpos]), read, keep⟩
    · rw [if_neg (by omega)] at run
      exact ⟨3, _, le_rfl, run,
        (step_reject rest.tail.tail.head).trans (by simp [verdictOf, hpos]), read, keep⟩

/-! ## Time and space of the compiled program -/

/-- A bound for the number of steps of the compiled program outside the outermost statement:
`dispPos` + `frameSize` + 9 before it (`steps_start`), at most three after it (`steps_tail`), and
the verdict. -/
def startCost (P : Program) (dec : Bool) : ℕ := dispPos P dec + frameSize P + 13

/-- A bound for the number of steps of the compiled program, for c steps of the light program. -/
def _root_.Light.ramSteps (P : Program) (dec : Bool) (c : ℕ) : ℕ :=
  startCost P dec + stepsPerStep (dispPos P dec) * c

/-- The number of cells of the stack that a run within the limits needs. -/
def stackCells (P : Program) (lim : Limits) : ℕ :=
  mainFrame + (frameSize P + 1) * (lim.depth + 1)

/-- A bound for the extent of the negative cells that the compiled program uses: the stack ends
before the cell -2 · stackCells, and the pool, which reaches further down than the temporaries, ends
at the cell -(25 + 4 · dispPos). -/
def lowCell (P : Program) (dec : Bool) (lim : Limits) : ℕ :=
  max (2 * stackCells P lim) (25 + 4 * dispPos P dec)

private theorem frame_le_stackCells (P : Program) (lim : Limits) :
    mainFrame + frameSize P + 1 ≤ stackCells P lim := by
  have := Nat.le_mul_of_pos_right (frameSize P + 1) (show 0 < lim.depth + 1 by omega)
  unfold stackCells
  omega

/-! ## The setting of the simulation theorem -/

section setting

variable {lim : Limits} {P : Program} {p0 : ℕ} {dec : Bool}

/-- The compiled program, with its numbers, satisfies what the simulation theorem assumes once and
for all. -/
private def setting (P : Program) (p0 : ℕ) (dec : Bool)
    (hfit : Fits W lim (dispPos P dec) (stackCells P lim)) : Setting W where
  toCodeLayout := codeLayout P dec
  lim := lim
  Q := stackCells P lim
  fits := hfit
  offsets_le := by
    have := two_mul_frameSize_add_le_dispPos P dec
    simp only [codeLayout]
    omega
  P := P
  code := compileProgram P p0 dec
  bodyAt := codeAt_bodies (codeLayout P dec) P _ (codeAt_bodiesCode P p0 dec)
  dispatcherAt := codeAt_dispatcher_dispPos P p0 dec
  width _ hb := width_le_frameSize hb

variable (hfit : Fits W lim (dispPos P dec) (stackCells P lim))

/-- The outermost statement is at `mainPos` and runs in the frame `mainFrame`. -/
private theorem start_mainStmt {σ : State} {m : ℤ → BitVec W} (hσ : σ.Bounded lim)
    (R : Rel (setting P p0 dec hfit).toSizes σ mainFrame m) :
    Start (setting P p0 dec hfit) 0 (mainStmt p0) σ mainPos mainFrame m where
  rel := R
  low := by decide
  high := (Nat.le_succ _).trans (frame_le_stackCells P lim)
  codeAt := codeAt_mainStmt P p0 dec
  below := by
    have := two_mul_frameSize_add_le_dispPos P dec
    simp only [size_mainStmt, setting, codeLayout, mainPos]
    omega
  width := (width_mainStmt p0).trans_le (three_le_frameSize P)
  bounded := hσ
  room := by
    simp only [setting, codeLayout, stackCells, Nat.sub_zero, Nat.mul_succ]
    omega

/-- The cells below `-lowCell` and the cells from `lim.space` on are not among those that the
start-up code, the outermost statement or the code for the verdict may change. -/
private theorem not_mem_of_far {a : ℤ}
    (ha : a < -(lowCell P dec lim : ℤ) ∨ (lim.space : ℤ) ≤ a) :
    a ∉ Constants (dispPos P dec) ∪ ({cFP} ∪ MainFrame (frameSize P)) ∪
      Writable (setting P p0 dec hfit).toSizes mainFrame ∪ {cRESULT, cD} := by
  have hframe := frame_le_stackCells P lim
  have htemps := two_mul_frameSize_add_le_dispPos P dec
  have hstack : 2 * stackCells P lim ≤ lowCell P dec lim := le_max_left _ _
  have hpool : 25 + 4 * dispPos P dec ≤ lowCell P dec lim := le_max_right _ _
  simp only [Writable, setting, codeLayout]
  rcases ha with ha | ha <;> cells

end setting

/-! ## The theorem -/

/-- The cells 0, 1, 2, … of the memory m of the machine hold the memory μ of the light language,
and μ holds words. -/
structure Holds (W : ℕ) (lim : Limits) (μ : ℕ → ℤ) (m : ℤ → BitVec W) : Prop where
  rep : ∀ a : ℕ, m (a : ℤ) = wd W (μ a)
  bounded : ∀ a, |μ a| ≤ lim.word

/-- What a run of a compiled program needs in the memory m: the memory μ of the light language, and
the arguments i and j, which are words, in their two cells. -/
structure Input (lim : Limits) (μ : ℕ → ℤ) (i j : ℤ) (m : ℤ → BitVec W) : Prop
    extends Holds W lim μ m where
  arg1 : m cARG1 = wd W i
  arg2 : m cARG2 = wd W j
  arg1_le : |i| ≤ lim.word
  arg2_le : |j| ≤ lim.word

/-- What a run of a compiled program from the memory m leaves in the memory m', if the light run
ends in σ'. -/
structure Outcome (lim : Limits) (P : Program) (dec : Bool) (m : ℤ → BitVec W) (σ' : State)
    (m' : ℤ → BitVec W) : Prop where
  /-- The cells 0, 1, 2, … hold the final memory. -/
  holds : Holds W lim σ'.mem m'
  /-- The cell for the result holds the result. -/
  result : (m' cRESULT).toInt = σ'.loc 0
  /-- The first argument is still there. -/
  arg1 : m' cARG1 = m cARG1
  /-- The second argument is still there. -/
  arg2 : m' cARG2 = m cARG2
  /-- The cells far below 0 and the cells from lim.space on are unchanged. -/
  far : ∀ a : ℤ, a < -(lowCell P dec lim : ℤ) ∨ (lim.space : ℤ) ≤ a → m' a = m a

/-- **The compiler is correct.**  Let the call of procedure p0 of the program P on the arguments i,
j and the memory μ end after c steps within the limits, and let the word size fit the limits.  Then
the compiled program, started on any memory whose cells `a ≥ 0` hold the words of μ and whose
cells -1 and -2 hold i and j, gives its verdict within `startCost + stepsPerStep · c` steps.  Then
the cell -3 holds the result of the procedure and the cells `a ≥ 0` hold the final memory.  The
cells -1 and -2, the cells below `-lowCell` and the cells from `lim.space` on are unchanged.  The
two constants of the time depend on the text of P and on dec only. -/
theorem compileProgram_correct {lim : Limits} {P : Program} {p0 : ℕ} {dec : Bool} {μ : ℕ → ℤ}
    {i j : ℤ} {σ' : State} {c : ℕ} {m : ℤ → BitVec W}
    (h : Exec lim P 0 (mainStmt p0) ⟨frame [0, i, j], μ⟩ σ' c)
    (hfit : Fits W lim (dispPos P dec) (stackCells P lim)) (hm : Input lim μ i j m) :
    ∃ m' : ℤ → BitVec W, exec (compileProgram P p0 dec) (ramSteps P dec c) 0 m
        = some (verdictOf dec (σ'.loc 0), m') ∧ Outcome lim P dec m σ' m' := by
  have hF := three_le_frameSize P
  have hdisp := two_mul_frameSize_add_le_dispPos P dec
  have hσ : State.Bounded lim ⟨frame [0, i, j], μ⟩ :=
    bounded_frame (by simp [hm.arg1_le, hm.arg2_le, (abs_nonneg i).trans hm.arg1_le]) hm.bounded
  have hσ' := h.bounded hσ
  -- the start-up code
  have run₁ := steps_start P p0 dec (setting P p0 dec hfit).inRange_neg_one m
  have keep₁ := agreeOutside_startMem hF (dispPos P dec) m
  -- the outermost statement
  obtain ⟨m', n, fin⟩ := sim (setting P p0 dec hfit) h mainPos mainFrame _ (start_mainStmt hfit hσ
    (rel_startMem _ hF (by simp only [setting, codeLayout, mainFrame]; omega)
      (fun a _ => hm.rep a) hm.arg1 hm.arg2))
  have hn : n ≤ stepsPerStep (dispPos P dec) * c := fin.le
  have run₂ := fin.run.cast_pos (p' := tailPos (frameSize P))
    (by simp only [tailPos, size_mainStmt, setting, codeLayout])
  -- the verdict
  obtain ⟨k, cfg, hk, run₃, tail⟩ := steps_tail (codeAt_tailCode P p0 dec)
    (fin.rel.loc 0 (show 0 < frameSize P by omega)) fin.rel.zero
    (hfit.inRange (by rw [abs_neg]; exact hσ'.1 0))
  have run := (run₁.trans run₂).trans run₃
  have keep := (keep₁.trans_union fin.agree).trans_union tail.agree
  have far (a : ℤ) ha : cfg.mem a = m a := keep.cell (not_mem_of_far hfit ha)
  refine ⟨cfg.mem, exec_mono (c := ⟨0, m⟩) (exec_of_steps run tail.verdict) ?_,
    { holds := ⟨fun a => ?_, hσ'.2⟩
      result := tail.result ▸ toInt_wd (hfit.inRange (hσ'.1 0))
      arg1 := keep.cell (by cells)
      arg2 := keep.cell (by cells)
      far := far }⟩
  · simp only [ramSteps, startCost]
    omega
  · by_cases ha : a < lim.space
    · exact tail.agree.read (by cells) (fin.rel.mem a ha)
    · rw [far _ (Or.inr (by exact_mod_cast not_lt.1 ha)), h.mem_outside a (not_lt.1 ha)]
      exact hm.rep a

end Light.Compiler

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Natural numbers in the tensor semiring -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v
variable (I K : Type*) [Fintype I] [Nonempty I] [CommSemiring K]

/-- A natural number in the tensor semiring is the class of the common-label
diagonal of that size. -/
@[simp] theorem ofRaw_diagonal_eq_natCast (α : Type v) [Fintype α] :
    ofRaw (Raw.diagonal I K α) = (Fintype.card α : TensorClass.{v} I K) := by
  classical
  refine Fintype.induction_empty_option (P := fun β _ =>
    ofRaw (Raw.diagonal I K β) = (Fintype.card β : TensorClass.{v} I K)) ?_ ?_ ?_ α
  · intro β γ _ e ih
    let := Fintype.ofEquiv γ e.symm
    rw [← Fintype.card_congr e, ← ih]
    exact ofRaw_eq_iff.mpr (Raw.diagonal_equiv I K e.symm)
  · rw [Fintype.card_pempty, Nat.cast_zero, ← ofRaw_zero]
    exact ofRaw_eq_iff.mpr (Raw.diagonal_empty_equivalent I K)
  · intro β _ ih
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, ← ih, ← ofRaw_one]
    have h := Raw.diagonal_equiv I K (Equiv.optionEquivSumPUnit.{v} β)
    rw [ofRaw_eq_iff.mpr h, ← ofRaw_eq_iff.mpr (Raw.diagonal_sum_equivalent I K β PUnit.{v + 1}),
      ofRaw_add, ofRaw_eq_iff.mpr (Raw.diagonal_unit_equivalent I K)]

@[simp] theorem ofRaw_diagonal_fin_eq_natCast (n : ℕ) :
    ofRaw (Raw.diagonal I K (Fin n)) = (n : TensorClass.{0} I K) := by
  simpa only [Fintype.card_fin] using ofRaw_diagonal_eq_natCast I K (Fin n)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Grouping placed tensors on restriction classes

Even with unoccupied sites, grouping commutes with tensor products and is
monotone for restriction. Applied to a diagonal of arbitrary label dimension,
any normalized spectral point therefore evaluates a power of that dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped NNReal

universe v u u' w
variable {I : Type u} {J : Type u'} {K : Type w} [Fintype I] [Fintype J] [CommSemiring K]

/-- Group local indices over the fibers of a placement at the level of tensor classes. -/
def groupClass (σ : I → J) : TensorClass.{v} I K → TensorClass.{max u v} J K :=
  Quotient.map (fun X => X.group σ) fun _ _ h =>
    ⟨Raw.group_restricts σ h.1, Raw.group_restricts σ h.2⟩

@[simp] theorem groupClass_ofRaw (σ : I → J) (X : Raw.{v} I K) :
    groupClass σ (ofRaw X) = ofRaw (X.group σ) := rfl

theorem groupClass_mono (σ : I → J) : Monotone (groupClass (K := K) σ) :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ => Raw.group_restricts σ

/-- Arbitrary (possibly colliding) placements preserve products and the scalar unit. -/
def groupMulHom [Nonempty I] [Nonempty J] (σ : I → J) :
    TensorClass.{v} I K →* TensorClass.{max u v} J K where
  toFun := groupClass σ
  map_one' := ofRaw_eq_iff.mpr (Raw.group_one_equivalent σ)
  map_mul' X Y := Quotient.inductionOn₂ X Y fun x y =>
    ofRaw_eq_iff.mpr (Raw.group_mul_equivalent σ x y)

/-- Grouping along a surjection also preserves direct sums, because each grouped
site can distinguish the two uniform tags. -/
def groupRingHom [Nonempty I] [Nonempty J] (σ : I → J) (hs : Function.Surjective σ) :
    TensorClass.{v} I K →+* TensorClass.{max u v} J K where
  __ := groupMulHom σ
  map_zero' := ofRaw_eq_iff.mpr (Raw.group_zero_equivalent σ hs)
  map_add' X Y := Quotient.inductionOn₂ X Y fun x y =>
    ofRaw_eq_iff.mpr (Raw.group_add_equivalent σ hs x y)

/-- Pull back a normalized spectral point when sites have been identified. -/
def groupSpectralPoint [Nonempty I] [Nonempty J] (σ : I → J) (hs : Function.Surjective σ)
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{max u v} J K → _ → Prop)) :
    normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop) := by
  let ψ := (normalizedSpectrum.toRingHom φ).comp (groupRingHom σ hs)
  exact ⟨ψ, ψ.map_zero, ψ.map_one, ψ.map_add, ψ.map_mul,
    fun x y h => φ.property.2.2.2.2 _ _ (groupClass_mono σ h)⟩

section Logarithms

variable {A B : Type} {F : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Field F]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} B F → _ → Prop))

/-- A grouped diagonal, including a wire with arbitrary endpoints, has log price
equal to its binary price times the base-two logarithm of its dimension. -/
theorem rawLogPrice_group_diagonal (σ : A → B) (c : ℝ) {α : Type} [Fintype α] [Nonempty α] :
    rawLogPrice φ c ((Raw.diagonal A F α).group σ) =
      rawLogPrice φ c ((Raw.diagonal A F (Fin 2)).group σ) * Real.logb 2 (Fintype.card α) := by
  let v : TensorClass.{0} A F →* ℝ≥0 := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (groupMulHom σ)
  have hv : ∀ {m n : ℕ}, 0 < m → m ≤ n → v m ≤ v n := by
    intro m n _ h
    apply φ.property.2.2.2.2
    apply groupClass_mono σ
    rw [← ofRaw_diagonal_fin_eq_natCast A F m, ← ofRaw_diagonal_fin_eq_natCast A F n]
    exact Raw.diagonal_restricts_of_embedding A F (Fin.castLEEmb h)
  have h := spectral_natCast_logb v hv (Fintype.card α) Fintype.card_pos
  have eval (β : Type) [Fintype β] : φ.val (ofRaw ((Raw.diagonal A F β).group σ)) =
      v (Fintype.card β : TensorClass.{0} A F) := by
    rw [← ofRaw_diagonal_eq_natCast A F β]
    rfl
  rw [rawLogPrice, rawLogPrice, eval α, eval (Fin 2), Fintype.card_fin, Nat.cast_ofNat, h, mul_assoc]

end Logarithms
end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # The compact spectrum of actual finite-party tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- The full diagonal indexed by the coefficient positions bounds the tensor class. -/
theorem exists_le_natCast (X : TensorClass.{v} I K) : ∃ n : ℕ, X ≤ n := by
  classical
  induction X using Quotient.inductionOn with
  | _ T =>
    refine ⟨Fintype.card (∀ i, T.Leg i), ?_⟩
    change ofRaw T ≤ (Fintype.card (∀ i, T.Leg i) : TensorClass.{v} I K)
    simpa only [ofRaw_diagonal_eq_natCast, Fintype.card_ulift, Fintype.card_fin] using
        (ofRaw_le_iff.mpr (T.restricts_diagonal I))

/-- The compactness assertion of the spectral comparison proposition with
the genuine tensor semiring and local restriction order. -/
theorem isCompact_spectrum :
    IsCompact (normalizedSpectrum (S := TensorClass.{v} I K) (· ≤ ·)) :=
  isCompact_normalizedSpectrum _ exists_le_natCast

theorem ofRaw_one_le_of_nonzero (X : Raw.{v} I K) (h : X.coeff ≠ 0) :
    1 ≤ ofRaw X :=
  X.one_restricts_of_nonzero h


end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Ordinary sums priced by the diagonal of their support

Adjoining trivial slots preserves tensor products. A direct sum formed only
on the occupied sites restricts from the ambient direct sum. The induced
multiplicative evaluation is therefore subadditive. The polynomially many
multinomial profiles in high powers turn this subadditivity into the sharp
logarithmic cost involving the binary diagonal on the occupied sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped BigOperators NNReal

namespace SiteTensor

universe v
variable {S O K : Type*} [Fintype S] [Fintype O] [Nonempty S] [CommSemiring K]

/-- Append scalar slots to each representative of a tensor class. -/
def withTrivialHom (O : Type*) [Fintype O] :
    TensorClass.{v} S K →* TensorClass.{v} (S ⊕ O) K where
  toFun := Quotient.map (Raw.withTrivial O) (fun _ _ h =>
    ⟨Raw.withTrivial_restricts O h.1, Raw.withTrivial_restricts O h.2⟩)
  map_one' := ofRaw_eq_iff.mpr (Raw.withTrivial_one_equivalent O)
  map_mul' X Y := Quotient.inductionOn₂ X Y fun x y =>
    ofRaw_eq_iff.mpr (Raw.withTrivial_mul_equivalent O x y)

theorem withTrivialHom_mono : Monotone (withTrivialHom (S := S) (K := K) O) := by
  intro X Y
  exact Quotient.inductionOn₂ X Y (fun _ _ => Raw.withTrivial_restricts O)

theorem withTrivialHom_add_le (X Y : TensorClass.{v} S K) :
    withTrivialHom O (X + Y) ≤ withTrivialHom O X + withTrivialHom O Y :=
  Quotient.inductionOn₂ X Y (Raw.withTrivial_add_restricts O)

@[simp] theorem withTrivialHom_zero :
    withTrivialHom O (0 : TensorClass.{v} S K) = 0 :=
  (ofRaw_eq_zero_iff _).mpr rfl

/-- The natural number in the smaller semiring becomes the corresponding
diagonal on the occupied sites in the ambient semiring. -/
theorem withTrivialHom_natCast (n : ℕ) :
    withTrivialHom O (n : TensorClass.{0} S K) = supportDiagonalHom S O K n := by
  rw [← ofRaw_diagonal_fin_eq_natCast S K n]
  rfl

section Field
variable {F : Type*} [Field F]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (S ⊕ O) F → _ → Prop))
variable {A : S → Type} [∀ s, Fintype (A s)]


/-- A zero price for the binary support diagonal forces the price of every
tensor on the support to vanish, since each tensor is bounded by a finite
diagonal. -/
theorem subset_log_price_eq_zero_of_diagonal
    (hδ : Real.logb 2 (φ.val (ofRaw (Raw.supportDiagonal S O F (Fin 2)))) = 0)
    (X : TensorClass.{0} S F) :
    Real.logb 2 (φ.val (withTrivialHom O X)) = 0 := by
  by_cases hx : X = 0
  · simp [hx, φ.property.1]
  obtain ⟨n, hn⟩ := exists_le_natCast X
  have hn' : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    exact hx (le_antisymm (by simpa [h0] using hn) (zero_le_tensor _))
  have hlow := φ.property.2.2.2.2 _ _ (withTrivialHom_mono (O := O) (one_le_of_ne_zero hx))
  simp only [map_one, φ.property.2.1] at hlow
  have hhi := φ.property.2.2.2.2 _ _ (withTrivialHom_mono (O := O) hn)
  rw [withTrivialHom_natCast] at hhi
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast zero_lt_one.trans_le hlow) (by exact_mod_cast hhi)
  have hd := supportDiagonal_log_price S O F φ hn'
  rw [hδ, zero_mul] at hd
  exact le_antisymm (hlog.trans_eq hd) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hlow))

end Field
end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Transport and collapse for an actual spectral point

A move of one index uses one wire of the appropriate dimension. Adding such
moves gives the transport inequality for any two placements in the finite
site set. Moving indices across wires of price zero preserves the price.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped NNReal

variable {I J : Type} {K : Type*} [Fintype I] [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)

/-- Binary wire distance in the placement supplied by a scaled spectral point. -/
def rawWireDistance (s t : J) : ℝ :=
  rawLogPrice φ c ((Raw.diagonal (Fin 2) K (Fin 2)).group ![s, t])

theorem rawWireDistance_symm (s t : J) : rawWireDistance φ c s t = rawWireDistance φ c t s := by
  unfold rawWireDistance rawLogPrice
  rw [ofRaw_eq_iff.mpr (Raw.grouped_wire_symm K (Fin 2) s t)]

private theorem diagonal_pair_ne_zero (D : Type) [Fintype D] [Nonempty D] :
    (Raw.diagonal (Fin 2) K D).coeff ≠ 0 := by
  classical
  let d := Classical.arbitrary D
  intro hzero
  have h := congrFun hzero (fun _ => d)
  have he (a : D) : (fun _ : Fin 2 => d) = (fun _ => a) ↔ d = a :=
    ⟨fun h => congrFun h 0, by rintro rfl; rfl⟩
  change (Raw.diagonal (Fin 2) K D).coeff (fun _ => d) = (0 : K) at h
  simp [Raw.diagonal, he] at h

omit [Nonempty J] in
/-- At a single occupied site the tensor is an ordinary vector, supplied by a
local map from the one-dimensional unit. -/
theorem Raw.group_const_restricts_one (T : Raw.{0} I K) (s : J) :
    (T.group (fun _ => s)).Restricts (Raw.one J K) := by
  classical
  let M (j : J) (b : (T.group (fun _ => s)).Leg j) (_ : (Raw.one J K).Leg j) : K :=
    if h : s = j then T.coeff (fun i => b ⟨i, h⟩) else 1
  refine ⟨M, fun x => ?_⟩
  let (j : J) : Unique ((Raw.one J K).Leg j) := inferInstanceAs (Unique PUnit)
  rw [Fintype.sum_unique]
  change T.coeff (fun i => x s ⟨i, rfl⟩) = 1 * ∏ j, M j (x j) PUnit.unit
  rw [one_mul, Finset.prod_eq_single s]
  · simp [M]
  · intro j _ hj
    simp [M, Ne.symm hj]
  · simp

/-- A placement with all indices at one point has price zero. -/
theorem rawLogPrice_const (hc : 0 ≤ c) (T : Raw.{0} I K) (s : J) :
    rawLogPrice φ c (T.group (fun _ => s)) = 0 := by
  apply le_antisymm _ (rawLogPrice_nonneg φ hc _)
  have h := rawLogPrice_mono φ hc (T.group_const_restricts_one s)
  simpa [rawLogPrice, φ.property.2.1] using h

@[simp] theorem rawWireDistance_self (hc : 0 ≤ c) (s : J) : rawWireDistance φ c s s = 0 := by
  have h : (![s, s] : Fin 2 → J) = fun _ => s := by funext i; fin_cases i <;> rfl
  simpa only [rawWireDistance, h] using rawLogPrice_const φ c hc (Raw.diagonal (Fin 2) K (Fin 2)) s

/-- The price increase under one move is bounded by the binary wire distance
times the base-two logarithm of the transported local dimension. -/
theorem rawLogPrice_move_le (hc : 0 ≤ c) (T : Raw.{0} I K) (hT : T.coeff ≠ 0)
    (a b : I → J) (i : I) (hagree : ∀ j, j ≠ i → a j = b j) :
    rawLogPrice φ c (T.group b) ≤ rawLogPrice φ c (T.group a) +
      rawWireDistance φ c (a i) (b i) * Real.logb 2 (Fintype.card (T.Leg i)) := by
  classical
  obtain ⟨x, _⟩ : ∃ x, T.coeff x ≠ 0 := by
    by_contra! h
    exact hT (funext h)
  let : Nonempty (T.Leg i) := ⟨x i⟩
  let f := ![a i, b i]
  have hd := ((Raw.diagonal (Fin 2) K (T.Leg i)).group_ne_zero_iff f).mpr
    (diagonal_pair_ne_zero (K := K) (T.Leg i))
  have h := rawLogPrice_mono φ hc (Raw.move_restricts_with_wire T a b i hagree)
  rw [rawLogPrice_mul φ c _ _ ((T.group_ne_zero_iff a).mpr hT) hd,
    rawLogPrice_group_diagonal] at h
  exact h

/-- Transporting one end of a binary wire through a third site gives the
triangle inequality for its price. -/
theorem rawWireDistance_triangle (hc : 0 ≤ c) (s t u : J) :
    rawWireDistance φ c s u ≤ rawWireDistance φ c s t + rawWireDistance φ c t u := by
  let W := Raw.diagonal (Fin 2) K (Fin 2)
  have h := rawLogPrice_move_le φ c hc W (diagonal_pair_ne_zero (Fin 2))
    ![s, t] ![s, u] 1 (by intro i hi; fin_cases i <;> simp_all)
  simpa [W, rawWireDistance, Raw.diagonal, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    using h

/-- The transport inequality from the preliminaries, derived from local linear maps. -/
theorem rawLogPrice_transport (hc : 0 ≤ c) (T : Raw.{0} I K) (x y : I → J) :
    |rawLogPrice φ c (T.group x) - rawLogPrice φ c (T.group y)| ≤
      ∑ i, rawWireDistance φ c (x i) (y i) * Real.logb 2 (Fintype.card (T.Leg i)) := by
  by_cases hT : T.coeff = 0
  · have h (a : I → J) : (T.group a).coeff = 0 := funext fun y => congrFun hT _
    rw [rawLogPrice_zero φ c _ (h x), rawLogPrice_zero φ c _ (h y), sub_self, abs_zero]
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (rawLogPrice_nonneg φ hc _)
    rcases (Fintype.card (T.Leg i)).eq_zero_or_pos with hi | hi
    · simp [hi]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hi)
  · exact abs_price_sub_le_transport _ _ _ (rawWireDistance_symm φ c)
      (rawLogPrice_move_le φ c hc T hT) x y


end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # The three wires and the progression support

The three edges carry the labels `i`, `j`, and `k`. At each site the two
incident labels form a local basis index. On arithmetic-progression support
those indices determine the entire term.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- A pure basis term of the wire triangle, ordered cyclically at the three sites. -/
def triangleWireTerm (q : ℕ) (s : Fin q × Fin q × Fin q) : Fin 3 → Fin q × Fin q :=
  ![(s.1, s.2.1), (s.2.1, s.2.2), (s.2.2, s.1)]

theorem triangleWireTerm_injective (q : ℕ) : Function.Injective (triangleWireTerm q) := by
  intro a b h
  have h₀ : (a.1, a.2.1) = (b.1, b.2.1) := congrFun h 0
  have h₁ : a.2 = b.2 := congrFun h 1
  exact Prod.ext (congrArg (Prod.fst : Fin q × Fin q → Fin q) h₀) h₁

/-- The tensor retaining exactly the triples whose integer labels satisfy `i + k = 2j`. -/
noncomputable def triangleAPTensor (K : Type*) [Field K] (q : ℕ)
    (x : Fin 3 → Fin q × Fin q) : K :=
  ∑ s : Fin q × Fin q × Fin q, if x = triangleWireTerm q s ∧
    (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0 then 1 else 0

end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # The diagonal inside the arithmetic-progression tensor

The triples `(2s, s+t, 2t)` for `s,t < r` are arithmetic progressions in
`Fin (2*r)`. At each of the three sites the incident pair determines both
parameters. Selecting those local pairs therefore leaves an independent
common label of size `r²`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open SiteTensor

private def twiceLabel {r : ℕ} (s : Fin r) : Fin (2*r) := ⟨2*s.val, by omega⟩
private def sumLabel {r : ℕ} (s t : Fin r) : Fin (2*r) := ⟨s.val+t.val, by omega⟩

private def progression {r : ℕ} (a : Fin r × Fin r) : Fin (2*r) × Fin (2*r) × Fin (2*r) :=
  (twiceLabel a.1, sumLabel a.1 a.2, twiceLabel a.2)

private def readPair {r : ℕ} (i : Fin 3) (a : Fin r × Fin r) :=
  triangleWireTerm (2*r) (progression a) i

private theorem progression_weight {r : ℕ} (a : Fin r × Fin r) :
    let s := progression a
    (s.1.val : ℤ) - 2 * (s.2.1.val : ℤ) + (s.2.2.val : ℤ) = 0 := by
  simp [progression, twiceLabel, sumLabel]
  ring

private theorem coherent_of_progression {r : ℕ} (x : Fin 3 → Fin r × Fin r)
    (s : Fin (2*r) × Fin (2*r) × Fin (2*r))
    (hread : (fun i ↦ readPair i (x i)) = triangleWireTerm (2*r) s)
    (hAP : (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0) : ∀ i, x i = x 0 := by
  have h₀ : (twiceLabel (x 0).1, sumLabel (x 0).1 (x 0).2) = (s.1, s.2.1) := congrFun hread 0
  have h₁ : (sumLabel (x 1).1 (x 1).2, twiceLabel (x 1).2) = (s.2.1, s.2.2) := congrFun hread 1
  have h₂ : (twiceLabel (x 2).2, twiceLabel (x 2).1) = (s.2.2, s.1) := congrFun hread 2
  have first {a b c d : Fin (2*r)} (h : (a,b) = (c,d)) : a.val = c.val := congrArg (fun p ↦ p.1.val) h
  have second {a b c d : Fin (2*r)} (h : (a,b) = (c,d)) : b.val = d.val := congrArg (fun p ↦ p.2.val) h
  have h0a := first h₀
  have h0b := second h₀
  have h1a := first h₁
  have h1b := second h₁
  have h2a := first h₂
  have h2b := second h₂
  simp only [twiceLabel, sumLabel] at h0a h0b h1a h1b h2a h2b
  intro i
  fin_cases i
  · rfl
  · change x 1 = x 0
    apply Prod.ext <;> apply Fin.ext <;> omega
  · change x 2 = x 0
    apply Prod.ext <;> apply Fin.ext <;> omega

private theorem triangleAPTensor_eq_indicator (K : Type*) [Field K] (q : ℕ)
    (x : Fin 3 → Fin q × Fin q) :
    triangleAPTensor K q x = if ∃ s : Fin q × Fin q × Fin q, x = triangleWireTerm q s ∧
      (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0 then 1 else 0 := by
  classical
  unfold triangleAPTensor
  split_ifs with h
  · obtain ⟨s, hs, hp⟩ := h
    rw [Finset.sum_eq_single s]
    · simp [hs,hp]
    · intro t _ hts
      exact if_neg fun hc ↦ hts (triangleWireTerm_injective q (hc.1.symm.trans hs))
    · simp
  · apply Finset.sum_eq_zero
    intro s _
    exact if_neg fun hp ↦ h ⟨s,hp⟩

/-- Projecting to the incident pairs of the indicated progressions supplies
one common independent pair `(s,t)` at the three sites. -/
theorem diagonal_restricts_triangleAPTensor (K : Type*) [Field K] (r : ℕ) :
    Crossing.IsRestriction (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff (triangleAPTensor K (2*r)) := by
  classical
  let Y : Raw.{0} (Fin 3) K := ⟨fun _ ↦ Fin (2*r) × Fin (2*r), fun _ ↦ inferInstance, triangleAPTensor K (2*r)⟩
  apply Raw.restrict_by_read (X := Raw.diagonal (Fin 3) K (Fin r × Fin r)) (Y := Y) readPair
  intro x
  change (Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff x = triangleAPTensor K _ (fun i ↦ readPair i (x i))
  rw [Raw.diagonal_coeff_at (0 : Fin 3) x, triangleAPTensor_eq_indicator]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨progression (x 0), funext (fun i ↦ congrArg (readPair i) (h i)), progression_weight _⟩
  · rintro ⟨s, hs, hp⟩
    exact coherent_of_progression x s hs hp

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Identity and composition of tensor groupings -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

universe u v
variable {I J : Type u} {D K : Type*} [Fintype I] [Fintype J] [Fintype D] [CommSemiring K]

/-- Grouping first over the fibers of `p` and then of `q` reindexes the local
basis of the tensor grouped directly along their composite. -/
theorem group_group_equivalent (T : Raw.{max u v} I K) (p : I → J) (q : J → D) :
    ((T.group p).group q).Equivalent (T.group (q ∘ p)) := by
  apply reindex_equivalent (X := (T.group p).group q) (Y := T.group (q ∘ p)) (fun d => {
    toFun := fun f t => f ⟨p t.1, t.2⟩ ⟨t.1, rfl⟩
    invFun := fun f j i => f ⟨i.1, (congrArg q i.2).trans j.2⟩
    left_inv := by
      intro f
      funext ⟨j, hj⟩ ⟨i, hi⟩
      change p i = j at hi
      subst j
      rfl
    right_inv := fun _ => rfl })
  intro x
  rfl

/-- Each fiber of the identity has a canonical coordinate, so grouping along
the identity preserves the tensor up to mutual restriction. -/
theorem group_id_equivalent (T : Raw.{max u v} I K) : (T.group id).Equivalent T := by
  apply reindex_equivalent (X := T.group id) (Y := T) (fun i => {
    toFun := fun f => f ⟨i, rfl⟩
    invFun := fun x j => cast (congrArg T.Leg (show i = j.1 from j.2.symm)) x
    left_inv := by
      intro f
      funext ⟨j, hj⟩
      change j = i at hj
      subst j
      rfl
    right_inv := fun _ => rfl })
  intro x
  rfl

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Endpoint costs for one exterior split

For each child both unchanged-mark costs are bounded by the price of the
middle exterior level. Moving the mark to the other endpoint instead costs
the upper level for DL or the lower level for LD. These statements include
vanishing children and coincident endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

variable {J : Type} {K : Type*} [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) {c : ℝ}

/-- The product log-price upper bound extends to zero tensors under the
convention that the price of the zero tensor is zero. -/
theorem rawLogPrice_mul_le (hc : 0 ≤ c) (X Y : Raw.{0} J K) :
    rawLogPrice φ c (X.mul Y) ≤ rawLogPrice φ c X + rawLogPrice φ c Y := by
  by_cases hx : X.coeff = 0
  · have h : (X.mul Y).coeff = 0 := funext fun x => by
      change X.coeff _ * Y.coeff _ = 0
      rw [hx]; exact zero_mul _
    rw [rawLogPrice_zero φ c _ h, rawLogPrice_zero φ c _ hx, zero_add]
    exact rawLogPrice_nonneg φ hc _
  by_cases hy : Y.coeff = 0
  · have h : (X.mul Y).coeff = 0 := funext fun x => by
      change X.coeff _ * Y.coeff _ = 0
      rw [hy]; exact mul_zero _
    rw [rawLogPrice_zero φ c _ h, rawLogPrice_zero φ c _ hy, add_zero]
    exact rawLogPrice_nonneg φ hc _
  exact (rawLogPrice_mul φ c X Y hx hy).le

namespace Relocation

variable {I Q H M : Type} {A : I → Type}
variable [Fintype I] [∀ i, Fintype (A i)] [Fintype Q] [Fintype H] [Fintype M]
variable [Nonempty H] [Nonempty M]

private theorem price_le_add_wire {D : Type} [Fintype D] [Nonempty D] (hc : 0 ≤ c)
    {X Y : Raw.{0} J K} (p q : J) (h : X.Restricts (Y.mul (wire K D p q))) :
    rawLogPrice φ c X ≤ rawLogPrice φ c Y +
      rawWireDistance φ c p q * Real.logb 2 (Fintype.card D) := by
  have hw : rawLogPrice φ c (wire K D p q) =
      rawWireDistance φ c p q * Real.logb 2 (Fintype.card D) :=
    rawLogPrice_group_diagonal φ ![p,q] c
  exact (rawLogPrice_mono φ hc h).trans ((rawLogPrice_mul_le φ hc Y _).trans_eq (by rw [hw]))

/-- Same-endpoint prices for an arbitrary single matrix acting on the mark. -/
theorem collocated_prices (hc : 0 ≤ c)
    (T : (∀ i, A i) → Q → K) (S : (∀ i, A i) → Q → H → H → K) (f : Q → Q → H → H → K)
    (hS : ∀ x i α β, S x i α β = ∑ j, T x j * f i j α β) (σ : I → J) (a b : J) :
    let child (p : J) := rawLogPrice φ c ((split A Q H S).group (placeSplit σ p a b))
    let parent (p : J) := rawLogPrice φ c ((marked A Q T).group (placeMark σ p))
    let t := rawWireDistance φ c a b
    child a ≤ parent a + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent b + t * Real.logb 2 (Fintype.card H) := by
  refine ⟨?_, price_le_add_wire φ hc a b (split_restricts_at_row T S f hS σ a b)⟩
  have h := price_le_add_wire φ hc b a (split_restricts_at_column T S f hS σ a b)
  rwa [rawWireDistance_symm φ c b a] at h

/-- All three endpoint bounds for the DL child. -/
theorem plus_endpoint_prices (hc : 0 ≤ c) (T : (∀ i, A i) → Q → K)
    (L : Q → M → H → K) (D : Q → H → M → K) (σ : I → J) (a b : J) :
    let child (p : J) := rawLogPrice φ c ((split A Q H (plusCoeff T L D)).group (placeSplit σ p a b))
    let parent (p : J) := rawLogPrice φ c ((marked A Q T).group (placeMark σ p))
    let t := rawWireDistance φ c a b
    child a ≤ parent a + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent b + t * Real.logb 2 (Fintype.card H) ∧
    child a ≤ parent b + t * Real.logb 2 (Fintype.card M) := by
  have h := collocated_prices φ hc T _ _ (plusCoeff_eq T L D) σ a b
  exact ⟨h.1, h.2, price_le_add_wire φ hc a b (plus_restricts_opposite T L D σ a b)⟩

/-- All three endpoint bounds for the LD child. -/
theorem minus_endpoint_prices (hc : 0 ≤ c) (T : (∀ i, A i) → Q → K)
    (D : Q → M → H → K) (L : Q → H → M → K) (σ : I → J) (a b : J) :
    let child (p : J) := rawLogPrice φ c ((split A Q H (minusCoeff T D L)).group (placeSplit σ p a b))
    let parent (p : J) := rawLogPrice φ c ((marked A Q T).group (placeMark σ p))
    let t := rawWireDistance φ c a b
    child a ≤ parent a + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent b + t * Real.logb 2 (Fintype.card H) ∧
    child b ≤ parent a + t * Real.logb 2 (Fintype.card M) := by
  have h := collocated_prices φ hc T _ _ (minusCoeff_eq T D L) σ a b
  refine ⟨h.1, h.2, ?_⟩
  have h' := price_le_add_wire φ hc b a (minus_restricts_opposite T D L σ b a)
  rwa [rawWireDistance_symm φ c b a] at h'

end Relocation
end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # Prices of the two exterior restrictions

The restriction in the tensor semiring yields an ordinary two-branch price
bound. Subtracting the wire cost from both branches leaves the differences
of the logarithms of adjacent exterior dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical NNReal
open Real

namespace SiteTensor

variable {J : Type} {K : Type*} [Fintype J] [Nonempty J] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))

private theorem logprice_le_of_sum (X Y Z : Raw.{0} J K) (c : ℝ) (hc : 0 ≤ c)
    (hX : X.coeff ≠ 0) (hs : ofRaw X ≤ ofRaw Y + ofRaw Z) :
    rawLogPrice φ c X ≤ c + max (rawLogPrice φ c Y) (rawLogPrice φ c Z) := by
  let f (T : Raw.{0} J K) : ℝ := φ.val (ofRaw T)
  have hx : 0 < f X := by exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X hX)
  have hnn := φ.property.2.2.2.2 _ _ hs
  rw [φ.property.2.2.1] at hnn
  have h : f X ≤ f Y + f Z := by exact_mod_cast hnn
  have branch {U : Raw.{0} J K} (hU : f X ≤ 2 * f U) : rawLogPrice φ c X ≤ c + rawLogPrice φ c U := by
    have hu : 0 < f U := by linarith
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hx hU
    rw [Real.logb_mul (by norm_num) hu.ne', Real.logb_self_eq_one (by norm_num)] at hl
    change c * logb 2 (f X) ≤ c + c * logb 2 (f U)
    linarith [mul_le_mul_of_nonneg_left hl hc]
  rcases le_total (f Y) (f Z) with h' | h'
  · exact (branch (U := Z) (by linarith)).trans (by gcongr; exact le_max_right _ _)
  · exact (branch (U := Y) (by linarith)).trans (by gcongr; exact le_max_left _ _)

omit [Fintype J] [Nonempty J] in
private theorem wire_coeff_nonzero (M : Type) [Fintype M] [Nonempty M] (p q : J) :
    (Relocation.wire K M p q).coeff ≠ 0 := by
  unfold Relocation.wire
  apply (Raw.group_ne_zero_iff ..).mpr
  intro h
  have H := congrFun h (fun _ => Classical.arbitrary M)
  change (Raw.diagonal (Fin 2) K M).coeff (fun _ => Classical.arbitrary M) = 0 at H
  simp [Raw.diagonal_coeff_at (0 : Fin 2)] at H

/-- The finite two-branch bound, for a marked tensor at three sites. The
input is the class inequality obtained by summing the two exterior restrictions. -/
theorem relocation_finite_price_bound (A B C : Raw.{0} J K)
    (hA : A.coeff ≠ 0) (hB : B.coeff ≠ 0) (hC : C.coeff ≠ 0)
    (H P M : Type) [Fintype H] [Fintype P] [Fintype M] [Nonempty H] [Nonempty P] [Nonempty M]
    (a b z : J) (u d c : ℝ) (hc : 0 ≤ c)
    (hd : rawWireDistance φ c a b = d) (hza : rawWireDistance φ c z a = u * d)
    (hzb : rawWireDistance φ c z b = (1 - u) * d)
    (h : ofRaw C * ofRaw (Relocation.wire K H a b) ≤
      (ofRaw B * ofRaw (Relocation.wire K P z b)) * ofRaw (Relocation.wire K H z a) +
      (ofRaw A * ofRaw (Relocation.wire K M z a)) * ofRaw (Relocation.wire K H z b)) :
    rawLogPrice φ c C ≤ c +
      max (rawLogPrice φ c B + ((1 - u) * d) * (logb 2 (Fintype.card P) - logb 2 (Fintype.card H)))
        (rawLogPrice φ c A + (u * d) * (logb 2 (Fintype.card M) - logb 2 (Fintype.card H))) := by
  have mul_ne (X Y : Raw.{0} J K) (hx : X.coeff ≠ 0) (hy : Y.coeff ≠ 0) : (X.mul Y).coeff ≠ 0 := by
    intro hzero
    have H := (ofRaw_eq_zero_iff (X.mul Y)).mpr hzero
    rw [ofRaw_mul] at H
    exact (mul_ne_zero ((ofRaw_eq_zero_iff X).not.mpr hx) ((ofRaw_eq_zero_iff Y).not.mpr hy)) H
  have hw (D : Type) [Fintype D] [Nonempty D] (p q : J) :
      rawLogPrice φ c (Relocation.wire K D p q) = rawWireDistance φ c p q * logb 2 (Fintype.card D) :=
    rawLogPrice_group_diagonal φ ![p,q] c
  have addwire (X : Raw.{0} J K) (hx : X.coeff ≠ 0) (D : Type) [Fintype D] [Nonempty D] (p q : J) :
      rawLogPrice φ c (X.mul (Relocation.wire K D p q)) =
        rawLogPrice φ c X + rawWireDistance φ c p q * logb 2 (Fintype.card D) := by
    rw [rawLogPrice_mul φ c _ _ hx (wire_coeff_nonzero D p q), hw]
  have hs := logprice_le_of_sum φ (C.mul (Relocation.wire K H a b))
    ((B.mul (Relocation.wire K P z b)).mul (Relocation.wire K H z a))
    ((A.mul (Relocation.wire K M z a)).mul (Relocation.wire K H z b)) c hc
    (mul_ne _ _ hC (wire_coeff_nonzero H a b)) h
  rw [addwire C hC, addwire _ (mul_ne _ _ hB (wire_coeff_nonzero P z b)),
    addwire _ (mul_ne _ _ hA (wire_coeff_nonzero M z a)), addwire B hB, addwire A hA,
    hd, hza, hzb] at hs
  rw [← sub_le_iff_le_add']
  apply le_trans (b := max _ _ - d * logb 2 (Fintype.card H))
  · linarith only [hs]
  rw [sub_eq_add_neg, ← max_add_add_right]
  apply max_le_max <;> apply le_of_eq <;> ring

namespace Relocation

open Exterior

/-- The two exterior-algebra factorizations give the finite price inequality
for every valid level `b + 1`, allowing coincident sites and zero summands. -/
theorem marked_finite_price_bound {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
    {Q b : ℕ} (hb : b + 2 ≤ Q) (T : (∀ i, A i) → Fin Q → K)
    (hT : (marked A (Fin Q) T).coeff ≠ 0) (σ : I → J) (a z e : J)
    (u d c : ℝ) (hc : 0 ≤ c) (hd : rawWireDistance φ c a e = d)
    (hza : rawWireDistance φ c z a = u * d) (hze : rawWireDistance φ c z e = (1 - u) * d) :
    rawLogPrice φ c ((marked A (Fin Q) T).group (placeMark σ z)) ≤ c +
      max (rawLogPrice φ c ((marked A (Fin Q) T).group (placeMark σ e)) +
            ((1 - u) * d) * (logb 2 (Q.choose (b+2)) - logb 2 (Q.choose (b+1))))
          (rawLogPrice φ c ((marked A (Fin Q) T).group (placeMark σ a)) +
            (u * d) * (logb 2 (Q.choose b) - logb 2 (Q.choose (b+1)))) := by
  have nz (k : ℕ) (hk : k ≤ Q) : Nonempty (Level Q k) :=
    Fintype.card_pos_iff.mp (by rw [card_level]; exact Nat.choose_pos hk)
  have := nz b (by omega)
  have := nz (b+1) (by omega)
  have := nz (b+2) hb
  have hsplit := grouped_split_le (b := b) T σ z a e
  have hprod := grouped_split_eq_mul T (Level Q (b+1)) σ z a e
  have hclass := hprod.symm.le.trans <| hsplit.trans (add_mono
    (ofRaw_le_iff.mpr (plus_restricts T (create K) (contract K) σ z a e))
    (ofRaw_le_iff.mpr (minus_restricts T (contract K) (create K) σ z a e)))
  have nth (p : J) := ((marked A (Fin Q) T).group_ne_zero_iff (placeMark σ p)).mpr hT
  simpa only [card_level] using relocation_finite_price_bound φ _ _ _ (nth a) (nth e) (nth z)
    (Level Q (b+1)) (Level Q (b+2)) (Level Q b) a e z u d c hc hd hza hze hclass

end Relocation
end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Wire distance is bounded by the price of a diagonal

A grouped diagonal distributes one common basis label to every recipient.
Projecting, or copying, the local basis indices restricts this tensor to any
list of recipients selected from the original placement.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped Classical

variable {H I J : Type} {K : Type*} [Fintype H] [Fintype I] [Fintype J]

omit [Fintype J] in
private theorem grouped_diagonal_coeff [CommSemiring K] (σ : I → J) (D : Type) [Fintype D] :
    ((Raw.diagonal I K D).group σ).coeff =
      pushCoeff (fun d (j : J) (_ : {i // σ i = j}) ↦ d) (fun _ : D ↦ (1 : K)) := by
  funext x
  apply Finset.sum_congr rfl
  intro d _
  change (if (fun i ↦ x (σ i) ⟨i, rfl⟩) = (fun _ ↦ d) then 1 else 0) =
    (if (fun _ _ ↦ d) = x then 1 else 0)
  congr 1
  apply propext
  constructor
  · intro hx
    funext j p
    obtain ⟨i, rfl⟩ := p
    exact (congrFun hx i).symm
  · intro hx
    funext i
    exact (congrFun (congrFun hx (σ i)) ⟨i, rfl⟩).symm

/-- A list of recipients, with repetitions allowed, receives a common label
by selecting basis indices independently at each occupied site. -/
theorem Raw.group_diagonal_restricts_of_comp [CommSemiring K] (σ : I → J) (f : H → I)
    (D : Type) [Fintype D] :
    ((diagonal H K D).group (σ ∘ f)).Restricts ((diagonal I K D).group σ) := by
  let crop (j : J) (a : {i // σ i = j} → D) (p : {h // (σ ∘ f) h = j}) : D :=
    a ⟨f p.val, p.property⟩
  have h := pushCoeff_restricts crop ((diagonal I K D).group σ).coeff
  change Crossing.IsRestriction _ _
  have he : ((diagonal H K D).group (σ ∘ f)).coeff =
      pushCoeff (fun x j ↦ crop j (x j)) ((diagonal I K D).group σ).coeff := by
    rw [grouped_diagonal_coeff, grouped_diagonal_coeff]
    erw [pushCoeff_comp]
    rfl
  rw [he]
  exact h

/-- The binary diagonal of an entire placement dominates the wire between
any two of its sites. -/
theorem rawWireDistance_le_group_diagonal [Field K] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
    {c : ℝ} (hc : 0 ≤ c) (x : I → J) (i j : I) :
    rawWireDistance φ c (x i) (x j) ≤ rawLogPrice φ c ((Raw.diagonal I K (Fin 2)).group x) := by
  have hf : x ∘ ![i, j] = ![x i, x j] := by funext k; fin_cases k <;> rfl
  simpa only [rawWireDistance, hf] using
    rawLogPrice_mono φ hc (Raw.group_diagonal_restricts_of_comp x ![i, j] (Fin 2))

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Normalized spectral evaluations on a subset of sites

A multiplicative subadditive evaluation monotone under inclusion of summands
becomes additive after taking the reciprocal diagonal power. This gives the
normalization on a subset of positive diameter in the manuscript.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Finset
open scoped NNReal

variable {A : Type*} [CommSemiring A] (v : A →* ℝ≥0) {p : ℝ} (hp : 0 < p)
  (hnat : ∀ n : ℕ, 0 < n → v (n : A) = (n : ℝ≥0) ^ p)

/-- Reciprocal diagonal power on a subset of positive diagonal price. -/
noncomputable def normalizeSpectral (p : ℝ) : A →* ℝ≥0 := (NNReal.rpowMonoidHom p⁻¹).comp v

include hp hnat in
private theorem normalizeSpectral_natCast (n : ℕ) (hn : 0 < n) :
    normalizeSpectral v p (n : A) = (n : ℝ≥0) := by
  change v (n : A) ^ p⁻¹ = _
  rw [hnat n hn, ← NNReal.rpow_mul, mul_inv_cancel₀ hp.ne', NNReal.rpow_one]

include hp hnat in
/-- The reciprocal power of a multiplicative, subadditive evaluation whose
value increases on adjoining direct summands is additive. -/
theorem normalizeSpectral_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    (hadd : ∀ x y, v (x + y) ≤ v x + v y) (hsub : ∀ x y, v x ≤ v (x + y)) (x : ι → A) :
    normalizeSpectral v p (∑ i, x i) = ∑ i, normalizeSpectral v p (x i) := by
  classical
  let w := normalizeSpectral v p
  let a := ∑ i, x i
  let b := ∑ i, w (x i)
  have hw (z : A) : w z ^ p = v z := by
    change (v z ^ p⁻¹) ^ p = v z
    rw [← NNReal.rpow_mul, inv_mul_cancel₀ hp.ne', NNReal.rpow_one]
  have hpow (m : ℕ) : v a ^ m ≤ ((m : ℝ≥0) + 1) ^ Fintype.card ι * (b ^ p)^m ∧
      b^m ≤ ((m : ℝ≥0) + 1) ^ Fintype.card ι * (w a)^m := by
    let J := (univ : Finset ι).piAntidiag m
    let t (k : ι → ℕ) : A := (Nat.multinomial univ k : A) * ∏ i, (x i)^(k i)
    have ha : a ^ m = ∑ k ∈ J, t k := Finset.sum_pow_eq_sum_piAntidiag univ x m
    have hb : b ^ m = ∑ k ∈ J, w (t k) := by
      dsimp only [b]
      rw [Finset.sum_pow_eq_sum_piAntidiag]
      apply Finset.sum_congr rfl
      intro k _
      simp only [t, map_mul, map_prod, map_pow]
      rw [show w (Nat.multinomial univ k : A) = (Nat.multinomial univ k : ℝ≥0) from
        normalizeSpectral_natCast v hp hnat _ (Nat.multinomial_pos univ k)]
    have hcard : (J.card : ℝ≥0) ≤ ((m : ℝ≥0) + 1)^Fintype.card ι := by
      exact_mod_cast degreeProfiles_card_le (ι := ι) m
    constructor
    · have hterm (k : ι → ℕ) (hk : k ∈ J) : v (t k) ≤ (b ^ p)^m := by
        rw [← hw, ← NNReal.rpow_mul_natCast, mul_comm p (m : ℝ), NNReal.rpow_natCast_mul]
        apply NNReal.rpow_le_rpow _ hp.le
        rw [hb]
        exact Finset.single_le_sum (f := fun j => w (t j)) (fun _ _ => by positivity) hk
      rw [← map_pow, ha]
      calc
        v (∑ k ∈ J, t k) ≤ ∑ k ∈ J, v (t k) :=
          Finset.le_sum_nonempty_of_subadditive v hadd (degreeProfiles_nonempty m) t
        _ ≤ ∑ _k ∈ J, (b^p)^m := sum_le_sum hterm
        _ = (J.card : ℝ≥0) * (b^p)^m := by simp
        _ ≤ _ := by gcongr
    · have hterm (k : ι → ℕ) (hk : k ∈ J) : w (t k) ≤ (w a)^m := by
        rw [← map_pow, ha, ← J.add_sum_erase t hk]
        exact NNReal.rpow_le_rpow (hsub _ _) (inv_nonneg.mpr hp.le)
      rw [hb]
      calc
        ∑ k ∈ J, w (t k) ≤ ∑ _k ∈ J, (w a)^m := sum_le_sum hterm
        _ = (J.card : ℝ≥0) * (w a)^m := by simp
        _ ≤ _ := by gcongr
  change w a = b
  apply le_antisymm
  · apply (NNReal.rpow_le_rpow_iff hp).mp
    rw [hw]
    exact nnreal_le_of_pow_le_polynomial_mul_pow _ fun m _ => (hpow m).1
  · exact nnreal_le_of_pow_le_polynomial_mul_pow _ fun m _ => (hpow m).2

include hp hnat in
/-- Normalization produces the semiring homomorphism of the restricted
spectrum when the evaluation vanishes at zero. -/
noncomputable def normalizeSpectralHom (hzero : v 0 = 0)
    (hadd : ∀ x y, v (x + y) ≤ v x + v y) (hsub : ∀ x y, v x ≤ v (x + y)) : A →+* ℝ≥0 where
  __ := normalizeSpectral v p
  map_zero' := by
    change v 0 ^ p⁻¹ = 0
    rw [hzero, NNReal.zero_rpow (inv_ne_zero hp.ne')]
  map_add' a b := by
    simpa [Fin.sum_univ_two] using normalizeSpectral_sum v hp hnat hadd hsub ![a, b]

end SpectralBooks
end LinearAlgebra
end OAI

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
# The spectral point on a noncollapsed subset of sites

For an ambient spectral point, extending tensors on the occupied sites by
scalar slots gives a multiplicative evaluation. The reciprocal power of its
binary diagonal exponent is a normalized spectral point on the occupied sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open Real
open scoped NNReal
noncomputable section

variable {S O K : Type*} [Fintype S] [Fintype O] [Nonempty S] [CommSemiring K]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (S ⊕ O) K → _ → Prop))

/-- The binary diagonal price on the occupied sites in units of the ambient price. -/
def subsetDiagonalExponent : ℝ := logb 2 (φ.val (ofRaw (Raw.supportDiagonal S O K (Fin 2))))

/-- Normalizing an ambient point on the sites `S` gives a spectral point
on the tensor semiring of `S`. -/
def normalizedSubsetPoint (hp : 0 < subsetDiagonalExponent φ) :
    normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S K → _ → Prop) := by
  let v := (normalizedSpectrum.toRingHom φ).toMonoidHom.comp (withTrivialHom (S := S) O)
  have hm : Monotone v := fun _ _ h => φ.2.2.2.2.2 _ _ (withTrivialHom_mono h)
  have hn {a b : ℕ} (_ : 0 < a) (h : a ≤ b) : v (a : TensorClass.{0} S K) ≤ v b := by
    apply hm
    rw [← ofRaw_diagonal_fin_eq_natCast S K a, ← ofRaw_diagonal_fin_eq_natCast S K b]
    exact Raw.diagonal_restricts_of_embedding S K (Fin.castLEEmb h)
  have hdiag : logb 2 (v 2) = subsetDiagonalExponent φ := congrArg (fun z => logb 2 (φ.val z))
    (withTrivialHom_natCast (S := S) (O := O) (K := K) 2)
  let F : TensorClass.{0} S K →+* ℝ≥0 := normalizeSpectralHom v hp (fun n hn' => by
    rw [← hdiag]; exact spectral_natCast_eq_rpow v hn n hn')
    ((congrArg φ.val withTrivialHom_zero).trans φ.2.1)
    (fun x y => (φ.2.2.2.2.2 _ _ (withTrivialHom_add_le x y)).trans_eq (φ.2.2.2.1 _ _))
    (fun x y => hm (by simpa only [add_zero] using add_mono (le_refl x) (zero_le_tensor y)))
  exact ⟨F, map_zero F, map_one F, map_add F, map_mul F, fun _ _ h =>
    NNReal.rpow_le_rpow (hm h) (inv_nonneg.mpr hp.le)⟩

theorem normalizedSubsetPoint_apply (hp : 0 < subsetDiagonalExponent φ) (X : TensorClass.{0} S K) :
    (normalizedSubsetPoint φ hp).val X =
      φ.val (withTrivialHom O X) ^ (subsetDiagonalExponent φ)⁻¹ := rfl

/-- The ambient price pulled back to `S` is the price of the binary diagonal
on `S` times the logarithm of the normalized subset point. -/
theorem normalizedSubsetPoint_price (hp : 0 < subsetDiagonalExponent φ)
    (X : TensorClass.{0} S K) (c : ℝ) :
    c * logb 2 (φ.val (withTrivialHom O X)) =
      (c * subsetDiagonalExponent φ) * logb 2 ((normalizedSubsetPoint φ hp).val X) := by
  rw [normalizedSubsetPoint_apply, NNReal.coe_rpow]
  by_cases hz : φ.val (withTrivialHom O X) = 0
  · simp [hz, Real.zero_rpow (inv_ne_zero hp.ne')]
  have hpos : 0 < (φ.val (withTrivialHom O X) : ℝ) := by
    exact_mod_cast (pos_iff_ne_zero.mpr hz)
  rw [Real.logb_rpow_eq_mul_logb_of_pos hpos]
  field_simp

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Normalization of prices along finite placements

Append a scalar leg at each ambient site. The resulting placement is surjective,
so grouping pulls the ambient spectral point back to the enlarged set of sites.
Normalizing on the original sites expresses every placed price in terms of the
price of the placed binary diagonal.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section

variable {I J : Type} {F : Type*} [Fintype I] [Fintype J] [Field F]

/-- Scalar legs appended before grouping contribute one basis choice at each site. -/
theorem Raw.group_withTrivial_equivalent (σ : I → J) (T : Raw.{0} I F) :
    ((T.withTrivial J).group (Sum.elim σ id)).Equivalent (T.group σ) := by
  let e (j : J) : (((T.withTrivial J).group (Sum.elim σ id)).Leg j) ≃ (T.group σ).Leg j :=
    { toFun := fun x i => x ⟨.inl i.val, i.property⟩
      invFun := fun y i => match i with
        | ⟨.inl k, h⟩ => y ⟨k, h⟩
        | ⟨.inr _, _⟩ => PUnit.unit
      left_inv := by
        intro x
        funext i
        rcases i with ⟨k | k, h⟩ <;> rfl
      right_inv := fun _ => rfl }
  exact Raw.reindex_equivalent e (fun _ => rfl)

variable [Nontrivial I] [Nonempty J]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J F → _ → Prop))

/-- Restricting the price to a finite placement gives a single normalized point
on the original sites, scaled by the price of the placed binary diagonal. -/
theorem rawLogPrice_group_placement (σ : I → J) (c : ℝ) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → Prop),
      ∀ T : Raw.{0} I F, rawLogPrice φ c (T.group σ) =
        rawLogPrice φ c ((Raw.diagonal I F (Fin 2)).group σ) *
          Real.logb 2 (ψ.val (ofRaw T) : ℝ) := by
  let f : I ⊕ J → J := Sum.elim σ id
  have hf : Function.Surjective f := fun j => ⟨Sum.inr j, rfl⟩
  let χ := groupSpectralPoint f hf φ
  have eval (T : Raw.{0} I F) :
      χ.val (withTrivialHom J (ofRaw T)) = φ.val (ofRaw (T.group σ)) :=
    congrArg φ.val (ofRaw_eq_iff.mpr (Raw.group_withTrivial_equivalent σ T))
  have hd : c * subsetDiagonalExponent χ =
      rawLogPrice φ c ((Raw.diagonal I F (Fin 2)).group σ) :=
    congrArg (fun z : NNReal => c * Real.logb 2 (z : ℝ)) (eval (Raw.diagonal I F (Fin 2)))
  have hp : 0 ≤ subsetDiagonalExponent χ := by
    simpa only [rawLogPrice, one_mul, subsetDiagonalExponent] using
      rawLogPrice_nonneg χ (c := 1) (by norm_num) (Raw.supportDiagonal I J F (Fin 2))
  rcases hp.eq_or_lt with hz | hpos
  · obtain ⟨ψ, hψ⟩ := spectrum_nonempty I F
    refine ⟨⟨ψ, hψ⟩, fun T => ?_⟩
    rw [← hd, ← hz, mul_zero, zero_mul, rawLogPrice, ← eval]
    rw [subset_log_price_eq_zero_of_diagonal χ hz.symm, mul_zero]
  · refine ⟨normalizedSubsetPoint χ hpos, fun T => ?_⟩
    rw [← hd, rawLogPrice, ← eval]
    exact normalizedSubsetPoint_price χ hpos (ofRaw T) c

/-- The normalization formula for an embedded finite set of sites. -/
theorem rawLogPrice_group_embedding (e : I ↪ J) (c : ℝ) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → Prop),
      ∀ T : Raw.{0} I F, rawLogPrice φ c (T.group e) =
        rawLogPrice φ c ((Raw.diagonal I F (Fin 2)).group e) *
          Real.logb 2 (ψ.val (ofRaw T) : ℝ) :=
  rawLogPrice_group_placement φ e c

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Removing zero distances from spectral placements

The transport inequality makes finite tensor prices independent of the choice
of representatives of points of the metric separation quotient.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SpectralPlacementPrices

open SiteTensor

variable {X K : Type*} [PseudoMetricSpace X] [Field K]

noncomputable def representative (x : SeparationQuotient X) : X :=
  (SeparationQuotient.surjective_mk x).choose

private theorem mk_representative (x : SeparationQuotient X) :
    SeparationQuotient.mk (representative x) = x :=
  (SeparationQuotient.surjective_mk x).choose_spec

theorem isometry_representative : Isometry (representative (X := X)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← SeparationQuotient.dist_mk, mk_representative, mk_representative]

/-- Every pseudometric spectral placement descends to the metric quotient. -/
noncomputable def separationQuotient (P : SpectralPlacementPrices K X) :
    SpectralPlacementPrices K (SeparationQuotient X) :=
  P.pullback representative isometry_representative

/-- The quotient projection preserves the price of every finite placed tensor. -/
theorem separationQuotient_price (P : SpectralPlacementPrices K X)
    {I : Type} [Fintype I] (T : Raw.{0} I K) (x : I → X) :
    P.separationQuotient.price T (SeparationQuotient.mk ∘ x) = P.price T x := by
  let y := representative ∘ SeparationQuotient.mk ∘ x
  have hdist (i : I) : dist (y i) (x i) = 0 := by
    change dist (representative _) _ = 0
    rw [← SeparationQuotient.dist_mk, mk_representative]
    exact dist_self _
  have h := P.transport T y x
  change P.price T y = P.price T x
  simpa [hdist] using h

end SpectralPlacementPrices

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # A finite spectral price as a metric spectral space

The distance of two sites is the price of their binary wire. After quotienting
by distance zero, the metric space still realizes every original tensor price,
including placements with repeated sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section

open scoped NNReal
variable {J : Type} [Fintype J] [Nonempty J] {K : Type*} [Field K]
  (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop))
  (c : ℝ) (hc : 0 ≤ c)

/-- Binary wire distance gives a pseudometric on the original sites. -/
@[instance_reducible] def wirePseudoMetric : PseudoMetricSpace J where
  dist := rawWireDistance φ c
  dist_self := rawWireDistance_self φ c hc
  dist_comm := rawWireDistance_symm φ c
  dist_triangle := rawWireDistance_triangle φ c hc

/-- On the finite set of sites the price of each placement is the price of
the tensor obtained by grouping its indices. -/
def finitePlacementPrices : letI := wirePseudoMetric φ c hc; SpectralPlacementPrices K J := by
  letI := wirePseudoMetric φ c hc
  refine {
    price := fun T x => rawLogPrice φ c (T.group x)
    zero_tensor := fun T h x => rawLogPrice_zero φ c _ (by
      exact funext fun y => congrFun h _)
    collapsed := fun T s => rawLogPrice_const φ c hc T s
    group := fun T σ x => ?_
    wire := fun x => ?_
    transport := fun T x y => ?_
    dist_le_diagonal := fun x i j => rawWireDistance_le_group_diagonal φ hc x i j
    normalized := fun e => ?_
  }
  · unfold rawLogPrice
    rw [ofRaw_eq_iff.mpr (Raw.group_group_equivalent T σ x)]
  · show rawLogPrice φ c ((Raw.diagonal (Fin 2) K (Fin 2)).group x) =
      rawLogPrice φ c ((Raw.diagonal (Fin 2) K (Fin 2)).group ![x 0, x 1])
    have h : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
    rw [h]
  · rw [Real.dist_eq]
    exact rawLogPrice_transport φ c hc T x y
  · obtain ⟨ψ, hψ⟩ := rawLogPrice_group_embedding φ e c
    exact ⟨ψ, fun T _ => hψ T⟩

include hc in
/-- Every finite spectral price over the field has a metric realization over
that same field, preserving all placed tensor prices and the binary wire distances. -/
theorem exists_metric_price_realization :
    ∃ (X : Type) (_ : MetricSpace X) (P : SpectralPlacementPrices K X) (ι : J → X),
      Function.Surjective ι ∧
      (∀ s t, dist (ι s) (ι t) = rawWireDistance φ c s t) ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → J),
        P.price T (ι ∘ p) = rawLogPrice φ c (T.group p) := by
  let := wirePseudoMetric φ c hc
  let P := finitePlacementPrices φ c hc
  refine ⟨SeparationQuotient J, inferInstance, P.separationQuotient,
    SeparationQuotient.mk, SeparationQuotient.surjective_mk, SeparationQuotient.dist_mk, ?_⟩
  intro I _ T p
  exact P.separationQuotient_price T p

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Placed tensors in the two-endpoint coupling proof

A wire split keeps the first mark free and appends an exterior column and row
at fixed sites. Keeping the other free index among the background legs allows
one tensor to be evaluated at all four choices of the two endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SiteTensor.Relocation

/-- A nonzero node of the binary-wire splitting argument. Both marks can
be moved independently. The offset is the cost of exterior wires added by
earlier splits. -/
structure WireNode (K : Type*) [Field K] (J : Type) (Q : ℕ) where
  I : Type
  [finiteI : Fintype I]
  A : I → Type
  [finiteA : ∀ i, Fintype (A i)]
  other : I
  site : I → J
  T : (∀ i, A i) → Fin Q → K
  nonzero : (marked A (Fin Q) T).coeff ≠ 0
  offset : ℝ

attribute [instance] WireNode.finiteI WireNode.finiteA

namespace WireNode

variable {K : Type*} [Field K] {J : Type} [Fintype J] [Nonempty J] {Q : ℕ}

def cost (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ)
    (N : WireNode K J Q) (p v : J) : ℝ :=
  rawLogPrice φ c ((marked N.A (Fin Q) N.T).group
    (placeMark (Function.update N.site N.other v) p)) - N.offset

end WireNode
end SiteTensor.Relocation

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Iterating finite midpoint extensions of spectral spaces

Starting from one-point extensions preserving all old prices, insert
midpoints for every pair of sites in a finite configuration. Iterating
these finite enlargements gives a countable system of spectral spaces.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

section

open SiteTensor

variable {K : Type*} [Field K]

/-- An isometry that preserves the price of every finite placement. -/
structure PriceEmbedding {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (P : SpectralPlacementPrices K X) (Q : SpectralPlacementPrices K Y) where
  map : X → Y
  isometry : Isometry map
  price {I : Type} [Fintype I] (T : Raw.{0} I K) (p : I → X) :
    Q.price T (map ∘ p) = P.price T p

namespace PriceEmbedding

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  {P : SpectralPlacementPrices K X} {Q : SpectralPlacementPrices K Y}
  {R : SpectralPlacementPrices K Z}

/-- Identity price embedding. -/
def refl (P : SpectralPlacementPrices K X) : PriceEmbedding P P :=
  ⟨id, isometry_id, fun _ _ ↦ rfl⟩

/-- Successive price-preserving embeddings. -/
def trans (f : PriceEmbedding P Q) (g : PriceEmbedding Q R) : PriceEmbedding P R :=
  ⟨g.map ∘ f.map, g.isometry.comp f.isometry, fun T p ↦
    (g.price T (f.map ∘ p)).trans (f.price T p)⟩

end PriceEmbedding

/-- The two distances prescribing an exact midpoint. -/
def IsWireMidpoint {X : Type*} [PseudoMetricSpace X] (a b m : X) : Prop :=
  dist a m = dist a b / 2 ∧ dist b m = dist a b / 2

theorem IsWireMidpoint.map {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {a b m : X} (h : IsWireMidpoint a b m) {f : X → Y} (hf : Isometry f) :
    IsWireMidpoint (f a) (f b) (f m) := by
  simpa only [IsWireMidpoint, hf.dist_eq] using h

/-- Finite metric realizations of spectral prices over the fixed field. -/
structure FinitePriceSpace (K : Type*) [Field K] where
  carrier : Type
  metric : MetricSpace carrier
  finite : Finite carrier
  prices : @SpectralPlacementPrices K _ carrier metric.toPseudoMetricSpace

attribute [instance] FinitePriceSpace.metric FinitePriceSpace.finite

/-- Finite one-new-party interpolation in a metric realization. -/
def HasFiniteMidpointExtensions (K : Type*) [Field K] : Prop :=
  ∀ (A : FinitePriceSpace K) (a b : A.carrier), ∃ (B : FinitePriceSpace K)
    (f : PriceEmbedding A.prices B.prices) (m : B.carrier), IsWireMidpoint (f.map a) (f.map b) m

private theorem insert_finite_midpoints (h : HasFiniteMidpointExtensions K) (A : FinitePriceSpace K)
    (s : Finset (A.carrier × A.carrier)) :
    ∃ (B : FinitePriceSpace K) (f : PriceEmbedding A.prices B.prices),
      ∀ p ∈ s, ∃ m, IsWireMidpoint (f.map p.1) (f.map p.2) m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨A, PriceEmbedding.refl _, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨B, f, hs⟩ := ih
    obtain ⟨C, g, m, hm⟩ := h B (f.map p.1) (f.map p.2)
    refine ⟨C, f.trans g, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨m, hm⟩
    obtain ⟨n, hn⟩ := hs q hq
    exact ⟨g.map n, hn.map g.isometry⟩

/-- One finite enlargement inserts midpoints for every pair of old sites. -/
theorem HasFiniteMidpointExtensions.all_pairs (h : HasFiniteMidpointExtensions K)
    (A : FinitePriceSpace K) :
    ∃ (B : FinitePriceSpace K) (f : PriceEmbedding A.prices B.prices),
      ∀ a b, ∃ m, IsWireMidpoint (f.map a) (f.map b) m := by
  classical
  let := Fintype.ofFinite A.carrier
  obtain ⟨B, f, hf⟩ := insert_finite_midpoints h A Finset.univ
  exact ⟨B, f, fun a b ↦ hf (a,b) (Finset.mem_univ _)⟩

/-- A sequence in which the next finite spectral space realizes all midpoints
of the previous one. -/
structure MidpointTower (K : Type*) [Field K] where
  stage : ℕ → FinitePriceSpace K
  step n : PriceEmbedding (stage n).prices (stage (n + 1)).prices
  midpoint n (a b : (stage n).carrier) :
    ∃ m, IsWireMidpoint ((step n).map a) ((step n).map b) m

/-- Any finite spectral space starts a midpoint tower. -/
theorem HasFiniteMidpointExtensions.tower (h : HasFiniteMidpointExtensions K)
    (A : FinitePriceSpace K) :
    ∃ T : MidpointTower K, Nonempty (PriceEmbedding A.prices (T.stage 0).prices) := by
  classical
  choose next embed mid using h.all_pairs
  let stage : ℕ → FinitePriceSpace K := Nat.rec A (fun _ B ↦ next B)
  let T : MidpointTower K := ⟨stage, fun n ↦ embed (stage n), fun n ↦ mid (stage n)⟩
  exact ⟨T, ⟨PriceEmbedding.refl _⟩⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI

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
# Old tensor prices after contracting a new party

A covector on the extra party contracts an enlarged tensor to the old sites.
Taking the supremum of the old prices over all covectors gives a monotone
cost on restriction classes, including for covectors on grouped wire copies.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical
noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

namespace Raw

/-- Contract the party indexed by `none` against a covector. -/
def contractNew (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) : Raw.{v} I K where
  Leg i := T.Leg (some i)
  finiteLeg _ := inferInstance
  coeff a := ∑ b, ξ b * T.coeff (Equiv.piOptionEquivProd.symm (b,a))

omit [Nonempty I] in
/-- A restriction on the enlarged site set pulls the new covector back by the
transpose of the new site's local map. The old sites keep their local maps. -/
theorem contractNew_restricts {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y)
    (ξ : X.Leg none → K) : ∃ η : Y.Leg none → K, (X.contractNew ξ).Restricts (Y.contractNew η) := by
  classical
  let : DecidableEq (Option I) := fun _ _ ↦ Classical.propDecidable _
  obtain ⟨M, hm⟩ := h
  let η (b : Y.Leg none) := ∑ c, ξ c * M none c b
  refine ⟨η, fun i ↦ M (some i), ?_⟩
  intro (x : ∀ i, X.Leg (some i))
  change (∑ c, ξ c * X.coeff (Equiv.piOptionEquivProd.symm (c,x))) =
    ∑ a, (∑ b, η b * Y.coeff (Equiv.piOptionEquivProd.symm (b,a))) * _
  have he (c : X.Leg none) (x : ∀ i, X.Leg (some i)) :
      X.coeff (Equiv.piOptionEquivProd.symm (c,x)) =
        ∑ b, ∑ a, Y.coeff (Equiv.piOptionEquivProd.symm (b,a)) *
          (M none c b * ∏ i, M (some i) (x i) (a i)) := by
    rw [hm, ← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Equiv.piOptionEquivProd (β := Y.Leg))
    intro y
    rw [Equiv.symm_apply_apply, Fintype.prod_option]
    rfl
  simp_rw [he]
  simp only [η, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ ?_
  dsimp [Equiv.piOptionEquivProd]
  ring

end Raw

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

/-- The old log price of the most expensive contraction, as a supremum. -/
def contractionPrice (T : Raw.{v} (Option I) K) : ℝ :=
  ⨆ ξ : T.Leg none → K, rawLogPrice φ 1 (T.contractNew ξ)

private theorem contraction_bdd (T : Raw.{v} (Option I) K) :
    BddAbove (Set.range fun ξ : T.Leg none → K ↦ rawLogPrice φ 1 (T.contractNew ξ)) := by
  classical
  let d := Fintype.card (∀ i, T.Leg (some i))
  refine ⟨rawLogPrice φ 1 (Raw.diagonal I K (ULift.{v} (Fin d))), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact rawLogPrice_mono φ zero_le_one ((T.contractNew ξ).restricts_diagonal I)

theorem le_contractionPrice (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) :
    rawLogPrice φ 1 (T.contractNew ξ) ≤ contractionPrice φ T := le_ciSup (contraction_bdd φ T) ξ

theorem contractionPrice_mono {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y) :
    contractionPrice φ X ≤ contractionPrice φ Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := Raw.contractNew_restricts h ξ
  exact (rawLogPrice_mono φ zero_le_one hη).trans (le_contractionPrice φ Y η)

theorem contractionPrice_nonneg (T : Raw.{v} (Option I) K) : 0 ≤ contractionPrice φ T :=
  (rawLogPrice_nonneg φ zero_le_one _).trans (le_contractionPrice φ T 0)

omit [Fintype I] [Nonempty I] in
@[simp] theorem contractNew_coeff_sum {T : Raw.{v} (Option I) K} {L : ℕ}
    (ξ : T.Leg none → K) (Z : Fin L → (∀ i, T.Leg i) → K)
    (hs : T.coeff = ∑ l, Z l) :
    (T.contractNew ξ).coeff = ∑ l, (({T with coeff := Z l} : Raw _ K).contractNew ξ).coeff := by
  funext (a : ∀ i, T.Leg (some i))
  change (∑ b, ξ b * T.coeff (Equiv.piOptionEquivProd.symm (b,a))) = _
  simp only [hs, Finset.sum_apply, Finset.mul_sum, Raw.contractNew]
  rw [Finset.sum_comm]
  exact (Finset.sum_apply a Finset.univ (fun l : Fin L ↦ fun y : (∀ i, T.Leg (some i)) ↦ ∑ b, ξ b * Z l (Equiv.piOptionEquivProd.symm (b,y)))).symm

/-- The contraction estimate is independent of the tensor representative. -/
def classContractionPrice (X : TensorClass.{v} (Option I) K) : ℝ :=
  Quotient.liftOn X (contractionPrice φ) fun _ _ h ↦
    le_antisymm (contractionPrice_mono φ h.1) (contractionPrice_mono φ h.2)

theorem classContractionPrice_mono {X Y : TensorClass.{v} (Option I) K} (h : X ≤ Y) :
    classContractionPrice φ X ≤ classContractionPrice φ Y := by
  induction X, Y using Quotient.inductionOn₂ with | _ X Y =>
    exact contractionPrice_mono φ h

/-- One already-chosen summand realizes the largest contraction supremum.
Every covector bounds the price of the contracted sum by that supremum and
the cost of the summand tag, so the same holds after maximizing in the covector. -/
theorem classContractionPrice_ordinary_sum
    (X : NonzeroProduct.{v} (Option I) K) (L : ℕ) (Z : Fin L → NonzeroProduct.{v} (Option I) K)
    (h : ClassOrdinarySum X L Z) :
    ∃ l, classContractionPrice φ (classOfProduct X) ≤
      classContractionPrice φ (classOfProduct (Z l)) + Real.logb 2 L := by
  classical
  obtain ⟨T, z, hT, hsum, hz⟩ := h
  have hL : 0 < L := by
    by_contra! hL
    obtain rfl : L = 0 := Nat.eq_zero_of_le_zero hL
    exact X.toMul.property (hT.symm.trans ((ofRaw_eq_zero_iff T).mpr (by simpa using hsum)))
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max (fun l ↦ classContractionPrice φ (classOfProduct (Z l)))
  refine ⟨j, ?_⟩
  rw [← hT]
  change contractionPrice φ T ≤ _
  apply ciSup_le
  intro ξ
  have hh := contractNew_coeff_sum ξ z hsum
  by_cases he : (T.contractNew ξ).coeff = 0
  · rw [rawLogPrice_zero φ 1 _ he, ← hz j]
    exact add_nonneg (contractionPrice_nonneg φ _) (Real.logb_nonneg (by norm_num)
      (by exact_mod_cast hL : (1 : ℝ) ≤ L))
  let zz (l : Fin L) := ({T with coeff := z l} : Raw _ K).contractNew ξ
  let C (l : Fin L) : (∀ i, T.Leg (some i)) → K := (zz l).coeff
  change (T.contractNew ξ).coeff = ∑ l, C l at hh
  obtain ⟨l, _, hp⟩ := ordinary_sum_logb_le φ C (hh ▸ he) zero_le_one
  have hprice : rawLogPrice φ 1 (T.contractNew ξ) ≤ rawLogPrice φ 1 (zz l) + Real.logb 2 L := by
    have heq := congrArg (coeffValue φ (A := fun i => T.Leg (some i))) hh
    simp only [← heq, Fintype.card_fin, one_mul] at hp
    simpa [rawLogPrice, coeffValue, ofCoeffs, C, zz, Raw.contractNew] using hp
  refine hprice.trans (add_le_add_left (?_ : rawLogPrice φ 1 (zz l) ≤ _) _)
  exact (le_contractionPrice φ {T with coeff := z l} ξ).trans (by
    change classContractionPrice φ (ofRaw _) ≤ _
    rw [hz]
    exact hj l)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # A pair of wires meeting at one new party

A covector at the new party has one entry for each pair of endpoint labels.
Contracting the two wires reads that entry at the two old endpoints.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical
noncomputable section

namespace SiteTensor.Raw

variable {I : Type*} (K : Type*) [Field K]

/-- The new party holds both labels, and each old endpoint holds its own label. -/
def newStar (a b : I) (A B : Type) [Fintype A] [Fintype B] : Raw.{0} (Option I) K where
  Leg := Option.rec (A × B) (fun i ↦ (i = a → A) × (i = b → B))
  finiteLeg := Option.rec (inferInstanceAs (Fintype (A × B))) (fun i ↦
    Fintype.ofFinite ((i = a → A) × (i = b → B)))
  coeff x := (if (x none).1 = (x (some a)).1 rfl then 1 else 0) *
    (if (x none).2 = (x (some b)).2 rfl then 1 else 0)

/-- Contracting the common end of the two wires gives the matrix of the covector. -/
theorem contractNew_newStar_coeff [Fintype I] (a b : I) (A B : Type) [Fintype A] [Fintype B]
    (ξ : A × B → K) (x : ∀ i, (i = a → A) × (i = b → B)) :
    ((newStar K a b A B).contractNew ξ).coeff x = ξ ((x a).1 rfl, (x b).2 rfl) := by
  change (∑ s : A × B, ξ s * ((if s.1 = (x a).1 rfl then 1 else 0) *
    (if s.2 = (x b).2 rfl then 1 else 0))) = _
  rw [Fintype.sum_prod_type]
  simp [mul_ite]

end SiteTensor.Raw

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Factoring the two wires incident to a new party -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical

namespace SiteTensor

variable {I : Type*} (K : Type*) [Field K]

private abbrev wireFiber (a : I) (s : Option I) :=
  {j : Fin 2 // ![none, some a] j = s}

private theorem wireFiber_ext (a : I) (s : Option I) (u v : wireFiber a s) : u = v := by
  apply Subtype.ext
  have h := u.property.trans v.property.symm
  rcases u with ⟨u, _⟩
  rcases v with ⟨v, _⟩
  fin_cases u <;> fin_cases v <;> simp_all

private theorem wireFiber_eq {a i : I} (j : wireFiber a (some i)) : i = a := by
  obtain ⟨j, h⟩ := j
  fin_cases j <;> simp_all

private def newLegEquiv (a : I) (A : Type) (s : Option I) :
    Option.rec A (fun i ↦ i = a → A) s ≃ (wireFiber a s → A) :=
  match s with
  | none =>
    { toFun := fun x _ ↦ x
      invFun := fun f ↦ f ⟨0, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun j ↦ congrArg f (wireFiber_ext _ _ _ j) }
  | some i =>
    { toFun := fun f j ↦ f (wireFiber_eq j)
      invFun := fun g hi ↦ g ⟨1, by subst i; rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun j ↦ congrArg f (wireFiber_ext _ _ _ j) }

private theorem twoDiagonal_coeff (A : Type) [Fintype A] (x : Fin 2 → A) :
    (Raw.diagonal (Fin 2) K A).coeff x = if x 0 = x 1 then 1 else 0 := by
  rw [Raw.diagonal_coeff_at (1 : Fin 2)]
  simp [Fin.forall_fin_two]

/-- Pairing the labels at the common new party and at each old party gives
the product of the independently grouped endpoint wires. -/
theorem ofRaw_newStar [Fintype I] (a b : I) (A B : Type) [Fintype A] [Fintype B] :
    ofRaw (Raw.newStar K a b A B) =
      ofRaw ((Raw.diagonal (Fin 2) K A).group ![none, some a]) *
      ofRaw ((Raw.diagonal (Fin 2) K B).group ![none, some b]) := by
  let W (i : I) (D : Type) [Fintype D] := (Raw.diagonal (Fin 2) K D).group ![none, some i]
  let e (s : Option I) : (Raw.newStar K a b A B).Leg s ≃ ((W a A).mul (W b B)).Leg s :=
    match s with
    | none => (newLegEquiv a A none).prodCongr (newLegEquiv b B none)
    | some i => (newLegEquiv a A (some i)).prodCongr (newLegEquiv b B (some i))
  rw [← ofRaw_mul]
  apply ofRaw_eq_iff.mpr (Raw.reindex_equivalent e ?_)
  intro x
  let u (j : Fin 2) : A := (e (![none, some a] j) (x _)).1 ⟨j, rfl⟩
  let v (j : Fin 2) : B := (e (![none, some b] j) (x _)).2 ⟨j, rfl⟩
  change _ = (Raw.diagonal (Fin 2) K A).coeff u * (Raw.diagonal (Fin 2) K B).coeff v
  rw [twoDiagonal_coeff K A u, twoDiagonal_coeff K B v]
  rfl

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Powers of placed diagonals

A diagonal whose common label consists of an `n`-tuple of symbols is a
product of `n` single-symbol diagonals, at every placement of its slots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I] [Nonempty I]
variable (K : Type*) [CommSemiring K] (σ : A → I)


/-- The same power identity with the symbols presented as a word of length `n`. -/
theorem ofRaw_group_diagonal_fun_fin (D : Type) [Fintype D] (n : ℕ) :
    ofRaw ((Raw.diagonal A K (Fin n → D)).group σ) =
      ofRaw ((Raw.diagonal A K D).group σ) ^ n := by
  change groupMulHom σ (ofRaw (Raw.diagonal A K (Fin n → D))) =
    groupMulHom σ (ofRaw (Raw.diagonal A K D)) ^ n
  rw [ofRaw_diagonal_eq_natCast, ofRaw_diagonal_eq_natCast, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, map_pow]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # A spectral point from absence of additive compression

We apply the compact state-space construction with a zero detector. The
resulting multiplicative state takes nonnegative real values, so it defines a
point of the normalized spectrum.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.AuxiliarySeparation

/-- A bounded Strassen preorder which cannot absorb a positive scalar into an
additive catalyst admits a normalized monotone semiring homomorphism. -/
theorem spectralPoint_of_no_compression {S : Type*} [CommSemiring S] [Preorder S]
    (R : S → ℕ) (hzero : ∀ x : S, 0 ≤ x) (hbound : ∀ x : S, x ≤ (R x : S))
    (hadd : ∀ a b c d : S, a ≤ b → c ≤ d → a + c ≤ b + d)
    (hmul : ∀ z a b : S, a ≤ b → z * a ≤ z * b)
    (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    (hno : ∀ (D : S) (m : ℕ), 0 < m → ¬ D + (m : S) ≤ D) :
    (normalizedSpectrum ((· ≤ ·) : S → S → Prop)).Nonempty := by
  have hstates := normalizedStates_nonempty_of_no_catalyst R 0 0 hzero hbound hadd
    (fun D s m hm => by simpa only [Nat.cast_zero, zero_mul, add_zero] using hno D m hm)
  have hdom (z x : S) : z * x ≤ (R x : S) * z :=
    (hmul z _ _ (hbound x)).trans_eq (mul_comm _ _)
  obtain ⟨f, hf, hfbound, _⟩ :=
    exists_monotone_semiringHom_of_normalizedStates R 0 0 hunit hmul hdom (by simpa only [Nat.cast_zero] using hstates)
  refine ⟨fun x => ⟨f x, (hfbound x).1⟩, ?_⟩
  exact ⟨Subtype.ext (map_zero f), Subtype.ext (map_one f),
    fun x y => Subtype.ext (map_add f x y), fun x y => Subtype.ext (map_mul f x y),
    fun _ _ h => hf h⟩

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Bounding one tensor by copies of a nonzero tensor

A finite upper bound for tensor rank and a restriction to the unit from any
nonzero tensor give Strassen's boundedness condition for the restriction order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v

variable {I K : Type*} [Fintype I] [Nonempty I]

instance [CommSemiring K] : IsOrderedAddMonoid (TensorClass.{v} I K) where
  add_le_add_left _ _ h _ := add_mono h le_rfl

instance [CommSemiring K] : IsOrderedMonoid (TensorClass.{v} I K) where
  mul_le_mul_left _ _ h _ := mul_mono h le_rfl

variable [Field K]



end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-!
# Strict spectral comparison over every field

Adjoin the comparison `y ≤ x` to the restriction order. A normalized spectral
point for the enlarged order would contradict the strict price gap. The state
existence theorem therefore supplies a compression in that order, which pays
for the tensor powers in the original order.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped NNReal

/-- Strict separation by all spectral points forces one uniform comparison for
all positive powers. Boundedness by naturals and the unit lower bound on
nonzero elements are the rank hypotheses in Strassen's restriction semiring. -/
theorem powerComparison_of_spectral_lt {S : Type*} [CommSemiring S] [Preorder S]
    [IsOrderedAddMonoid S] [IsOrderedMonoid S] (hzero : ∀ z : S, 0 ≤ z)
    (hbound : ∀ z : S, ∃ n : ℕ, z ≤ (n : S)) (hunit : ∀ z : S, z ≠ 0 → 1 ≤ z)
    {x y : S} (hy : y ≠ 0)
    (hgap : ∀ f : normalizedSpectrum ((· ≤ ·) : S → S → Prop), f.val x < f.val y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → x ^ n ≤ C • y ^ n := by
  classical
  by_contra hnone
  let R (a : S) : ℕ := (hbound a).choose
  have hno (D : S) (m : ℕ) (hm : 0 < m) : ¬ TradeLE x y (D + m) D :=
    fun h => hnone (powerComparison_of_tradeCompression hzero hbound (hunit y hy) hm h)
  obtain ⟨f, hf⟩ := @spectralPoint_of_no_compression S _ (tradePreorder x y) R
    (fun a => TradeLE.of_le (hzero a)) (fun a => TradeLE.of_le (hbound a).choose_spec)
    (fun _ _ _ _ h g => TradeLE.add h g) (fun z _ _ h => TradeLE.mul_left z h)
    (fun z hz => TradeLE.of_le (hunit z hz)) hno
  have point : f ∈ normalizedSpectrum ((· ≤ ·) : S → S → Prop) :=
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, fun a b h => hf.2.2.2.2 a b (TradeLE.of_le h)⟩
  exact (hgap ⟨f, point⟩).not_ge (hf.2.2.2.2 y x (TradeLE.reversed x y))

namespace SiteTensor

universe v
variable (I K : Type*) [Fintype I] [Nonempty I] [Field K]

/-- Strict comparison in Proposition 2.1, for local linear restriction of
actual finite tensors, over the given ground field. -/
theorem strictSpectralComparison : StrictSpectralComparison.{v} I K :=
  fun _ _ _ hy hgap => powerComparison_of_spectral_lt zero_le_tensor exists_le_natCast
    (fun _ => one_le_of_ne_zero) hy hgap

/-- The finite-family ordinary-sum expansion now has no external
strict-comparison hypothesis. -/
theorem expandedStrictComparison :
    ExpandedStrictComparison (Set.range (logPoint.{v} (I := I) (K := K)))
      (fun x y => classOfProduct x ≤ classOfProduct y) ClassOrdinarySum :=
  expandedStrictComparison_of_strict (strictSpectralComparison I K)

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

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
# Selecting a normalized spectral point in a one-party extension

In the finite interpolation argument of the circuit dichotomy, a monomial
specifies old tensors and wires to a newly added party. Its prescribed log
value bounds the old log prices after contraction at that party. The bound is
sharp on the submonoid where the two wire multiplicities agree. This file
proves the separation step. The same spectral point realizes all the sharp
bounds and simultaneously respects the upper bounds on the other monomials.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open scoped BigOperators NNReal
noncomputable section

section

variable {M T : Type*} [AddCommMonoid M] [AddCommMonoid T]

/-- Pull expanded strict comparison back to formal products of generators.
The ordinary summands live in the target format and are bounded by local
linear images of the indicated products. -/
private theorem comparison_on_generators
    {E : Type*} (F : E → T →+ ℝ) (eval : M →+ T)
    {res : T → T → Prop} {ordinary : T → (L : ℕ) → (Fin L → T) → Prop}
    (h : ExpandedStrictComparison (Set.range F) res ordinary) :
    ExpandedStrictComparison (Set.range fun f ↦ (F f).comp eval) Eq
      (fun x L y ↦ ∃ z : Fin L → T, ordinary (eval x) L z ∧ ∀ l, res (z l) (eval (y l))) := by
  intro J x y hj cover
  obtain ⟨k, hk, hi⟩ := h (eval x) (eval ∘ y) hj (by
    rintro _ ⟨f,rfl⟩
    exact cover _ ⟨f, rfl⟩)
  refine ⟨k, hk, fun n hn ↦ ?_⟩
  obtain ⟨L, hL, hcount, z, hsum, words⟩ := hi n hn
  choose w hw using words
  refine ⟨L, hL, hcount, fun l ↦ ∑ t, y (w l t), ?_, fun l ↦ ⟨w l, rfl⟩⟩
  exact ⟨z, by simpa using hsum, fun l ↦ by simpa using hw l⟩

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nontrivial I] [Field K]

/-- Spectral interpolation from the contraction estimates. The hypothesis on
`cost` for ordinary sums is the old spectral point's direct-sum bound after
contracting the new party. In the interval interpolation application, `G`
contains the old tensors, the full diagonal, and the balanced two-wire supply. -/
theorem spectral_extension_of_contraction_bounds
    (eval : M →+ NonzeroProduct.{v} I K) (target : M →+ ℝ) (G : AddSubmonoid M)
    (cost : NonzeroProduct.{v} I K → ℝ)
    (hmono : ∀ {x y}, classOfProduct x ≤ classOfProduct y → cost x ≤ cost y)
    (upper : ∀ x, cost (eval x) ≤ target x)
    (sharp : ∀ x ∈ G, target x ≤ cost (eval x))
    (nneg : ∀ x, 0 ≤ target x)
    (cost_sum : ∀ (x L z), ClassOrdinarySum x L z →
      ∃ l, cost x ≤ cost (z l) + Real.logb 2 L)
    (u : M) (hu : u ∈ G) (h1 : target u = 1)
    (hu1 : ∀ f, logPoint.{v} (I := I) (K := K) f (eval u) = 1) :
    ∃ f, (∀ x, logPoint.{v} (I := I) (K := K) f (eval x) ≤ target x) ∧
      ∀ x ∈ G, logPoint f (eval x) = target x := by
  classical
  let E := normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop)
  let : CompactSpace E := isCompact_iff_compactSpace.mp isCompact_spectrum
  let : Nonempty E := (spectrum_nonempty.{v} I K).to_subtype
  let F (f : E) : M →+ ℝ := (logPoint f).comp eval
  have cont (x : M) : Continuous (fun f ↦ F f x) :=
    continuous_spectralLogHom unit_le_nonzeroClass (eval x)
  have pos (f : E) (x : M) : 0 ≤ F f x := spectralLogHom_nonneg unit_le_nonzeroClass f _
  let ord (x : M) (L : ℕ) (y : Fin L → M) := ∃ z : Fin L → NonzeroProduct.{v} I K,
    ClassOrdinarySum (eval x) L z ∧ ∀ l, classOfProduct (z l) ≤ classOfProduct (eval (y l))
  have compare : ExpandedStrictComparison (Set.range F) Eq ord := @comparison_on_generators M (NonzeroProduct.{v} I K) _ _ E
    (logPoint (I := I) (K := K)) eval (fun x y ↦ classOfProduct x ≤ classOfProduct y)
    ClassOrdinarySum (expandedStrictComparison I K)
  obtain ⟨f, c, _, hle, heq⟩ := select_spectral_price_of_finite_comparison F target G 0 u
    cont pos nneg hu (h1 ▸ zero_lt_one) (fun f ↦ ⟨u, (hu1 f).symm ▸ zero_lt_one⟩) (by
      intro x hx J y cover
      obtain ⟨j, _⟩ := cover (Classical.choice inferInstance)
      refine finite_comparison_of_ordinary_sum (spectrum := Set.range F) (restricts := Eq)
        (ordinarySum := ord) (fun {j} ↦ @compare j) target (fun he ↦ (congrArg target he).le)
        (C := 1) zero_le_one ?_ (Fin.pos j) y ?_
      · intro n L Y _ hord
        obtain ⟨z, hsum, hz⟩ := hord
        obtain ⟨l, hl⟩ := cost_sum _ _ _ hsum
        have htarget := sharp (n • (0 + x)) (G.nsmul_mem (show 0 + x ∈ G by simpa) n)
        have hh := (hmono (hz l)).trans (upper _)
        exact ⟨l, by simpa only [one_mul] using htarget.trans (hl.trans (add_le_add_left hh _))⟩
      · rintro _ ⟨q, rfl⟩
        exact cover q)
  have hc : c = 1 := by
    have h := heq u hu
    change c * logPoint f (eval u) = target u at h
    simpa [hu1, h1] using h
  exact ⟨f, fun x ↦ by simpa [hc, F] using hle x, fun x hx ↦ by simpa [hc, F] using heq x hx⟩

end SiteTensor
end

end

end SpectralBooks
end LinearAlgebra
end OAI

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
# Price interpolation with two wires to a new site

A formal product records an old tensor, the numbers of copies of the two
new wires, and the number of copies of the full binary diagonal. Equal wire
counts give the products on which the contraction bound must be sharp.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

namespace SiteTensor

variable {O T : Type*} [AddCommMonoid O] [AddCommMonoid T]

/-- Tensor product on the old tensors, with three independent copy counts. -/
abbrev IntervalMonomial (O : Type*) := O × ℕ × ℕ × ℕ

/-- Evaluate a formal product of an old tensor, two wires and a full diagonal. -/
def intervalEval (embed : O →+ T) (A B D : T) : IntervalMonomial O →+ T where
  toFun x := embed x.1 + x.2.1 • A + x.2.2.1 • B + x.2.2.2 • D
  map_zero' := by simp
  map_add' := by
    rintro ⟨x, m, n, k⟩ ⟨y, p, q, r⟩
    simp [add_nsmul]
    abel

/-- The target is additive, with prescribed prices on both new wires. -/
def intervalTarget (old : O →+ ℝ) (la lb : ℝ) : IntervalMonomial O →+ ℝ where
  toFun x := old x.1 + (x.2.1 : ℝ) * la + (x.2.2.1 : ℝ) * lb + (x.2.2.2 : ℝ)
  map_zero' := by simp
  map_add' := by
    rintro ⟨x, m, n, k⟩ ⟨y, p, q, r⟩
    simp [add_mul]
    ring

/-- Balanced products have the same number of copies of each wire. -/
def intervalBalanced (O : Type*) [AddCommMonoid O] : AddSubmonoid (IntervalMonomial O) where
  carrier := {x | x.2.1 = x.2.2.1}
  zero_mem' := rfl
  add_mem' := by
    rintro x y (hx : x.2.1 = x.2.2.1) (hy : y.2.1 = y.2.2.1)
    exact congrArg₂ (· + ·) hx hy

/-- Individual upper bounds and equality on balanced products determine both
wire prices, as well as the price on every embedded old tensor. -/
theorem interval_prices_of_balanced (embed : O →+ T) (A B D : T)
    (old : O →+ ℝ) (la lb : ℝ) (price : T →+ ℝ)
    (upper : ∀ x, price (intervalEval embed A B D x) ≤ intervalTarget old la lb x)
    (exactOn : ∀ x ∈ intervalBalanced O,
      price (intervalEval embed A B D x) = intervalTarget old la lb x) :
    (∀ X, price (embed X) = old X) ∧ price A = la ∧ price B = lb := by
  refine ⟨fun X ↦ ?_, ?_⟩
  · simpa [intervalEval, intervalTarget] using exactOn (X, 0, 0, 0) rfl
  have ha : price A ≤ la := by
    simpa [intervalEval, intervalTarget] using upper (0, 1, 0, 0)
  have hb : price B ≤ lb := by
    simpa [intervalEval, intervalTarget] using upper (0, 0, 1, 0)
  have hab : price A + price B = la + lb := by
    simpa [intervalEval, intervalTarget] using exactOn (0, 1, 1, 0) rfl
  constructor <;> linarith

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- If the maximum old price obtained by contracting a product is bounded by
the smaller wire supply and is attained for equal supplies, a single normalized
spectral point preserves the old prices and splits the wire price in the
prescribed proportions. The full binary diagonal fixes its scale. -/
theorem spectral_interval_of_contraction_formula
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))
    (embed : NonzeroProduct.{v} I K →+ NonzeroProduct.{v} (Option I) K)
    (A B D : NonzeroProduct.{v} (Option I) K) (hD : classOfProduct D = 2)
    (la lb : ℝ) (ha : 0 ≤ la) (hb : 0 ≤ lb)
    (upper : ∀ X (m n k : ℕ),
      classContractionPrice φ (classOfProduct (intervalEval embed A B D (X, m, n, k))) ≤
        logPoint φ X + (min m n : ℕ) * (la + lb) + (k : ℝ))
    (sharp : ∀ X (m k : ℕ),
      logPoint φ X + (m : ℝ) * (la + lb) + (k : ℝ) ≤
        classContractionPrice φ (classOfProduct (intervalEval embed A B D (X, m, m, k)))) :
    ∃ f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} (Option I) K → _ → Prop),
      (∀ X, logPoint f (embed X) = logPoint φ X) ∧ logPoint f A = la ∧ logPoint f B = lb := by
  let eval := intervalEval embed A B D
  let target := intervalTarget (logPoint φ) la lb
  let G := intervalBalanced (NonzeroProduct.{v} I K)
  let u : IntervalMonomial (NonzeroProduct.{v} I K) := (0, 0, 0, 1)
  have upper' (x) : classContractionPrice φ (classOfProduct (eval x)) ≤ target x := by
    obtain ⟨X, m, n, k⟩ := x
    refine (upper X m n k).trans ?_
    have hm : ((min m n : ℕ) : ℝ) ≤ m := by exact_mod_cast min_le_left m n
    have hn : ((min m n : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_right m n
    change _ ≤ logPoint φ X + (m : ℝ) * la + (n : ℝ) * lb + (k : ℝ)
    rw [mul_add]
    linarith [mul_le_mul_of_nonneg_right hm ha, mul_le_mul_of_nonneg_right hn hb]
  have sharp' (x) (hx : x ∈ G) : target x ≤ classContractionPrice φ (classOfProduct (eval x)) := by
    obtain ⟨X, m, n, k⟩ := x
    change m = n at hx
    subst n
    simpa [target, intervalTarget, eval, mul_add, add_assoc] using sharp X m k
  have nneg (x) : 0 ≤ target x := by
    change 0 ≤ logPoint φ x.1 + _ * la + _ * lb + _
    have := spectralLogHom_nonneg unit_le_nonzeroClass φ x.1
    positivity
  have normalized (f : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} (Option I) K → _ → Prop)) :
      logPoint f (eval u) = 1 := by
    have h : eval u = D := by simp [eval, u, intervalEval]
    rw [h]
    change Real.logb 2 (f.val (classOfProduct D) : ℝ) = 1
    rw [hD, show f.val 2 = 2 from map_ofNat (normalizedSpectrum.toRingHom f) 2]
    exact Real.logb_self_eq_one (by norm_num)
  obtain ⟨f, hf, hG⟩ := spectral_extension_of_contraction_bounds eval target G
    (fun x ↦ classContractionPrice φ (classOfProduct x))
    (fun h ↦ classContractionPrice_mono φ h) upper' sharp' nneg
    (classContractionPrice_ordinary_sum φ) u rfl (by simp [target, intervalTarget, u]) normalized
  exact ⟨f, interval_prices_of_balanced embed A B D (logPoint φ) la lb (logPoint f) hf hG⟩

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Detecting a nonzero tensor by contraction at the new party -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators

namespace SiteTensor.Raw

universe v
variable {I K : Type*} [Fintype I] [Field K]

/-- Contracting against a coordinate covector recovers a nonzero slice of
any nonzero enlarged tensor. -/
theorem exists_contractNew_ne_zero (T : Raw.{v} (Option I) K) (h : T.coeff ≠ 0) :
    ∃ ξ : T.Leg none → K, (T.contractNew ξ).coeff ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, T.coeff a ≠ 0 := by
    by_contra! hz
    exact h (funext hz)
  let e := Equiv.piOptionEquivProd (β := T.Leg)
  refine ⟨fun b ↦ if (e a).1 = b then 1 else 0, fun hz ↦ ha ?_⟩
  have hs := congrFun hz (e a).2
  change (∑ b, (if (e a).1 = b then 1 else 0) * T.coeff (e.symm (b, (e a).2))) = 0 at hs
  simpa [ite_mul] using hs

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Contraction of a block direct sum -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

universe v
variable {I : Type*}

private abbrev extendIndex {L : Option I → Type v} (b : L none) (a : ∀ i, L (some i)) :
    ∀ j, L j := Equiv.piOptionEquivProd.symm (b, a)

private theorem extendIndex_inl {A B : Option I → Type v} (b : A none) (a : ∀ i, A (some i)) :
    extendIndex (L := fun j => A j ⊕ B j) (Sum.inl b) (fun i => Sum.inl (a i)) =
      (fun j => Sum.inl (extendIndex b a j)) := by
  funext j
  cases j <;> rfl

private theorem extendIndex_inr {A B : Option I → Type v} (b : B none) (a : ∀ i, B (some i)) :
    extendIndex (L := fun j => A j ⊕ B j) (Sum.inr b) (fun i => Sum.inr (a i)) =
      (fun j => Sum.inr (extendIndex b a j)) := by
  funext j
  cases j <;> rfl

variable {K : Type*} [Fintype I] [Nonempty I] [Field K]

/-- Contracting the new site of a direct sum contracts each of its two blocks
against the corresponding part of the covector. -/
theorem ofRaw_contractNew_add (X Y : Raw.{v} (Option I) K) (ξ : X.Leg none ⊕ Y.Leg none → K) :
    ofRaw ((X.add Y).contractNew ξ) =
      ofRaw (X.contractNew (ξ ∘ Sum.inl)) + ofRaw (Y.contractNew (ξ ∘ Sum.inr)) := by
  classical
  rw [← ofRaw_add, ofRaw_eq_iff]
  apply Raw.reindex_equivalent (X := (X.add Y).contractNew ξ)
    (Y := (X.contractNew (ξ ∘ Sum.inl)).add (Y.contractNew (ξ ∘ Sum.inr)))
    (fun _ => Equiv.refl _)
  intro (a : ∀ i, X.Leg (some i) ⊕ Y.Leg (some i))
  change (∑ z : X.Leg none ⊕ Y.Leg none, ξ z * sumCoeff X.coeff Y.coeff
    (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) z a)) =
      sumCoeff (fun x => ∑ b, ξ (Sum.inl b) * X.coeff (extendIndex b x))
        (fun y => ∑ b, ξ (Sum.inr b) * Y.coeff (extendIndex b y)) a
  rw [Fintype.sum_sum_type]
  by_cases hl : ∃ x : ∀ i, X.Leg (some i), (fun i => Sum.inl (x i)) = a
  · obtain ⟨x, rfl⟩ := hl
    rw [sumCoeff_inl]
    simp_rw [extendIndex_inl, sumCoeff_inl]
    have hm (b : Y.Leg none) : sumCoeff X.coeff Y.coeff
        (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) (Sum.inr b) (fun i => Sum.inl (x i))) = 0 := by
      apply sumCoeff_mixed
      · intro z hz
        cases congrFun hz none
      · intro z hz
        cases congrFun hz (some (Classical.arbitrary I))
    simp [hm]
  by_cases hr : ∃ y : ∀ i, Y.Leg (some i), (fun i => Sum.inr (y i)) = a
  · obtain ⟨y, rfl⟩ := hr
    rw [sumCoeff_inr]
    simp_rw [extendIndex_inr, sumCoeff_inr]
    have hm (b : X.Leg none) : sumCoeff X.coeff Y.coeff
        (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) (Sum.inl b) (fun i => Sum.inr (y i))) = 0 := by
      apply sumCoeff_mixed
      · intro z hz
        cases congrFun hz (some (Classical.arbitrary I))
      · intro z hz
        cases congrFun hz none
    simp [hm]
  have hm (b : X.Leg none ⊕ Y.Leg none) : sumCoeff X.coeff Y.coeff
      (extendIndex (L := fun j => X.Leg j ⊕ Y.Leg j) b a) = 0 := by
    apply sumCoeff_mixed
    · intro z hz
      exact hl ⟨fun i => z (some i), funext fun i => congrFun hz (some i)⟩
    · intro z hz
      exact hr ⟨fun i => z (some i), funext fun i => congrFun hz (some i)⟩
  rw [sumCoeff_mixed _ _ a (not_exists.mp hl) (not_exists.mp hr)]
  simp [hm]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI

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


/-! # Contraction prices of repeated tensors

In a block direct sum, a covector is a pair of independent covectors on its
summands. Thus the supremum of the ordinary spectral values is additive.
Taking logarithms gives the exact price increase for a positive number of
copies of a nonzero tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators NNReal Classical

noncomputable section

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → Prop))

def contractedValue (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) : ℝ :=
  φ.val (ofRaw (T.contractNew ξ))

def rawContractionValue (T : Raw.{v} (Option I) K) : ℝ :=
  ⨆ ξ, contractedValue φ T ξ

private theorem rawContractionValue_bdd (T : Raw.{v} (Option I) K) :
    BddAbove (Set.range (contractedValue φ T)) := by
  let d := Fintype.card (∀ i, T.Leg (some i))
  refine ⟨(φ.val (ofRaw (Raw.diagonal I K (ULift.{v} (Fin d)))) : ℝ), ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact_mod_cast φ.property.2.2.2.2 _ _ (ofRaw_le_iff.mpr ((T.contractNew ξ).restricts_diagonal I))

private theorem le_rawContractionValue (T : Raw.{v} (Option I) K) (ξ : T.Leg none → K) :
    contractedValue φ T ξ ≤ rawContractionValue φ T :=
  le_ciSup (rawContractionValue_bdd φ T) ξ

theorem rawContractionValue_mono {X Y : Raw.{v} (Option I) K} (h : X.Restricts Y) :
    rawContractionValue φ X ≤ rawContractionValue φ Y := by
  apply ciSup_le
  intro ξ
  obtain ⟨η, hη⟩ := Raw.contractNew_restricts h ξ
  apply le_trans _ (le_rawContractionValue φ Y η)
  exact_mod_cast φ.property.2.2.2.2 _ _ (ofRaw_le_iff.mpr hη)

/-- The supremum of the ordinary values of all contractions at the extra site. -/
def classContractionValue (X : TensorClass.{v} (Option I) K) : ℝ :=
  Quotient.liftOn X (rawContractionValue φ) fun _ _ h ↦
    le_antisymm (rawContractionValue_mono φ h.1) (rawContractionValue_mono φ h.2)

theorem classContractionPrice_eq_logb {X : TensorClass.{v} (Option I) K}
    (h : 1 ≤ classContractionValue φ X) :
    classContractionPrice φ X = Real.logb 2 (classContractionValue φ X) := by
  induction X using Quotient.inductionOn with | _ T =>
    change 1 ≤ rawContractionValue φ T at h
    change contractionPrice φ T = Real.logb 2 (rawContractionValue φ T)
    apply le_antisymm
    · apply ciSup_le
      intro ξ
      change 1 * Real.logb 2 (contractedValue φ T ξ) ≤ _
      rw [one_mul]
      by_cases hz : contractedValue φ T ξ = 0
      · simpa [hz] using Real.logb_nonneg (b := 2) (by norm_num) h
      · have hp : 0 ≤ contractedValue φ T ξ := NNReal.coe_nonneg _
        exact Real.logb_le_logb_of_le (by norm_num) (lt_of_le_of_ne hp (Ne.symm hz))
          (le_rawContractionValue φ T ξ)
    · apply (Real.logb_le_iff_le_rpow (by norm_num) (zero_lt_one.trans_le h)).mpr
      apply ciSup_le
      intro ξ
      by_cases hz : contractedValue φ T ξ = 0
      · rw [hz]
        positivity
      · have hp : 0 ≤ contractedValue φ T ξ := NNReal.coe_nonneg _
        apply (Real.logb_le_iff_le_rpow (by norm_num) (lt_of_le_of_ne hp (Ne.symm hz))).mp
        simpa only [rawLogPrice, one_mul, contractedValue] using le_contractionPrice φ T ξ

theorem one_le_classContractionValue {X : TensorClass.{v} (Option I) K} (hX : X ≠ 0) :
    1 ≤ classContractionValue φ X := by
  induction X using Quotient.inductionOn with | _ T =>
    obtain ⟨ξ, hξ⟩ := T.exists_contractNew_ne_zero (fun h ↦ hX ((ofRaw_eq_zero_iff T).mpr h))
    apply le_trans _ (le_rawContractionValue φ T ξ)
    exact_mod_cast one_le_raw_spectralValue φ (T.contractNew ξ) hξ

/-- The old spectral values of the blocks add, and their covectors can be
chosen independently. -/
theorem classContractionValue_add (X Y : TensorClass.{v} (Option I) K) :
    classContractionValue φ (X + Y) = classContractionValue φ X + classContractionValue φ Y := by
  induction X, Y using Quotient.inductionOn₂ with | _ X Y =>
    change rawContractionValue φ (X.add Y) = rawContractionValue φ X + rawContractionValue φ Y
    have hv (ζ : X.Leg none ⊕ Y.Leg none → K) :
        contractedValue φ (X.add Y) ζ =
          contractedValue φ X (ζ ∘ Sum.inl) + contractedValue φ Y (ζ ∘ Sum.inr) := by
      simp only [contractedValue, ofRaw_contractNew_add, φ.property.2.2.1, NNReal.coe_add]
    apply le_antisymm
    · apply ciSup_le
      intro ζ
      apply (hv ζ).le.trans
      exact add_le_add (le_rawContractionValue φ X _) (le_rawContractionValue φ Y _)
    · apply le_sub_iff_add_le.mp
      apply ciSup_le
      intro ξ
      apply le_sub_iff_add_le.mpr
      apply le_sub_iff_add_le'.mp
      apply ciSup_le
      intro η
      apply le_sub_iff_add_le'.mpr
      exact (hv (Sum.elim ξ η)).symm.le.trans (le_rawContractionValue φ (X.add Y) _)

theorem classContractionValue_natCast_mul (k : ℕ) (X : TensorClass.{v} (Option I) K) :
    classContractionValue φ (k * X) = k * classContractionValue φ X := by
  induction k with
  | zero =>
    have h := classContractionValue_add φ (0 : TensorClass.{v} (Option I) K) 0
    simp only [add_zero] at h
    simpa using (show classContractionValue φ (0 : TensorClass.{v} (Option I) K) = 0 by linarith)
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, classContractionValue_add, ih,
      Nat.cast_succ, add_mul, one_mul]

/-- A positive full diagonal at all sites raises the contraction price of a
nonzero enlarged tensor by the logarithm of its number of labels. -/
theorem classContractionPrice_natCast_mul {k : ℕ} (hk : 0 < k)
    {X : TensorClass.{v} (Option I) K} (hX : X ≠ 0) :
    classContractionPrice φ (k * X) = Real.logb 2 k + classContractionPrice φ X := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hval := one_le_classContractionValue φ hX
  have hmul : 1 ≤ classContractionValue φ (k * X) := by
    rw [classContractionValue_natCast_mul]
    exact one_le_mul_of_one_le_of_one_le hk' hval
  rw [classContractionPrice_eq_logb φ hmul, classContractionPrice_eq_logb φ hval,
    classContractionValue_natCast_mul, Real.logb_mul (by positivity) (zero_lt_one.trans_le hval).ne']

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

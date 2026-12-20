import Lake.Check.Compare
import Lake.Check.Axioms
import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson

/-!
The compare step of the verifier's in-core check (task 49290141). It is `verifyCompare` of upstream
`Lake.Check.verifyMatch` (Lean v4.35.0, lake/Lake/CLI/Check.lean): the same calls, in the same order, with the
same arguments. Lean's kernel (`leanchecker`) runs after it in its own unit, so that each has its own memory cap
(docs/execution.md, In-core check). Exit 0: the solution matches the challenge and uses only permitted axioms.
Exit 1: it does not, or an export does not parse. Exit 2: bad arguments or configuration.
-/

open Lean

/-- A copy of upstream `primitiveTargets`. Setup compares the lines between `#[` and `]` with the toolchain's own
Check.lean, byte for byte, and fails closed on any difference. -/
def primitiveTargets : Array Lean.Name :=
  #[
    -- ``Nat.zero,
    -- ``Nat.succ,
    ``Nat.add,
    ``Nat.sub,
    ``Nat.mul,
    ``Nat.pow,
    ``Nat.gcd,
    ``Nat.div,
    ``Nat.mod,
    ``Nat.beq,
    ``Nat.ble,
    ``Nat.land,
    ``Nat.lor,
    ``Nat.xor,
    ``Nat.shiftLeft,
    ``Nat.shiftRight,
    ``String.ofList,
    ``Char.ofNat,
    ``List,
    ``eagerReduce,
    ``Nat,
    ``String,
    ``String.mk,
    ``Char,
    ``optParam,
    ``autoParam,
    ``semiOutParam,
    ``outParam
  ]

/-- The fields of upstream `Lake.Check.Config` that the compare step reads. -/
structure Config where
  theorem_names : Array String
  definition_names : Option (Array String) := none
  permitted_axioms : Array String
  deriving FromJson

def main (args : List String) : IO UInt32 := do
  let [configFile, challengeExportPath, solutionExportPath] := args
    | IO.eprintln "usage: bos-compare CONFIG CHALLENGE_EXPORT SOLUTION_EXPORT"; return 2
  let cfg ← match Json.parse (← IO.FS.readFile configFile) >>= fromJson? (α := Config) with
    | .error e => IO.eprintln s!"malformed configuration: {e}"; return 2
    | .ok cfg => pure cfg
  -- As upstream runComparator.
  let theoremNames := cfg.theorem_names.map String.toName
  let definitionNames := cfg.definition_names.getD #[] |>.map String.toName
  let legalAxioms := cfg.permitted_axioms.map String.toName
  if theoremNames.isEmpty && definitionNames.isEmpty then
    IO.eprintln "nothing to check: the configuration names no theorems or definitions"; return 2
  try
    -- As upstream verifyCompare.
    let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk challengeExportPath .read)
    let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk solutionExportPath .read)
    let targets := theoremNames ++ legalAxioms
    IO.ofExcept <| Lake.Check.compareAt challenge solution targets definitionNames primitiveTargets
    IO.ofExcept <| Lake.Check.checkAxioms solution theoremNames definitionNames legalAxioms
    IO.println "The solution matches the challenge"
    return 0
  catch e =>
    IO.eprintln s!"error: {e}"
    return 1

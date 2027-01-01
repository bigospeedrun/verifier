import Mathlib
import OAI.Computability.NearSquareRoot.UniformWorstCase

/-! The definitions of our part of `SavingStatement.lean`, for a proof that imports OpenAI's library. Not trusted, and not part of any
target. Use this file or `SavingStatement.lean`, not both: they declare the same names.

Copy this file as it is. Only the way to write the real number 2 differs from the statement (see `two`). When you copy the definitions
from the statement file instead, Lean makes another helper constant for this number, and the check refuses the proof: "Const does not match
between challenge and target". -/

namespace BigOSpeedrun.IntegerMultiplication

open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot

/-- The real number 2. Lean keeps the proof of `2 ≤ 2` that this number needs in a helper constant. In `SavingStatement.lean` that is the
helper of OpenAI's `Goal`, so this names the same one. -/
local notation "two" =>
  (@OfNat.ofNat ℝ (nat_lit 2)
    (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast OAI.Computability.IntegerMultiplication.Goal._proof_1))

/-- `log n`. -/
noncomputable def log (n : ℕ) : ℝ := Real.logb two (max (n : ℝ) 16)

/-- One multitape machine for all lengths. On any two numbers of `n ≥ 1` bits it halts within `T n` steps, with the full
product of `2 n` bits on the output tape and blanks around it. -/
def MultipliesIn (T : ℕ → ℝ) : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q) (m : TM.Rule A Q I),
    Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x y : List Bool, x.length = n → y.length = n →
      ∃ (t : ℕ) (finish : TM.Config A Q I) (z : List Bool),
        Trace (TM.advance m) (initialConfig start inp bit sep blank x y) t finish ∧ TM.advance m finish = none ∧
        TM.whole blank (z.map bit) (finish.tape out) ∧ z.length = 2 * n ∧
        bitValue z = bitValue x * bitValue y ∧ (t : ℝ) ≤ T n

/-- At most `D * n * (log n) ^ (1 - κ)` steps for every length `n ≥ 1`, with one constant `D` for all lengths. -/
def Bound (κ : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ MultipliesIn fun n => D * (n * log n ^ (1 - κ))

end BigOSpeedrun.IntegerMultiplication

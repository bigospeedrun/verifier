import OAI.LinearAlgebra.MatrixMultiplication.Model

/-! The definitions of our part of `OverheadStatement.lean`, for a proof that imports OpenAI's library. Not trusted, and not part of any
target. Use this file or `OverheadStatement.lean`, not both: they declare the same names.

Copy this file as it is. Only the way to write the real number 2 differs from the statement (see `two`). When you copy the definitions
from the statement file instead, Lean makes another helper constant for this number, and the check refuses the proof: "Const does not match
between challenge and target". -/

namespace BigOSpeedrun.MatrixMultiplicationOverhead

open OAI.MatrixMultiplication.Arithmetic

/-- The real number 2. Lean keeps the proof of `2 ≤ 2` that this number needs in a helper constant. In `OverheadStatement.lean` that is the
helper of OpenAI's `complexAlpha`, so this names the same one. -/
local notation "two" =>
  (@OfNat.ofNat ℝ (nat_lit 2)
    (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast OAI.MatrixMultiplication.Arithmetic.complexAlpha._proof_1))

/-- `log n`. -/
noncomputable def log (n : ℕ) : ℝ := Real.logb two (max (n : ℝ) 16)

/-- `log log n`. -/
noncomputable def logLog (n : ℕ) : ℝ := Real.logb two (log n)

/-- `log log log n`. -/
noncomputable def logLogLog (n : ℕ) : ℝ := Real.logb two (logLog n)

/-- `log* n`: how many times the logarithm is applied until the value is at most 1. -/
noncomputable def logStar (n : ℕ) : ℝ :=
  ((sInf {k : ℕ | (Real.logb two)^[k] (max (n : ℝ) 16) ≤ 1} : ℕ) : ℝ)

/-- `(log n) ^ a * (log log n) ^ b`. -/
noncomputable def logPower (a b : ℝ) (n : ℕ) : ℝ := log n ^ a * logLog n ^ b

/-- `log n / log log log n`. -/
noncomputable def logOverLogLogLog (n : ℕ) : ℝ := log n / logLogLog n

/-- `log n / log* n`. -/
noncomputable def logOverLogStar (n : ℕ) : ℝ := log n / logStar n

/-- One correct circuit for every size `n ≥ 1`, with at most `D * n ^ r` operations and one constant `D` for all sizes. -/
def Attained (r : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n → ∃ P : MatrixAlgorithm ℂ n n n,
    P.Correct ∧ (P.cost : ℝ) ≤ D * (n : ℝ) ^ r

/-- One correct circuit for every size `n ≥ 1`, with at most `D * n ^ r * 2 ^ (C * M n)` operations and one constant `D`
for all sizes. -/
def Bound (r : ℝ) (M : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n → ∃ P : MatrixAlgorithm ℂ n n n,
    P.Correct ∧ (P.cost : ℝ) ≤ D * (n : ℝ) ^ r * two ^ (C * M n)

/-- The bound with every positive constant in place of `C`. The constant `D` may depend on `e`. -/
def BoundForEvery (r : ℝ) (M : ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → Bound r M e

end BigOSpeedrun.MatrixMultiplicationOverhead

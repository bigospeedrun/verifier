/-
Imports, options and the statement of polynomial_time_verified: copied from Lean/Reservations/Algorithm/CloudPolynomialFinal.lean of
https://github.com/Mehrdad-Sohrabi/Metric-TSP, commit 8976df4e4659e26137fb260d321c0e027009d25b, by Swati Gupta, Mehrdad Sohrabi and
Levent Tunçel, Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0). Our change: the proof is replaced by sorry.
Big O Speedrun uses it only to measure the time and memory of a check. It imports the definitions of the proof itself, so a pass says
nothing about the meaning of the statement. It is not the statement of a board.
-/
import CloudPolynomialBase
import CloudStandaloneFinal
import Reservations.SectionFiveComputed
import Reservations.MixedComputed

namespace Reservations.Paper.Spread
open MetricTSP ShiftMachine Laminar Turing Turing.MultiTapeTM Finset DirectedLP Fair.Search
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem polynomial_time_verified :
    (∃ cert : TM2ComputableInPolyTime matrixEncoding natEncoding completeSolver,
      ∀ i, Finite (cert.tm.Γ i)) ∧
    ∀ {n : ℕ}, 3 ≤ n → ∀ c : Fin n → Fin n → ℚ,
      (∀ i j, c i j = c j i) → (∀ i j, 0 ≤ c i j) → (∀ i, c i i = 0) →
      (∀ i j k, c i k ≤ c i j + c j k) →
      ∃ σ : Equiv.Perm (Fin n),
        completeSolver (n, (List.finRange n).flatMap fun i => (List.finRange n).map (c i)) =
          List.ofFn (fun i => (σ i).val) ∧
        ∀ x : Fin n → Fin n → ℝ, (∀ i j, x i j = x j i) →
          (∀ i j, 0 ≤ x i j) → (∀ i, x i i = 0) → (∀ i, (∑ j, x i j) = 2) →
          (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) →
          let C := ∑ i : Fin n, (c (σ i) (σ (finRotate n i)) : ℝ)
          let L := (∑ i, ∑ j, (c i j : ℝ) * x i j) / 2
          C ≤ (1499899562692 / 1000000000000 : ℝ) * L ∧
          (0 < L → C < (1499899562692 / 1000000000000 : ℝ) * L) :=
  sorry

end Reservations.Paper.Spread

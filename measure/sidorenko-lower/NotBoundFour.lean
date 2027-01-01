import Submission

/-! Our short file for the check that 5 is the least constant of the Sidorenko race (verifier #480, Lead 2027-01-01). The proof is the
theorem `Race.supported_optimal` of skudo492 (skudo492/sidorenko-residual-c5 at d3b3faa9). This file only restates it in our statement
`challenges/other-sidorenko/NotBoundFour.lean`. Branch only; never merged.

The definition `BigOSpeedrun.SidorenkoLower.Bound` below is the one of that statement, byte for byte. After it, nothing is trusted. -/

namespace BigOSpeedrun.SidorenkoLower

open Module OAI.SidorenkoCounterexample
open scoped BigOperators

/-- The nondirect residual families, counted together with their center gain, have exponent at most `-D + C`.

`K` is a finite field with `q` elements, `q` odd (`1 + 1 ≠ 0`), and `E` is a symplectic space of dimension `2 * D` over `K`. The
number `h e`, 0 or 2, is the dimension of the intersection on the pair `e`, and it is 0 outside the 28 pairs of separation count 1. The
factor `q ^ (∑ e, h e)` is the center gain. The constant `A D` may depend on `D` only. A smaller `C` is better. `C` is a whole number: with
fractions, one bound for `D ≥ n + 1` would give `n + 1/2`, `n + 1/3` and so on without end. -/
def Bound (C : ℕ) : Prop :=
  ∃ A : ℕ → ℝ, ∀ (K E : Type) [Field K] [Fintype K] [AddCommGroup E] [Module K E] [Finite E]
    (ω : LinearMap.BilinForm K E), (1 + 1 : K) ≠ 0 → ω.IsAlt → ω.Nondegenerate →
    ∀ D : ℕ, 2 * D = finrank K E → C ≤ D →
    ∀ h : Fin 33 → ℕ, (∀ e, h e = 0 ∨ h e = 2) → (∀ e, separationCount e = 1 ∨ h e = 0) →
      (Nat.card (NonDirectPairProfile ω h) : ℝ) * (Fintype.card K : ℝ) ^ (∑ e, h e) ≤
        A D * (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 * (Fintype.card K : ℝ) ^ (-(D : ℝ) + C)

/-- Our bound gives the author's bound on the 28 pairs: the same count, with OpenAI's form of the gain. -/
theorem supported_of_bound {C : ℕ} (h : Bound C) : BigOSpeedrun.Sidorenko.SupportedBound C := by
  obtain ⟨A, hA⟩ := h
  intro D hCD
  refine ⟨max (A D) 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro K E _ _ _ _ _ ω h2 ha hω hD h hh hs
  have hg : (2 : ℝ) / 3 * ∑ e, triangular (h e) = ((∑ e, h e : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    rcases hh e with he | he <;> norm_num [he, triangular]
  rw [hg, Real.rpow_natCast]
  have h1 := hA K E ω (by rwa [one_add_one_eq_two]) ha hω D hD hCD h hh hs
  have hN : (0 : ℝ) ≤ (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 := pow_nonneg (Nat.cast_nonneg _) _
  have hq : (0 : ℝ) ≤ (Fintype.card K : ℝ) ^ (-(D : ℝ) + (C : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hN) hq)

end BigOSpeedrun.SidorenkoLower

theorem Race.not_bound_four : ¬ BigOSpeedrun.SidorenkoLower.Bound 4 := fun h =>
  absurd (Race.supported_optimal.2 (BigOSpeedrun.SidorenkoLower.supported_of_bound h)) (by norm_num)

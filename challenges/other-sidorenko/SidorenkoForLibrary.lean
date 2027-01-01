import OAI.Combinatorics.Sidorenko.Spans

/-! For a proof that imports OpenAI's library: our part of `Statement.lean`, word for word, then `bound_of_weighted` and
`bound_of_openai`, which take a bound in OpenAI's notation. Not trusted, and not part of any target. Use this file or `Statement.lean`, not both: they declare the same names. -/

/-! The Big O Speedrun target for the Sidorenko constant `C`, not a proof of a bound. This part is ours (prepared with assistance from
Claude (Anthropic)); everything above is OpenAI's. -/
namespace BigOSpeedrun.Sidorenko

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

/-- For a proof on OpenAI's library: a bound in its notation, with any constant `A D` that depends on `D` only, gives `Bound C`. -/
theorem bound_of_weighted (C : ℕ) (A : ℕ → ℝ)
    (H : ∀ (K E : Type) [Field K] [Fintype K] [AddCommGroup E] [Module K E] [Finite E]
      (ω : LinearMap.BilinForm K E), (2 : K) ≠ 0 → ω.IsAlt → ω.Nondegenerate →
      ∀ D : ℕ, 2 * D = finrank K E → C ≤ D →
      ∀ h : Fin 33 → ℕ, (∀ e, h e = 0 ∨ h e = 2) → (∀ e, separationCount e = 1 ∨ h e = 0) →
        (Nat.card (NonDirectPairProfile ω h) : ℝ) * (Fintype.card K : ℝ) ^ ((2 / 3 : ℝ) * ∑ e : Fin 33, triangular (h e)) ≤
          A D * (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 * (Fintype.card K : ℝ) ^ (-(D : ℝ) + C)) : Bound C := by
  refine ⟨A, ?_⟩
  intro K E _ _ _ _ _ ω h2 ha hω D hD hCD h hh hs
  have hg : (2 / 3 : ℝ) * ∑ e, triangular (h e) = ((∑ e, h e : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    rcases hh e with he | he <;> norm_num [he, triangular]
  have := H K E ω (by rwa [← one_add_one_eq_two]) ha hω D hD hCD h hh hs
  rwa [hg, Real.rpow_natCast] at this

/-- The same with the constant `c * lagrangianConstant D ^ 13`, gives `Bound C`. -/
theorem bound_of_openai (C : ℕ) (c : ℝ)
    (H : ∀ (K E : Type) [Field K] [Fintype K] [AddCommGroup E] [Module K E] [Finite E]
      (ω : LinearMap.BilinForm K E), (2 : K) ≠ 0 → ω.IsAlt → ω.Nondegenerate →
      ∀ D : ℕ, 2 * D = finrank K E → C ≤ D →
      ∀ h : Fin 33 → ℕ, (∀ e, h e = 0 ∨ h e = 2) → (∀ e, separationCount e = 1 ∨ h e = 0) →
        (Nat.card (NonDirectPairProfile ω h) : ℝ) * (Fintype.card K : ℝ) ^ ((2 / 3 : ℝ) * ∑ e : Fin 33, triangular (h e)) ≤
          c * (lagrangianConstant D) ^ 13 * (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 *
            (Fintype.card K : ℝ) ^ (-(D : ℝ) + C)) : Bound C :=
  bound_of_weighted C (fun D => c * (lagrangianConstant D) ^ 13) H

/-- OpenAI's own count, 1575 plus at most 66 of gain, in the board's form. An example for `bound_of_openai`. -/
theorem bound_1641 : Bound 1641 := by
  refine bound_of_openai 1641 ((67 * 13 ^ 13) * 2 ^ 132) ?_
  intro K E _ _ _ _ _ ω h2 ha hω D hD _ h hh _
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith
  have hg : (2 / 3 : ℝ) * ∑ e, triangular (h e) ≤ 66 := by
    have : ∑ e, triangular (h e) ≤ ∑ _e : Fin 33, (3 : ℝ) :=
      Finset.sum_le_sum fun e _ => by rcases hh e with he | he <;> norm_num [he, triangular]
    norm_num at this ⊢; linarith
  have hb := nondirectPairProfile_card_bound ω h2 ha hω D hD h hh
  have hc := (lagrangianConstant_pos D).le
  refine (mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le hq hg) (by positivity) (by positivity)).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.rpow_add hq0]
  congr 2
  push_cast; ring

end BigOSpeedrun.Sidorenko

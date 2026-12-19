import Statement

/-!
# Validation of `Statement.lean` (not part of the trusted target)

Released under Apache 2.0. Prepared with assistance from Claude (Anthropic).

No bound has a proof here. `Target c` is the verifier's target `Race.bound` at the constant `c`, as one proposition
(for types in `Type`). These checks show that the target has the intended shape:

* `target_zero`: `Target 0` holds with no work (the left side is `0`), so the form refuses `c ≤ 0`.
* `target_mono`: a proof at `c` gives every smaller constant, so the board ranks by `c` (higher is better).
* `not_target_of_half_lt`: `Target c` is false for every `c > 1/2` (the family `{∅, {()}}` on one point has
  frequency exactly `1/2`), so the form refuses `c > 1/2`. `Target (1/2)` is Frankl's conjecture itself
  (formal-conjectures `union_closed`).
* `yu_constant`: Yu's constant `0.38234` of formal-conjectures `union_closed.variants.yu` is `19117/50000`, so the
  target at `19117/50000` is that theorem with the constant written as a fraction.
-/

open Finset

namespace BigOSpeedrun.UnionClosed

/-- The verifier's target at the constant `c`, for types in `Type`. -/
def Target (c : ℚ) : Prop :=
  ∀ (n : Type) [DecidableEq n] [Nonempty n] (A : Finset (Finset n)), A ≠ {∅} → IsUnionClosed A →
    ∃ i : n, c * #A ≤ #{x ∈ A | i ∈ x}

theorem target_zero : Target 0 := by
  intro n _ _ A _ _
  exact ⟨Classical.arbitrary n, by simp⟩

theorem target_mono {c c' : ℚ} (h : c' ≤ c) (hc : Target c) : Target c' := by
  intro n _ _ A hA hU
  obtain ⟨i, hi⟩ := hc n A hA hU
  exact ⟨i, le_trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) hi⟩

theorem not_target_of_half_lt {c : ℚ} (hc : 1 / 2 < c) : ¬ Target c := by
  intro h
  obtain ⟨i, hi⟩ := h Unit ({∅, {()}} : Finset (Finset Unit)) (by decide) (by decide)
  have hA : #({∅, {()}} : Finset (Finset Unit)) = 2 := by decide
  have hi' : #({x ∈ ({∅, {()}} : Finset (Finset Unit)) | i ∈ x}) = 1 := by
    cases i; decide
  rw [hA, hi'] at hi
  push_cast at hi
  linarith

theorem yu_constant : (0.38234 : ℚ) = 19117 / 50000 := by norm_num

end BigOSpeedrun.UnionClosed

# Sidorenko constant: trusted statement

Board: https://bigospeedrun.com/other/sidorenko

`Statement.lean` is the trusted statement. It is not a proof of a bound. For a whole number `n`, the target is:

```lean
theorem Race.bound : BigOSpeedrun.Sidorenko.Bound n := by
  -- proof supplied by a contributor
```

A smaller `C` is better. The weakest bound of the board is OpenAI's 1641.

## What `Bound C` says

```lean
def Bound (C : ℕ) : Prop :=
  ∃ A : ℕ → ℝ, ∀ (K E : Type) [Field K] [Fintype K] [AddCommGroup E] [Module K E] [Finite E]
    (ω : LinearMap.BilinForm K E), (1 + 1 : K) ≠ 0 → ω.IsAlt → ω.Nondegenerate →
    ∀ D : ℕ, 2 * D = finrank K E → C ≤ D →
    ∀ h : Fin 33 → ℕ, (∀ e, h e = 0 ∨ h e = 2) → (∀ e, separationCount e = 1 ∨ h e = 0) →
      (Nat.card (NonDirectPairProfile ω h) : ℝ) * (Fintype.card K : ℝ) ^ (∑ e, h e) ≤
        A D * (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 * (Fintype.card K : ℝ) ^ (-(D : ℝ) + C)
```

Take a finite field with `q` elements, `q` odd, and a symplectic space of dimension `2D` over it with `D ≥ C`. OpenAI's argument puts a
Lagrangian subspace on each of 13 vertices. For each of 33 pairs of vertices, `h e` is the dimension of the intersection of the two
Lagrangians. `NonDirectPairProfile ω h` is the set of all such families with the dimensions `h` whose 33 intersections are not
independent. `Bound C` says: the number of these families, times the center gain, is at most `A(D) q^(-D + C)` times the number of all
families. The constant `A(D)` may depend on `D` only, not on the field, the space or `h`.

- **The gain.** OpenAI writes it as `q ^ ((2/3) * ∑ h (h + 1) / 2)`. For dimensions 0 and 2 this is `q ^ (∑ h)` (`gain_eq` in
  `Validation.lean`). So `C` includes the gain, as in OpenAI's 1641 = 1575 + 66.
- **Dimensions 0 and 2.** OpenAI's own count, `nondirectPairProfile_card_bound`, has the same condition.
- **The 28 pairs.** `h e` is 0 on the five pairs whose separation count is not 1. This says that OpenAI's separation excess is zero
  (`support_iff`). Their argument uses the count only in this case (`uniform_tail_dichotomy` in `Coercivity.lean`).
- **`D ≥ C`.** This is the range of the board. A smaller `C` must also hold for more values of `D`.
- **A whole number.** With fractions, a proof of the exponent `-D + n` for `D ≥ n + 1` would give `n + 1/2`, `n + 1/3` and so on without
  end, each a smaller `C` with no new mathematics. All rows of the board are whole numbers.

`Bound` does not say that a counterexample graph of some size exists. That needs the rest of OpenAI's argument.

## Source

The four marked blocks are copied byte for byte from https://github.com/openai/math at `0364b3e06d1c3b91010358658966a9ae79491f15`
(Apache-2.0): the eight definitions that `Bound` uses, with the scope lines around them. To check the copy, clone that repository and run
`python3 -I check_copy.py Statement.lean <clone>`. `provenance.json` has the file hashes. The namespace `BigOSpeedrun.Sidorenko` is ours
(prepared with assistance from Claude (Anthropic)); OpenAI did not author it. The review is in verifier issue #478.

## Submitting

Use one of these two files, not both. They declare the same names.

- **A proof without OpenAI's library:** copy `Statement.lean` byte for byte into your sources, and import it where you state `Race.bound`.
- **A proof on OpenAI's library:** keep `OAI/Combinatorics/Sidorenko/` as it is, apart from the import names, and add `SidorenkoForLibrary.lean`. Its theorem
  `bound_of_weighted` takes a bound in OpenAI's notation, with any constant that depends on `D` only, and gives `Bound C`. `bound_of_openai`
  is the same for OpenAI's constant `c * lagrangianConstant D ^ 13`. `bound_1641` in the same file is an example.

Put every source under `Submission/`, with imports renamed to `Submission.*`. The `Submission` root builds with
`autoImplicit = false`, Lean `leanprover/lean4:v4.34.1` and the Mathlib pin in `profiles/lake-manifest.json`.

## Validation

`Validation.lean` (not trusted) builds with the statement on the same Lean and Mathlib. Its theorems use only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

- `bound_mono`: a larger `C` is a weaker claim.
- `gain_eq`, `support_iff`, `bound_of_weighted`: our short forms say the same as OpenAI's.
- `not_bound_zero`: `Bound 0` is false, so the statement is not empty. One family in dimension 4 shows it: 19 of the 28 pairs have
  dimension 2, so the gain is `q ^ 38`, and there are at most `4 q ^ 3` Lagrangians.

# Frankl's union-closed sets conjecture: trusted statement

Board: https://bigospeedrun.com/other/union-closed

`Statement.lean` is the trusted statement of the `union-closed` profile (Lean `leanprover/lean4:v4.36.0`, Mathlib
`fc4f59e5`, tag `v4.36.0`). It is not a proof of a frequency bound. It defines
`BigOSpeedrun.UnionClosed.IsUnionClosed`. For a reduced fraction `p / q` with `0 < p / q ≤ 1/2`, the verifier appends
the target:

```lean
theorem Race.bound
    [Nonempty n]
    (h_ne_singleton_empty : A ≠ {∅})
    (h_union_closed : BigOSpeedrun.UnionClosed.IsUnionClosed A) :
    ∃ i : n, ((p : ℚ) / q) * #A ≤ #{x ∈ A | i ∈ x} := by
  sorry
```

The variables `{n : Type*} [DecidableEq n] {A : Finset (Finset n)}` and `open Finset` come from the statement file.
A higher constant is better. The contributor does not choose the board or the definitions.

## What the target says

For every type `n` with decidable equality and at least one element, and every finite family `A` of finite subsets
of `n` that is union-closed (`X ∪ Y ∈ A` for all `X, Y ∈ A`) and is not the family `{∅}`, some element `i` is in at
least `c · |A|` of the sets of `A`, with `c = p / q`. Frankl's conjecture is `c = 1/2`.

## Source

The target is `union_closed.variants.yu` of https://github.com/google-deepmind/formal-conjectures at
`836bc68103eb087a7f5c480da2d3be9f6392c6ff`, `FormalConjectures/Wikipedia/UnionClosed.lean` (Apache-2.0, Copyright
2025 The Formal Conjectures Authors), with three changes:

- Yu's constant `(0.38234 : ℚ)` is replaced by the submitted `((p : ℚ) / q)`.
- `UnionClosed.IsUnionClosed` is `BigOSpeedrun.UnionClosed.IsUnionClosed`, so a proof that imports formal-conjectures
  has no name clash. Its definition is not changed.
- The theorem is named `Race.bound`, with no attributes and no doc comment.

Lines 10-19 of `Statement.lean` are lines 34-41 and the closing `end` (line 227) of that file, with the namespace
renamed. `provenance.json` has the hashes; `tests/test_union_closed.py` checks the copy against the pinned file.

## Limits of the constant

`Validation.lean` (not part of the trusted target) states the target at `c` as `Target c` and proves:

- `target_zero`: `Target 0` needs no proof (the left side is `0`). The form refuses `c ≤ 0`.
- `target_mono`: a proof at `c` gives every smaller constant. The board ranks by `c`.
- `not_target_of_half_lt`: `Target c` is false for every `c > 1/2`, from the family `{∅, {()}}` on one point. The form
  refuses `c > 1/2` (the profile maximum).
- `yu_constant`: `(0.38234 : ℚ) = 19117 / 50000`.

## How to submit

Copy `Statement.lean` byte for byte into your sources (for example `Submission/UnionClosedStatement.lean`) and import
it; do not define `IsUnionClosed` again. A variable does not cross a module boundary, so your `Race.bound` states the
same binders in the same order:

```lean
import Submission.UnionClosedStatement

open Finset

theorem Race.bound {n : Type*} [DecidableEq n] {A : Finset (Finset n)}
    [Nonempty n]
    (h_ne_singleton_empty : A ≠ {∅})
    (h_union_closed : BigOSpeedrun.UnionClosed.IsUnionClosed A) :
    ∃ i : n, ((p : ℚ) / q) * #A ≤ #{x ∈ A | i ∈ x} := by
  -- Supply the proof.
```

A proof of formal-conjectures' form at a constant `c` (with its own `IsUnionClosed`, which is the same definition)
closes this target at `c` after one `exact`, with the constant written as `p / q`.

# Depth-two Walsh-Hadamard transform: trusted statement

Board: https://bigospeedrun.com/other/walsh-hadamard-depth-two

`Statement.lean` is the trusted statement of the `walsh-hadamard-depth-two` profile. It is not a proof of a bound. For a
reduced fraction `p / q`, the race target is:

```lean
theorem Race.bound : BigOSpeedrun.WalshHadamard.Bound ((p : ℚ) / q) := by
  -- proof supplied by a contributor
```

A smaller exponent is better. The contributor does not choose the board or the definitions.

## What `Bound a` says

For `N = 2 ^ n`, the Walsh-Hadamard matrix `H_N` has a row and a column for each string of `n` bits. Its entry in row `x`
and column `y` is `(-1) ^ (x · y)`, where `x · y` counts the places where both strings have a 1. This is the `n`-th
Kronecker power of `[[1, 1], [1, -1]]`, with no scaling factor.

`Bound a` says: there is one constant `C` such that, for every `n`, `H_N = A * B` for two matrices with complex entries
that have at most `C * N ^ a` nonzero entries together.

- **The inner size is free.** `A` is `N × r` and `B` is `r × N`, for any `r`, which can depend on `n`.
- **Only existence counts.** The statement does not ask for a method that computes `A` and `B`.
- **There is no epsilon.** A proof of `N ^ (a + ε)` for every `ε > 0` gives this statement at each fraction above `a`: send
  a slightly larger fraction. The same holds for a bound with a factor such as `log N`.
- **`n = 0` is included.** It is the 1 × 1 matrix and changes nothing.

## Which bounds run

The form takes a fraction `a` with `1 ≤ a < 3/2`.

- **3/2 is already proved in Lean, in our check file:** `bound_three_halves` in [`Validation.lean`](Validation.lean). So a
  submission must beat a proved bound here, as on every board.
- **Below 1 every exponent is false** (`not_bound_of_lt_one`), so no run is spent on it.

## A proof over the integers counts

`Bound a` is `BoundOver ℂ a`. `Validation.lean` has the lemmas that turn other forms into it. They are not part of the
trusted target. Copy the ones that you need into your sources:

- `bound_of_int`, `bound_of_rat`, `bound_of_real`: matrices over the integers, the rational or the real numbers.
- `DepthTwo.of_reindex`: rows and columns in any order, with any index types, and any finite type for the inner index.
- `boundOver_of_large`: a proof for all large `n` only.
- `nonzeros_eq_card`: the count as the size of a `Finset`.

A result over a finite field only is a different statement and does not count.

## Checks in `Validation.lean`

- `bound_mono`: a proof of `a` proves each larger exponent.
- `bound_two`: the exponent 2 holds for `H = H * 1`.
- `bound_three_halves`: the exponent 3/2, the classic bound, from the two halves of the fast transform.
- `not_bound_of_lt_one`: each exponent below 1 is false, because each row of `A` needs a nonzero entry.
- `hadamard_add`: `H` on `m + k` bits is the Kronecker product of `H` on `m` bits and `H` on `k` bits.

All of this was checked on 2026-12-31. The axioms are `propext`, `Classical.choice` and `Quot.sound` only.

## Pins

Lean `leanprover/lean4:v4.34.1` and the Mathlib pin of `profiles/lake-manifest.json`
(`d13f23b723b8a846827a245b89c10fc7d3f11612`).

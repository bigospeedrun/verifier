# Integer multiplication: the exact power of the logarithm

**The route for this statement is not open yet.** You cannot submit a proof here now, and an issue gets no run. The statement can
still change until the route opens. We publish it early so that authors can aim a proof at it.

This is our proposed statement for the [integer multiplication board](https://bigospeedrun.com/integer-multiplication). The two
Lean Verified rows at 1/2 prove `O(n (log n)^(1-κ))` for every `κ < 1/2`. The statement here can also express the end of that
range, `O(n √(log n))` itself, and every better power.

## Statement

A bound `κ`, with `1/2 ≤ κ ≤ 1`, states:

> One multitape Turing machine multiplies any two numbers of `n` bits in at most `D · n · (log n)^(1-κ)` steps, for every length
> `n ≥ 1`, with one constant `D`.

| `κ` | Time |
|---|---|
| 1/2 | O(n √(log n)) |
| 3/4 | O(n (log n)^(1/4)) |
| 1 | O(n) |

A larger `κ` is better.

- **Only a multitape machine counts.** The number of tapes, the alphabet and the states are finite and the same for every length.
  Each tape has one dimension, and each step moves each head by at most one cell. A proof for a RAM, or for any other machine that
  reaches a far memory cell in one step, does not prove this statement.
- **Input:** the two numbers on one tape, first bit highest, with one separator between them. Both have exactly `n` bits, and
  leading zeros are allowed. All other cells are blank.
- **Output:** the machine halts with the full product, exactly `2n` bits, on the output tape. All other cells of that tape are blank.
- **Logarithm:** base 2, of `max(n, 16)`. So it is at least 4, also for `n = 1`. Another base changes only `D`.
- **Every length counts.** A bound for all large `n` is enough in practice, because a larger `D` covers the finitely many small lengths.
- **Not asked for:** linear space, and the exact largest halting time for each length. A proof that also gives them still counts.

In Lean, the target for `κ = 1/2` is:

```lean
theorem Race.bound : BigOSpeedrun.IntegerMultiplication.Bound ((1 : ℝ) / 2) := by ...
```

## A factor behind the power of the logarithm

Results rank first by `κ`, then by the factor behind `n · (log n)^(1-κ)`. Three more definitions state such a factor, `2^(C · M(n))` with a shape `M`:

- `BoundWithFactor κ M C`: time at most `D · n · (log n)^(1-κ) · 2^(C · M(n))`. `C` can be negative, which makes the bound better than `Bound κ`.
- `BoundForEvery κ M`: this bound for every `C > 0`.
- `BoundForSome κ M`: this bound for some `C > 0` that the statement does not name.

For example, `BoundForSome ((1 : ℝ) / 2) (logLogPower ((5 : ℝ) / 6) ((1 : ℝ) / 3))` is the time
`n √(log n) · 2^O((log log n)^(5/6) (log log log n)^(1/3))`. `Bound` and the target for the exact `O(n √(log n))` did not change.

## Files

- `NearSquareRootMultiplication.lean` is OpenAI's file `lean/ComparatorChallenges/NearSquareRootMultiplication.lean` of
  [openai/math at 92b516e](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/ComparatorChallenges/NearSquareRootMultiplication.lean),
  byte for byte. Our two Lean Verified rows at 1/2 use the same machine.
- `SavingStatement.lean` is the statement: OpenAI's file, byte for byte, and then our part in the namespace
  `BigOSpeedrun.IntegerMultiplication`. The two theorems with `sorry` in OpenAI's part are not targets, and `Race.bound` must
  not use them.
- `SavingForLibrary.lean` has the same definitions for a proof that imports OpenAI's library. It is not trusted.
- `SavingValidation.lean` is not trusted. You can copy it into your proof.

All files use Lean `leanprover/lean4:v4.34.1` and Mathlib `d13f23b` (`profiles/lake-manifest.json`).

## Which file to import

- **Your proof does not import OpenAI's library:** copy `SavingStatement.lean` byte for byte and import it.
- **Your proof imports OpenAI's library** (`lean/OAI/Computability/NearSquareRoot/` and the files that it imports): copy `SavingForLibrary.lean`
  as it is and import it. Do not use `SavingStatement.lean` too: the library declares the same machine under the same names, and Lean reports that a
  name is already declared.

**Do not copy our definitions from the statement file by hand.** An earlier version of this page, of 31 December 2026, said that you can. That was
wrong: Lean then builds a slightly different constant, and the check refuses a correct proof with "Const does not match". `SavingForLibrary.lean`
avoids this. Lean shows a warning about `Goal._proof_1` in this file. You can ignore it. We tested the file with [openai/math at 92b516e](https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/Computability).

If you use `SavingValidation.lean` with the library, change its first line, `import SavingStatement`, to import your copy of `SavingForLibrary.lean`.

## From OpenAI's statement to this one

If you prove OpenAI's `UniformWorstCaseSpec` with another time clause, `SavingValidation.lean` closes the gap:

- `bound_half_of_sqrt`: the clause `W n ≤ C · n · √(ln n)` for all large `n`, with a constant `C > 0`, gives `Bound (1 / 2)`.
- `of_spec`: the same step for any time clause.
- `bound_of_worstCaseSpec`: OpenAI's own clause gives `Bound κ` for every `κ < 1/2`.

```lean
theorem Race.bound : BigOSpeedrun.IntegerMultiplication.Bound ((1 : ℝ) / 2) :=
  BigOSpeedrun.IntegerMultiplication.bound_half_of_sqrt yourTheorem
```

These steps start from `SpecWith`, which is OpenAI's statement with another time clause. So they still ask for linear space and for the exact
largest halting time of each length. Our statement asks for neither. If your proof does not give them, prove `Bound` directly.

## License

OpenAI's file is under the Apache License 2.0 (`LICENSE`). Our part is under the same license.

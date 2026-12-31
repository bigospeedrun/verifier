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

## Files

- `NearSquareRootMultiplication.lean` is OpenAI's file `lean/ComparatorChallenges/NearSquareRootMultiplication.lean` of
  [openai/math at 92b516e](https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/ComparatorChallenges/NearSquareRootMultiplication.lean),
  byte for byte. Our two Lean Verified rows at 1/2 use the same machine.
- `SavingStatement.lean` is the statement: OpenAI's file, byte for byte, and then our part in the namespace
  `BigOSpeedrun.IntegerMultiplication`. The two theorems with `sorry` in OpenAI's part are not targets, and `Race.bound` must
  not use them.
- `SavingValidation.lean` is not trusted. You can copy it into your proof.

All files use Lean `leanprover/lean4:v4.34.1` and Mathlib `d13f23b` (`profiles/lake-manifest.json`).

## Which file to import

OpenAI's library (`lean/OAI/Computability/NearSquareRoot/` and the files that it imports) defines the same machine under the same
names. If your proof already imports those files, do not import `SavingStatement.lean` as well: Lean then reports that a name is
already declared. Instead:

1. Copy only our part of `SavingStatement.lean`, from the comment `Big O Speedrun: integer multiplication` to the end, into a new
   file that imports Mathlib and OpenAI's files. Do not change the definitions.
2. If you use `SavingValidation.lean`, change its first line, `import SavingStatement`, to import your new file.

## From OpenAI's statement to this one

If you prove OpenAI's `UniformWorstCaseSpec` with another time clause, `SavingValidation.lean` closes the gap:

- `bound_half_of_sqrt`: the clause `W n ≤ C · n · √(ln n)` for all large `n`, with a constant `C > 0`, gives `Bound (1 / 2)`.
- `of_spec`: the same step for any time clause.
- `bound_of_worstCaseSpec`: OpenAI's own clause gives `Bound κ` for every `κ < 1/2`.

```lean
theorem Race.bound : BigOSpeedrun.IntegerMultiplication.Bound ((1 : ℝ) / 2) :=
  BigOSpeedrun.IntegerMultiplication.bound_half_of_sqrt yourTheorem
```

## License

OpenAI's file is under the Apache License 2.0 (`LICENSE`). Our part is under the same license.

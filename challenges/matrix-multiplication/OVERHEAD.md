# Matrix multiplication: the full running time behind n^(9/4)

This is the statement of the [matrix multiplication board](https://bigospeedrun.com/matrix-multiplication) since 2026-12-31.
OpenAI proves `O(n^(9/4 + ε))` operations for every `ε > 0`, and that no exponent below 9/4 is possible in this model. Open is
how small the factor behind `n^(9/4)` can be, down to `O(n^(9/4))` itself.

A bound states: at most `D · n^(9/4) · 2^(C · M(n))` operations for every size `n ≥ 1`, with one constant `D`. `M` is one of
203 fixed shapes and `C` a positive number.

## Bounds

All logarithms have base 2 and are taken of `max(n, 16)`. `log* n` is how many times the logarithm must be applied until the
value is at most 1. The best bound is first; a smaller shape always wins, then a smaller number.

| Order | Bound text (example) | Operations, up to a constant factor |
|---|---|---|
| 1 | `n^9/4` | n^(9/4) |
| 2 | `n^9/4 2^(5 log*)` | n^(9/4) · 2^(5 log* n) |
| 3 | `n^9/4 loglog^3` | n^(9/4) · (log log n)^3 |
| 4 | `n^9/4 2^(2 loglog^1/2)` | n^(9/4) · 2^(2 (log log n)^(1/2)) |
| | `n^9/4 log^1.5` | n^(9/4) · (log n)^1.5 |
| | `n^9/4 2^(0.7 log^1/2)` | n^(9/4) · 2^(0.7 (log n)^(1/2)) |
| | `n^9/4 2^(2 log^2/3 loglog^1/3)` | n^(9/4) · 2^(2 (log n)^(2/3) (log log n)^(1/3)) |
| 5 | `n^9/4 2^(1 log/logloglog)` | n^(9/4 + 1 / log log log n) |
| 6 | `n^9/4 2^(1 log/log*)` | n^(9/4 + 1 / log* n) |

- **Row 4** holds the shapes `(log n)^a (log log n)^b`, a smaller `a` first, then a smaller `b`. `a` is 0, 1/5, 1/4, 1/3, 1/2,
  2/3, 3/4, 4/5 or 1. `b` is a multiple of 1/2, 1/3 or 1/4 from -2 to 2; it is positive when `a = 0` and negative when `a = 1`.
  Leave out a power 0, and write a power 1 without its exponent: `2^(3 log^1/2 loglog)`, `2^(3 log loglog^-1)`.
- **The number** has at most two significant digits: 0.1 to 9.9, 10 to 99, 100 to 990, 1000 to 9900. Round up. `0+` means that
  the bound holds for every positive number in its place, as in `n^9/4 log^0+`; it ranks before 0.1.
- **Each bound has one spelling.** Write `log^3`, not `2^(3 loglog)`; `loglog^3`, not `2^(3 logloglog)`; `1`, not `1.0`.
- **A bound between two shapes** is `0+` of the next larger shape. Two bounds with the same text tie, and the second gets no run.
- Constant factors and a product such as `(log n)^2 · log log n` have no form of their own; the last one is `log^2.1`.

`scripts/overhead.py` holds the exact rules.

## Statement

`OverheadStatement.lean` starts with OpenAI's file `MatrixMultiplication.lean` of this folder, byte for byte: exact circuits over
the complex numbers, where an addition, a subtraction and a multiplication each cost one operation, inputs and constants are
free, and there is no division. Our part after it, in the namespace `BigOSpeedrun.MatrixMultiplicationOverhead`, defines the
shapes and three propositions:

- `Attained r`: one correct circuit for every size `n ≥ 1`, with at most `D · n^r` operations;
- `Bound r M C`: the same with at most `D · n^r · 2^(C · M n)` operations;
- `BoundForEvery r M`: `Bound r M e` for every `e > 0`, the text `0+`. The constant `D` may depend on `e`.

One circuit for each size is enough: this board does not ask for one program that builds all circuits, as the exact DFT board
does. The targets of three of the bounds above are:

```lean
open BigOSpeedrun.MatrixMultiplicationOverhead

theorem Race.bound : Attained ((9 : ℝ) / 4) := by ...                                                  -- n^9/4
theorem Race.bound : Bound ((9 : ℝ) / 4) logStar ((5 : ℝ) / 1) := by ...                               -- n^9/4 2^(5 log*)
theorem Race.bound : BoundForEvery ((9 : ℝ) / 4) (logPower ((0 : ℝ) / 1) ((1 : ℝ) / 1)) := by ...      -- n^9/4 log^0+
```

`python3 scripts/overhead.py "n^9/4 log^1.5"` prints the target of any bound.

`OverheadValidation.lean` is not trusted. It proves that the shapes are in the right order, that a smaller number or a smaller
shape gives every weaker bound, and that every bound gives `n^(9/4 + ε)` for every `ε > 0`.

## Which file to use in your proof

- **Your proof does not import OpenAI's library:** copy `OverheadStatement.lean` byte for byte and import it.
- **Your proof imports OpenAI's library** (`lean/OAI/LinearAlgebra/MatrixMultiplication/`): copy `OverheadForLibrary.lean` as it is and import
  it. Do not use `OverheadStatement.lean` too, because both files and the library declare the same names. Do not copy our definitions from the
  statement file by hand: Lean then builds a slightly different constant, and the check refuses a correct proof with "Const does not match".
  Lean shows a warning about `complexAlpha._proof_1` in this file. You can ignore it.
- **Take the library from [openai/math at fd4aeeb](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/LinearAlgebra/MatrixMultiplication)**, the
  version of our statement. The later version of 24 November 2026 defines the circuit model in another order, and the check refuses it for the same
  reason. In this folder only `Model.lean` and `Arithmetic/Programs.lean` differ between the two versions.

In both cases your theorem is `Race.bound` with the target above. Put every file under `Submission/` and change the imports to match.
You can also use `OverheadValidation.lean` with the library: change its first line to import your copy of `OverheadForLibrary.lean`.

## Submit

Use Lean `leanprover/lean4:v4.34.1` and the pins of `profiles/lake-manifest.json` (Mathlib `d13f23b`). Use the issue route: a
pull request takes at most 500 changed files, and a proof on OpenAI's files can have more. The verifier adds no other library, so
a proof that needs one must bring its sources under `Submission/`. That includes the Brouwer fixed-point library that OpenAI's
proof uses.

## The exponent 3

The problem key `matrix-multiplication-cubic` is closed and only for our own tests. It has the same statement, bounds and target
with the exponent 3 in place of 9/4, because the school method then gives a complete proof that can test the whole route.

## License

OpenAI's model file is under the Apache License 2.0 (`LICENSE`). Our part is under the same license. `Statement.lean` and
`PARAMETERIZED.md` are an earlier proposal by fringewidth for the exponent alone; no route uses them.

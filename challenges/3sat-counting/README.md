# 3-SAT: Anthropic's two theorems with the full running time

This is the statement of the [3-SAT board](https://bigospeedrun.com/3sat) for Anthropic's row.
`Challenge.lean` comes from [anthropics/formal-math](https://github.com/anthropics/formal-math) commit
`16a5ce41304fcdaea4e0be7c132e1c361dc26da5`, folder `eth`:

1. their `MainResults.lean`, byte for byte: all definitions, no theorem. Its only import is Mathlib;
2. one comment of ours that marks the place;
3. the two theorems of their `Challenge.lean`, byte for byte, each with `sorry` as its proof.

`LICENSE` and `NOTICE` are their files, unchanged. [provenance.json](provenance.json) has the Git blob and
SHA-256 values. `tests/test_3sat_counting.py` checks the layout and the hashes.

Both theorems are targets:

```lean
theorem MainResults.mainTheorem : MainResults.MainTheorem := by
theorem MainResults.ethIsFalse : MainResults.ETHIsFalse := by
```

## What the theorems say

`MainTheorem` is Theorem 1 of their paper, for every `k`. There are one deterministic machine `M` and one
constant `C`, both chosen before `k`, `n` and the formula. For every k-CNF on `n ≥ 4` variables with `m ≥ 2`
clauses, `M` writes the number of satisfying assignments and stops within

    2^(C · min(k·m/√(log₂ m), k²·n·log₂ log₂ n/√(log₂ n)))

steps, rounded down. With `k = 3` this is time `2^O(n log log n/√(log n))`, the rate of the board row. A formula
is satisfiable when its number of satisfying assignments is not zero.
The score of this rate on the board is `α = 1/2`, attained: the factor `log log n` is inside the `o(1)` of the board's form
`2^(n/(log n)^(α − o(1)))`. The profile gives that score as `bound`.

`ETHIsFalse` is the decision form, without that rate: for every `δ > 0` one machine decides 3-SAT on `n`
variables within `c · 2^(δn)` steps, for every `n` and every 3-CNF with no repeated clause.

| Problem page | `Challenge.lean` |
| --- | --- |
| CNF on `n` variables, at most `k` literals in a clause | `φ : CNF n`, a list of clauses, with `IsKCNF k φ` |
| Output | `binary n (numSat φ)`: the number of satisfying assignments in `n + 1` bits |
| Input | `encInput k φ`: `k` and `n` in unary, then `k` numbers of `⌊log₂ 2n⌋ + 1` bits for each clause |
| Bit operations | the steps of Mathlib's `Turing.FinTM2`: a deterministic machine with finitely many stacks, finitely many states and (the condition `∀ i, Finite (M.tm.Γ i)`) finite stack alphabets |
| One algorithm for all inputs | `M` and `C` come before `k`, `n` and `φ` |
| Time | `timeMin C k m n`; no other factor and no error term |

Points for a reviewer:

- **No hypothesis.** Both targets are closed propositions. They assume nothing.
- **Limits of `MainTheorem`.** Each of the `n` variables occurs in the formula (`AllOccur`), no clause is written
  twice, `n ≥ 4` and `m ≥ 2`. The general 3-SAT input reduces to this in polynomial time: remove repeated clauses,
  rename the variables that occur, and multiply the count by 2 for each variable that does not occur. When fewer than
  4 variables or fewer than 2 clauses remain, count directly; this takes polynomial time. The number of variables
  never goes up, so the rate stays the same. This step is standard, and it is **not** part of `MainTheorem`.
- **Why no `(n + m)^O(1)` factor is needed.** All variables occur and no clause is repeated, so `n ≤ km` and
  `m ≤ (2n + 1)^k`. The polynomial factor is then inside the constant `C`.
- **The bound is not empty.** For `m ≥ 2` and `n ≥ 4` all logarithms in the bound are at least 1, so no case
  divides by zero.

## Difference from the board's route

[../3sat](../3sat/README.md) is the route for submissions. Its bound is `2^(n/(log n)^(α − o(1)))`. The `o(1)`
removes every factor of the size of `log log n`, so that statement cannot hold the rate above. It also uses
another machine (OpenAI's `PrimitiveMachine`) and another input format. This folder does not change that route.

## Run

This profile is closed to issues and PRs. Only a maintainer can run it, with the `Verify a Lean proof` workflow on
GitHub Actions:

- `repo_url`: `https://github.com/anthropics/formal-math`
- `commit`: `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`
- `challenge_file`: `challenges/3sat-counting/Challenge.lean`
- `theorem_names`: `MainResults.ethIsFalse,MainResults.mainTheorem`
- `lean_toolchain`: `leanprover/lean4:v4.33.1`

The run builds the import closure of their `Solution` (810 of the 1,052 modules of `eth`) from the folder `eth`
(`Solution` and `MainResults`) and the nine library folders of `eth/proof`, with the Lean options of their
lakefile. It does not use their Lake files, scripts or compiled objects, and their own `Challenge.lean` is not
staged. Comparator checks the elaborated statements and definitions of their `Solution` against this file, and the
axiom audit admits only `propext`, `Quot.sound` and `Classical.choice`.

`Solution` and `MainResults` get only `autoImplicit = false`, as our challenge does. The other options of their
lakefile change nothing in these two files: `relaxedAutoImplicit` has no effect without `autoImplicit`,
`pp.unicode.fun` only changes printing, and no number there has a large exponent.

Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` are their pins.
[profiles/anthropic-lake-manifest.json](../../profiles/anthropic-lake-manifest.json) has the same package
revisions as their `lake-manifest.json`; only the package name and one branch label differ.

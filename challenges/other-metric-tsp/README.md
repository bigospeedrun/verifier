# Metric TSP approximation ratio: trusted statement

Board: https://bigospeedrun.com/other/metric-tsp

**The verifier does not accept proofs for this statement yet.** You can write a proof against it now. Before the route opens, the
statement can still change after review; the board then says so.

`Statement.lean` is the trusted statement. It is not a proof of a bound. For a rational number `s`, the target is:

```lean
theorem Race.bound : BigOSpeedrun.MetricTSP.Bound s := by
  -- proof supplied by a contributor
```

`Bound s` says: one polynomial-time algorithm, deterministic or randomized, has approximation ratio `3 / 2 - s`. A larger `s` is better.
The classic algorithm of Christofides and Serdyukov has `s = 0`.

## What `Bound s` says

```lean
def HasRatio (r : ℚ) : Prop :=
  ∃ (a b : ℕ) (tour : (I : Instance) → (Fin (I.numBits a b) → Bool) → Equiv.Perm (Fin I.n))
    (M : Turing.TM2ComputableInPolyTime (Input.text (a := a) (b := b)) encodeNats
      fun x => List.ofFn fun i => (tour x.1 x.2 i : ℕ)),
    (∀ k, Finite (M.tm.Γ k)) ∧
    ∀ (I : Instance) (τ : Equiv.Perm (Fin I.n)),
      ((∑ ω, I.cost (tour I ω) : ℕ) : ℚ) / ((2 ^ I.numBits a b : ℕ) : ℚ) ≤ r * (I.cost τ : ℚ)

def Bound (s : ℚ) : Prop :=
  HasRatio (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) - s)
```

- **Instance.** `n ≥ 3` cities and a cost for each pair. The costs are natural numbers, symmetric, 0 from a city to itself, and satisfy the
  triangle inequality. Rational costs become natural numbers by one common factor (`natural_costs` in `Validation.lean`), and every tour
  changes by the same factor.
- **Tour.** `tour I ω` is a permutation of the cities, so each output visits each city once. There is no failure output.
- **Random bits.** The algorithm reads `n ^ a * L ^ b` random bits, where `L` is the length of the text of the instance. The exponents `a`
  and `b` are fixed before the instance, so the number of bits carries no information about it.
- **Expected cost.** On each instance, the average over all strings of random bits counts. A deterministic algorithm is the case where the
  tour does not depend on the bits.
- **Ratio.** The average is at most `r` times the cost of each tour `τ`. That is the same as `r` times the cost of a cheapest tour.
- **Machine and time.** Mathlib's `Turing.TM2ComputableInPolyTime`: one Turing machine with several stacks, whose number of steps is at most
  a polynomial in the length of its input. All its alphabets are finite. The integer factoring board uses the same model.
- **Text.** The input is `n` and then the costs row by row, each in binary (lowest digit first) with an end mark, then the random bits. The
  output is the list of the cities in the order of the tour, written in the same way.

A bound against the value of a linear program also gives `Bound s`, when the algorithm is part of the proof: that value is at most the cost of
each tour. A bound only for the integrality gap does not, because it names no algorithm.

## Tools for a proof

These files are not trusted. Copy them into your sources when they help.

| Your machine | Theorem | File |
|---|---|---|
| reads a list of numbers and a list of random bits, and returns a list of cities | `hasRatio_of_lists` | `Lists.lean` |
| reads only the list of numbers (deterministic) | `hasRatio_of_deterministic` | `Lists.lean` |
| has an alphabet that is not known to be finite | `finiteAlphabets` | `Tools.lean` |

The first two theorems ask for a machine that stops in polynomial time on every list of numbers, also on a list that is not an instance.
`HasRatio` itself asks for this only on instances, so a proof can also use it directly.

The machine must read the text of `Statement.lean`. If your machine reads another text, for example one with rational costs, your proof
needs one more machine that first changes our text into yours. These files do not contain such a machine.

`hasRatio_of_lists` uses the texts of Mahdi JafariRaviz's public statement of the theorem of Karlin, Klein and Oveis Gharan. `Outside.lean` proves
that this statement gives `Bound (1 / 10 ^ 36)`.

## Checks of the statement

`Validation.lean` and `Outside.lean` are not trusted either. All theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

- `bound_mono`: a smaller saving is a weaker claim.
- `not_bound`: `Bound s` is false for `s > 1 / 2`, because no ratio is below 1.
- `hasRatio_iff_cheapest`: for `r ≥ 0`, "each tour" and "a cheapest tour" say the same.
- `encodeNats_injective`: different lists of numbers have different texts.
- `three_cities`: a complete example in this machine model. On instances with 3 cities, a machine that always writes `0, 1, 2` is optimal.
- No machine for all `n` is built here. That `Bound s` is true for some `s` near 0 follows from the literature, and in Lean only from an
  author's proof.

## Versions

The verifier route uses Lean v4.36.0 (`leanprover/lean4:v4.36.0`) and the Mathlib pin in `profiles/v4.36.0-lake-manifest.json`. The same
files also build on Lean v4.34.1 (`leanprover/lean4:v4.34.1`) and the Mathlib pin in `profiles/lake-manifest.json`.

The verifier reads only the folder `Submission`, and it has only Mathlib. Copy each other package that your proof imports into that folder:
[the guide](../../docs/convert-layout.md#a-proof-that-uses-other-packages) has a script for this.

Build with `autoImplicit = false`. Copy the text of `Statement.lean` from its `namespace` line to its end into your sources, without a
change. In place of `import Mathlib`, you can import only the modules that you need. We compared all 31 constants of the statement for
`import Mathlib` and for this list, on both versions, and they are the same: `Mathlib.Computability.TuringMachine.Computable`,
`Mathlib.Logic.Equiv.Fin.Rotate`, `Mathlib.Algebra.BigOperators.Fin`, `Mathlib.Data.Rat.Cast.Order`,
`Mathlib.Algebra.Order.BigOperators.Group.Finset`, `Mathlib.Algebra.Polynomial.Eval.Degree`, `Mathlib.Data.Fintype.Pi` and
`Mathlib.Tactic`.

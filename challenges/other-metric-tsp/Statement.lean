import Mathlib

/-! Big O Speedrun: metric traveling salesman problem (TSP), the target for the approximation ratio `3 / 2 - s`. It is not a proof of a
bound. The machine, its time and the binary digits are Mathlib's (`Turing.TM2ComputableInPolyTime`, `Computability.encodeNat`). The way to
write an instance and a tour is that of Mahdi JafariRaviz's statement of the theorem of Karlin, Klein and Oveis Gharan
(github.com/mahdi-jfri/MetricTSPBelow3Over2, MetricTSP/Comparator/Challenge.lean at 46e728bc, Apache License 2.0; see LICENSE and NOTICE):
the definition `encodeNats` is copied from that file, and `Instance.numbers` is its `instanceList` for our `Instance`. Prepared with
assistance from Claude (Anthropic). -/
namespace BigOSpeedrun.MetricTSP

open Computability

/-- An instance: `n ≥ 3` cities and a cost `c u v` for each pair, a natural number. The costs are symmetric, they are 0 from a city to
itself, and they satisfy the triangle inequality. (For rational costs, multiply by a common denominator: each tour changes by the same
factor.) -/
structure Instance where
  n : ℕ
  three_le : 3 ≤ n
  c : Fin n → Fin n → ℕ
  self : ∀ u, c u u = 0
  symm : ∀ u v, c u v = c v u
  triangle : ∀ u v w, c u w ≤ c u v + c v w

/-- A tour visits the cities in the order `σ 0, σ 1, …, σ (n - 1)`, each city once, and then returns to `σ 0`. This is its cost. -/
def Instance.cost (I : Instance) (σ : Equiv.Perm (Fin I.n)) : ℕ :=
  ∑ i, I.c (σ i) (σ (finRotate I.n i))

/-- A list of natural numbers as text: the binary digits of each number (`some b`, lowest digit first), then the end mark `none`. -/
def encodeNats (l : List ℕ) : List (Option Bool) :=
  l.flatMap fun x => (encodeNat x).map some ++ [none]

/-- The numbers of an instance: `n`, then the costs row by row. -/
def Instance.numbers (I : Instance) : List ℕ :=
  I.n :: (List.finRange I.n).flatMap fun u => (List.finRange I.n).map fun v => I.c u v

/-- The text of an instance. -/
def Instance.text (I : Instance) : List (Option Bool) :=
  encodeNats I.numbers

/-- The number of random bits is `n ^ a * L ^ b`, with `L` the length of the text. The algorithm fixes `a` and `b` for all instances. -/
def Instance.numBits (I : Instance) (a b : ℕ) : ℕ :=
  I.n ^ a * I.text.length ^ b

/-- What the machine reads: an instance and a string of random bits. -/
abbrev Input (a b : ℕ) := (I : Instance) × (Fin (I.numBits a b) → Bool)

/-- The input as text: the instance, then the random bits. -/
def Input.text {a b : ℕ} (x : Input a b) : List (Option Bool ⊕ Bool) :=
  x.1.text.map Sum.inl ++ (List.ofFn x.2).map Sum.inr

/-- One polynomial-time algorithm, deterministic or randomized, has approximation ratio `r`.

`tour I ω` is the tour that the algorithm returns on the instance `I` with the random bits `ω`. One Turing machine `M` with finite
alphabets computes it in time polynomial in the length of its input, and writes the list of the cities in the order of the tour. On each
instance `I`, the average cost over all strings `ω` is at most `r` times the cost of each tour `τ`, so at most `r` times the cost of a
cheapest tour. A deterministic algorithm is the case where `tour I ω` does not depend on `ω`. -/
def HasRatio (r : ℚ) : Prop :=
  ∃ (a b : ℕ) (tour : (I : Instance) → (Fin (I.numBits a b) → Bool) → Equiv.Perm (Fin I.n))
    (M : Turing.TM2ComputableInPolyTime (Input.text (a := a) (b := b)) encodeNats
      fun x => List.ofFn fun i => (tour x.1 x.2 i : ℕ)),
    (∀ k, Finite (M.tm.Γ k)) ∧
    ∀ (I : Instance) (τ : Equiv.Perm (Fin I.n)),
      ((∑ ω, I.cost (tour I ω) : ℕ) : ℚ) / ((2 ^ I.numBits a b : ℕ) : ℚ) ≤ r * (I.cost τ : ℚ)

/-- The target: approximation ratio `3 / 2 - s`. A larger `s` is better. -/
def Bound (s : ℚ) : Prop :=
  HasRatio (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) - s)

end BigOSpeedrun.MetricTSP

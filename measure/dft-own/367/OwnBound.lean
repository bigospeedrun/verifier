import Submission

/-! Our short file for the check of the bound that Halit Ziya KARTAL's v9 (verifier PR 367, HalitZiyaKARTAL/bigO-dft-verifier d6184654) proves (Lead, 2027-01-01). The proof is the author's theorem
`Pro9.B10.Q64.fiveHalf`. This file only restates it in our statement `challenges/dft/OwnBound367.lean`. Branch only; never merged.

The block `BigOSpeedrun.ExactDFT` below is the block of the same name in that statement, byte for byte. After it, nothing is trusted. -/

namespace BigOSpeedrun.ExactDFT

open OAI.PowerSaving Filter Asymptotics

/-- One fixed pair of programs `order, solve` computes the exact DFT of every positive length (`DFTProgram` above, unchanged),
and its work `W n` is `O(n √(log n) · f i n)` for every `i` with `p i`. The programs come before `i`, so they do not depend on it. -/
def WorkWithin {ι : Type} (p : ι → Prop) (f : ι → ℕ → ℝ) : Prop :=
  ∃ order solve W, DFTProgram order solve W ∧
    ∀ i, p i → (fun n : ℕ => (W n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log n) * f i n

/-- One bound: work `O(n √(log n) · f n)`. -/
def WorkIn (f : ℕ → ℝ) : Prop := WorkWithin (fun _ : Unit => True) fun _ => f

/-- The logarithm with base 2. The real numbers 2 and 5 below are casts of natural numbers: a real literal needs a small proof,
which Lean names after the first definition of the same file that needs it, so the same text can give other terms in another file. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log ((2 : ℕ) : ℝ)

/-- One more logarithm with base 2 while the value is above 1, else 0: `log₂ (max x 1)`. -/
noncomputable def step (x : ℝ) : ℝ := log2 (max x 1)

/-- `x + log₂ x + log₂ log₂ x + ...`, the sum that runs while the logarithms are above 0. -/
noncomputable def logSeries (x : ℝ) : ℝ := ∑' i : ℕ, step^[i] x

/-- `⌈log₂ m⌉` for `m ≥ 2`, and 0 for `m ≤ 1`. -/
def clog (m : ℕ) : ℕ := if m ≤ 1 then 0 else (m - 1).log2 + 1

/-- At most `k` steps of `clog`: the number of steps from `m` to a value at most 1. -/
def starFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => if m ≤ 1 then 0 else starFuel k (clog m) + 1

/-- `log* m` with `clog`: `a₀ = m`, `aᵢ₊₁ = ⌈log₂ aᵢ⌉`, and `log* m` is the first `s` with `aₛ ≤ 1`. `m` steps are always enough. -/
def logStar (m : ℕ) : ℕ := starFuel m m

/-- At most `k` steps: the product of `aᵢ - 1` over the `aᵢ > 1` of the chain above. -/
def prodFuel : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, m => if m ≤ 1 then 1 else (m - 1) * prodFuel k (clog m)

/-- `∏ (aᵢ - 1)` over the chain `a₀ = m, aᵢ₊₁ = ⌈log₂ aᵢ⌉` while `aᵢ > 1`. -/
def lowerProd (m : ℕ) : ℕ := prodFuel m m

/-- verifier#367: `(log log n)^(5/2) · e^(√(log log log n))`. -/
noncomputable def factor367 (n : ℕ) : ℝ :=
  Real.log (Real.log n) ^ (((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * Real.exp (Real.sqrt (Real.log (Real.log (Real.log n))))

/-- verifier#397: `(log log n)^(5/2) · e^(c (log log log log n)^2)`, for every `c > 5 / (4 log 2)` with one program. -/
noncomputable def factor397 (c : ℝ) (n : ℕ) : ℝ :=
  Real.log (Real.log n) ^ (((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * Real.exp (c * Real.log (Real.log (Real.log (Real.log n))) ^ 2)

/-- verifier#398, the form of its author: `L₂ · L₃^(L₄ + L₅ + ...)` with `Lₖ` the k-fold logarithm with base 2. -/
noncomputable def factor398 (n : ℕ) : ℝ := log2^[2] (n : ℝ) * (log2^[3] (n : ℝ)) ^ logSeries (log2^[4] (n : ℝ))

/-- verifier#398, the stronger bound of its commit: `L₂ · L₃^L₄`. -/
noncomputable def factor398exact (n : ℕ) : ℝ := log2^[2] (n : ℝ) * (log2^[3] (n : ℝ)) ^ (log2^[4] (n : ℝ))

/-- verifier#450: `√(∏ (aᵢ - 1)) · 2^(69 log* n)`, the product over the chain from `a₂ = ⌈log₂ ⌈log₂ n⌉⌉` on. With the
factor `√(log n)` of `WorkWithin` this is `n · √(∏ over the chain from a₁) · 2^(69 log* n)`. -/
noncomputable def factor450 (n : ℕ) : ℝ := Real.sqrt (lowerProd (clog (clog n))) * ((2 : ℕ) : ℝ) ^ (69 * logStar n)

/-- verifier#453: `2^(69 log* n)`. -/
noncomputable def factor453 (n : ℕ) : ℝ := ((2 : ℕ) : ℝ) ^ (69 * logStar n)

end BigOSpeedrun.ExactDFT

open BigOSpeedrun.ExactDFT

theorem Race.own367 : WorkIn factor367 := by
  obtain ⟨⟨o, s, a, b, h, hW, -⟩, -⟩ := Pro9.B10.Q64.fiveHalf
  refine ⟨o, s, _, h, fun _ _ => hW.congr_right fun n => ?_⟩
  simp only [Pro9.Rate.sharp, factor367, OAI.PowerSaving.Timing.logN, OAI.PowerSaving.Timing.logLogN, Nat.cast_ofNat]
  ring

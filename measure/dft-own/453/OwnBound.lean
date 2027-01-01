import Submission
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Our short file for the check of the bound that Halit Ziya KARTAL's logception4 (verifier PR 453, HalitZiyaKARTAL/bigO-dft-verifier 381102d6) proves (Lead, 2027-01-01). The proof is the author's theorem
`Race.logception4`. This file only restates it in our statement `challenges/dft/OwnBound453.lean`. Branch only; never merged.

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

namespace BigOSpeedrun.ExactDFT.Common

/-- `k · log 2 ≤ log n` when `2^k ≤ n`. -/
theorem pow_log_le {k n : ℕ} (h : 2 ^ k ≤ n) : (k : ℝ) * Real.log 2 ≤ Real.log n := by
  have h0 : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : ((2 : ℝ) ^ k) ≤ n := by exact_mod_cast h
  have := Real.log_le_log h0 h1
  rwa [Real.log_pow] at this

end BigOSpeedrun.ExactDFT.Common

namespace BigOSpeedrun.ExactDFT.Own453

open Filter Asymptotics BigOSpeedrun.ExactDFT.Common

theorem clog_eq : clog = Rate.lg := rfl

theorem starFuel_eq : ∀ k m : ℕ, m ≤ k → starFuel k m = Rate.star m
  | 0, m, h => by
    obtain rfl : m = 0 := by omega
    rw [Rate.star, dite_eq_left (by omega)]
    rfl
  | k + 1, m, h => by
    rw [Rate.star]
    by_cases hm : m ≤ 1
    · rw [dite_eq_left hm]
      simp only [starFuel, ite_eq_left hm]
    · rw [dite_eq_right hm]
      simp only [starFuel, ite_eq_right hm]
      rw [clog_eq, starFuel_eq k _ (by have := Rate.smaller (show 1 < m by omega); omega)]

theorem logStar_eq (m : ℕ) : logStar m = Rate.star m := starFuel_eq m m le_rfl

/-- From the author's theorem: `W n ≤ √(log₂ n + 1) · C n 2^(69 log* n)`, and `log₂ n + 1 ≤ 3 log n`. -/
theorem own : WorkIn factor453 := by
  obtain ⟨o, s, W, h, C, hC⟩ := Race.logception4
  refine ⟨o, s, W, h, fun _ _ => IsBigO.of_bound (Real.sqrt 3 * C) ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  set K := C * n * 2 ^ (69 * Rate.star n) with hK
  have hn0 : n ≠ 0 := by omega
  -- 2^(W²) ≤ n^(K²) ≤ 2^((log₂ n + 1) K²), so W² ≤ (log₂ n + 1) K².
  have a : n ^ (K ^ 2) ≤ 2 ^ ((n.log2 + 1) * K ^ 2) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_log2_self.le _
  have b : W n ^ 2 ≤ (n.log2 + 1) * K ^ 2 :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp ((hC n hn).trans a)
  have br : ((W n : ℝ)) ^ 2 ≤ ((n.log2 : ℝ) + 1) * (K : ℝ) ^ 2 := by exact_mod_cast b
  -- log₂ n + 1 ≤ 3 log n for n ≥ 2.
  have l1 := pow_log_le (Nat.log2_self_le hn0)
  have l2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have l3 := Real.log_two_gt_d9
  have l4 : (0 : ℝ) ≤ n.log2 := Nat.cast_nonneg _
  have l5 : ((n.log2 : ℝ) + 1) ≤ 3 * Real.log n := by nlinarith
  have hl : 0 ≤ Real.log n := by linarith
  have w : (W n : ℝ) ≤ Real.sqrt 3 * Real.sqrt (Real.log n) * K := by
    have e1 : (W n : ℝ) = Real.sqrt ((W n : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    rw [e1, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_sq (Nat.cast_nonneg K), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (br.trans (mul_le_mul_of_nonneg_right l5 (by positivity)))
  have kf : (K : ℝ) = C * ((n : ℝ) * factor453 n) := by
    simp only [hK, factor453, logStar_eq, Nat.cast_ofNat]
    push_cast
    ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by unfold factor453; positivity)]
  calc (W n : ℝ) ≤ Real.sqrt 3 * Real.sqrt (Real.log n) * K := w
    _ = Real.sqrt 3 * C * ((n : ℝ) * Real.sqrt (Real.log n) * factor453 n) := by rw [kf]; ring

end BigOSpeedrun.ExactDFT.Own453

theorem Race.own453 : WorkIn factor453 := BigOSpeedrun.ExactDFT.Own453.own

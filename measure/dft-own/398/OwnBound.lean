import Submission
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Our short file for the check of the bound that Halit Ziya KARTAL's v10 (verifier PR 398, HalitZiyaKARTAL/bigO-dft-verifier 711db821) proves (Lead, 2027-01-01). The proof is the author's theorem
`Race.seven_pair` (its part `RealSeven`). This file only restates it in our statement `challenges/dft/OwnBound398.lean`. Branch only; never merged.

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

namespace BigOSpeedrun.ExactDFT.Own398

open Pro9.B10.LineWalsh Pro9.B10.LineWalsh.Receipt Filter Asymptotics

theorem log2_eq (x : ℝ) : log2 x = Real.log x / Real.log 2 := by rw [log2, Nat.cast_ofNat]

theorem tower_eq (k n : ℕ) : tower k n = log2^[k] (n : ℝ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, log2_eq]; rfl

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem step_nonneg (x : ℝ) : 0 ≤ step x :=
  div_nonneg (Real.log_nonneg (le_max_right _ _)) log_two_pos.le

theorem step_of_le {x : ℝ} (h : x ≤ 1) : step x = 0 := by
  rw [step, max_eq_right h, log2_eq, Real.log_one, zero_div]

/-- One step takes at least 1/2 away: `log₂ x ≤ x - 1/2` for `x > 1`. -/
theorem step_le (x : ℝ) (h : 1 < x) : step x ≤ x - 1 / 2 := by
  rw [step, max_eq_left h.le, log2_eq, div_le_iff₀ log_two_pos]
  have e : Real.log x = Real.log (2 * x / 3) + Real.log (3 / 2) := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  have a := Real.log_le_sub_one_of_pos (show 0 < 2 * x / 3 by positivity)
  have b := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have c := Real.log_two_gt_d9
  nlinarith

theorem iter_le (x : ℝ) : ∀ i : ℕ, step^[i] x ≤ max 0 (x - i / 2)
  | 0 => by
    simp only [Function.iterate_zero, id, Nat.cast_zero, zero_div, sub_zero]
    exact le_max_right _ _
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := iter_le x i
    by_cases h : 1 < step^[i] x
    · have h1 := step_le _ h
      have h2 : step^[i] x ≤ x - i / 2 := by
        rcases le_max_iff.mp ih with h3 | h3
        · linarith
        · exact h3
      push_cast
      exact le_max_of_le_right (by linarith)
    · rw [step_of_le (not_lt.mp h)]
      exact le_max_left _ _

theorem iter_nonneg (x : ℝ) (i : ℕ) (hi : i ≠ 0) : 0 ≤ step^[i] x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [Function.iterate_succ_apply']
  exact step_nonneg _

/-- The sum has finitely many terms that are not 0. -/
theorem summable_iter (x : ℝ) : Summable fun i : ℕ => step^[i] x := by
  apply summable_of_ne_finset_zero (s := Finset.range (⌈2 * x⌉₊ + 1))
  intro i hi
  rw [Finset.mem_range, not_lt] at hi
  have h1 : 2 * x ≤ i := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * x⌉₊ ≤ i))
  have h2 := iter_le x i
  have h3 : max 0 (x - i / 2) = 0 := max_eq_left (by linarith)
  exact le_antisymm (h3 ▸ h2) (iter_nonneg x i (by omega))

theorem le_logSeries (x : ℝ) : x ≤ logSeries x := by
  have h := (summable_iter x).le_tsum 0 fun j hj => iter_nonneg x j hj
  simpa [logSeries] using h

theorem tendsto_iter : ∀ k : ℕ, Tendsto (fun n : ℕ => log2^[k] (n : ℝ)) atTop atTop
  | 0 => tendsto_natCast_atTop_atTop
  | k + 1 => by
    simp only [Function.iterate_succ_apply', log2_eq]
    exact (Real.tendsto_log_atTop.atTop_div_const log_two_pos).comp (tendsto_iter k)

/-- The commit proves `L₂ · L₃^L₄` (Race.seven_pair, RealSeven). -/
theorem exact : WorkIn factor398exact := by
  obtain ⟨⟨o, s, W, h, -, -, -, hR, -⟩, -⟩ := Race.seven_pair
  refine ⟨o, s, W, h, fun _ _ => ?_⟩
  have key : ∀ n : ℕ, (n : ℝ) * √(tower 1 n) * tower 2 n * stop n =
      (Real.sqrt (Real.log 2))⁻¹ * ((n : ℝ) * Real.sqrt (Real.log n) * factor398exact n) := by
    intro n
    simp only [stop, factor398exact, tower_eq]
    rw [show log2^[1] (n : ℝ) = Real.log n / Real.log 2 from log2_eq _, Real.sqrt_div' _ log_two_pos.le]
    ring
  exact (hR.congr_right key).trans (isBigO_const_mul_self _ _ _)

/-- The form of the author, `L₂ · L₃^(L₄ + L₅ + ...)`, follows: `L₃ ≥ 1` and `L₄ ≤ L₄ + L₅ + ...`. -/
theorem author : WorkIn factor398 := by
  obtain ⟨o, s, W, h, hW⟩ := exact
  refine ⟨o, s, W, h, fun u hu => (hW u hu).trans (IsBigO.of_bound 1 ?_)⟩
  filter_upwards [(tendsto_iter 2).eventually_ge_atTop 0, (tendsto_iter 3).eventually_ge_atTop 1,
    (tendsto_iter 4).eventually_ge_atTop 0, eventually_ge_atTop 1] with n h2 h3 h4 hn
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have e : factor398exact n ≤ factor398 n :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h3 (le_logSeries _)) h2
  have p : 0 ≤ factor398exact n := mul_nonneg h2 (Real.rpow_nonneg (by linarith) _)
  have q : 0 ≤ factor398 n := p.trans e
  have r : (0 : ℝ) ≤ (n : ℝ) * Real.sqrt (Real.log n) := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg r p), Real.norm_of_nonneg (mul_nonneg r q), one_mul]
  exact mul_le_mul_of_nonneg_left e r

end BigOSpeedrun.ExactDFT.Own398

theorem Race.own398 : WorkIn factor398 := BigOSpeedrun.ExactDFT.Own398.author

theorem Race.own398exact : WorkIn factor398exact := BigOSpeedrun.ExactDFT.Own398.exact

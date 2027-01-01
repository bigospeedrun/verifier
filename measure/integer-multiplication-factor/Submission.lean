import SharpSpec
import AdaptiveMultiplierWorkDraftWiringTail
import Submission.SavingForLibrary

/-! Our short file for the check of Max Petersen's explicit rate (mvp593/math at 224c1fe8, verifier issue 363). The proof is the author's theorem
`adaptiveMultiplier_sharp`. This file only restates its time clause in our statement. `Submission/SavingForLibrary.lean` is the file of the same
name in challenges/integer-multiplication. -/

namespace BigOSpeedrun.IntegerMultiplication

open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot

/-! From here on nothing is trusted: the step from Max Petersen's `SharpWorstCaseSpec` (`SharpSpec.lean`) to our statement. The machine
is the same. In the time clause, `ln` is at most our `log`, and `exp (C * p) ≤ 2 ^ (2 * C * p)`. A bound for all large `n` gives one for
every `n ≥ 1` with a larger constant. The exact largest halting time and the linear space are not needed. -/

open Filter

theorem four_le_log (n : ℕ) : 4 ≤ log n := by
  have h : Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) = 4 := by
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]; norm_num
  calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := h.symm
    _ ≤ log n := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)

theorem two_le_logLog (n : ℕ) : 2 ≤ logLog n := by
  have h : Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) = 2 := by
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]; norm_num
  calc (2 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) := h.symm
    _ ≤ logLog n := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith [four_le_log n])

theorem one_le_logLogLog (n : ℕ) : 1 ≤ logLogLog n := by
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ logLogLog n := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (two_le_logLog n)

/-- The natural logarithm is at most the one with base 2, from 1 on. -/
theorem ln_le_logb {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ Real.logb 2 x := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
  nlinarith [Real.log_nonneg hx]

theorem one_add_ln_le_log {n : ℕ} (hn : 16 ≤ n) : 1 + Real.log n ≤ log n := by
  have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : log n = Real.log n / Real.log 2 := by rw [log, max_eq_left h16, Real.logb]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : Real.log n = log n * Real.log 2 := by rw [h1]; field_simp
  rw [h3]
  nlinarith [four_le_log n, Real.log_two_lt_d9]

/-- A bound for all large `n` gives one for every `n ≥ 1`, with another constant. -/
theorem all_of_eventually {f g : ℕ → ℝ} (hg : ∀ n, 1 ≤ n → 0 < g n) {C : ℝ} (h : ∀ᶠ n in atTop, f n ≤ C * g n) :
    ∃ D : ℝ, 0 < D ∧ ∀ n, 1 ≤ n → f n ≤ D * g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hs : 0 ≤ ∑ k ∈ Finset.range N, |f k / g k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨|C| + ∑ k ∈ Finset.range N, |f k / g k| + 1, by positivity, fun n hn => ?_⟩
  have hp := hg n hn
  rcases le_or_gt N n with h1 | h1
  · refine (hN n h1).trans (mul_le_mul_of_nonneg_right ?_ hp.le)
    linarith [le_abs_self C]
  · have h2 : |f n / g n| ≤ ∑ k ∈ Finset.range N, |f k / g k| :=
      Finset.single_le_sum (f := fun k => |f k / g k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 h1)
    have h3 : f n = f n / g n * g n := by field_simp
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ hp.le
    linarith [le_abs_self (f n / g n), abs_nonneg C]

theorem sharpPenalty_le {n : ℕ} (hn : 16 ≤ n) : sharpPenalty (sharpLogWidth n) ≤ logLogPower (5 / 6) (1 / 3) n := by
  have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : Real.exp 1 ≤ 1 + Real.log n := by
    have h1 : Real.log ((2 : ℝ) ^ (4 : ℕ)) ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  have hpos : 0 < 1 + Real.log n := (Real.exp_pos 1).trans_le e1
  have w1 : 1 ≤ sharpLogWidth n := (Real.le_log_iff_exp_le hpos).2 e1
  have w2 : sharpLogWidth n ≤ logLog n :=
    (Real.log_le_log hpos (one_add_ln_le_log hn)).trans (ln_le_logb (by linarith [four_le_log n]))
  have w3 : Real.log (sharpLogWidth n) ≤ logLogLog n :=
    (Real.log_le_log (by linarith) w2).trans (ln_le_logb (by linarith [two_le_logLog n]))
  have a1 : sharpLogWidth n ^ (5 / 6 : ℝ) ≤ logLog n ^ (5 / 6 : ℝ) := Real.rpow_le_rpow (by linarith) w2 (by norm_num)
  have a2 : Real.log (sharpLogWidth n) ^ (1 / 3 : ℝ) ≤ logLogLog n ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (Real.log_nonneg w1) w3 (by norm_num)
  exact mul_le_mul a1 a2 (Real.rpow_nonneg (Real.log_nonneg w1) _) (Real.rpow_nonneg (by linarith [two_le_logLog n]) _)

theorem exp_le_two_rpow {C p q : ℝ} (hC : 0 < C) (hq : 0 ≤ q) (h : p ≤ q) : Real.exp (C * p) ≤ (2 : ℝ) ^ (2 * C * q) := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
  have h1 : C * p ≤ C * q := mul_le_mul_of_nonneg_left h hC.le
  nlinarith [mul_nonneg hC.le hq, Real.log_two_gt_d9]

theorem boundForSome_of_sharp (h : SharpWorstCaseSpec) : BoundForSome (1 / 2) (logLogPower (5 / 6) (1 / 3)) := by
  obtain ⟨A, Q, I, a, q, i, bit, sep, blank, inp, out, start, m, W, S, h1, h2, h3, ⟨C, hC, hW⟩, h5, H⟩ := h
  have hM : ∀ n, 0 ≤ logLogPower (5 / 6) (1 / 3) n := fun n =>
    mul_nonneg (Real.rpow_nonneg (by linarith [two_le_logLog n]) _) (Real.rpow_nonneg (by linarith [one_le_logLogLog n]) _)
  have hg : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) * log n ^ (1 - 1 / 2 : ℝ) * (2 : ℝ) ^ (2 * C * logLogPower (5 / 6) (1 / 3) n) := by
    intro n hn
    have b1 : (0 : ℝ) < n := by exact_mod_cast hn
    have b2 : 0 < log n := by linarith [four_le_log n]
    positivity
  have hev : ∀ᶠ n : ℕ in atTop,
      (W n : ℝ) ≤ C * ((n : ℝ) * log n ^ (1 - 1 / 2 : ℝ) * (2 : ℝ) ^ (2 * C * logLogPower (5 / 6) (1 / 3) n)) := by
    filter_upwards [hW, eventually_ge_atTop 16] with n c1 c2
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have c3 : (1 + Real.log n) ^ (1 / 2 : ℝ) ≤ log n ^ (1 - 1 / 2 : ℝ) := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      exact Real.rpow_le_rpow (by linarith) (one_add_ln_le_log c2) (by norm_num)
    have c5 : 0 < log n := by linarith [four_le_log n]
    have c4 := exp_le_two_rpow hC (hM n) (sharpPenalty_le c2)
    calc (W n : ℝ) ≤ C * n * (1 + Real.log n) ^ (1 / 2 : ℝ) * Real.exp (C * sharpPenalty (sharpLogWidth n)) := c1
      _ ≤ C * n * log n ^ (1 - 1 / 2 : ℝ) * (2 : ℝ) ^ (2 * C * logLogPower (5 / 6) (1 / 3) n) := by gcongr
      _ = _ := by ring
  obtain ⟨D, hD, hD'⟩ := all_of_eventually hg hev
  refine ⟨2 * C, by positivity, D, hD, A, Q, I, a, q, i, bit, sep, blank, inp, out, start, m, h1, h2, h3, fun n hn x y hx hy => ?_⟩
  obtain ⟨t, c, z, r1, r2, r3, r4, r5, -⟩ := H n hn x y hx hy
  refine ⟨t, c, z, r1, r2, r3, r4, r5, ?_⟩
  have ht : t ≤ W n := (h5 n hn).2 ⟨x, y, hx, hy, c, r1, r2⟩
  exact (by exact_mod_cast ht : (t : ℝ) ≤ W n).trans (hD' n hn)

end BigOSpeedrun.IntegerMultiplication

theorem Race.bound : BigOSpeedrun.IntegerMultiplication.BoundForSome ((1 : ℝ) / 2)
    (BigOSpeedrun.IntegerMultiplication.logLogPower ((5 : ℝ) / 6) ((1 : ℝ) / 3)) :=
  BigOSpeedrun.IntegerMultiplication.boundForSome_of_sharp
    AdaptiveTape.MultiplierWorkDraft.adaptiveMultiplier_sharp

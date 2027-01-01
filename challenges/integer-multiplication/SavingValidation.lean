import SavingStatement
/-! Checks of `SavingStatement.lean`. Not trusted, and not part of any target.
A higher `κ` is a better bound (`Bound.mono`); `κ = 1/2` is `n √(log n)` and `κ = 1` is `n` (`bound_half_iff`, `bound_one_iff`).
A proof of OpenAI's statement with another time clause gives our statement (`of_spec`): `W n ≤ C n √(ln n)` for all large `n`
gives `κ = 1/2` (`bound_half_of_sqrt`), and their own clause gives every `κ < 1/2` (`bound_of_worstCaseSpec`). -/
open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot Filter

namespace BigOSpeedrun.IntegerMultiplication

theorem four_le_log (n : ℕ) : 4 ≤ log n := by
  have h : Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) = 4 := by
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]; norm_num
  calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := h.symm
    _ ≤ log n := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)

/-- The smallest length: the logarithm is 4 there, not 0. -/
theorem log_one : log 1 = 4 := by
  have h : Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) = 4 := by
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]; norm_num
  rw [log, ← h]; norm_num

theorem ln_le_log {n : ℕ} (hn : 1 ≤ n) : Real.log n ≤ log n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log n ≤ Real.logb 2 n := by
    rw [Real.logb, le_div_iff₀ h3]; nlinarith [Real.log_nonneg h1]
  exact h4.trans (Real.logb_le_logb_of_le (by norm_num) (by linarith) (le_max_left _ _))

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

theorem MultipliesIn.mono {S T : ℕ → ℝ} (h : ∀ n, 1 ≤ n → S n ≤ T n) : MultipliesIn S → MultipliesIn T := by
  rintro ⟨A, Q, I, a, q, i, bit, sep, blank, inp, out, start, m, h1, h2, h3, H⟩
  refine ⟨A, Q, I, a, q, i, bit, sep, blank, inp, out, start, m, h1, h2, h3, fun n hn x y hx hy => ?_⟩
  obtain ⟨t, c, z, r1, r2, r3, r4, r5, r6⟩ := H n hn x y hx hy
  exact ⟨t, c, z, r1, r2, r3, r4, r5, r6.trans (h n hn)⟩

/-- A higher `κ` is a better bound. -/
theorem Bound.mono {κ μ : ℝ} (h : κ ≤ μ) : Bound μ → Bound κ := by
  rintro ⟨D, hD, H⟩
  refine ⟨D, hD, H.mono fun n _ => ?_⟩
  have h1 : (1 : ℝ) ≤ log n := by linarith [four_le_log n]
  have h2 : log n ^ (1 - μ) ≤ log n ^ (1 - κ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)) hD.le

theorem bound_half_iff : Bound (1 / 2) ↔ ∃ D : ℝ, 0 < D ∧ MultipliesIn fun n => D * (n * √(log n)) := by
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [Bound, h, Real.sqrt_eq_rpow]

theorem bound_one_iff : Bound 1 ↔ ∃ D : ℝ, 0 < D ∧ MultipliesIn fun n => D * n := by
  simp only [Bound, sub_self, Real.rpow_zero, mul_one]

/-- OpenAI's `UniformWorstCaseSpec` with any time clause in place of theirs. -/
def SpecWith (P : (ℕ → ℕ) → Prop) : Prop :=
  ∃ (A Q I : Type) (_ : Finite A) (_ : Finite Q) (_ : Finite I)
    (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I) (W : ℕ → ℕ) (S : ℕ),
    Function.Injective bit ∧ (∀ b, bit b ≠ sep ∧ bit b ≠ blank) ∧ sep ≠ blank ∧ P W ∧
    (∀ n : ℕ, 0 < n → IsGreatest
      (haltingTimes m (initialConfig start inp bit sep blank) n) (W n)) ∧
    ∀ n : ℕ, 0 < n → ∀ x y : List Bool, x.length = n → y.length = n →
      let init := initialConfig start inp bit sep blank x y
      ∃ (t : ℕ) (finish : TM.Config A Q I) (z : List Bool),
        Trace (TM.advance m) init t finish ∧ TM.advance m finish = none ∧
        TM.whole blank (z.map bit) (finish.tape out) ∧ z.length = 2*n ∧
        bitValue z = bitValue x*bitValue y ∧ VisitsAtMost m init t (S*n)

theorem specWith_openai : UniformWorstCaseSpec ↔ SpecWith fun W => ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧
    ∀ᶠ n in atTop, (W n : ℝ) ≤ n*(1+Real.log n)^((1 : ℝ) / (2 : ℕ) + δ n) := Iff.rfl

/-- A proof of OpenAI's statement with a time clause `W n ≤ C · T n` for all large `n` gives ours: the exact maximum and the
linear space are not needed. -/
theorem of_spec {P : (ℕ → ℕ) → Prop} {T : ℕ → ℝ} (hT : ∀ n, 1 ≤ n → 0 < T n)
    (hP : ∀ W, P W → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (W n : ℝ) ≤ C * T n) (h : SpecWith P) :
    ∃ D : ℝ, 0 < D ∧ MultipliesIn fun n => D * T n := by
  obtain ⟨A, Q, I, a, q, i, bit, sep, blank, inp, out, start, m, W, S, h1, h2, h3, h4, h5, H⟩ := h
  obtain ⟨C, hC⟩ := hP W h4
  obtain ⟨D, hD, hD'⟩ := all_of_eventually hT hC
  refine ⟨D, hD, A, Q, I, a, q, i, bit, sep, blank, inp, out, start, m, h1, h2, h3, fun n hn x y hx hy => ?_⟩
  obtain ⟨t, c, z, r1, r2, r3, r4, r5, -⟩ := H n hn x y hx hy
  refine ⟨t, c, z, r1, r2, r3, r4, r5, ?_⟩
  have ht : t ≤ W n := (h5 n hn).2 ⟨x, y, hx, hy, c, r1, r2⟩
  exact (by exact_mod_cast ht : (t : ℝ) ≤ W n).trans (hD' n hn)

/-- OpenAI's statement with the time clause `W n ≤ C n √(ln n)` for all large `n` gives `κ = 1/2`. -/
theorem bound_half_of_sqrt
    (h : SpecWith fun W => ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (W n : ℝ) ≤ C * n * √(Real.log n)) : Bound (1 / 2) := by
  refine bound_half_iff.2 (of_spec (T := fun n => n * √(log n)) (fun n hn => ?_) (fun W hW => ?_) h)
  · have h1 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : 0 < √(log n) := Real.sqrt_pos.2 (by linarith [four_le_log n])
    positivity
  obtain ⟨C, hC, hW⟩ := hW
  refine ⟨C, ?_⟩
  filter_upwards [hW, eventually_ge_atTop 1] with n h1 h2
  refine h1.trans ?_
  rw [mul_assoc]
  gcongr
  exact ln_le_log h2

/-- OpenAI's own statement gives every `κ < 1/2`. It does not say `κ = 1/2`. -/
theorem bound_of_worstCaseSpec {κ : ℝ} (hκ : κ < 1 / 2) (h : UniformWorstCaseSpec) : Bound κ := by
  refine of_spec (T := fun n => n * log n ^ (1 - κ)) (fun n hn => ?_) (fun W hW => ?_) (specWith_openai.1 h)
  · have h1 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : 0 < log n := by linarith [four_le_log n]
    positivity
  obtain ⟨δ, hδ, hW⟩ := hW
  refine ⟨2 ^ (1 - κ), ?_⟩
  have hpos : (0 : ℝ) < 1 / 2 - κ := by linarith
  filter_upwards [hW, eventually_ge_atTop 1, hδ.eventually (gt_mem_nhds hpos)] with n h1 h2 h3
  have a1 : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast h2)
  have a2 := ln_le_log h2
  have a3 := four_le_log n
  have a4 : ((1 : ℝ) / (2 : ℕ)) + δ n ≤ 1 - κ := by push_cast; linarith
  have a5 : (1 + Real.log n) ^ ((1 : ℝ) / (2 : ℕ) + δ n) ≤ 2 ^ (1 - κ) * log n ^ (1 - κ) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) a4).trans
      (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
  calc (W n : ℝ) ≤ n * (1 + Real.log n) ^ ((1 : ℝ) / (2 : ℕ) + δ n) := h1
    _ ≤ n * (2 ^ (1 - κ) * log n ^ (1 - κ)) := mul_le_mul_of_nonneg_left a5 (Nat.cast_nonneg n)
    _ = _ := by ring

/-! The factor behind `n * (log n) ^ (1 - κ)`: `C = 0` is `Bound κ`, a negative `C` is better, a smaller `C` is better. -/

theorem boundWithFactor_zero (κ : ℝ) (M : ℕ → ℝ) : BoundWithFactor κ M 0 ↔ Bound κ := by
  simp [BoundWithFactor, Bound]

theorem BoundWithFactor.mono {κ : ℝ} {M : ℕ → ℝ} (hM : ∀ n, 0 ≤ M n) {C E : ℝ} (h : C ≤ E) :
    BoundWithFactor κ M C → BoundWithFactor κ M E := by
  rintro ⟨D, hD, H⟩
  refine ⟨D, hD, H.mono fun n _ => ?_⟩
  have h1 : (2 : ℝ) ^ (C * M n) ≤ (2 : ℝ) ^ (E * M n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right h (hM n))
  have h2 : 0 < log n := by linarith [four_le_log n]
  gcongr

theorem bound_of_negative {κ : ℝ} {M : ℕ → ℝ} (hM : ∀ n, 0 ≤ M n) {C : ℝ} (hC : C ≤ 0) (h : BoundWithFactor κ M C) : Bound κ :=
  (boundWithFactor_zero κ M).1 (h.mono hM hC)

theorem BoundForEvery.some {κ : ℝ} {M : ℕ → ℝ} (h : BoundForEvery κ M) : BoundForSome κ M := ⟨1, one_pos, h 1 one_pos⟩

/-- A shape that is small against `log log n` gives every worse power of the logarithm. -/
theorem BoundForSome.bound {κ μ : ℝ} {M : ℕ → ℝ}
    (hM : ∀ C : ℝ, 0 < C → ∃ K : ℝ, ∀ n, C * M n ≤ K + (κ - μ) * logLog n) (h : BoundForSome κ M) : Bound μ := by
  obtain ⟨C, hC, D, hD, H⟩ := h
  obtain ⟨K, hK⟩ := hM C hC
  refine ⟨D * (2 : ℝ) ^ K, by positivity, H.mono fun n _ => ?_⟩
  have h2 : 0 < log n := by linarith [four_le_log n]
  have h3 : (2 : ℝ) ^ logLog n = log n := Real.rpow_logb (by norm_num) (by norm_num) h2
  have h4 : (2 : ℝ) ^ (C * M n) ≤ (2 : ℝ) ^ K * log n ^ (κ - μ) := by
    calc (2 : ℝ) ^ (C * M n) ≤ (2 : ℝ) ^ (K + (κ - μ) * logLog n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (hK n)
      _ = (2 : ℝ) ^ K * log n ^ (κ - μ) := by
        rw [Real.rpow_add (by norm_num), mul_comm (κ - μ), Real.rpow_mul (by norm_num), h3]
  calc D * (n * log n ^ (1 - κ) * (2 : ℝ) ^ (C * M n)) ≤ D * (n * log n ^ (1 - κ) * ((2 : ℝ) ^ K * log n ^ (κ - μ))) := by gcongr
    _ = D * (2 : ℝ) ^ K * (n * (log n ^ (1 - κ) * log n ^ (κ - μ))) := by ring
    _ = _ := by rw [← Real.rpow_add h2]; ring_nf

end BigOSpeedrun.IntegerMultiplication

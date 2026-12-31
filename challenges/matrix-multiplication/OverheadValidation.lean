import OverheadStatement
/-! Checks of `OverheadStatement.lean`. Not trusted, and not part of any target.
Every shape of `scripts/overhead.py` is at least 0 (`nonneg`) and their order is right (`chain`); a smaller shape with any
constant gives the `0+` bound of a larger one (`shape_order`), a smaller constant gives a larger one (`mono`), and every bound
gives the exponent bound with every `ε > 0` (`below_plain`). -/
open Filter Asymptotics OAI.MatrixMultiplication.Arithmetic

namespace BigOSpeedrun.MatrixMultiplicationOverhead

variable {r : ℝ}

theorem log_ge (n : ℕ) : 4 ≤ log n := by
  unfold log; rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
  exact le_trans (by norm_num) (le_max_right _ _)
theorem logLog_ge (n : ℕ) : 2 ≤ logLog n := by
  have := log_ge n
  unfold logLog; rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
theorem logLogLog_ge (n : ℕ) : 1 ≤ logLogLog n := by
  have := logLog_ge n
  unfold logLogLog; rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; norm_num; linarith
theorem logPower_pos (a b : ℝ) (n : ℕ) : 0 < logPower a b n := by
  have := log_ge n; have := logLog_ge n; unfold logPower; positivity

/-- log^K and loglog^K are the shapes (0,1) and logLogLog. -/
theorem log_pow (K : ℝ) (n : ℕ) : (2 : ℝ) ^ (K * logPower 0 1 n) = log n ^ K := by
  have := log_ge n
  unfold logPower logLog; rw [Real.rpow_zero, one_mul, Real.rpow_one, mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
theorem loglog_pow (K : ℝ) (n : ℕ) : (2 : ℝ) ^ (K * logLogLog n) = logLog n ^ K := by
  have := logLog_ge n
  unfold logLogLog; rw [mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]

/-- `C = 0` is the attained `n ^ r`, for every shape. -/
theorem bound_zero_iff (M : ℕ → ℝ) : Bound r M 0 ↔ Attained r := by
  simp [Bound, Attained]

/-- The general step: pointwise comparison of the overheads up to a constant. -/
theorem step {M M' : ℕ → ℝ} {C C' K : ℝ} (h : ∀ n, C' * M' n ≤ K + C * M n) (hb : Bound r M' C') : Bound r M C := by
  obtain ⟨D, hD, h1⟩ := hb
  refine ⟨D * 2 ^ K, by positivity, fun n hn => ?_⟩
  obtain ⟨P, hP, hc⟩ := h1 n hn
  refine ⟨P, hP, hc.trans ?_⟩
  have : (2 : ℝ) ^ (C' * M' n) ≤ 2 ^ K * 2 ^ (C * M n) := by
    rw [← Real.rpow_add (by norm_num)]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (h n)
  calc D * (n : ℝ) ^ r * 2 ^ (C' * M' n)
      ≤ D * (n : ℝ) ^ r * (2 ^ K * 2 ^ (C * M n)) := by gcongr
    _ = _ := by ring

theorem mono {M : ℕ → ℝ} (hM : ∀ n, 0 ≤ M n) {C C' : ℝ} (h : C' ≤ C) : Bound r M C' → Bound r M C :=
  step (K := 0) fun n => by rw [zero_add]; exact mul_le_mul_of_nonneg_right h (hM n)

/-- A smaller shape with any C beats "0+" of a larger shape. -/
theorem shape_order {M M' : ℕ → ℝ} (hM : ∀ n, 0 ≤ M n) (ho : M' =o[atTop] M) {C : ℝ} (hC : 0 ≤ C) :
    Bound r M' C → BoundForEvery r M := by
  intro hb e he
  have hc : (0 : ℝ) < e / (C + 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ho.bound hc)
  let S := ∑ i ∈ Finset.range N, |C * M' i|
  refine step (K := S) (fun n => ?_) hb
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hMn : 0 ≤ e * M n := mul_nonneg he.le (hM n)
  by_cases hn : N ≤ n
  · have h1 := hN n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hM n)] at h1
    have h2 : C * M' n ≤ C * (e / (C + 1) * M n) := by
      gcongr; exact (le_abs_self _).trans h1
    have h3 : C * (e / (C + 1) * M n) ≤ e * M n := by
      have : C * (e / (C + 1) * M n) = (C / (C + 1)) * (e * M n) := by ring
      rw [this]
      have h4 : C / (C + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      exact mul_le_of_le_one_left hMn h4
    linarith
  · have : |C * M' n| ≤ S := Finset.single_le_sum (f := fun i => |C * M' i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (not_le.mp hn))
    linarith [le_abs_self (C * M' n)]

theorem tendsto_log : Tendsto log atTop atTop := by
  have : Tendsto (fun n : ℕ => max (n : ℝ) 16) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_natCast_atTop_atTop
  exact (Real.tendsto_logb_atTop (by norm_num)).comp this
theorem tendsto_logLog : Tendsto logLog atTop atTop := (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_log

theorem logb_little (r : ℝ) {e : ℝ} (he : 0 < e) :
    (fun x : ℝ => Real.logb 2 x ^ r) =o[atTop] fun x => x ^ e := by
  have h := isLittleO_log_rpow_rpow_atTop r he
  have : (fun x : ℝ => Real.logb 2 x ^ r) =ᶠ[atTop] fun x => (Real.log 2 ^ r)⁻¹ * Real.log x ^ r := by
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Real.logb, Real.div_rpow (Real.log_nonneg hx) (Real.log_nonneg (by norm_num)), div_eq_inv_mul]
  exact this.trans_isLittleO (h.const_mul_left _)

/-- The order (a, then b) of the shapes log^a loglog^b. -/
theorem lex {a b a' b' : ℝ} (h : a' < a ∨ a' = a ∧ b' < b) : logPower a' b' =o[atTop] logPower a b := by
  rcases h with h | ⟨rfl, h⟩
  · have := (logb_little (b' - b) (sub_pos.mpr h)).comp_tendsto tendsto_log
    have h2 := (isBigO_refl (fun n => log n ^ a' * logLog n ^ b) atTop).mul_isLittleO this
    refine (h2.congr (fun n => ?_) (fun n => ?_))
    · have := logLog_ge n
      simp only [Function.comp, logPower]; change _ * logLog n ^ (b' - b) = _
      rw [mul_assoc, ← Real.rpow_add (by linarith)]; ring_nf
    · have := log_ge n
      simp only [Function.comp, logPower]
      rw [mul_right_comm, ← Real.rpow_add (by linarith)]; ring_nf
  · have h1 : (fun x : ℝ => x ^ b') =o[atTop] fun x => x ^ b := by
      have h0 : (fun x : ℝ => x ^ (-(b - b'))) =o[atTop] fun _ => (1 : ℝ) :=
        (isLittleO_one_iff ℝ).mpr (tendsto_rpow_neg_atTop (sub_pos.mpr h))
      have h2 := (isBigO_refl (fun x : ℝ => x ^ b) atTop).mul_isLittleO h0
      refine h2.congr' ?_ (Eventually.of_forall fun x => mul_one _)
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_add hx]; ring_nf
    exact (isBigO_refl (fun n => log n ^ a') atTop).mul_isLittleO (h1.comp_tendsto tendsto_logLog)

/-- log log log n is below every shape with a = 0, b > 0. -/
theorem logLogLog_little {b : ℝ} (hb : 0 < b) : logLogLog =o[atTop] logPower 0 b := by
  have := (logb_little 1 hb).comp_tendsto tendsto_logLog
  refine this.congr (fun n => ?_) (fun n => ?_)
  · simp [logLogLog]
  · simp [logPower]

theorem tendsto_logLogLog : Tendsto logLogLog atTop atTop := (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_logLog

theorem logb_le_sub_one {x : ℝ} (hx : 2 ≤ x) : Real.logb 2 x ≤ x - 1 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
  have h := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) (p := x - 1) (by linarith)
  norm_num at h
  linarith

/-- log* is well defined: the set in `logStar` is never empty. -/
theorem reach (N : ℕ) : ∀ x : ℝ, x ≤ N + 1 → ∃ k ≤ N, (Real.logb 2)^[k] x ≤ 1 := by
  induction N with
  | zero => intro x hx; exact ⟨0, le_rfl, by simpa using hx⟩
  | succ N ih =>
    intro x hx
    by_cases h : x ≤ 1
    · exact ⟨0, Nat.zero_le _, by simpa using h⟩
    push Not at h
    by_cases h2 : x ≤ 2
    · refine ⟨1, by omega, ?_⟩
      rw [Function.iterate_one, Real.logb_le_iff_le_rpow (by norm_num) (by linarith)]
      simpa using h2
    · push Not at h2
      have h1 := logb_le_sub_one h2.le
      obtain ⟨k, hk, hx'⟩ := ih (Real.logb 2 x) (by push_cast at hx; linarith)
      exact ⟨k + 1, by omega, by simpa [Function.iterate_succ_apply] using hx'⟩

theorem logStar_le (n : ℕ) : logStar n ≤ Real.logb 2 (logLogLog n) + 5 := by
  have h0 : 0 ≤ Real.logb 2 (logLogLog n) := Real.logb_nonneg (by norm_num) (logLogLog_ge n)
  obtain ⟨k, hk, h⟩ := reach ⌈Real.logb 2 (logLogLog n)⌉₊ (Real.logb 2 (logLogLog n))
    (by have := Nat.le_ceil (Real.logb 2 (logLogLog n)); linarith)
  have h1 : sInf {k : ℕ | (Real.logb 2)^[k] (max (n : ℝ) 16) ≤ 1} ≤ k + 4 := Nat.sInf_le (by
    show (Real.logb 2)^[k + 4] (max (n : ℝ) 16) ≤ 1
    rw [Function.iterate_add_apply]; exact h)
  have h2 : logStar n ≤ (⌈Real.logb 2 (logLogLog n)⌉₊ : ℝ) + 4 := by
    unfold logStar; exact_mod_cast h1.trans (by omega)
  linarith [(Nat.ceil_lt_add_one h0).le]

/-- log* n is below log log log n. -/
theorem logStar_little : logStar =o[atTop] logLogLog := by
  have h1 : (fun x : ℝ => Real.logb 2 x + 5) =o[atTop] fun x : ℝ => x := by
    have h := logb_little 1 one_pos
    simp only [Real.rpow_one] at h
    exact h.add (isLittleO_const_id_atTop 5)
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)) (h1.comp_tendsto tendsto_logLogLog)
  have h2 : 0 ≤ logStar n := Nat.cast_nonneg _
  have h3 := logStar_le n
  change ‖logStar n‖ ≤ 1 * ‖Real.logb 2 (logLogLog n) + 5‖
  rw [Real.norm_of_nonneg h2, Real.norm_of_nonneg (h2.trans h3), one_mul]
  exact h3

theorem tendsto_logStar : Tendsto logStar atTop atTop := by
  have it : ∀ k : ℕ, Tendsto (fun n : ℕ => (Real.logb 2)^[k] (max (n : ℝ) 16)) atTop atTop := by
    intro k
    induction k with
    | zero => exact tendsto_atTop_mono (fun _ => le_max_left _ _) tendsto_natCast_atTop_atTop
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact (Real.tendsto_logb_atTop (by norm_num)).comp ih
  have h : Tendsto (fun n : ℕ => sInf {k : ℕ | (Real.logb 2)^[k] (max (n : ℝ) 16) ≤ 1}) atTop atTop := by
    refine tendsto_atTop.mpr fun K => ?_
    have h1 : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range K, 1 < (Real.logb 2)^[k] (max (n : ℝ) 16) :=
      (Filter.eventually_all_finset _).mpr fun k _ => (it k).eventually_gt_atTop 1
    filter_upwards [h1] with n hn
    have hne : {k : ℕ | (Real.logb 2)^[k] (max (n : ℝ) 16) ≤ 1}.Nonempty := by
      obtain ⟨N, hN⟩ := exists_nat_ge (max (n : ℝ) 16)
      obtain ⟨k, _, hk⟩ := reach N _ (by linarith)
      exact ⟨k, hk⟩
    by_contra hc
    exact absurd (Nat.sInf_mem hne) (not_le.mpr (hn _ (Finset.mem_range.mpr (not_le.mp hc))))
  exact tendsto_natCast_atTop_atTop.comp h

/-- Every log n (log log n)^b with b < 0 is below log n / log log log n. -/
theorem below_logOverLogLogLog {b : ℝ} (hb : b < 0) : logPower 1 b =o[atTop] logOverLogLogLog := by
  have h : logLogLog =o[atTop] fun n => logLog n ^ (-b) := by
    refine ((logb_little 1 (neg_pos.mpr hb)).comp_tendsto tendsto_logLog).congr (fun n => ?_) (fun n => rfl)
    simp [logLogLog]
  have h2 := h.inv_rev (Eventually.of_forall fun n h0 => absurd h0 (by have := logLogLog_ge n; linarith))
  refine ((isBigO_refl log atTop).mul_isLittleO h2).congr (fun n => ?_) (fun n => ?_)
  · have := logLog_ge n
    simp only [logPower]; rw [Real.rpow_one, Real.rpow_neg (by linarith), inv_inv]
  · simp only [logOverLogLogLog, div_eq_mul_inv]

/-- log n / log log log n is below log n / log* n. -/
theorem logOverLogLogLog_little : logOverLogLogLog =o[atTop] logOverLogStar := by
  have h2 := logStar_little.inv_rev (by
    filter_upwards [tendsto_logStar.eventually_gt_atTop 0] with n hn h0
    exact absurd h0 hn.ne')
  refine ((isBigO_refl log atTop).mul_isLittleO h2).congr (fun n => ?_) (fun n => ?_)
  · simp only [logOverLogLogLog, div_eq_mul_inv]
  · simp only [logOverLogStar, div_eq_mul_inv]

/-- log n / log* n is below log n. -/
theorem logOverLogStar_little : logOverLogStar =o[atTop] logPower 1 0 := by
  have h0 : (fun n => (logStar n)⁻¹) =o[atTop] fun _ => (1 : ℝ) := (isLittleO_one_iff ℝ).mpr tendsto_logStar.inv_tendsto_atTop
  refine ((isBigO_refl log atTop).mul_isLittleO h0).congr (fun n => ?_) (fun n => ?_)
  · simp only [logOverLogStar, div_eq_mul_inv]
  · simp [logPower]

/-- The whole chain: log* n, log log log n, all (a, b), log n / log log log n, log n / log* n, log n (the shape of n^C). -/
theorem chain : logStar =o[atTop] logLogLog ∧ (∀ b : ℝ, 0 < b → logLogLog =o[atTop] logPower 0 b) ∧
    (∀ a b a' b' : ℝ, (a' < a ∨ a' = a ∧ b' < b) → logPower a' b' =o[atTop] logPower a b) ∧
    (∀ a b : ℝ, (a < 1 ∨ a = 1 ∧ b < 0) → logPower a b =o[atTop] logOverLogLogLog) ∧ logOverLogLogLog =o[atTop] logOverLogStar ∧ logOverLogStar =o[atTop] logPower 1 0 := by
  refine ⟨logStar_little, fun b hb => logLogLog_little hb, fun _ _ _ _ h => lex h, fun a b h => ?_, logOverLogLogLog_little, logOverLogStar_little⟩
  rcases h with h | ⟨rfl, h⟩
  · exact (lex (b' := b) (b := -1) (Or.inl h)).trans (below_logOverLogLogLog (by norm_num))
  · exact below_logOverLogLogLog h

/-- All shapes are at least 0, as `mono` and `shape_order` need. -/
theorem nonneg (n : ℕ) : 0 ≤ logStar n ∧ 0 ≤ logLogLog n ∧ (∀ a b, 0 ≤ logPower a b n) ∧ 0 ≤ logOverLogLogLog n ∧ 0 ≤ logOverLogStar n := by
  have h1 := log_ge n
  have h3 := logLogLog_ge n
  have hs : 0 ≤ logStar n := Nat.cast_nonneg _
  exact ⟨hs, by linarith, fun a b => (logPower_pos a b n).le, div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) hs⟩

/-- A keyed row of any such shape implies "every ε > 0": the plain row is below every keyed row. -/
theorem below_plain {M' : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (ho : M' =o[atTop] logPower 1 0) :
    Bound r M' C → AdmissibleExponent ℂ r := by
  intro hb e he
  have hb := shape_order (M := logPower 1 0) (fun n => (logPower_pos _ _ n).le) ho hC hb e he
  obtain ⟨D, hD, h1⟩ := hb
  refine ⟨D * 16 ^ e, by positivity, fun n hn => ?_⟩
  obtain ⟨P, hP, hc⟩ := h1 n hn
  refine ⟨P, hP, hc.trans ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : (2 : ℝ) ^ (e * logPower 1 0 n) = (max (n : ℝ) 16) ^ e := by
    unfold logPower log; rw [Real.rpow_one, Real.rpow_zero, mul_one, mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have e2 : (max (n : ℝ) 16) ^ e ≤ 16 ^ e * (n : ℝ) ^ e := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by positivity) (max_le (by linarith) (by linarith)) he.le
  rw [e1, Real.rpow_add (by linarith)]
  calc D * (n : ℝ) ^ r * (max (n : ℝ) 16) ^ e
      ≤ D * (n : ℝ) ^ r * (16 ^ e * (n : ℝ) ^ e) := by gcongr
    _ = _ := by ring

/-- "0+": a family for each e gives one family that works for every e (take the cheapest circuit of each size). -/
theorem one_family (M : ℕ → ℝ) : BoundForEvery r M ↔ ∃ P : ∀ n, MatrixAlgorithm ℂ n n n, (∀ n, 1 ≤ n → (P n).Correct) ∧
    ∀ e : ℝ, 0 < e → ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n →
      ((P n).cost : ℝ) ≤ D * (n : ℝ) ^ r * (2 : ℝ) ^ (e * M n) := by
  constructor
  · intro h
    have hex : ∀ n : ℕ, ∃ P : MatrixAlgorithm ℂ n n n, 1 ≤ n → P.Correct ∧
        ∀ Q : MatrixAlgorithm ℂ n n n, Q.Correct → P.cost ≤ Q.cost := by
      intro n
      obtain ⟨D, _, h1⟩ := h 1 one_pos
      by_cases hn : 1 ≤ n
      · obtain ⟨P0, hP0, _⟩ := h1 n hn
        have hne : {c : ℕ | ∃ P : MatrixAlgorithm ℂ n n n, P.Correct ∧ P.cost = c}.Nonempty := ⟨_, P0, hP0, rfl⟩
        obtain ⟨P, hP, hc⟩ := Nat.sInf_mem hne
        exact ⟨P, fun _ => ⟨hP, fun Q hQ => hc ▸ Nat.sInf_le ⟨Q, hQ, rfl⟩⟩⟩
      · obtain rfl : n = 0 := by omega
        exact ⟨⟨0, .nil, fun i => i.elim0⟩, fun h => absurd h (by norm_num)⟩
    choose P hP using hex
    refine ⟨P, fun n hn => (hP n hn).1, fun e he => ?_⟩
    obtain ⟨D, hD, h1⟩ := h e he
    refine ⟨D, hD, fun n hn => ?_⟩
    obtain ⟨Q, hQ, hc⟩ := h1 n hn
    exact le_trans (by exact_mod_cast (hP n hn).2 Q hQ) hc
  · rintro ⟨P, hP, h⟩ e he
    obtain ⟨D, hD, h1⟩ := h e he
    exact ⟨D, hD, fun n hn => ⟨P n, hP n hn, h1 n hn⟩⟩

end BigOSpeedrun.MatrixMultiplicationOverhead

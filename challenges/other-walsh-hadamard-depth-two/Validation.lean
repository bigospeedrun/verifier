import Statement

/-! Checks of `Statement.lean`, not part of the trusted target. -/

open Matrix Finset

namespace BigOSpeedrun.WalshHadamard

variable {R S : Type} [CommRing R] [CommRing S]

/-! ### Counting -/

theorem nonzeros_eq_card {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq R] (M : Matrix ι κ R) :
    nonzeros M = (univ.filter fun p : ι × κ => M p.1 p.2 ≠ 0).card := by
  unfold nonzeros
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

theorem nonzeros_le_of {ι κ ι' κ' : Type} [Finite ι'] [Finite κ'] (M : Matrix ι κ R) (M' : Matrix ι' κ' S)
    (f : ι × κ → ι' × κ') (hf : Function.Injective f)
    (h : ∀ p, M p.1 p.2 ≠ 0 → M' (f p).1 (f p).2 ≠ 0) : nonzeros M ≤ nonzeros M' := by
  unfold nonzeros
  rw [← Set.ncard_image_of_injective _ hf]
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro _ ⟨p, hp, rfl⟩
  exact h p hp

theorem nonzeros_le_mul {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ R) :
    nonzeros M ≤ Fintype.card ι * Fintype.card κ := by
  unfold nonzeros
  calc _ ≤ (Set.univ : Set (ι × κ)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = _ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem nonzeros_one_le {ι : Type} [Fintype ι] [DecidableEq ι] :
    nonzeros (1 : Matrix ι ι R) ≤ Fintype.card ι := by
  unfold nonzeros
  calc _ ≤ (Set.range fun i : ι => (i, i)).ncard := by
        apply Set.ncard_le_ncard _ (Set.toFinite _)
        rintro ⟨i, j⟩ h
        by_cases hij : i = j
        · exact ⟨i, by simp [hij]⟩
        · exact absurd (Matrix.one_apply_ne hij) h
    _ ≤ (Set.univ : Set ι).ncard := by
        rw [← Set.image_univ]
        exact Set.ncard_image_le (Set.toFinite _)
    _ = _ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]

/-! ### The order of rows and columns and the type of the inner index do not matter -/

theorem DepthTwo.of_reindex {n w : ℕ} {ι κ ρ : Type} [Fintype ρ] (e : ι ≃ (Fin n → Bool)) (e' : κ ≃ (Fin n → Bool))
    (A : Matrix ι ρ R) (B : Matrix ρ κ R) (h : A * B = (hadamard R n).submatrix e e')
    (hw : nonzeros A + nonzeros B ≤ w) : DepthTwo R n w := by
  classical
  let g := Fintype.equivFin ρ
  refine ⟨Fintype.card ρ, A.submatrix e.symm g.symm, B.submatrix g.symm e'.symm, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, h]
    ext x y
    simp
  · refine le_trans (Nat.add_le_add ?_ ?_) hw
    · have : Finite ι := Finite.of_equiv _ e.symm
      exact nonzeros_le_of _ _ (Prod.map e.symm g.symm) (e.symm.injective.prodMap g.symm.injective) fun _ hp => hp
    · have : Finite κ := Finite.of_equiv _ e'.symm
      exact nonzeros_le_of _ _ (Prod.map g.symm e'.symm) (g.symm.injective.prodMap e'.symm.injective) fun _ hp => hp

/-! ### A result over the integers (or the rational or real numbers) counts over the complex numbers -/

theorem hadamard_map (f : R →+* S) (n : ℕ) : (hadamard R n).map f = hadamard S n := by
  ext x y
  simp [hadamard]

theorem DepthTwo.map (f : R →+* S) {n w : ℕ} (h : DepthTwo R n w) : DepthTwo S n w := by
  obtain ⟨r, A, B, hAB, hw⟩ := h
  refine ⟨r, A.map f, B.map f, by rw [← Matrix.map_mul, hAB, hadamard_map], le_trans (Nat.add_le_add ?_ ?_) hw⟩
  all_goals
    refine nonzeros_le_of _ _ id Function.injective_id fun p hp h0 => hp ?_
    simp only [id_eq] at h0
    simp [Matrix.map_apply, h0]

theorem BoundOver.map (f : R →+* S) {a : ℚ} (h : BoundOver R a) : BoundOver S a := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun n => let ⟨w, hw, hle⟩ := hC n; ⟨w, hw.map f, hle⟩⟩

theorem bound_of_int {a : ℚ} (h : BoundOver ℤ a) : Bound a := h.map (Int.castRingHom ℂ)
theorem bound_of_rat {a : ℚ} (h : BoundOver ℚ a) : Bound a := h.map (Rat.castHom ℂ)
theorem bound_of_real {a : ℚ} (h : BoundOver ℝ a) : Bound a := h.map Complex.ofRealHom

/-! ### The trivial product, and "for all large n" is the same claim as "for every n" -/

theorem depthTwo_trivial (n : ℕ) : DepthTwo R n (2 ^ n * 2 ^ n + 2 ^ n) := by
  classical
  refine DepthTwo.of_reindex (Equiv.refl _) (Equiv.refl _) (hadamard R n) (1 : Matrix (Fin n → Bool) (Fin n → Bool) R)
    (by simp) (Nat.add_le_add ?_ ?_)
  · simpa using nonzeros_le_mul (hadamard R n)
  · simpa using nonzeros_one_le (R := R) (ι := Fin n → Bool)

theorem one_le_size (n : ℕ) (a : ℚ) (ha : 0 ≤ a) : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ (a : ℝ) :=
  Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by exact_mod_cast ha)

theorem boundOver_of_large {a : ℚ} (ha : 0 ≤ a) (C : ℝ) (n₀ : ℕ)
    (h : ∀ n, n₀ ≤ n → ∃ w : ℕ, DepthTwo R n w ∧ (w : ℝ) ≤ C * ((2 : ℝ) ^ n) ^ (a : ℝ)) : BoundOver R a := by
  refine ⟨max C (2 ^ n₀ * 2 ^ n₀ + 2 ^ n₀), fun n => ?_⟩
  have h1 := one_le_size n a ha
  rcases le_or_gt n₀ n with hn | hn
  · obtain ⟨w, hw, hle⟩ := h n hn
    exact ⟨w, hw, hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))⟩
  · refine ⟨_, depthTwo_trivial n, ?_⟩
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ n₀ := pow_le_pow_right₀ (by norm_num) hn.le
    have h3 : (0 : ℝ) ≤ 2 ^ n := by positivity
    calc ((2 ^ n * 2 ^ n + 2 ^ n : ℕ) : ℝ) = 2 ^ n * 2 ^ n + 2 ^ n := by push_cast; ring
      _ ≤ 2 ^ n₀ * 2 ^ n₀ + 2 ^ n₀ := by gcongr
      _ ≤ max C (2 ^ n₀ * 2 ^ n₀ + 2 ^ n₀) := le_max_right _ _
      _ = max C (2 ^ n₀ * 2 ^ n₀ + 2 ^ n₀) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (le_trans (by positivity) (le_max_right _ _))

/-! ### The range of the exponent -/

/-- A smaller exponent is a stronger bound. -/
theorem bound_mono {a b : ℚ} (hab : a ≤ b) (h : BoundOver R a) : BoundOver R b := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun n => ?_⟩
  obtain ⟨w, hw, hle⟩ := hC n
  refine ⟨w, hw, hle.trans ?_⟩
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  calc C * ((2 : ℝ) ^ n) ^ (a : ℝ) ≤ max C 0 * ((2 : ℝ) ^ n) ^ (a : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2 (by exact_mod_cast hab)) (le_max_right _ _)

/-- The exponent 2 needs no idea: `H = H * 1`. -/
theorem bound_two : BoundOver R 2 := by
  refine ⟨2, fun n => ⟨_, depthTwo_trivial n, ?_⟩⟩
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h3 : ((2 : ℝ) ^ n) ^ ((2 : ℚ) : ℝ) = 2 ^ n * 2 ^ n := by
    rw [show ((2 : ℚ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [h3]
  push_cast
  nlinarith

/-- Each row of `A` has a nonzero entry, so no exponent below 1 is possible. -/
theorem size_le_of_depthTwo [Nontrivial R] {n w : ℕ} (h : DepthTwo R n w) : 2 ^ n ≤ w := by
  classical
  obtain ⟨r, A, B, hAB, hw⟩ := h
  have hrow : ∀ x, ∃ j, A x j ≠ 0 := by
    intro x
    by_contra hx
    push Not at hx
    have h1 : (A * B) x (fun _ => false) = 0 := by simp [Matrix.mul_apply, hx]
    rw [hAB] at h1
    simp [hadamard] at h1
  choose j hj using hrow
  have : (Set.univ : Set (Fin n → Bool)).ncard ≤ nonzeros A := by
    unfold nonzeros
    rw [← Set.ncard_image_of_injective (f := fun x => (x, j x)) Set.univ (fun x y h => (Prod.mk.inj h).1)]
    apply Set.ncard_le_ncard _ (Set.toFinite _)
    rintro _ ⟨x, _, rfl⟩
    exact hj x
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this
  simp at this
  omega

theorem not_bound_of_lt_one {a : ℚ} (ha : a < 1) : ¬ Bound a := by
  rintro ⟨C, hC⟩
  have hd : (0 : ℝ) < 1 - (a : ℝ) := by
    have : (a : ℝ) < 1 := by exact_mod_cast ha
    linarith
  have key : ∀ n : ℕ, ((2 : ℝ) ^ (1 - (a : ℝ))) ^ n ≤ C := by
    intro n
    obtain ⟨w, hw, hle⟩ := hC n
    have h1 : ((2 : ℝ) ^ n) ≤ w := by exact_mod_cast size_le_of_depthTwo hw
    have h0 : (0 : ℝ) < 2 ^ n := by positivity
    have h2 : (0 : ℝ) < ((2 : ℝ) ^ n) ^ (a : ℝ) := Real.rpow_pos_of_pos h0 _
    have h3 : ((2 : ℝ) ^ (1 - (a : ℝ))) ^ n = 2 ^ n / ((2 : ℝ) ^ n) ^ (a : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_natCast, Real.rpow_sub h0, Real.rpow_one]
    rw [h3, div_le_iff₀ h2]
    exact h1.trans hle
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hd)
  exact absurd (key n) (not_le.mpr hn)

/-! ### The classic bound: the two halves of the fast transform give the exponent 3/2 -/

/-- `H` on `m + k` bits is the tensor product of `H` on `m` bits and `H` on `k` bits. -/
theorem hadamard_add (m k : ℕ) : (hadamard R (m + k)).submatrix (Fin.appendEquiv m k) (Fin.appendEquiv m k) =
    Matrix.kroneckerMap (· * ·) (hadamard R m) (hadamard R k) := by
  ext ⟨x, x'⟩ ⟨y, y'⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, hadamard, ← pow_add]
  congr 1
  simp only [card_filter, Fin.sum_univ_add]
  simp [Fin.appendEquiv]

theorem depthTwo_split (m k : ℕ) : DepthTwo R (m + k) (2 ^ (m + k) * (2 ^ m + 2 ^ k)) := by
  classical
  have hmul : (hadamard R m).kronecker (1 : Matrix (Fin k → Bool) (Fin k → Bool) R) *
      (1 : Matrix (Fin m → Bool) (Fin m → Bool) R).kronecker (hadamard R k) =
      (hadamard R (m + k)).submatrix (Fin.appendEquiv m k) (Fin.appendEquiv m k) := by
    rw [hadamard_add]
    exact (Matrix.mul_kronecker_mul _ _ _ _).symm.trans (by simp)
  refine DepthTwo.of_reindex _ _ _ _ hmul ?_
  have h1 : nonzeros ((hadamard R m).kronecker (1 : Matrix (Fin k → Bool) (Fin k → Bool) R)) ≤ 2 ^ m * 2 ^ m * 2 ^ k := by
    unfold nonzeros
    calc _ ≤ (Set.range fun p : ((Fin m → Bool) × (Fin m → Bool)) × (Fin k → Bool) =>
            ((p.1.1, p.2), (p.1.2, p.2))).ncard := by
          apply Set.ncard_le_ncard _ (Set.toFinite _)
          rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ h
          by_cases hxy : x' = y'
          · exact ⟨((x, y), x'), by simp [hxy]⟩
          · exact absurd (by simp [Matrix.kronecker, Matrix.one_apply_ne hxy]) h
      _ ≤ _ := by
          rw [← Set.image_univ]
          refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
          simp
  have h2 : nonzeros ((1 : Matrix (Fin m → Bool) (Fin m → Bool) R).kronecker (hadamard R k)) ≤ 2 ^ k * 2 ^ k * 2 ^ m := by
    unfold nonzeros
    calc _ ≤ (Set.range fun p : ((Fin k → Bool) × (Fin k → Bool)) × (Fin m → Bool) =>
            ((p.2, p.1.1), (p.2, p.1.2))).ncard := by
          apply Set.ncard_le_ncard _ (Set.toFinite _)
          rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ h
          by_cases hxy : x = y
          · exact ⟨((x', y'), x), by simp [hxy]⟩
          · exact absurd (by simp [Matrix.kronecker, Matrix.one_apply_ne hxy]) h
      _ ≤ _ := by
          rw [← Set.image_univ]
          refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
          simp
  refine (Nat.add_le_add h1 h2).trans (le_of_eq ?_)
  ring

theorem bound_three_halves : BoundOver R (3 / 2) := by
  refine ⟨4, fun n => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = n / 2 := ⟨_, rfl⟩
  have hn : m + (n - m) = n := by omega
  have h := depthTwo_split (R := R) m (n - m)
  rw [hn] at h
  refine ⟨_, h, ?_⟩
  -- With s = sqrt (2 ^ n): 2 ^ m ≤ s and 2 ^ (n - m) ≤ 2 s.
  set s := Real.sqrt ((2 : ℝ) ^ n) with hs
  have h0 : (0 : ℝ) < 2 ^ n := by positivity
  have hss : s * s = 2 ^ n := Real.mul_self_sqrt h0.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have e1 : (2 : ℝ) ^ m ≤ s := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have e2 : (2 : ℝ) ^ (n - m) ≤ 2 * s := by
    rw [show (2 : ℝ) * s = Real.sqrt (2 ^ (n + 2)) by
      rw [pow_add, Real.sqrt_mul h0.le, hs, show ((2 : ℝ) ^ 2) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
      ring]
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have e3 : ((2 : ℝ) ^ n) ^ (((3 / 2 : ℚ)) : ℝ) = 2 ^ n * s := by
    rw [show (((3 / 2 : ℚ)) : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h0, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [e3]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add e1 e2) h0.le, mul_nonneg h0.le hs0]

/-! ### Values, and a small case written out -/

/-- One bit: the matrix `[[1, 1], [1, -1]]`. -/
theorem hadamard_one (x y : Bool) : hadamard ℤ 1 (fun _ => x) (fun _ => y) = if x && y then -1 else 1 := by
  cases x <;> cases y <;> decide

theorem fraction_1377858 : (1.377858 : ℚ) = 688929 / 500000 := by norm_num

end BigOSpeedrun.WalshHadamard

#print axioms BigOSpeedrun.WalshHadamard.DepthTwo.of_reindex
#print axioms BigOSpeedrun.WalshHadamard.hadamard_add
#print axioms BigOSpeedrun.WalshHadamard.hadamard_one
#print axioms BigOSpeedrun.WalshHadamard.bound_mono
#print axioms BigOSpeedrun.WalshHadamard.bound_of_int
#print axioms BigOSpeedrun.WalshHadamard.bound_of_rat
#print axioms BigOSpeedrun.WalshHadamard.bound_of_real
#print axioms BigOSpeedrun.WalshHadamard.boundOver_of_large
#print axioms BigOSpeedrun.WalshHadamard.not_bound_of_lt_one
#print axioms BigOSpeedrun.WalshHadamard.bound_two
#print axioms BigOSpeedrun.WalshHadamard.bound_three_halves

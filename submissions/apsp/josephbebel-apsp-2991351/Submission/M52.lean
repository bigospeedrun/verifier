module

public import Submission.M33
public import Submission.M35
public import Submission.M50
public import Submission.M51
public import Submission.M54

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/-! ### merged from `Submission.ThreeSumApsp.Sec4.ParameterSteps` -/

section

/-!
# Section 4.4: the steps of the proof of Corollary 26 that hold for all parameters

The proof of Corollary 31 begins: "We repeat the proof of Corollary 26 with L := ⌈cm⌉ and t :=
⌈θm⌉". This file has the parts of the proof of Corollary 26 that mention neither `L = 21m` nor
`t = ⌈m/9⌉`, under the headings of that proof. Both corollaries use them.

* Setting up. The inner dimension is padded to `D = 4^m` with `m = ⌈log_4 D⌉`
  (`Corollary26.setting_up`). This changes no entry of the product (`Corollary26.padding`), and it
  changes the bounds by a constant factor (`padded_le`). The switching order `t = ⌈θm⌉` is
  `switchOf θ m`, and `t ≤ m` (`switchOf_le`).
* Queries. `∑_{d ≤ t} α_d ≤ (9x)^t (1 + 1/x)^m` for every `x ≥ 1/9` (`sum_alpha_le`), and for
  `x = (1-θ)/θ` the right-hand side at `t = θm` is `D^q` (`rpow_mul_pow_eq_D_rpow_qOf`).
* Encodings. Inequality (10), whose left-hand side is `lhs10 L m γ`, bounds the last term of (8) and
  gives the hypothesis `N ≥ √K N₀` of Theorem 30 (`Equation10.last_term`, `Equation10.tile_fits`).
* Conclusion. The expression (8) from a bound on its first term and (10)
  (`dominated_cost8_of_eq_10`).

Bounds "up to a constant" are written with `Dominated`, in the one parameter `m` or in the record
`Sizes` of the given inner dimension, of `N` and of `m`.
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-! ### Setting up -/

/-- Proof of Corollary 26, "Setting up": for "m := ⌈log_4 D⌉" and `D ≥ 2` the padded inner dimension
satisfies `D ≤ 4^m` and "4^m < 4D", and "the original D was larger than 4^{m-1}". -/
theorem Corollary26.setting_up (D₀ m : ℕ) (hD : 2 ≤ D₀) (hm : m = ⌈Real.logb 4 (D₀ : ℝ)⌉₊) :
    D₀ ≤ D m ∧ D m < 4 * D₀ ∧ 4 ^ (m - 1) < D₀ := by
  obtain rfl : m = Nat.clog 4 D₀ := by
    rw [hm, ← Real.natCeil_logb_natCast]
    norm_num
  have hpos : 1 ≤ Nat.clog 4 D₀ := Nat.clog_pos (by norm_num) hD
  have hlt : 4 ^ (Nat.clog 4 D₀ - 1) < D₀ := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hsucc : 4 ^ Nat.clog 4 D₀ = 4 * 4 ^ (Nat.clog 4 D₀ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  refine ⟨Nat.le_pow_clog (by norm_num) _, ?_, hlt⟩
  unfold D
  omega

/-- Proof of Corollary 26, "Setting up": "pad the inner dimension to 4^m < 4D with zero columns of X
and zero rows of Y. This changes no entry of XY". -/
theorem Corollary26.padding {N D₀ : ℕ} (D' : ℕ) (hD : D₀ ≤ D') (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) :
    padInnerCols D' X * padInnerRows D' Y = X * Y := by
  ext I J
  rw [Matrix.mul_apply, Matrix.mul_apply]
  -- The sum over the `D'` columns has the `D₀` terms of `XY`, and zeros at the added columns.
  refine (Fintype.sum_of_injective (Fin.castLE hD) (Fin.castLE_injective hD) _ _
    (fun k hk => ?_) fun k => ?_).symm
  · have hk' : ¬ (k : ℕ) < D₀ := fun h => hk ⟨⟨k, h⟩, rfl⟩
    simp only [padInnerCols, dif_neg hk', zero_mul]
  · simp only [padInnerCols, padInnerRows, Fin.val_castLE, k.isLt, dite_true, Fin.eta]

/-- The numbers in which the bounds of Section 4.4 are stated. -/
structure Sizes where
  /-- The given inner dimension, before the padding. -/
  D₀ : ℕ
  /-- The size of the product: the matrices are `N × D₀` and `D₀ × N`. -/
  N : ℕ
  /-- The padded inner dimension is `D = 4^m`. -/
  m : ℕ

/-- Proof of Corollary 26, "Setting up": "m := ⌈log_4 D⌉", for a given inner dimension `D₀ ≥ 2`. -/
structure Sizes.SetUp (p : Sizes) : Prop where
  two_le : 2 ≤ p.D₀
  m_eq : p.m = ⌈Real.logb 4 (p.D₀ : ℝ)⌉₊

/-- The padded inner dimension is at least the given one. -/
theorem Sizes.SetUp.le {p : Sizes} (h : p.SetUp) : p.D₀ ≤ D p.m :=
  (Corollary26.setting_up p.D₀ p.m h.two_le h.m_eq).1

/-- "4^m < 4D". -/
theorem Sizes.SetUp.lt {p : Sizes} (h : p.SetUp) : D p.m < 4 * p.D₀ :=
  (Corollary26.setting_up p.D₀ p.m h.two_le h.m_eq).2.1

/-- "the original D was larger than 4^{m-1}". -/
theorem Sizes.SetUp.gt {p : Sizes} (h : p.SetUp) : 4 ^ (p.m - 1) < p.D₀ :=
  (Corollary26.setting_up p.D₀ p.m h.two_le h.m_eq).2.2

/-- `m ≥ 1`, because `2 ≤ D₀ ≤ 4^m`. -/
theorem Sizes.SetUp.m_pos {p : Sizes} (h : p.SetUp) : 1 ≤ p.m :=
  Nat.pos_of_ne_zero fun h0 => by
    have hle := h.le
    have htwo := h.two_le
    rw [h0, D, pow_zero] at hle
    omega

/-- Proof of Corollary 26, "Setting up": padding "changes D by a factor less than 4, which only
affects the constants". A bound `D^a log^k D` in the padded `D = 4^m` is, up to a constant, the same
bound in the original inner dimension `D₀`. (Corollary 26 has `k = 0`; the bounds of Corollary 31
have logarithms.) -/
theorem padded_le (a : ℝ) (k : ℕ) :
    Dominated Sizes.SetUp (fun p => (D p.m : ℝ) ^ a * Real.log (D p.m) ^ k)
      fun p => (p.D₀ : ℝ) ^ a * Real.log p.D₀ ^ k := by
  refine .of_le_const_mul (C := 4 ^ |a| * 3 ^ k) (by positivity) fun ⟨D₀, _, m⟩ h => ?_
  have htwo : (2 : ℝ) ≤ D₀ := by exact_mod_cast h.two_le
  have hD₀ : (0 : ℝ) < D₀ := by linarith
  have hle' : 1 ≤ (D m : ℝ) / D₀ := (one_le_div hD₀).2 (by exact_mod_cast h.le)
  have hle4 : (D m : ℝ) ≤ 4 * D₀ := by exact_mod_cast h.lt.le
  have hpow : (D m : ℝ) ^ a ≤ 4 ^ |a| * (D₀ : ℝ) ^ a :=
    calc (D m : ℝ) ^ a = ((D m : ℝ) / D₀) ^ a * (D₀ : ℝ) ^ a := by
          rw [← Real.mul_rpow (by positivity) hD₀.le, div_mul_cancel₀ _ hD₀.ne']
      _ ≤ 4 ^ |a| * (D₀ : ℝ) ^ a :=
          mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le hle' (le_abs_self a)).trans
              (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hD₀).2 hle4) (abs_nonneg a)))
            (by positivity)
  have hlog : Real.log (D m) ≤ 3 * Real.log D₀ :=
    calc Real.log (D m) ≤ Real.log (4 * D₀) := Real.log_le_log (cast_D_pos m) hle4
      _ = 2 * Real.log 2 + Real.log D₀ := by
          rw [Real.log_mul (by norm_num) hD₀.ne', Real.log_four]
      _ ≤ 3 * Real.log D₀ := by linarith [Real.log_le_log two_pos htwo]
  calc (D m : ℝ) ^ a * Real.log (D m) ^ k
      ≤ 4 ^ |a| * (D₀ : ℝ) ^ a * (3 * Real.log D₀) ^ k :=
        mul_le_mul hpow (pow_le_pow_left₀ (by positivity) hlog k) (by positivity) (by positivity)
    _ = 4 ^ |a| * 3 ^ k * ((D₀ : ℝ) ^ a * Real.log D₀ ^ k) := by
        rw [mul_pow]
        ring

/-- The switching order `t = ⌈θm⌉`: "t := ⌈m/9⌉" in the proof of Corollary 26, where `θ = 1/9`, and
"t := ⌈θm⌉" in the proof of Corollary 31. -/
noncomputable def switchOf (θ : ℝ) (m : ℕ) : ℕ := ⌈θ * (m : ℝ)⌉₊

/-- The hypothesis `t ≤ m` of Theorem 30 holds for `t = ⌈θm⌉` with `θ ≤ 1`. -/
theorem switchOf_le {θ : ℝ} (hθ : θ ≤ 1) (m : ℕ) : switchOf θ m ≤ m :=
  Nat.ceil_le.2 (mul_le_of_le_one_left (Nat.cast_nonneg m) hθ)

/-! ### Queries -/

/-- Proof of Corollary 26, "Queries": "A query reads ∑_{d≤t} α_d numbers, and we bound this sum as
in the proof of Lemma 11. Since 9^d = 72^d 8^{-d} ≤ 72^t 8^{-d} for d ≤ t", the sum `∑_{d ≤ t} α_d`
is at most `72^t ∑_{d=0}^{m} binom(m, d) 8^{-d} = 72^t (9/8)^m`. Here any `x > 0` with `9x ≥ 1`
stands for 8, because the proof of Corollary 31 makes "the same calculation with x := (1-θ)/θ in
place of 8". -/
theorem sum_alpha_le {x : ℝ} (hx : 0 < x) (h9x : 1 ≤ 9 * x) {m t : ℕ} (htm : t ≤ m) :
    ∑ d ∈ range (t + 1), (alpha m d : ℝ) ≤ (9 * x) ^ t * (1 + 1 / x) ^ m := by
  -- `9^d = (9x)^d x^{-d} ≤ (9x)^t x^{-d}` for `d ≤ t`
  have hterm : ∀ d ∈ range (t + 1),
      (alpha m d : ℝ) ≤ (9 * x) ^ t * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by
    intro d hd
    have hpow : (9 * x) ^ d ≤ (9 * x) ^ t :=
      pow_le_pow_right₀ h9x (by rw [mem_range] at hd; omega)
    calc (alpha m d : ℝ) = (9 * x) ^ d * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by
          rw [alpha, one_pow, mul_one, ← mul_assoc, ← mul_pow,
            show 9 * x * (1 / x) = 9 by field_simp]
          push_cast
          ring
      _ ≤ (9 * x) ^ t * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by gcongr
  calc ∑ d ∈ range (t + 1), (alpha m d : ℝ)
      ≤ ∑ d ∈ range (t + 1), (9 * x) ^ t * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) :=
        sum_le_sum hterm
    _ ≤ ∑ d ∈ range (m + 1), (9 * x) ^ t * ((1 / x) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          fun _ _ _ => by positivity
    _ = (9 * x) ^ t * (1 + 1 / x) ^ m := by rw [← mul_sum, ← add_pow, add_comm]

/-- `(9x)^{θm} (1+1/x)^m = D^q` for "x := (1-θ)/θ". -/
theorem rpow_mul_pow_eq_D_rpow_qOf {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (m : ℕ) :
    (9 * ((1 - θ) / θ)) ^ (θ * (m : ℝ)) * (1 + 1 / ((1 - θ) / θ)) ^ m = (D m : ℝ) ^ qOf θ := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have hinv : 1 + 1 / ((1 - θ) / θ) = (1 - θ)⁻¹ := by
    field_simp
    ring
  rw [← exp_entropy_eq_D_rpow_qOf, hinv, Real.rpow_def_of_pos (by positivity),
    ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.log_inv,
    Real.log_mul (by norm_num) (by positivity), Real.log_div h1θ.ne' hθ0.ne', entropy]
  congr 1
  ring

/-! ### Encodings -/

/-- The left-hand side of (10): "D^γ · 10^L / (√K N₀)", with `D = 4^m`. Inequality (10) says that it
is at most `N`. -/
noncomputable def lhs10 (L m : ℕ) (γ : ℝ) : ℝ := (D m : ℝ) ^ γ * (10 : ℝ) ^ L / sqrtKN0 L m

/-- Proof of Corollary 26: (10) implies "that the last term of (8) is at most N²/D^γ", "by
rearranging". -/
theorem Equation10.last_term {L m N : ℕ} {γ : ℝ} (h10 : lhs10 L m γ ≤ N) :
    (N : ℝ) * (10 : ℝ) ^ L / sqrtKN0 L m ≤ (N : ℝ) ^ 2 / (D m : ℝ) ^ γ := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (cast_D_pos m) γ)]
  calc (N : ℝ) * (10 : ℝ) ^ L / sqrtKN0 L m * (D m : ℝ) ^ γ
      = (N : ℝ) * lhs10 L m γ := by rw [lhs10]; ring
    _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg N)
    _ = (N : ℝ) ^ 2 := (sq _).symm

/-- Proof of Corollary 26: (10) implies "that N ≥ √K N₀", "because 10^L ≥ M = K N₀² and D^γ ≥ 1"
(here `γ ≥ 0`). -/
theorem Equation10.tile_fits {L m N : ℕ} (hmL : m ≤ L) {γ : ℝ} (hγ : 0 ≤ γ)
    (h10 : lhs10 L m γ ≤ N) : sqrtKN0 L m ≤ N := by
  have hpos := sqrtKN0_pos hmL
  have hM : sqrtKN0 L m ^ 2 ≤ (10 : ℝ) ^ L := by
    rw [sqrtKN0_sq]
    exact_mod_cast M_le_ten_pow L m
  have hD1 : 1 ≤ (D m : ℝ) ^ γ := Real.one_le_rpow (one_le_cast_D m) hγ
  calc sqrtKN0 L m = sqrtKN0 L m ^ 2 / sqrtKN0 L m := by field_simp
    _ ≤ (10 : ℝ) ^ L / sqrtKN0 L m := div_le_div_of_nonneg_right hM hpos.le
    _ ≤ lhs10 L m γ :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hD1) hpos.le
    _ ≤ (N : ℝ) := h10

/-! ### Conclusion -/

/-- The expression (8) from its two terms, with `L` and `t` given as functions of `m`. If the first
term, without its factor `N²`, is `O(G)`, where `G ≥ D^{-γ}`, then (8) is `O(G N²)` wherever (10)
holds. -/
theorem dominated_cost8_of_eq_10 {Lof tof : ℕ → ℕ} {γ : ℝ} {G : ℕ → ℝ} {domM : ℕ → Prop}
    {dom : Sizes → Prop}
    (hfirst : Dominated domM
      (fun m => (Lof m : ℝ) * m * (rho (Lof m) m ^ tof m / (1 - rho (Lof m) m))) G)
    (hdom : ∀ p, dom p → domM p.m) (hG : ∀ p, dom p → (D p.m : ℝ) ^ (-γ) ≤ G p.m)
    (h10 : ∀ p, dom p → lhs10 (Lof p.m) p.m γ ≤ p.N) :
    Dominated dom (fun p => cost8 (Lof p.m) p.m (tof p.m) p.N) fun p => G p.m * (p.N : ℝ) ^ 2 := by
  -- the first term of (8), with its factor `N²`
  have hboxes := (hfirst.comp Sizes.m hdom).mul_right (k := fun p => (p.N : ℝ) ^ 2)
    fun _ _ => sq_nonneg _
  -- the last term
  have hencodings : Dominated dom
      (fun p => (p.N : ℝ) * (10 : ℝ) ^ Lof p.m / sqrtKN0 (Lof p.m) p.m)
      fun p => G p.m * (p.N : ℝ) ^ 2 :=
    .of_le fun p hp => (Equation10.last_term (h10 p hp)).trans <| by
      rw [div_eq_mul_inv, mul_comm, ← Real.rpow_neg (cast_D_pos p.m).le]
      exact mul_le_mul_of_nonneg_right (hG p hp) (sq_nonneg _)
  exact hboxes.add hencodings

end ThreeSumApsp

end
end

/-! ### merged from `Submission.ThreeSumApsp.Sec4.Corollary31` -/

section

/-!
# Corollary 31: the costs of Theorem 30 as powers of `D`

"We repeat the proof of Corollary 26 with L := ⌈cm⌉ and t := ⌈θm⌉". Here `L` is `levelsOf c m` and
`t` is `switchOf θ m`, for constants `c > 10` and `0 < θ < 0.9`; the inner dimension satisfies
`2 ≤ D ≤ N^ε` with `ε < R_c(γ)`, and `m = ⌈log_4 D⌉`. The main result is `Corollary31.costs`: for
all `m` from some `m₀` on, the preprocessing cost (8) of Theorem 30 (`cost8`, the sum of a first
term for the boxes and a last term for the encodings) is `O(N² log² D / D^γ)`, and its query cost
`L ∑_{d ≤ t} α_d` (`costQuery`) is `O(D^q log D)`. What the paper says of the finitely many smaller
`m` is `Corollary31.small_m`; nothing else rests on that lemma.

The steps are those of the proof of Corollary 26. What does not depend on `c` and `θ` is proved
before, for both corollaries; the rest is what the paper says of each step.

* Setting up. As for Corollary 26, the inner dimension is padded to `D = 4^m`
  (`Corollary26.setting_up`, `Corollary26.padding`); this changes the bounds by a constant factor
  (`padded_le`). The hypothesis reads `N ≥ 4^{(m-1)/ε}` (`Corollary31.hypothesis`).
* Boxes. `ρ < ρ_c` and `ρ^t ≤ D^{-γ}` (`Corollary31.rho_lt`, `Corollary31.rho_pow_le`), which bounds
  the first term of (8) (`Corollary31.first_term`).
* Queries. The calculation of Corollary 26, `∑_{d ≤ t} α_d ≤ (9x)^t (1 + 1/x)^m` (`sum_alpha_le`),
  with `x = (1-θ)/θ` in place of 8 gives `O(D^q)` (`Corollary31.sum_alpha`) and so
  `Corollary31.query_cost`.
* Encodings. As for Corollary 26, inequality (10) (`eq_10`) bounds the last term of (8)
  (`Equation10.last_term`) and gives the hypothesis `N ≥ √K N₀` of Theorem 30
  (`Equation10.tile_fits`). Its left-hand side is `O(√m · Λ^m)` (`Corollary31.lhs10_le`), and the
  base `Λ` is smaller than the base `4^{1/ε}` (`eq_11_iff`). This `Λ` is the general form of the `Λ`
  of Corollary 26 (`exp_lnΛ`, `baseLambda_eq_exp_lnΛ`).

The last sentence of the corollary, on `R_c(0)`, is `sec4_Rc_strictAntiOn` and
`sec4_Rc_zero_tendsto`. Bounds "up to a constant" are written with `Dominated`, in the one parameter
`m` or in the record `Sizes` of the given `D`, of `N` and of `m`.
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-! ### Setting up -/

/-- The hypotheses of Corollary 31 on its parameters: "Let c > 10 and 0 < θ < 0.9", and "ε <
R_c(γ)". -/
structure Admissible (c θ ε : ℝ) : Prop where
  c_gt : 10 < c
  θ_pos : 0 < θ
  θ_lt : θ < 0.9
  thin : ε < Rc c (gammaOf c θ)

/-- The exponent `γ` of admissible parameters is positive. -/
theorem Admissible.gamma_pos {c θ ε : ℝ} (h : Admissible c θ ε) : 0 < gammaOf c θ :=
  corollary_31_gamma_pos c θ h.c_gt h.θ_pos

/-- With "L := ⌈cm⌉" (proof of Corollary 31) the hypothesis `L ≥ 10m` of Theorem 30 holds. -/
theorem ten_mul_le_levelsOf {c : ℝ} (hc : 10 < c) (m : ℕ) : 10 * m ≤ levelsOf c m := by
  have h : ((10 * m : ℕ) : ℝ) ≤ c * m := by
    push_cast
    exact mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg m)
  exact_mod_cast h.trans (Nat.le_ceil _)

/-- `L = ⌈cm⌉ ≤ (c + 1) m` for `m ≥ 1`. -/
private lemma levelsOf_le {c : ℝ} (hc : 10 < c) {m : ℕ} (hm : 1 ≤ m) :
    (levelsOf c m : ℝ) ≤ (c + 1) * m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : (levelsOf c m : ℝ) < c * m + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

/-- `m = O(log D)` for `D = 4^m`. -/
private lemma dominated_cast_log_D :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => (m : ℝ)) fun m => Real.log (D m) :=
  .of_le fun m _ => cast_le_log_cast_D m

/-- `L = ⌈cm⌉ = O(log D)` for `D = 4^m`. -/
private lemma dominated_levelsOf_log_D {c : ℝ} (hc : 10 < c) :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => (levelsOf c m : ℝ)) fun m => Real.log (D m) :=
  (Dominated.of_le_const_mul (C := c + 1) (by linarith) fun _ hm => levelsOf_le hc hm).trans
    dominated_cast_log_D

/-- Proof of Corollary 31: "After the padding, the assumption D ≤ N^ε now reads N ≥ 4^{(m-1)/ε}",
because `4^{m-1} < D ≤ N^ε` for the original `D`. -/
theorem Corollary31.hypothesis {m D₀ N : ℕ} {ε : ℝ} (hm : 1 ≤ m) (hε : 0 < ε)
    (hgt : 4 ^ (m - 1) < D₀) (hthin : (D₀ : ℝ) ≤ (N : ℝ) ^ ε) :
    (4 : ℝ) ^ (((m : ℝ) - 1) / ε) ≤ (N : ℝ) := by
  have hle : (4 : ℝ) ^ ((m : ℝ) - 1) ≤ (N : ℝ) ^ ε := by
    rw [← Nat.cast_one, ← Nat.cast_sub hm, Real.rpow_natCast]
    exact le_trans (by exact_mod_cast hgt.le) hthin
  calc (4 : ℝ) ^ (((m : ℝ) - 1) / ε) = ((4 : ℝ) ^ ((m : ℝ) - 1)) ^ (1 / ε) := by
        rw [← Real.rpow_mul (by norm_num), mul_one_div]
    _ ≤ ((N : ℝ) ^ ε) ^ (1 / ε) := Real.rpow_le_rpow (by positivity) hle (by positivity)
    _ = (N : ℝ) := by
        rw [← Real.rpow_mul N.cast_nonneg, mul_one_div_cancel hε.ne', Real.rpow_one]

/-! ### Boxes -/

/-- Proof of Corollary 31: "ρ < ρ_c", where `ρ = 9m/(L-m+1)` and `L = ⌈cm⌉ ≥ cm`. -/
theorem Corollary31.rho_lt {c : ℝ} (hc : 10 < c) (m : ℕ) : rho (levelsOf c m) m < rhoC c := by
  have hL : c * m ≤ levelsOf c m := Nat.le_ceil _
  have hm : (m : ℝ) ≤ c * m := le_mul_of_one_le_left (Nat.cast_nonneg m) (by linarith)
  unfold rho rhoC
  -- after clearing denominators: `9m (c - 1) < 9 (L - m + 1)`, from `cm ≤ L`
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Proof of Corollary 31: "ρ < ρ_c gives ρ^t ≤ ρ_c^{θm} = D^{-γ}". -/
theorem Corollary31.rho_pow_le {c : ℝ} (hc : 10 < c) (θ : ℝ) (m : ℕ) :
    rho (levelsOf c m) m ^ switchOf θ m ≤ (D m : ℝ) ^ (-gammaOf c θ) := by
  calc rho (levelsOf c m) m ^ switchOf θ m
      ≤ rhoC c ^ switchOf θ m :=
        pow_le_pow_left₀ (rho_nonneg (ten_mul_le_levelsOf hc m))
          (Corollary31.rho_lt hc m).le _
    _ = rhoC c ^ ((switchOf θ m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ rhoC c ^ (θ * (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (rhoC_pos hc) (rhoC_lt_one hc).le (Nat.le_ceil _)
    _ = (D m : ℝ) ^ (-gammaOf c θ) := rhoC_rpow_eq_D_rpow c θ hc m

/-- The step on the boxes for general `c` and `θ`: `1/(1-ρ) = O(1)` and `ρ^t ≤ D^{-γ}`, so the first
term of (8) is `O(L m D^{-γ} N²) = O(N² log² D / D^γ)`. (In the proof of Corollary 26: "Hence the
first term of (8) is O(m² N²/D^γ)".) The common factor `N²` is left out. -/
theorem Corollary31.first_term {c : ℝ} (hc : 10 < c) (θ : ℝ) :
    Dominated (fun m : ℕ => 1 ≤ m)
      (fun m => (levelsOf c m : ℝ) * m *
        (rho (levelsOf c m) m ^ switchOf θ m / (1 - rho (levelsOf c m) m)))
      fun m => (D m : ℝ) ^ (-gammaOf c θ) * Real.log (D m) ^ 2 := by
  have hgap : 0 < 1 - rhoC c := sub_pos.2 (rhoC_lt_one hc)
  have hgap_le : ∀ m, 1 - rhoC c ≤ 1 - rho (levelsOf c m) m := fun m => by
    linarith [Corollary31.rho_lt hc m]
  -- `ρ^t/(1-ρ) = O(D^{-γ})`
  have hboxes : Dominated (fun m : ℕ => 1 ≤ m)
      (fun m => rho (levelsOf c m) m ^ switchOf θ m / (1 - rho (levelsOf c m) m))
      fun m => (D m : ℝ) ^ (-gammaOf c θ) :=
    .of_le_const_mul (C := 1 / (1 - rhoC c)) (by positivity) fun m _ => by
      rw [one_div_mul_eq_div]
      exact div_le_div₀ (by positivity) (Corollary31.rho_pow_le hc θ m) hgap (hgap_le m)
  -- `L m = O(log² D)`
  have hLm := (dominated_levelsOf_log_D hc).mul dominated_cast_log_D
    (fun _ _ => by positivity) (fun _ _ => by positivity)
  exact (hLm.mul hboxes (fun _ _ => by positivity)
    fun m _ => rho_pow_div_nonneg _ (ten_mul_le_levelsOf hc m)).congr (fun _ _ => rfl)
      fun m _ => by ring

/-! ### Queries -/

/-- Proof of Corollary 31: "the same calculation with x := (1-θ)/θ in place of 8, where 9x > 1
because θ < 0.9, gives ∑_{d≤t} α_d ≤ (9x)^t (1+1/x)^m = O(D^q)". The constant is `9x`, because
`t = ⌈θm⌉ < θm + 1`. -/
theorem Corollary31.sum_alpha {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 0.9) :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => ∑ d ∈ range (switchOf θ m + 1), (alpha m d : ℝ))
      fun m => (D m : ℝ) ^ qOf θ := by
  have hx : 0 < (1 - θ) / θ := div_pos (by linarith) hθ0
  have h9x : 1 < 9 * ((1 - θ) / θ) := by
    rw [← mul_div_assoc, lt_div_iff₀ hθ0]
    linarith
  refine .of_le_const_mul (C := 9 * ((1 - θ) / θ)) (by positivity) fun m _ => ?_
  have ht : ((switchOf θ m : ℕ) : ℝ) ≤ θ * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  calc ∑ d ∈ range (switchOf θ m + 1), (alpha m d : ℝ)
      ≤ (9 * ((1 - θ) / θ)) ^ switchOf θ m * (1 + 1 / ((1 - θ) / θ)) ^ m :=
        sum_alpha_le hx h9x.le (switchOf_le (by linarith) m)
    _ ≤ (9 * ((1 - θ) / θ)) ^ (θ * (m : ℝ) + 1) * (1 + 1 / ((1 - θ) / θ)) ^ m := by
        gcongr
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h9x.le ht
    _ = 9 * ((1 - θ) / θ) * (D m : ℝ) ^ qOf θ := by
        rw [← rpow_mul_pow_eq_D_rpow_qOf hθ0 (by linarith) m, Real.rpow_add (by positivity),
          Real.rpow_one]
        ring

/-- The query cost `L ∑_{d ≤ t} α_d` of Theorem 30 is `O(L D^q) = O(D^q log D)`, for `D = 4^m`. (In
the proof of Corollary 26: "Hence a query takes O(L D^q) = O(m D^q) time".) -/
theorem Corollary31.query_cost {c θ : ℝ} (hc : 10 < c) (hθ0 : 0 < θ) (hθ1 : θ < 0.9) :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => costQuery (levelsOf c m) m (switchOf θ m))
      fun m => (D m : ℝ) ^ qOf θ * Real.log (D m) :=
  ((dominated_levelsOf_log_D hc).mul (Corollary31.sum_alpha hθ0 hθ1) (fun _ _ => by positivity)
    fun _ _ => by positivity).congr (fun _ _ => rfl) fun m _ => by ring

/-! ### Encodings

As in the proof of Corollary 26, `m`-th powers are compared by comparing their bases. The paper's
sentences are one lemma each: the bound on the binomial coefficient (`Corollary31.le_K`, for which
`Corollary31.mul_entropy_monotoneOn` passes from `L` to `cm`), the bound `O(√m · Λ^m)` on the
left-hand side (`Corollary31.lhs10_le`), where `Λ` is `Real.exp (lnΛ c γ)` (`exp_lnΛ`), and
`Λ < 4^{1/ε}` (`eq_11_iff`); `eq_10` puts them together with `Corollary31.hypothesis`. Throughout,
`L = ⌈cm⌉`, and `D₀` is the inner dimension before padding. -/

/-- The function `x ↦ x H(m/x)` is increasing on `x ≥ m ≥ 1`. The entropy function is concave with
`H(0) = 0`, and `m/y` is the point `(x/y) (m/x) + (1 - x/y) 0`. -/
theorem Corollary31.mul_entropy_monotoneOn {m : ℕ} (hm : 1 ≤ m) :
    MonotoneOn (fun x : ℝ => x * entropy ((m : ℝ) / x)) (Set.Ici (m : ℝ)) := by
  intro x hx y _ hxy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hx0 : 0 < x := hm0.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hmem : (m : ℝ) / x ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ hx hx0.le⟩
  have hconc := entropy_concaveOn.2 hmem ⟨le_rfl, zero_le_one⟩ (by positivity : 0 ≤ x / y)
    (sub_nonneg.2 ((div_le_one hy0).2 hxy)) (by ring)
  simp only [smul_eq_mul, entropy_zero, mul_zero, add_zero] at hconc
  rw [show x / y * ((m : ℝ) / x) = (m : ℝ) / y by field_simp] at hconc
  calc x * entropy ((m : ℝ) / x) = y * (x / y * entropy ((m : ℝ) / x)) := by field_simp
    _ ≤ y * entropy ((m : ℝ) / y) := mul_le_mul_of_nonneg_left hconc hy0.le

/-- Proof of Corollary 31: the bound on the binomial coefficient (`exp_entropy_div_le_choose`), for
`K = binom(L, m)`. It gives `K ≥ e^{L H(m/L)}/(L+1) ≥ e^{cm H(1/c)}/(cm+2)`, as `cm ≤ L < cm + 1`
and `x ↦ x H(m/x)` is increasing. -/
theorem Corollary31.le_K {c : ℝ} (hc : 10 < c) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (c * m * entropy (1 / c)) / (c * m + 2) ≤ (K (levelsOf c m) m : ℝ) := by
  set L : ℕ := levelsOf c m
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcm : (m : ℝ) ≤ c * m := le_mul_of_one_le_left (Nat.cast_nonneg m) (by linarith)
  have hcL : c * m ≤ L := Nat.le_ceil _
  have hLc : (L : ℝ) < c * m + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmL : m ≤ L := by exact_mod_cast hcm.trans hcL
  calc Real.exp (c * m * entropy (1 / c)) / (c * m + 2)
      = Real.exp (c * m * entropy (m / (c * m))) / (c * m + 2) := by
        rw [show (m : ℝ) / (c * m) = 1 / c by field_simp]
    _ ≤ Real.exp (L * entropy (m / L)) / (L + 1) :=
        div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2
          (mul_entropy_monotoneOn hm (Set.mem_Ici.2 hcm) (Set.mem_Ici.2 (hcm.trans hcL)) hcL))
          (by positivity) (by linarith)
    _ ≤ (K L m : ℝ) := exp_entropy_div_le_choose m L hmL

/-- The bound on `K`, under the square root: `√K ≥ (e^{(1/2) c H(1/c)})^m / (√(c+2) √m)`. -/
private lemma le_sqrt_K {c : ℝ} (hc : 10 < c) {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (1 / 2 * c * entropy (1 / c)) ^ m / (Real.sqrt (c + 2) * Real.sqrt m)
      ≤ Real.sqrt (K (levelsOf c m) m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine Real.le_sqrt_of_sq_le ?_
  calc (Real.exp (1 / 2 * c * entropy (1 / c)) ^ m / (Real.sqrt (c + 2) * Real.sqrt m)) ^ 2
      = Real.exp (c * m * entropy (1 / c)) / ((c + 2) * m) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), ← pow_mul,
          ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
    _ ≤ Real.exp (c * m * entropy (1 / c)) / (c * m + 2) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)
    _ ≤ (K (levelsOf c m) m : ℝ) := Corollary31.le_K hc hm

/-- `10^L / N₀ = (10/3)^L 3^m ≤ (10/3) (10^c 3^{-(c-1)})^m`, as `N₀ = 3^{L-m}` and `L < cm + 1`. -/
private lemma ten_pow_div_N0_le {c : ℝ} (hc : 10 < c) (m : ℕ) :
    (10 : ℝ) ^ levelsOf c m / (N0 (levelsOf c m) m : ℝ)
      ≤ 10 / 3 * ((10 : ℝ) ^ c * (3 : ℝ) ^ (-(c - 1))) ^ m := by
  set L : ℕ := levelsOf c m
  have hmL : m ≤ L := by have := ten_mul_le_levelsOf hc m; omega
  have hLc : (L : ℝ) ≤ c * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hbase : (10 : ℝ) ^ c * (3 : ℝ) ^ (-(c - 1)) = (10 / 3 : ℝ) ^ c * 3 := by
    rw [Real.div_rpow (by norm_num) (by norm_num), neg_sub, Real.rpow_sub (by norm_num),
      Real.rpow_one]
    ring
  calc (10 : ℝ) ^ L / (N0 L m : ℝ) = (10 / 3 : ℝ) ^ L * 3 ^ m := by
        rw [N0]
        push_cast
        rw [div_pow, pow_sub₀ _ (by norm_num) hmL]
        field_simp
    _ = (10 / 3 : ℝ) ^ (L : ℝ) * 3 ^ m := by rw [Real.rpow_natCast]
    _ ≤ (10 / 3 : ℝ) ^ (c * m + 1) * 3 ^ m := by
        gcongr
        norm_num
    _ = 10 / 3 * ((10 : ℝ) ^ c * (3 : ℝ) ^ (-(c - 1))) ^ m := by
        rw [hbase, mul_pow, Real.rpow_add (by norm_num), Real.rpow_one,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
        ring

/-- `Real.exp (lnΛ c γ)` is the `Λ` of Section 4.4: "Λ := 10^c e^{-(1/2) c H(1/c)} 3^{-(c-1)} 4^γ".
-/
theorem exp_lnΛ (c γ : ℝ) :
    Real.exp (lnΛ c γ)
      = (10 : ℝ) ^ c * Real.exp (-(1 / 2 * c * entropy (1 / c))) * (3 : ℝ) ^ (-(c - 1))
        * (4 : ℝ) ^ γ := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, lnΛ]
  congr 1
  ring

/-- Proof of Corollary 31: "the left-hand side of (10) is O(√m · Λ^m)", for `m ≥ 1`, with
`L = ⌈cm⌉`, `Λ = Real.exp (lnΛ c γ)` and any real `γ`. -/
theorem Corollary31.lhs10_le {c : ℝ} (hc : 10 < c) (γ : ℝ) :
    Dominated (fun m : ℕ => 1 ≤ m) (fun m => lhs10 (levelsOf c m) m γ)
      fun m => Real.sqrt m * Real.exp (lnΛ c γ) ^ m := by
  refine .of_le_const_mul (C := 10 / 3 * Real.sqrt (c + 2)) (by positivity) fun m hm => ?_
  have hD : (D m : ℝ) ^ γ = ((4 : ℝ) ^ γ) ^ m := by
    rw [cast_D_eq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hc2 : 0 < Real.sqrt (c + 2) := Real.sqrt_pos.2 (by linarith)
  have hroot : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
  calc lhs10 (levelsOf c m) m γ
      = ((4 : ℝ) ^ γ) ^ m * ((10 : ℝ) ^ levelsOf c m / (N0 (levelsOf c m) m : ℝ))
        / Real.sqrt (K (levelsOf c m) m) := by
        rw [lhs10, sqrtKN0, hD]
        ring
    _ ≤ ((4 : ℝ) ^ γ) ^ m * (10 / 3 * ((10 : ℝ) ^ c * (3 : ℝ) ^ (-(c - 1))) ^ m)
        / (Real.exp (1 / 2 * c * entropy (1 / c)) ^ m / (Real.sqrt (c + 2) * Real.sqrt m)) := by
        gcongr
        · exact ten_pow_div_N0_le hc m
        · exact le_sqrt_K hc hm
    _ = 10 / 3 * Real.sqrt (c + 2) * (Real.sqrt m * Real.exp (lnΛ c γ) ^ m) := by
        rw [exp_lnΛ, Real.exp_neg, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow]
        field_simp

/-- A power `r^m` with `r > 1` exceeds `A √m` "once m exceeds a constant". -/
private lemma exists_mul_sqrt_le_pow {A r : ℝ} (hA : 0 ≤ A) (hr : 1 < r) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → A * Real.sqrt m ≤ r ^ m := by
  -- `A m / r^m` tends to 0
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul A
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1
    (hlim.eventually_le_const (by norm_num : A * 0 < 1))
  refine ⟨m₀, fun m hm => ?_⟩
  have hpow : 0 < r ^ m := by positivity
  have hsqrt : Real.sqrt m ≤ m := Real.sqrt_le_self_iff.2 <| by
    rcases m.eq_zero_or_pos with rfl | hpos
    · exact .inl Nat.cast_zero
    · exact .inr (by exact_mod_cast hpos)
  calc A * Real.sqrt m ≤ A * m := mul_le_mul_of_nonneg_left hsqrt hA
    _ = A * ((m : ℝ) ^ 1 / r ^ m) * r ^ m := by field_simp
    _ ≤ 1 * r ^ m := mul_le_mul_of_nonneg_right (hm₀ m hm) hpow.le
    _ = r ^ m := one_mul _

/-- `4^{m-1} < D₀ ≤ N^ε` is possible only for `ε > 0`, because `D₀ ≥ 2`. -/
private lemma pos_of_le_rpow {m D₀ N : ℕ} {ε : ℝ} (hgt : 4 ^ (m - 1) < D₀)
    (hthin : (D₀ : ℝ) ≤ (N : ℝ) ^ ε) : 0 < ε := by
  have hD : (2 : ℝ) ≤ D₀ := by
    have : 1 ≤ 4 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast (by omega : 2 ≤ D₀)
  have hN : 0 < N := by
    by_contra h0
    obtain rfl : N = 0 := by omega
    rw [Nat.cast_zero] at hthin
    linarith [Real.zero_rpow_le_one ε]
  refine lt_of_not_ge fun hε => ?_
  linarith [Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 hN) hε]

/-- Equation (10), `D^γ · 10^L / (√K N₀) ≤ N`, with the parameters of Corollary 31, whose proof
says: "the inequality (10) thus holds once m exceeds a constant depending on c, θ, and ε". Here `D₀`
is the original inner dimension, `m = ⌈log_4 D₀⌉` (that is, `4^{m-1} < D₀ ≤ 4^m`), the `D` of (10)
is the padded `4^m`, `L = ⌈cm⌉`, `γ = θ ln(1/ρ_c)/ln 4`, and `D₀ ≤ N^ε` with `ε < R_c(γ)`. The
threshold `m₀` depends only on `c`, `θ`, `ε`. No hypothesis `ε > 0` is needed: for `ε ≤ 0` no
natural number `N` satisfies `2 ≤ D₀ ≤ N^ε`. -/
theorem eq_10 (c θ ε : ℝ) (hc : 10 < c) (hθ0 : 0 < θ) (hθ1 : θ < 0.9)
    (hε : ε < Rc c (gammaOf c θ)) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∀ D₀ N : ℕ, 4 ^ (m - 1) < D₀ → D₀ ≤ D m → (D₀ : ℝ) ≤ (N : ℝ) ^ ε →
        (D m : ℝ) ^ gammaOf c θ * (10 : ℝ) ^ levelsOf c m
            / (Real.sqrt (K (levelsOf c m) m) * (N0 (levelsOf c m) m : ℝ))
          ≤ (N : ℝ) := by
  have _ := hθ1 -- the corollary's hypothesis `θ < 0.9` is not needed for (10)
  rcases le_or_gt ε 0 with hε0 | hε0
  · exact ⟨0, fun m _ D₀ N hgt _ hthin => absurd (pos_of_le_rpow hgt hthin) hε0.not_gt⟩
  set γ : ℝ := gammaOf c θ
  obtain ⟨C, hC, hlhs⟩ := Corollary31.lhs10_le hc γ
  -- "As ε < R_c(γ) says that Λ < 4^{1/ε}"
  have hΛ0 : 0 < Real.exp (lnΛ c γ) := Real.exp_pos _
  have hΛ : Real.exp (lnΛ c γ) < (4 : ℝ) ^ (1 / ε) :=
    (eq_11_iff c γ ε hc.le (corollary_31_gamma_pos c θ hc hθ0).le hε0).2 hε
  -- "once m exceeds a constant": `(4^{1/ε}/Λ)^m ≥ C 4^{1/ε} √m`
  obtain ⟨m₀, hm₀⟩ := exists_mul_sqrt_le_pow (A := C * (4 : ℝ) ^ (1 / ε)) (by positivity)
    ((one_lt_div hΛ0).2 hΛ)
  refine ⟨m₀ + 1, fun m hm D₀ N hgt _ hthin => ?_⟩
  have hpow : (4 : ℝ) ^ (((m : ℝ) - 1) / ε) = ((4 : ℝ) ^ (1 / ε)) ^ m / (4 : ℝ) ^ (1 / ε) := by
    rw [sub_div, Real.rpow_sub (by norm_num), div_eq_mul_one_div (m : ℝ) ε, mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  calc lhs10 (levelsOf c m) m γ
      ≤ C * (Real.sqrt m * Real.exp (lnΛ c γ) ^ m) := hlhs m (by omega)
    _ = C * (4 : ℝ) ^ (1 / ε) * Real.sqrt m / ((4 : ℝ) ^ (1 / ε) / Real.exp (lnΛ c γ)) ^ m
          * (4 : ℝ) ^ (((m : ℝ) - 1) / ε) := by
        rw [hpow, div_pow]
        field_simp
    _ ≤ 1 * (4 : ℝ) ^ (((m : ℝ) - 1) / ε) := by
        gcongr
        exact (div_le_one (by positivity)).2 (hm₀ m (by omega))
    _ ≤ (N : ℝ) := by
        rw [one_mul]
        exact Corollary31.hypothesis (by omega) hε0 hgt hthin

/-! ### The corollary -/

/-- The expression (8) is `O(N² log² D / D^γ)`, in the given `D`, wherever (10) holds: by the step
on the boxes and by (10) this is so for `D = 4^m`, and the padding only affects the constant. -/
private lemma dominated_cost8 {c : ℝ} (hc : 10 < c) (θ : ℝ) {dom : Sizes → Prop}
    (hset : ∀ p, dom p → p.SetUp)
    (h10 : ∀ p, dom p → lhs10 (levelsOf c p.m) p.m (gammaOf c θ) ≤ p.N) :
    Dominated dom (fun p => cost8 (levelsOf c p.m) p.m (switchOf θ p.m) p.N)
      fun p => (p.N : ℝ) ^ 2 * Real.log p.D₀ ^ 2 / (p.D₀ : ℝ) ^ gammaOf c θ := by
  have hpadded : Dominated dom (fun p => cost8 (levelsOf c p.m) p.m (switchOf θ p.m) p.N)
      fun p => (D p.m : ℝ) ^ (-gammaOf c θ) * Real.log (D p.m) ^ 2 * (p.N : ℝ) ^ 2 :=
    dominated_cost8_of_eq_10 (Lof := levelsOf c) (tof := switchOf θ)
      (G := fun m => (D m : ℝ) ^ (-gammaOf c θ) * Real.log (D m) ^ 2)
      (Corollary31.first_term hc θ) (fun p hp => (hset p hp).m_pos)
      (fun p hp => le_mul_of_one_le_right (by positivity) (one_le_pow₀
        ((Nat.one_le_cast.2 (hset p hp).m_pos).trans (cast_le_log_cast_D p.m)))) h10
  refine (hpadded.trans (((padded_le (-gammaOf c θ) 2).mono_dom hset).mul_right
    fun _ _ => sq_nonneg _)).congr (fun _ _ => rfl) fun p _ => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  ring

/-- The cost of a query is `O(D^q log D)`, in the given `D`. -/
private lemma dominated_costQuery {c θ : ℝ} (hc : 10 < c) (hθ0 : 0 < θ) (hθ1 : θ < 0.9) :
    Dominated Sizes.SetUp (fun p => costQuery (levelsOf c p.m) p.m (switchOf θ p.m))
      fun p => (p.D₀ : ℝ) ^ qOf θ * Real.log p.D₀ :=
  ((Corollary31.query_cost hc hθ0 hθ1).comp Sizes.m fun _ hp => hp.m_pos).trans
    (by simpa only [pow_one] using padded_le (qOf θ) 1)

/-- The instances of Corollary 31 from a threshold `m₀` on: `2 ≤ D ≤ N^ε` and `m = ⌈log_4 D⌉ ≥ m₀`.
-/
structure Sizes.Corollary31 (ε : ℝ) (m₀ : ℕ) (p : Sizes) : Prop where
  setUp : p.SetUp
  thin : (p.D₀ : ℝ) ≤ (p.N : ℝ) ^ ε
  large : m₀ ≤ p.m

/-- Corollary 31, the cost bounds obtained from Theorem 30, for all large `m`. For `c > 10`,
`0 < θ < 0.9`, `ε < R_c(γ)` there are a constant `C` and a threshold `m₀`, depending only on `c`,
`θ`, `ε` ("The constants hidden in the O(·) depend on c, θ, and ε"), such that for all `2 ≤ D ≤ N^ε`
with `m = ⌈log_4 D⌉ ≥ m₀`, `L = ⌈cm⌉`, `t = ⌈θm⌉`: the hypothesis `N ≥ √K N₀` of Theorem 30 holds,
the expression (8) is at most `C N² log² D / D^γ`, and the query cost is at most `C D^q log D`, all
in terms of the original `D`. (The case `m < m₀` is `Corollary31.small_m`. No hypothesis `ε > 0` is
needed: for `ε ≤ 0` no natural number `N` satisfies `2 ≤ D₀ ≤ N^ε`.) -/
theorem Corollary31.costs {c θ ε : ℝ} (h : Admissible c θ ε) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ D₀ N m : ℕ, 2 ≤ D₀ → (D₀ : ℝ) ≤ (N : ℝ) ^ ε →
      m = ⌈Real.logb 4 (D₀ : ℝ)⌉₊ → m₀ ≤ m →
      sqrtKN0 (levelsOf c m) m ≤ N ∧
      cost8 (levelsOf c m) m (switchOf θ m) N
        ≤ C * ((N : ℝ) ^ 2 * Real.log (D₀ : ℝ) ^ 2 / (D₀ : ℝ) ^ gammaOf c θ) ∧
      costQuery (levelsOf c m) m (switchOf θ m) ≤ C * ((D₀ : ℝ) ^ qOf θ * Real.log (D₀ : ℝ)) := by
  obtain ⟨hc, hθ0, hθ1, hε⟩ := h
  obtain ⟨m₀, heq10⟩ := eq_10 c θ ε hc hθ0 hθ1 hε
  -- (10) holds for the instances of the corollary from the threshold on
  have h10 : ∀ p : Sizes, p.Corollary31 ε m₀ →
      lhs10 (levelsOf c p.m) p.m (gammaOf c θ) ≤ p.N :=
    fun p hp => heq10 p.m hp.large p.D₀ p.N hp.setUp.gt hp.setUp.le hp.thin
  have hpre := dominated_cost8 hc θ (fun p (hp : p.Corollary31 ε m₀) => hp.setUp) h10
  have hquery := (dominated_costQuery hc hθ0 hθ1).mono_dom
    fun p (hp : p.Corollary31 ε m₀) => hp.setUp
  obtain ⟨C, hC, hboth⟩ := hpre.exists_const_and hquery
    (fun p _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    fun p hp => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.log_nonneg (Nat.one_le_cast.2 (one_le_two.trans hp.setUp.two_le)))
  refine ⟨C, m₀, hC, fun D₀ N m hD hDN hm hm₀ => ?_⟩
  have hp : Sizes.Corollary31 ε m₀ ⟨D₀, N, m⟩ := ⟨⟨hD, hm⟩, hDN, hm₀⟩
  have hmL : m ≤ levelsOf c m := by have := ten_mul_le_levelsOf hc m; omega
  exact ⟨Equation10.tile_fits hmL (corollary_31_gamma_pos c θ hc hθ0).le (h10 ⟨D₀, N, m⟩ hp),
    hboth ⟨D₀, N, m⟩ hp⟩

/-- Proof of Corollary 31: "for smaller m the corollary again holds trivially": `D` is bounded, and
a query can compute an inner product. For `D₀ ≤ 4^{m₀}` the `D₀` operations of an inner product are
at most `C D₀^q log D₀`, with a constant `C` that depends only on `q` and `m₀`. -/
theorem Corollary31.small_m (q : ℝ) (hq : 0 ≤ q) (m₀ : ℕ) :
    ∃ C : ℝ, ∀ D₀ : ℕ, 2 ≤ D₀ → D₀ ≤ 4 ^ m₀ →
      (D₀ : ℝ) ≤ C * ((D₀ : ℝ) ^ q * Real.log (D₀ : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(4 : ℝ) ^ m₀ / Real.log 2, fun D₀ hD hD' => ?_⟩
  have hD2 : (2 : ℝ) ≤ D₀ := by exact_mod_cast hD
  have hpow : (1 : ℝ) ≤ (D₀ : ℝ) ^ q := Real.one_le_rpow (by linarith) hq
  have hlog : Real.log 2 ≤ Real.log (D₀ : ℝ) := Real.log_le_log (by norm_num) hD2
  have hle : (D₀ : ℝ) ≤ (4 : ℝ) ^ m₀ := by exact_mod_cast hD'
  calc (D₀ : ℝ) ≤ (4 : ℝ) ^ m₀ := hle
    _ = (4 : ℝ) ^ m₀ / Real.log 2 * (1 * Real.log 2) := by field_simp
    _ ≤ (4 : ℝ) ^ m₀ / Real.log 2 * ((D₀ : ℝ) ^ q * Real.log (D₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpow hlog hlog2.le (by linarith)) (by positivity)

end ThreeSumApsp

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.ChoosingParameters.Setup` -/

section

/-!
# Corollaries 26 and 31 in the light language: m, the places of the padded matrices, the query

m = ⌈log₄ D⌉ (`logFour`), the places of the padded matrices and of the block of Theorem 30 behind
the free pointer (`paddedXAt`, `paddedYAt`, `blockAt`), the text of the query, and the bounds on the
entries of the padded matrices. The text of the query serves all rational parameters; its
specification is `QuerySpec31`, proved in `query31_meets`.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## Parameters and map -/

/-- m = ⌈log₄ D⌉. -/
def logFour (D₀ : ℕ) : ℕ := Nat.clog 4 D₀
/-- The address of the padded X. -/
def paddedXAt (fr : ℕ) : ℕ := fr + 3
/-- The address of the padded Y. -/
def paddedYAt (N D₀ fr : ℕ) : ℕ := fr + 3 + N * D (logFour D₀)
/-- The base address of the block of Theorem 30. -/
def blockAt (N D₀ fr : ℕ) : ℕ := fr + 3 + N * D (logFour D₀) + N * D (logFour D₀)
/-! ## The query -/

namespace Query31

/-- The locals of query31 are its arguments I, J, N, D, aX, aY, fr; the answer replaces I. -/
abbrev Row : ℕ := 0
@[inherit_doc Row] abbrev Col : ℕ := 1
@[inherit_doc Row] abbrev Size : ℕ := 2
@[inherit_doc Row] abbrev Dim : ℕ := 3
@[inherit_doc Row] abbrev MatX : ℕ := 4
@[inherit_doc Row] abbrev MatY : ℕ := 5
@[inherit_doc Row] abbrev Free : ℕ := 6

end Query31

open Query31 in
/-- query31(I, J, N, D, aX, aY, fr): if the flag is 1, the query of Theorem 30, and otherwise the
inner product. -/
def query31Body : Stmt :=
  .ite (M (v Free) =' k 1) (.call Proc.queryAt [v Row, v Col, M (v Free +' k 1)] Row)
    (.call Proc.ipAt [v Row, v Col, v Size, v Dim, v MatX, v MatY] Row)

theorem abs_padInnerCols_le {N D₀ D' : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ} {U : ℤ}
    (h : ∀ i j, |X i j| ≤ U) (hU : 0 ≤ U) (i : Fin N) (j : Fin D') :
    |padInnerCols D' X i j| ≤ U := by
  unfold padInnerCols
  split_ifs
  · exact h _ _
  · simpa using hU

theorem abs_padInnerRows_le {N D₀ D' : ℕ} {Y : Matrix (Fin D₀) (Fin N) ℤ} {U : ℤ}
    (h : ∀ i j, |Y i j| ≤ U) (hU : 0 ≤ U) (i : Fin D') (j : Fin N) :
    |padInnerRows D' Y i j| ≤ U := by
  unfold padInnerRows
  split_ifs
  · exact h _ _
  · simpa using hU

theorem le_D_logFour (D₀ : ℕ) : D₀ ≤ D (logFour D₀) := Nat.le_pow_clog (by norm_num) D₀

/-- The ceiling ⌈log₄ D⌉ in natural numbers. -/
theorem ceil_logb_four (D₀ : ℕ) : ⌈Real.logb 4 (D₀ : ℝ)⌉₊ = logFour D₀ := by
  have := Real.natCeil_logb_natCast 4 D₀
  simpa [logFour] using this

/-- m ≤ 4 D, because m ≤ 4^m ≤ 4 D. -/
theorem logFour_le_four_mul {D₀ : ℕ} (hD : 1 ≤ D₀) : logFour D₀ ≤ 4 * D₀ :=
  le_trans (Nat.lt_pow_self (by norm_num)).le (Nat.pow_clog_le_mul (b := 4) (by norm_num) hD)

/-- m ≥ 1 means D ≥ 2. -/
theorem two_le_of_clog {D₀ : ℕ} (h : 1 ≤ logFour D₀) : 2 ≤ D₀ := by
  by_contra hc
  have : logFour D₀ = 0 := Nat.clog_of_right_le_one (by omega) 4
  omega

end Light.Sec4

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.ChoosingParameters.Parameters` -/

section

/-!
# Corollaries 26 and 31 in the light language: rational parameters in the program text

Proof of Corollary 26: "Setting up. Let m := ⌈log₄ D⌉, and pad the inner dimension to 4^m < 4D";
proof of Corollary 31: "with L := ⌈cm⌉ and t := ⌈θm⌉". A program is a finite text, so it can hold c
and θ only if they are rational: c = a/b and θ = p/q (`RatParams`). For real c and θ the statements
follow by approximation (`exists_ratParams`). Corollary 26 is the case c = 21, θ = 1/9, with the
threshold 60 (`ratParams26`).

This file has the parameters, what a structure at the free pointer fr consists of (`structEnd`,
`Ready31`), what the routines ask of the limits (`Lim31`), the query with its specification and its
proof (`QuerySpec31`, `query31_meets`), and the text and the specification of the preprocessing
(`pre31Body`, `PreSpec31`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## Parameters -/

/-- The parameters in the program text: c = a/b > 10, θ = p/q in (0, 0.9), and the threshold m₀ ≥ 1
below which queries compute inner products. -/
structure RatParams where
  a : ℕ
  b : ℕ
  p : ℕ
  q : ℕ
  m₀ : ℕ
  hb : 1 ≤ b
  hq : 1 ≤ q
  hc : 10 * b < a
  hp : 1 ≤ p
  hθ : 10 * p < 9 * q
  hm₀ : 1 ≤ m₀

variable {lim : Limits} {P : Program} {G : RatParams} {N D₀ : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {aX aY fr : ℕ} {U : ℤ} {μ μ' : ℕ → ℤ}

/-- L = ⌈(a/b) m⌉. -/
def RatParams.L (G : RatParams) (m : ℕ) : ℕ := (G.a * m + G.b - 1) / G.b
/-- t = ⌈(p/q) m⌉. -/
def RatParams.t (G : RatParams) (m : ℕ) : ℕ := (G.p * m + G.q - 1) / G.q

/-- 10 m ≤ L. -/
theorem RatParams.ten_le_L (G : RatParams) (m : ℕ) : 10 * m ≤ G.L m := by
  unfold RatParams.L
  rw [Nat.le_div_iff_mul_le G.hb]
  have h1 : 10 * G.b * m ≤ G.a * m := Nat.mul_le_mul_right _ G.hc.le
  have h2 : 10 * m * G.b = 10 * G.b * m := by ring
  have := G.hb
  omega

/-- t ≤ m. -/
theorem RatParams.t_le (G : RatParams) (m : ℕ) : G.t m ≤ m := by
  unfold RatParams.t
  have hq := G.hq
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have h1 : 10 * G.p * m ≤ 9 * G.q * m := Nat.mul_le_mul_right _ G.hθ.le
  have h2 : G.p * m ≤ G.q * m := by
    have e1 : 10 * G.p * m = 10 * (G.p * m) := by ring
    have e2 : 9 * G.q * m = 9 * (G.q * m) := by ring
    omega
  omega

theorem RatParams.L_mono (G : RatParams) {m m' : ℕ} (h : m ≤ m') : G.L m ≤ G.L m' := by
  unfold RatParams.L
  have := Nat.mul_le_mul_left G.a h
  exact Nat.div_le_div_right (by omega)

/-- a m ≤ b L. -/
theorem RatParams.am_le (G : RatParams) (m : ℕ) : G.a * m ≤ G.b * G.L m := by
  unfold RatParams.L
  have hb := G.hb
  have hdiv := Nat.div_add_mod (G.a * m + G.b - 1) G.b
  have hmod := Nat.mod_lt (G.a * m + G.b - 1) (by omega : 0 < G.b)
  omega

/-- p m ≤ q m. -/
theorem RatParams.pm_le (G : RatParams) (m : ℕ) : G.p * m ≤ G.q * m :=
  Nat.mul_le_mul_right _ (by have := G.hθ; omega)

/-- The parameters of Theorem 30. -/
def parOf (G : RatParams) (N D₀ : ℕ) : Sec2.Par := ⟨G.L (logFour D₀), logFour D₀, N⟩
/-- The switching order. -/
def switchOf31 (G : RatParams) (D₀ : ℕ) : ℕ := G.t (logFour D₀)
/-- The hypotheses of Theorem 30 at these parameters. -/
abbrev RatParams.Hyp (G : RatParams) (N D₀ : ℕ) : Prop := Hyp30 (parOf G N D₀) (switchOf31 G D₀)
/-- The cost (8) of the preprocessing of Theorem 30 at these parameters. -/
noncomputable abbrev RatParams.preCost (G : RatParams) (N D₀ : ℕ) : ℝ :=
  cost8 (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) N
/-- The cost L ∑ α_d of a query of Theorem 30 at these parameters. -/
noncomputable abbrev RatParams.queryCost (G : RatParams) (D₀ : ℕ) : ℝ :=
  costQuery (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀)
/-- The first address after the block of Theorem 30. -/
abbrev RatParams.blockEnd (G : RatParams) (N D₀ fr : ℕ) : ℕ :=
  top (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr)
/-- The first address that is not used. -/
def structEnd (G : RatParams) (N D₀ fr : ℕ) : ℕ :=
  if logFour D₀ < G.m₀ then fr + 3 else top (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr)

/-- Below the threshold a structure has three cells. -/
theorem structEnd_small (h : logFour D₀ < G.m₀) (N fr : ℕ) : structEnd G N D₀ fr = fr + 3 :=
  if_pos h

/-- For m ≥ m₀ a structure ends with the block of Theorem 30. -/
theorem structEnd_large (h : G.m₀ ≤ logFour D₀) (N fr : ℕ) :
    structEnd G N D₀ fr = G.blockEnd N D₀ fr :=
  if_neg (not_lt.2 h)

/-- The block of Theorem 30 begins after the first three cells. -/
theorem add_three_le_blockAt (N D₀ fr : ℕ) : fr + 3 ≤ blockAt N D₀ fr := by
  unfold blockAt
  omega

/-- The block of Theorem 30 is not empty. -/
theorem RatParams.blockAt_lt_blockEnd (G : RatParams) (N D₀ fr : ℕ) :
    blockAt N D₀ fr < G.blockEnd N D₀ fr :=
  base_lt_top _ _ _

/-- The cells that a query of Theorem 30 writes lie in the block. -/
theorem RatParams.scratch_in_block (G : RatParams) (N D₀ fr : ℕ) :
    blockAt N D₀ fr ≤ aWD (parOf G N D₀) (blockAt N D₀ fr) ∧
      aWD (parOf G N D₀) (blockAt N D₀ fr) + (3 * (parOf G N D₀).L + (parOf G N D₀).m)
        ≤ G.blockEnd N D₀ fr :=
  Sec4.scratch_in_block _ _ _

/-- A structure has at least three cells. -/
theorem add_three_le_structEnd (G : RatParams) (N D₀ fr : ℕ) : fr + 3 ≤ structEnd G N D₀ fr := by
  have hblock := add_three_le_blockAt N D₀ fr
  have hend := G.blockAt_lt_blockEnd N D₀ fr
  by_cases h : logFour D₀ < G.m₀
  · rw [structEnd_small h]
  · rw [structEnd_large (not_lt.1 h)]
    omega

/-- m ≤ L. -/
theorem logFour_le_levels (G : RatParams) (N D₀ : ℕ) : (parOf G N D₀).m ≤ (parOf G N D₀).L := by
  change logFour D₀ ≤ G.L (logFour D₀)
  have := G.ten_le_L (logFour D₀)
  omega

/-- The data structure of Theorem 30 for the padded matrices has been built in the cells after fr.
-/
abbrev Built31 (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (fr : ℕ) (μ : ℕ → ℤ) : Prop :=
  DSReady (parOf G N D₀) (switchOf31 G D₀) (logFour_le_levels G N D₀) (paddedXAt fr)
    (paddedYAt N D₀ fr) (blockAt N D₀ fr) (padInnerCols (D (logFour D₀)) X)
    (padInnerRows (D (logFour D₀)) Y) μ

/-- **The cells from fr on hold what a query needs.** -/
structure Ready31 (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (aX aY fr : ℕ) (μ : ℕ → ℤ) : Prop where
  matX : MatAt μ aX X
  matY : MatAt μ aY Y
  small : logFour D₀ < G.m₀ → μ fr = 0
  large : G.m₀ ≤ logFour D₀ → μ fr = 1 ∧ μ (fr + 1) = blockAt N D₀ fr ∧ Built31 G X Y fr μ

/-- The limits that the two routines need. -/
structure Lim31 (lim : Limits) (G : RatParams) (N D₀ fr : ℕ) (U : ℤ) : Prop where
  std : Std lim
  space : structEnd G N D₀ fr ≤ lim.space
  pow : ((4 ^ logFour D₀ : ℕ) : ℤ) ≤ lim.word
  /-- For the computation of L and t. -/
  mword : ((G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q : ℕ) : ℤ) ≤ lim.word
  m0word : (G.m₀ : ℤ) ≤ lim.word
  ip : (D₀ : ℤ) * (U * U) ≤ lim.word
  large : G.m₀ ≤ logFour D₀ → Lim30 lim (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) U

/-- The numbers formed on the way to L fit in a word. -/
theorem Lim31.wordL (h : Lim31 lim G N D₀ fr U) : ((G.a * logFour D₀ + G.b : ℕ) : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast (by omega :
    G.a * logFour D₀ + G.b ≤ G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q)) h.mword

/-- The numbers formed on the way to t fit in a word. -/
theorem Lim31.wordT (h : Lim31 lim G N D₀ fr U) : ((G.p * logFour D₀ + G.q : ℕ) : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast (by omega :
    G.p * logFour D₀ + G.q ≤ G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q)) h.mword

/-- **What both routines are given**: matrices X and Y with entries bounded by U, the addresses aX
and aY of their cells, which lie below the free pointer fr, and limits that suffice. -/
structure Input31 (lim : Limits) (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (aX aY fr : ℕ) (U : ℤ) : Prop where
  one_le_D : 1 ≤ D₀
  one_le_N : 1 ≤ N
  lim : Lim31 lim G N D₀ fr U
  absX : ∀ i j, |X i j| ≤ U
  absY : ∀ i j, |Y i j| ≤ U
  belowX : aX + N * D₀ ≤ fr
  belowY : aY + D₀ * N ≤ fr

theorem Input31.zero_le_U (h : Input31 lim G X Y aX aY fr U) : 0 ≤ U :=
  le_trans (abs_nonneg _) (h.absX ⟨0, h.one_le_N⟩ ⟨0, h.one_le_D⟩)

/-! ## The query: the text is query31Body -/

/-- The time of a query. -/
def tQuery31 (G : RatParams) (D₀ : ℕ) : ℕ :=
  (if logFour D₀ < G.m₀ then tIpAt D₀ else tQueryAt (G.L (logFour D₀)) (logFour D₀)
      (switchOf31 G D₀)) + 20

/-- query31 returns the entry (XY)[I, J], keeps the structure ready, and changes only cells of the
structure behind its first three. -/
def QuerySpec31 (lim : Limits) (P : Program) (G : RatParams) : Prop :=
  ∀ (N D₀ aX aY fr : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ)
      (μ : ℕ → ℤ) (I J : Fin N), Input31 lim G X Y aX aY fr U → Ready31 G X Y aX aY fr μ →
    ∀ d, d + 3 ≤ lim.depth → Meets lim P Proc.query31 d [(I : ℕ), (J : ℕ), N, D₀, aX, aY, fr] μ
        (tQuery31 G D₀) fun r μ' =>
      r = (X * Y) I J ∧ Ready31 G X Y aX aY fr μ' ∧
          SameOutside μ μ' (fr + 3) (structEnd G N D₀ fr - (fr + 3))

/-- A query to the data structure of Theorem 30 changes only cells of its block, so that the
structure stays ready. -/
theorem Ready31.of_query (h : Ready31 G X Y aX aY fr μ) (bX : aX + N * D₀ ≤ fr)
    (bY : aY + D₀ * N ≤ fr) (hm : G.m₀ ≤ logFour D₀) (hkept : ∀ a < blockAt N D₀ fr, μ' a = μ a)
    (hDS : Built31 G X Y fr μ') : Ready31 G X Y aX aY fr μ' := by
  have hb0 := add_three_le_blockAt N D₀ fr
  obtain ⟨hflag, hbase, -⟩ := h.large hm
  exact ⟨h.matX.congr_below hkept (by omega), h.matY.congr_below hkept (by omega),
    fun hm' => absurd hm (by omega),
    fun _ => ⟨(hkept _ (by omega)).trans hflag, (hkept _ (by omega)).trans hbase, hDS⟩⟩

/-- query31 reads the flag and calls the query of Theorem 30 if it is 1 and the inner product
otherwise; it returns the entry (XY)[I, J] and keeps the structure ready. -/
theorem query31_meets (G : RatParams) (hP : P[Proc.query31]? = some query31Body)
    (hq : QueryAtSpec lim P) (hip : IpAtSpec lim P) : QuerySpec31 lim P G := by
  intro N D₀ aX aY fr X Y U μ I J hin hR
  have hlim := hin.lim
  have bX := hin.belowX
  have bY := hin.belowY
  refine fun d hd => ⟨query31Body, hP, ?_⟩
  have hw := hlim.std.space_le
  have h100 := hlim.std.const_le
  have hU0 := hin.zero_le_U
  have hfr3 := add_three_le_structEnd G N D₀ fr
  have hsp := hlim.space
  unfold query31Body
  -- if mem[fr] = 1
  refine Ends.iteLast (fun hflag => ?_) (fun hflag => ?_) (hT := by simp [tQuery31])
  · -- the data structure has been built: return queryAt(I, J, mem[fr + 1])
    have hlarge : G.m₀ ≤ logFour D₀ := by
      by_contra hc
      have hzero := hR.small (by omega)
      have hone : μ fr = 1 := by simpa using hflag
      omega
    obtain ⟨-, hbase, hDS⟩ := hR.large hlarge
    have haddr : ((fr : ℤ) + 1).toNat = fr + 1 := by omega
    refine Ends.callTo
      (hq (parOf G N D₀) (switchOf31 G D₀) (logFour_le_levels G N D₀) (paddedXAt fr)
        (paddedYAt N D₀ fr) (blockAt N D₀ fr) _ _ U μ I J (G.t_le _) (hlim.large hlarge)
        (abs_padInnerCols_le hin.absX hU0) (abs_padInnerRows_le hin.absY hU0) hDS _ (by omega)) ?_
      (by light_side [haddr, hbase])
      (hT := by simp [tQuery31, if_neg (not_lt.mpr hlarge), parOf]; omega)
    rintro r μ' ⟨hr, hDS', hout⟩
    have hscratch := G.scratch_in_block N D₀ fr
    have hb0 := add_three_le_blockAt N D₀ fr
    have htop := structEnd_large hlarge N fr
    refine ⟨?_, hR.of_query bX bY hlarge (fun a ha => hout a (by omega)) hDS',
      fun a ha => hout a (by omega)⟩
    -- padding changes no entry of the product
    exact hr.trans (congrFun (congrFun
      (Corollary26.padding (D (logFour D₀)) (le_D_logFour D₀) X Y) I) J)
  · -- m is below the threshold: return the inner product ipAt(I, J, N, D, aX, aY)
    have hsmall : logFour D₀ < G.m₀ := by
      by_contra hc
      exact hflag (by simpa using (hR.large (by omega)).1)
    refine Ends.callTo (hip N D₀ aX aY X Y U μ I J hin.one_le_D hR.matX hR.matY hin.absX hin.absY
      (by omega) (by omega) hlim.ip _ (by omega)) ?_
      (hT := by simp [tQuery31, if_pos hsmall]; omega)
    rintro r μ' ⟨hr, rfl⟩
    exact ⟨hr, hR, .refl⟩

/-! ## The preprocessing: text and interface -/

/-- The time of ceilMul: it counts up to ⌈a m / b⌉. -/
def tCeilMul (a m : ℕ) : ℕ := 20 * (a * m) + 40

/-- Procedure number pn returns ⌈a m / b⌉ on the argument m, and changes no cell. -/
def CeilMulSpec (lim : Limits) (P : Program) (pn a b : ℕ) : Prop :=
  ∀ (m : ℕ) (μ : ℕ → ℤ), ((a * m + b : ℕ) : ℤ) ≤ lim.word → ∀ d, d ≤ lim.depth →
    Meets lim P pn d [m] μ (tCeilMul a m) fun r μ' => r = ((a * m + b - 1) / b : ℕ) ∧ μ' = μ

namespace Pre31

/-- The locals of pre31. The first five are its arguments N, D, aX, aY, fr. Then come m, 4^m, L, t,
the addresses of the padded matrices, the base address b0 of the block of Theorem 30, a result that
is not used, and the product N 4^m. -/
abbrev Size : ℕ := 0
@[inherit_doc Size] abbrev Dim : ℕ := 1
@[inherit_doc Size] abbrev MatX : ℕ := 2
@[inherit_doc Size] abbrev MatY : ℕ := 3
@[inherit_doc Size] abbrev Free : ℕ := 4
@[inherit_doc Size] abbrev Log : ℕ := 5
@[inherit_doc Size] abbrev Padded : ℕ := 6
@[inherit_doc Size] abbrev Levels : ℕ := 7
@[inherit_doc Size] abbrev Switch : ℕ := 8
@[inherit_doc Size] abbrev PadX : ℕ := 9
@[inherit_doc Size] abbrev PadY : ℕ := 10
@[inherit_doc Size] abbrev Block : ℕ := 11
@[inherit_doc Size] abbrev Res : ℕ := 12
@[inherit_doc Size] abbrev Area : ℕ := 13

end Pre31

open Pre31 in
/-- The first part of pre31 for m ≥ m₀: L, t, the addresses, and the padded matrices. -/
def prePad31 : Stmt :=
  .set Padded (M (v Free +' k 2)) ;;
  .call Proc.levels31 [v Log] Levels ;;
  .call Proc.switch31 [v Log] Switch ;;
  .set PadX (v Free +' k 3) ;;
  .set Area (v Size *' v Padded) ;;
  .set PadY (v PadX +' v Area) ;;
  .set Block (v PadY +' v Area) ;;
  .call Proc.padX [v Size, v Dim, v Padded, v MatX, v PadX] Res ;;
  .call Proc.copy [v MatY, v PadY, v Dim *' v Size] Res ;;
  .call Proc.fill [v PadY +' v Dim *' v Size, (v Padded -' v Dim) *' v Size, k 0] Res

open Pre31 in
/-- The second part: the preprocessing of Theorem 30, the base address and the flag 1. -/
def preBuild31 : Stmt :=
  .call Proc.preCore [v Levels, v Log, v Switch, v Size, v Padded, v PadX, v PadY, v Block] Res ;;
  .store (v Free +' k 1) (v Block) ;;
  .store (v Free) (k 1)

/-- The part of pre31 for m ≥ m₀. -/
def preLarge31 : Stmt := prePad31 ;; preBuild31

open Pre31 in
/-- pre31(N, D, aX, aY, fr): m and 4^m; for m < m₀ the flag 0, for m ≥ m₀ preLarge31. -/
def pre31Body (G : RatParams) : Stmt :=
  .call Proc.log4 [v Dim, v Free +' k 2] Log ;;
  .ite (v Log <' k G.m₀) (.store (v Free) (k 0)) preLarge31

/-- The time of the preprocessing; c is the constant of the shared stage. -/
def tPre31 (c : ℕ) (G : RatParams) (N D₀ : ℕ) : ℕ :=
  tLog4 (logFour D₀) + 30 +
    if logFour D₀ < G.m₀ then 0 else
      tCeilMul G.a (logFour D₀) + tCeilMul G.p (logFour D₀) + tPadX N (D (logFour D₀))
        + tCopy (D₀ * N) + tFill ((D (logFour D₀) - D₀) * N)
        + tPreCore c (parOf G N D₀) (switchOf31 G D₀) + 120

/-- pre31 prepares the cells from fr on, about which nothing is assumed, for queries to XY. -/
def PreSpec31 (lim : Limits) (P : Program) (c : ℕ) (G : RatParams) : Prop :=
  ∀ (N D₀ aX aY fr : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ)
      (μ : ℕ → ℤ), Input31 lim G X Y aX aY fr U → MatAt μ aX X → MatAt μ aY Y →
    ∀ d, d + (G.L (logFour D₀) + 7) ≤ lim.depth → Meets lim P Proc.pre31 d [N, D₀, aX, aY, fr] μ
        (tPre31 c G N D₀) fun _ μ' =>
      Ready31 G X Y aX aY fr μ' ∧ SameOutside μ μ' fr (structEnd G N D₀ fr - fr)

end Light.Sec4

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.ChoosingParameters.Ceiling` -/

section

/-!
# Corollaries 26 and 31 in the light language: ⌈a m / b⌉ by counting

Proof of Corollary 26: "Let L := 21m and t := ⌈m/9⌉"; proof of Corollary 31: "with L := ⌈cm⌉ and t
:= ⌈θm⌉". For rational c = a/b the number ⌈a m / b⌉ is found without division: count in steps of b
up to a m. The numbers a and b are constants of the program text.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp

namespace CeilMul

/-- The locals of ceilMul: the argument m, which the result replaces; the product a m; a counter
that goes up in steps of b; and the number of its steps. -/
abbrev Arg : ℕ := 0
@[inherit_doc Arg] abbrev Goal : ℕ := 1
@[inherit_doc Arg] abbrev Reached : ℕ := 2
@[inherit_doc Arg] abbrev Steps : ℕ := 3

end CeilMul

open CeilMul in
/-- ceilMul(m) counts up to a m in steps of b. For m = 0 the result is 0, and the constant a is not
touched (it need not fit in a word then). -/
def ceilMulBody (a b : ℕ) : Stmt :=
  .ite (v Arg =' k 0) .skip
    (.set Goal (k a *' v Arg) ;; .set Reached (k 0) ;; .set Steps (k 0) ;;
      .while (v Reached <' v Goal)
        (.set Reached (v Reached +' k b) ;; .set Steps (v Steps +' k 1)) ;;
      .set Arg (v Steps))

theorem ceilMul_meets {lim : Limits} {P : Program} {pn a b : ℕ} (hb : 1 ≤ b)
    (hP : P[pn]? = some (ceilMulBody a b)) : CeilMulSpec lim P pn a b := by
  intro m μ hw
  refine fun d _ => ⟨ceilMulBody a b, hP, ?_⟩
  unfold ceilMulBody tCeilMul
  -- if m = 0
  refine Ends.iteLast (fun h0 => ?_) (fun h0 => ?_)
  · -- return m
    obtain rfl : m = 0 := by simpa using h0
    exact Ends.skip ⟨by simp [Nat.div_eq_of_lt (by omega : b - 1 < b)], rfl⟩
  · have hm : m ≠ 0 := by simpa using h0
    have hax : a ≤ a * m := Nat.le_mul_of_pos_right a (by omega)
    have hxZ : (a : ℤ) * m = (a * m : ℕ) := by push_cast; rfl
    generalize a * m = x at hw hax hxZ ⊢
    have hlt : ∀ i, i < (x + b - 1) / b ↔ i * b < x := fun i => Nat.lt_ceilDiv_iff hb
    have hnx : (x + b - 1) / b ≤ x := by
      by_contra hc
      have := (hlt x).1 (by omega)
      have := Nat.le_mul_of_pos_right x hb
      omega
    generalize (x + b - 1) / b = n at hlt hnx ⊢
    -- am := a * m ; c := 0 ; steps := 0
    light_set x using hxZ
    light_set 0
    light_set 0
    -- while c < am: c := c + b ; steps := steps + 1.  Before round i, c = i b and steps = i.
    refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [m, x, ((i * b : ℕ) : ℤ), i], μ⟩) n
      (by simp) ?round ?done (hT := le_rfl))
    case round =>
      rintro i _ hi rfl
      have hbi := (hlt i).1 hi
      rw [Nat.succ_mul]
      generalize i * b = c at hbi ⊢
      exact ⟨by light_side, by simp; omega, by light_side, by simp [update_frame_setLocal]⟩
    case done =>
      rintro _ rfl
      have hbn := mt (hlt n).2 (lt_irrefl n)
      generalize n * b = c at hbn ⊢
      -- return steps
      exact ⟨by light_side, by simp; omega, Ends.setTo (n : ℤ) ⟨rfl, rfl⟩⟩

end Light.Sec4

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.ChoosingParameters.Limits` -/

section

/-!
# Section 4.4: the limits of the programs with rational parameters

`lim31` gives the limits within which the programs run, in two regimes: for m < m₀ queries compute
inner products; for m ≥ m₀ the limits are those of Theorem 30 plus the numbers formed in the
computation of L and t. They are what the programs need (`lim31_ok`), they allow exactly the cells
of the structure (`lim31_space`), and they are polynomial in N (`small_lim31`): every summand is at
most a constant, which depends on the parameters only, times ((N + 1) (D₀ + 1))^(20 + 2c).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

/-! ## The limits -/

/-- The numbers that the computation of L and t and the comparison with the threshold form. -/
def extraWord31 (G : RatParams) (D₀ : ℕ) : ℕ := G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q +
    G.m₀

/-- The word bound when m is below the threshold. -/
def wordSmall31 (G : RatParams) (N D₀ fr c : ℕ) : ℕ :=
  fr + 3 + 100 + 4 ^ logFour D₀ + extraWord31 G D₀ + D₀ * (N ^ c * N ^ c) + N ^ c

/-- The word bound of Theorem 30 at the parameters of the programs. -/
private abbrev word30At (G : RatParams) (N D₀ fr c : ℕ) : ℕ :=
  word30 (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) c

/-- The limits of the programs. -/
def lim31 (G : RatParams) (N D₀ fr c : ℕ) : Limits :=
  if logFour D₀ < G.m₀ then ⟨(wordSmall31 G N D₀ fr c : ℤ), fr + 3, G.L G.m₀ + 10⟩
  else ⟨((word30 (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) c + extraWord31 G D₀ : ℕ) : ℤ),
    G.blockEnd N D₀ fr, G.L (logFour D₀) + 10⟩

/-- Larger words do no harm. -/
theorem Lim30.of_word_le {w w' : ℤ} {sp dp : ℕ} {p : Sec2.Par} {t b0 : ℕ} {U : ℤ}
    (h : Lim30 ⟨w, sp, dp⟩ p t b0 U) (hw : w ≤ w') : Lim30 ⟨w', sp, dp⟩ p t b0 U :=
  ⟨⟨h.std.space_le.trans hw, h.std.const_le.trans hw⟩, h.space, h.value.trans hw, h.enc.trans hw,
    h.pow.trans hw⟩

theorem lim31_small {G : RatParams} {D₀ : ℕ} (h : logFour D₀ < G.m₀) (N fr c : ℕ) :
    lim31 G N D₀ fr c = ⟨(wordSmall31 G N D₀ fr c : ℤ), fr + 3, G.L G.m₀ + 10⟩ :=
  if_pos h

theorem lim31_large {G : RatParams} {D₀ : ℕ} (h : ¬ logFour D₀ < G.m₀) (N fr c : ℕ) :
    lim31 G N D₀ fr c =
      ⟨((word30 (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) c + extraWord31 G D₀ : ℕ) : ℤ),
        G.blockEnd N D₀ fr, G.L (logFour D₀) + 10⟩ :=
  if_neg h

/-- Below the threshold every number that the programs form is a summand of the word bound. -/
private theorem lim31_ok_small {G : RatParams} {D₀ : ℕ} (h : logFour D₀ < G.m₀) (N fr c : ℕ) :
    Lim31 ⟨(wordSmall31 G N D₀ fr c : ℤ), fr + 3, G.L G.m₀ + 10⟩ G N D₀ fr ((N : ℤ) ^ c) := by
  have sum : wordSmall31 G N D₀ fr c = fr + 3 + 100 + 4 ^ logFour D₀ +
      (G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q + G.m₀) + D₀ * (N ^ c * N ^ c) + N ^ c := rfl
  refine {
    std := ⟨?_, ?_⟩
    space := (if_pos h).le
    pow := ?_
    mword := ?_
    m0word := ?_
    ip := ?_
    large := fun h' => absurd h' (by omega) }
  all_goals
    dsimp only
    norm_cast
    generalize 4 ^ logFour D₀ = pow4 at *
    omega

/-- From the threshold on the word bound of Theorem 30 covers 4^m and the inner products, and the
numbers on the way to L and t are added to it. -/
private theorem lim31_ok_large {G : RatParams} {D₀ : ℕ} (h : ¬ logFour D₀ < G.m₀) (N fr c : ℕ) :
    Lim31 ⟨((word30At G N D₀ fr c + extraWord31 G D₀ : ℕ) : ℤ), G.blockEnd N D₀ fr,
      G.L (logFour D₀) + 10⟩ G N D₀ fr ((N : ℤ) ^ c) := by
  have hok := Lim30.of_word_le (w' := ((word30At G N D₀ fr c + extraWord31 G D₀ : ℕ) : ℤ))
    (lim30_ok (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) c)
        (by exact_mod_cast Nat.le_add_right _ _)
  obtain ⟨-, -, hvalue, -, hpow, -, -⟩ := word30_parts (parOf G N D₀) (switchOf31 G D₀)
      (blockAt N D₀ fr) c
  have extra : extraWord31 G D₀ = G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q + G.m₀ := rfl
  -- 4^m ≤ 10^m ≤ 10^(L + 1)
  have h4 : 4 ^ logFour D₀ ≤ 10 ^ logFour D₀ := Nat.pow_le_pow_left (by norm_num) _
  have h10 : 10 ^ logFour D₀ ≤ 10 ^ (G.L (logFour D₀) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by have := G.ten_le_L (logFour D₀); omega)
  -- D₀ U² ≤ 10^m (7^L U)²
  have hU : N ^ c ≤ 7 ^ G.L (logFour D₀) * N ^ c := Nat.le_mul_of_pos_left _ (by positivity)
  have hip : D₀ * (N ^ c * N ^ c) ≤ word30At G N D₀ fr c :=
    (Nat.mul_le_mul ((le_D_logFour D₀).trans h4) (Nat.mul_le_mul hU hU)).trans hvalue
  have hpow4 : 4 ^ logFour D₀ ≤ word30At G N D₀ fr c := h4.trans (h10.trans hpow)
  refine {
    std := hok.std
    space := (if_neg h).le
    pow := ?_
    mword := ?_
    m0word := ?_
    ip := ?_
    large := fun _ => hok }
  all_goals
    dsimp only
    norm_cast
    omega

/-- The limits are what the programs need. -/
theorem lim31_ok (G : RatParams) (N D₀ fr c : ℕ) :
    Lim31 (lim31 G N D₀ fr c) G N D₀ fr ((N : ℤ) ^ c) := by
  by_cases h : logFour D₀ < G.m₀
  · exact lim31_small h N fr c ▸ lim31_ok_small h N fr c
  · exact lim31_large h N fr c ▸ lim31_ok_large h N fr c

/-- The limits allow for the nesting of calls and for the numbers of the input. -/
theorem lim31_facts (G : RatParams) (N D₀ fr c : ℕ) :
    G.L (logFour D₀) + 10 ≤ (lim31 G N D₀ fr c).depth ∧ (N : ℤ) ^ c ≤ (lim31 G N D₀ fr c).word := by
  by_cases h : logFour D₀ < G.m₀
  · rw [lim31_small h]
    have hentry : N ^ c ≤ wordSmall31 G N D₀ fr c := Nat.le_add_left _ _
    exact ⟨Nat.add_le_add_right (G.L_mono h.le) 10, by dsimp only; exact_mod_cast hentry⟩
  · rw [lim31_large h]
    obtain ⟨-, -, -, -, -, hentry, -⟩ := word30_parts (parOf G N D₀) (switchOf31 G D₀)
        (blockAt N D₀ fr) c
    have hentry' : N ^ c ≤ word30At G N D₀ fr c + extraWord31 G D₀ := hentry.trans
        (Nat.le_add_right _ _)
    exact ⟨le_rfl, by dsimp only; exact_mod_cast hentry'⟩

/-! ## The limits are polynomial in N

All limits are at most `slopeConst31 G` times the polynomial B = ((N + 1) (D₀ + 1))^(20 + 2c): the
summands that grow with N and D₀ are at most a numeral times B, and each summand that depends on the
parameters only occurs in `slopeConst31 G`. -/

/-- The constant factor in the polynomial bound on the limits; it depends on the parameters only. -/
def slopeConst31 (G : RatParams) : ℕ :=
  1200 + 4 ^ G.m₀ + 4 * (G.a + G.p) * (G.m₀ + 1) + G.b + G.q + G.m₀ + G.L G.m₀

/-- The exponent of two in the polynomial bound on the limits: the number of binary digits of the
constant factor. -/
def slopeExp31 (G : RatParams) : ℕ := Nat.size (slopeConst31 G)

theorem nine_le_slopeExp31 (G : RatParams) : 9 ≤ slopeExp31 G := by
  refine Nat.lt_size.2 ?_
  unfold slopeConst31
  generalize 4 ^ G.m₀ = x1
  generalize 4 * (G.a + G.p) * (G.m₀ + 1) = x2
  norm_num
  omega

/-- The base address of the block of Theorem 30 is polynomial in N, for a free pointer behind an
input of 3 + 2 N D₀ + 3 w cells, w ≤ N². -/
theorem blockAt_le {D₀ N w : ℕ} (hD : 1 ≤ D₀) (hDN : D₀ ≤ N) (hw : w ≤ N * N) :
    blockAt N D₀ (3 + 2 * (N * D₀) + 3 * w) ≤ 10 * (N + 1) ^ 3 := by
  have h4 := Nat.pow_clog_le_mul (b := 4) (by norm_num) hD
  change 3 + 2 * (N * D₀) + 3 * w + 3 + N * 4 ^ Nat.clog 4 D₀ + N * 4 ^ Nat.clog 4 D₀ ≤ _
  generalize 4 ^ Nat.clog 4 D₀ = F at *
  -- N D₀ ≤ N² and N 4^m ≤ 4 N D₀; the right side is 10 N³ + 30 N² + 30 N + 10
  have hND : N * D₀ ≤ N * N := Nat.mul_le_mul_left _ hDN
  have hNF : N * F ≤ 4 * (N * D₀) := (Nat.mul_le_mul_left _ h4).trans_eq (by ring)
  have hcube : 10 * (N + 1) ^ 3 = 10 * (N * N * N) + 30 * (N * N) + 30 * N + 10 := by ring
  omega

section poly

variable {G : RatParams} {N D₀ fr c : ℕ}

/-- The polynomial B = ((N + 1) (D₀ + 1))^(20 + 2c). -/
private def limPoly31 (N D₀ c : ℕ) : ℕ := ((N + 1) * (D₀ + 1)) ^ (20 + 2 * c)

private theorem pow_le_limPoly31 {x j : ℕ} (hx : x ≤ (N + 1) * (D₀ + 1)) (hj : j ≤ 20 + 2 * c) :
    x ^ j ≤ limPoly31 N D₀ c :=
  (Nat.pow_le_pow_left hx j).trans (Nat.pow_le_pow_right (Nat.mul_pos N.succ_pos D₀.succ_pos) hj)

private theorem le_mul_limPoly31 (N D₀ c x : ℕ) : x ≤ x * limPoly31 N D₀ c :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos N.succ_pos D₀.succ_pos))

private theorem N_le_base (N D₀ : ℕ) : N + 1 ≤ (N + 1) * (D₀ + 1) :=
  Nat.le_mul_of_pos_right _ D₀.succ_pos

private theorem D_le_base (N D₀ : ℕ) : D₀ + 1 ≤ (N + 1) * (D₀ + 1) :=
  Nat.le_mul_of_pos_left _ N.succ_pos

/-- The constant times B, summand by summand. -/
private theorem slopeConst31_mul (G : RatParams) (B : ℕ) :
    slopeConst31 G * B = 1200 * B + 4 ^ G.m₀ * B + 4 * (G.a + G.p) * (G.m₀ + 1) * B + G.b * B + G.q
        * B +
      G.m₀ * B + G.L G.m₀ * B := by
  unfold slopeConst31
  ring

/-- Limits below the constant times B are small. -/
private theorem small_of_le {w sp dp : ℕ} (hw : w ≤ slopeConst31 G * limPoly31 N D₀ c)
    (hsp : sp ≤ slopeConst31 G * limPoly31 N D₀ c) (hdp : dp ≤ slopeConst31 G * limPoly31 N D₀ c) :
    Small (slopeExp31 G) (20 + 2 * c) [N, D₀] ⟨(w : ℤ), sp, dp⟩ := by
  have hfin :
      slopeConst31 G * limPoly31 N D₀ c ≤ polyBound (slopeExp31 G) (20 + 2 * c) [N, D₀] := by
    rw [show polyBound (slopeExp31 G) (20 + 2 * c) [N, D₀] = 2 ^ slopeExp31 G * limPoly31 N D₀ c by
      simp [polyBound, limPoly31]]
    exact Nat.mul_le_mul_right _ (Nat.lt_size_self (slopeConst31 G)).le
  exact ⟨Int.natCast_nonneg w, Int.ofNat_le.2 (hw.trans hfin), hsp.trans hfin, hdp.trans hfin⟩

/-- The numbers a m and p m on the way to L and t. -/
private theorem am_add_pm_le (G : RatParams) {m B : ℕ} (hm : m ≤ 4 * (G.m₀ + 1) * B) :
    G.a * m + G.p * m ≤ 4 * (G.a + G.p) * (G.m₀ + 1) * B :=
  calc G.a * m + G.p * m = (G.a + G.p) * m := by ring
    _ ≤ (G.a + G.p) * (4 * (G.m₀ + 1) * B) := Nat.mul_le_mul_left _ hm
    _ = 4 * (G.a + G.p) * (G.m₀ + 1) * B := by ring

/-- The word bound below the threshold. -/
private theorem wordSmall31_le (h : logFour D₀ < G.m₀) (hfr : fr + 3 ≤ 10 * limPoly31 N D₀ c) :
    wordSmall31 G N D₀ fr c ≤ slopeConst31 G * limPoly31 N D₀ c := by
  have up := le_mul_limPoly31 N D₀ c
  have hN := N_le_base N D₀
  have hD := D_le_base N D₀
  have hentry : N ^ c ≤ limPoly31 N D₀ c := pow_le_limPoly31 (by omega) (by omega)
  have hip : D₀ * (N ^ c * N ^ c) ≤ limPoly31 N D₀ c :=
    calc D₀ * (N ^ c * N ^ c)
        ≤ (N + 1) * (D₀ + 1) * (((N + 1) * (D₀ + 1)) ^ c * ((N + 1) * (D₀ + 1)) ^ c) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) c)
            (Nat.pow_le_pow_left (by omega) c))
      _ = ((N + 1) * (D₀ + 1)) ^ (1 + c + c) := by ring
      _ ≤ limPoly31 N D₀ c := pow_le_limPoly31 le_rfl (by omega)
  have h4 : 4 ^ logFour D₀ ≤ 4 ^ G.m₀ * limPoly31 N D₀ c :=
    (Nat.pow_le_pow_right (by norm_num) h.le).trans (up _)
  have ham := am_add_pm_le G (m := logFour D₀) (B := limPoly31 N D₀ c)
    (by have := up (4 * (G.m₀ + 1)); omega)
  have hb := up G.b
  have hq := up G.q
  have hm₀ := up G.m₀
  -- fr + 3 ≤ 10 B, 100 ≤ 100 B, and two summands are at most B
  have h100 := up 100
  rw [slopeConst31_mul]
  unfold wordSmall31 extraWord31
  omega

/-- The word bound from the threshold on. -/
private theorem word30At_add_le (hD : 1 ≤ D₀) (hb0 : blockAt N D₀ fr ≤ 10 * (N + 1) ^ 3)
    (hyp : G.Hyp N D₀) :
    word30At G N D₀ fr c + extraWord31 G D₀ ≤ slopeConst31 G * limPoly31 N D₀ c := by
  have up := le_mul_limPoly31 N D₀ c
  have hword : word30At G N D₀ fr c ≤ 512 * limPoly31 N D₀ c :=
    (word30_le hyp (blockAt N D₀ fr) c hb0).trans
      (Nat.mul_le_mul_left _ (pow_le_limPoly31 (N_le_base N D₀) le_rfl))
  -- m ≤ 4 D₀ ≤ 4 B
  have hm : logFour D₀ ≤ 4 * limPoly31 N D₀ c := by
    have h1 : logFour D₀ ≤ 4 * D₀ := logFour_le_four_mul hD
    have h2 : (N + 1) * (D₀ + 1) ≤ limPoly31 N D₀ c := by
      simpa using pow_le_limPoly31 (c := c) (j := 1) (le_refl ((N + 1) * (D₀ + 1))) (by omega)
    have := D_le_base N D₀
    omega
  have ham := am_add_pm_le G (m := logFour D₀) (B := limPoly31 N D₀ c)
    (hm.trans (Nat.mul_le_mul_right _ (by omega)))
  have hb := up G.b
  have hq := up G.q
  have hm₀ := up G.m₀
  rw [slopeConst31_mul]
  unfold extraWord31
  omega

end poly

/-- **The limits are polynomial in N.** -/
theorem small_lim31 {G : RatParams} {N D₀ fr : ℕ} (c : ℕ) (hD : 1 ≤ D₀) (_ : D₀ ≤ N)
    (hb0 : blockAt N D₀ fr ≤ 10 * (N + 1) ^ 3)
    (hyp : G.m₀ ≤ logFour D₀ → G.Hyp N D₀) :
    Small (slopeExp31 G) (20 + 2 * c) [N, D₀] (lim31 G N D₀ fr c) := by
  by_cases h : logFour D₀ < G.m₀
  · have hfr : fr + 3 ≤ 10 * limPoly31 N D₀ c := by
      have h1 : fr + 3 ≤ blockAt N D₀ fr := by unfold blockAt; omega
      have h2 : (N + 1) ^ 3 ≤ limPoly31 N D₀ c := pow_le_limPoly31 (N_le_base N D₀) (by omega)
      omega
    have hword := wordSmall31_le (G := G) h hfr
    have hdepth : G.L G.m₀ + 10 ≤ slopeConst31 G * limPoly31 N D₀ c :=
      le_trans (by unfold slopeConst31; generalize 4 ^ G.m₀ = pow4; omega)
          (le_mul_limPoly31 N D₀ c (slopeConst31 G))
    have hspace : fr + 3 ≤ wordSmall31 G N D₀ fr c := by
      unfold wordSmall31
      generalize 4 ^ logFour D₀ = pow4
      omega
    rw [lim31_small h]
    exact small_of_le hword (hspace.trans hword) hdepth
  · have hword := word30At_add_le (c := c) hD hb0 (hyp (by omega))
    obtain ⟨htop, -, -, -, -, -, hdepth⟩ :=
      word30_parts (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) c
    rw [lim31_large h]
    exact small_of_le hword ((htop.trans (Nat.le_add_right _ _)).trans hword)
      ((hdepth.trans (Nat.le_add_right _ _)).trans hword)


/-! ## Cells and natural numbers -/

/-- The limits allow exactly the cells of the structure. -/
theorem lim31_space (G : RatParams) (N D₀ fr c : ℕ) :
    (lim31 G N D₀ fr c).space = structEnd G N D₀ fr := by
  unfold lim31 structEnd
  split_ifs <;> rfl

/-- A natural number up to the free pointer fits in a word. -/
theorem lim31_natCast_le (G : RatParams) (N D₀ fr c : ℕ) {z : ℕ} (hz : z ≤ fr) :
    (z : ℤ) ≤ (lim31 G N D₀ fr c).word := by
  have hlim := lim31_ok G N D₀ fr c
  have hz' : z ≤ (lim31 G N D₀ fr c).space :=
    le_trans (by have := add_three_le_structEnd G N D₀ fr; omega) hlim.space
  exact le_trans (by exact_mod_cast hz') hlim.std.space_le


end Light.Sec4

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.Theorem30.OfflineStatement` -/

section

/-!
# Theorem 30, the offline form (9), on the word RAM

From the specifications of preCore and queryAt to Items.Theorem_30_wanted, for any program that
holds wantedCore and wantedMain at their numbers (`theorem_30_wanted_of`). The light program solves
the problem (`wanted_topSolves`) for four reasons, one lemma each: the trusted input is laid out as
wantedMain expects (`wantedLayout_input`), the time is `O((9))` (`exists_tWantedCore_le`), the block
starts at an address that is polynomial in N (`wantedB0_le`), and the numbers of the input fit in a
word (`abs_wanted_input_le`).
-/

public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

/-- A list of positions without repetitions has at most N² members. -/
theorem length_le_sq {N : ℕ} {W : List (Fin N × Fin N)} (h : W.Nodup) : W.length ≤ N * N := by
  simpa using h.length_le_card

/-- **The time** of the main procedure is `O((9))`: the preprocessing is within (8), and each of the
w rounds is within the cost of a query. -/
theorem exists_tWantedCore_le (c0 : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Sec2.Par) (t w : ℕ), Hyp30 p t →
    ((tWantedCore c0 p t w + 70 : ℕ) : ℝ) ≤ C * cost9 p.L p.m t p.N w := by
  obtain ⟨A, hA, hpre⟩ := exists_tPreCore_le c0
  obtain ⟨B, hB, hquery⟩ := exists_tQueryAt_le
  refine ⟨A + B + 86, by positivity, fun p t w h => ?_⟩
  have hpre := hpre p t h
  have hquery := hquery p t h
  have hone8 := one_le_cost8 p.L p.m t p.N h.L_ge h.N_ge
  have honeQ := one_le_costQuery (t := t) h.m_pos h.L_ge
  have hrounds : (w : ℝ) * ((tQueryAt p.L p.m t : ℝ) + 24)
      ≤ (w : ℝ) * ((B + 24) * costQuery p.L p.m t) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg w)
  have hwQ : 0 ≤ (w : ℝ) * costQuery p.L p.m t := mul_nonneg (Nat.cast_nonneg w) (by linarith)
  have hAwQ := mul_nonneg hA hwQ
  have hB8 : 0 ≤ B * cost8 p.L p.m t p.N := mul_nonneg hB (by linarith)
  -- tPreCore + w (tQueryAt + 24) + 86 ≤ (A + 86) (8) + (B + 24) w (query cost)
  rw [Theorem30.cost9_eq]
  unfold tWantedCore
  push_cast
  linarith [hpre, hrounds, hone8, hwQ, hAwQ, hB8]

/-- The trusted input of the offline form, with D = 4^m, is laid out as wantedMain expects. -/
theorem wantedLayout_input {N U : ℕ} (m L t : ℕ) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (bX : ∀ i j, |X i j| ≤ (U : ℤ))
    (bY : ∀ i j, |Y i j| ≤ (U : ℤ)) (W : List (Fin N × Fin N)) (nd : W.Nodup) :
    WantedLayout m L t X Y W (memOf
      ((⟨⟨N, D m, U, X, Y, bX, bY⟩, W, nd⟩ : ThinInstance).input [(m : ℤ), (L : ℤ), (t : ℤ)])) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, thinInstance_matAt_X _ _, thinInstance_matAt_Y _ _,
    thinInstance_seg_rows _ _, thinInstance_seg_cols _ _⟩

/-- **The block** starts at an address that is polynomial in N. -/
theorem wantedB0_le {N m w : ℕ} (hD : D m ≤ N) (hw : w ≤ N * N) :
    wantedB0 N m w ≤ 10 * (N + 1) ^ 3 := by
  have harea : N * D m ≤ N * N := Nat.mul_le_mul_left _ hD
  have hcube : 6 + 5 * (N * N) ≤ 10 * (N + 1) ^ 3 := by
    have : (N + 1) ^ 3 = N * N * N + 3 * (N * N) + 3 * N + 1 := by ring
    omega
  simp only [wantedB0, wantedOut]
  omega

/-- **The numbers of the input fit in a word** of the limits of Theorem 30, if the block starts
behind them. -/
theorem abs_wanted_input_le (x : ThinInstance) {m L t c b0 : ℕ} (hmL : m ≤ L) (ht : t ≤ m)
    (hU : x.U = x.N ^ c) (hN : x.N ≤ b0) (hD : x.D ≤ b0) (hW : x.W.length ≤ b0) :
    ∀ v ∈ x.input [(m : ℤ), (L : ℤ), (t : ℤ)], |v| ≤ (lim30 ⟨L, m, x.N⟩ t b0 c).word := by
  exact abs_thinInstance_input_le (cast_le_word30 _ t b0 c (Or.inl hN))
    (cast_le_word30 _ t b0 c (Or.inl hD)) (cast_le_word30 _ t b0 c (Or.inl hW))
    (hU ▸ pow_le_word30 ⟨L, m, x.N⟩ t b0 c) (abs_params_le_word30 x.N b0 c hmL ht)

/-- **The offline form of Theorem 30 as a light program.** -/
theorem wanted_topSolves {P : Program} {c0 : ℕ} (h56 : P[Proc.wantedCore]? = some wantedCoreBody)
    (h57 : P[Proc.wantedMain]? = some wantedMainBody) (hpre : ∀ lim, PreCoreSpec lim P c0)
    (hq : ∀ lim, QueryAtSpec lim P) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c m L t : ℕ,
    ProgramSolves (thinProduct [(m : ℤ), (L : ℤ), (t : ℤ)]) P Proc.wantedMain false 9 (20 + 2 * c)
      (fun x => Items.theorem30Dom c m L t x.toThinPair)
      (fun x => C * cost9 L m t x.N x.W.length) := by
  obtain ⟨C, hC, htime⟩ := exists_tWantedCore_le c0
  refine ⟨C, hC, fun c m L t => ?_⟩
  rintro ⟨⟨N, D', U, X, Y, bX, bY⟩, W, nd⟩ ⟨hm, hD, hL, ht, hN, hU⟩
  simp only at hD hN hU bX bY
  subst hD hU
  have hyp : Hyp30 ⟨L, m, N⟩ t := ⟨hm, hL, ht, hN⟩
  have hDN : D m ≤ N := hyp.D_le_N
  have hb0 := wantedB0_le hDN (length_le_sq nd)
  obtain ⟨b0, hblock⟩ : ∃ b0, b0 = wantedB0 N m W.length := ⟨_, rfl⟩
  rw [← hblock] at hb0
  have bX' : ∀ i j, |X i j| ≤ (N : ℤ) ^ c := fun i j => by exact_mod_cast bX i j
  have bY' : ∀ i j, |Y i j| ≤ (N : ℤ) ^ c := fun i j => by exact_mod_cast bY i j
  obtain ⟨σ', n, hexec, hn, -, hanswers⟩ := (wantedMain_meets (lim := lim30 ⟨L, m, N⟩ t b0 c) h57
    (wantedCore_spec h56 (hpre _) (hq _)) (by omega : m ≤ L) ht bX' bY'
    (hblock ▸ lim30_ok ⟨L, m, N⟩ t b0 c) (by change L + 9 ≤ L + 10; omega)
    (wantedLayout_input m L t X Y bX bY W nd)).main (by change 0 < L + 10; omega)
      (le_trans (Nat.cast_le.2 (by omega)) (htime ⟨L, m, N⟩ t W.length hyp))
  refine ⟨_, σ', n, hexec, hn, ?_, small_lim30 hyp b0 c hb0, rfl, fun i hi => ?_⟩
  · have hNb : N ≤ N * D m := Nat.le_mul_of_pos_right _ (by unfold D; positivity)
    simp only [wantedB0, wantedOut] at hblock
    exact abs_wanted_input_le _ (by omega) ht rfl (by change N ≤ b0; omega)
      (by change D m ≤ b0; omega)
      (by change W.length ≤ b0; omega)
  · -- the answer stands behind the input
    have hcell := hanswers i (by simpa using hi)
    rw [List.getElem_map] at hcell
    exact (congrArg (fun a => σ'.mem (a + i))
      ((length_thinInstance_input _ _).trans rfl)).trans hcell

/-- **Theorem 30, the offline form, on the word RAM**, for any program that holds the routines. -/
theorem theorem_30_wanted_of {P : Program} {c0 : ℕ}
    (h56 : P[Proc.wantedCore]? = some wantedCoreBody)
    (h57 : P[Proc.wantedMain]? = some wantedMainBody) (hpre : ∀ lim, PreCoreSpec lim P c0)
    (hq : ∀ lim, QueryAtSpec lim P) : Items.Theorem_30_wanted := by
  obtain ⟨C, -, hsolves⟩ := wanted_topSolves h56 h57 hpre hq
  intro c
  refine ⟨compileProgram P Proc.wantedMain false, slopeOf P false 9 (20 + 2 * c) 2,
    (timeConst P false : ℝ) * (C + 1), fun m L t => ?_⟩
  refine solves_of_programSolves_scaled (hsolves c m L t) (fun x => by simp [thinProduct]) ?_
  rintro x ⟨hm, -, hL, -, hN, -⟩
  -- (9) is at least (8), which is at least 1
  rw [Theorem30.cost9_eq]
  have hone8 := one_le_cost8 L m t x.N hL hN
  have honeQ := one_le_costQuery (t := t) hm hL
  have hwQ : (0 : ℝ) ≤ (x.W.length : ℝ) * costQuery L m t :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  linarith

end Light.Sec4

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.ChoosingParameters.Preprocessing` -/

section

/-!
# Corollaries 26 and 31 in the light language: the preprocessing, with rational parameters

Proof of Corollary 26: "Setting up. Let m := ⌈log₄ D⌉, and pad the inner dimension to 4^m < 4D with
zero columns of X and zero rows of Y." Proof of Corollary 31: "We repeat the proof of Corollary 26
with L := ⌈cm⌉ and t := ⌈θm⌉". Then the preprocessing of Theorem 30 on the padded matrices; "for
smaller m the corollary again holds trivially".

The routine meets its specification (`pre31_meets`). It computes m and branches. Below the threshold
it writes the flag 0 (`PreInput31.ready_small`). From the threshold on it computes L, t and the
addresses, pads X, and pads Y by a copy and a fill with zeros (`prePad31_ends`,
`matAt_padInnerRows`); then it calls the preprocessing of Theorem 30 and writes the base address and
the flag 1 (`preBuild31_ends`, `PreInput31.ready_large`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {G : RatParams} {N D₀ : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {aX aY fr : ℕ} {U : ℤ} {μ μ' : ℕ → ℤ}

/-! ## What the routine is given, and what it leaves -/

/-- The routines that the preprocessing calls meet their specifications. -/
structure PreCalls31 (lim : Limits) (P : Program) (c : ℕ) (G : RatParams) : Prop where
  log4 : Log4Spec lim P
  levels : CeilMulSpec lim P Proc.levels31 G.a G.b
  switch : CeilMulSpec lim P Proc.switch31 G.p G.q
  padX : PadXSpec lim P
  copy : CopySpec lim P
  fill : FillSpec lim P
  preCore : PreCoreSpec lim P c

/-- What the preprocessing is given: besides what both routines are given, the matrices X and Y
stand at aX and aY. -/
structure PreInput31 (lim : Limits) (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (aX aY fr : ℕ) (U : ℤ) (μ : ℕ → ℤ) : Prop
    extends Input31 lim G X Y aX aY fr U where
  matX : MatAt μ aX X
  matY : MatAt μ aY Y

/-- Below the threshold the flag 0 is all that a query needs. -/
theorem PreInput31.ready_small (h : PreInput31 lim G X Y aX aY fr U μ) (hm : logFour D₀ < G.m₀)
    (hkept : SameOn (· < fr) μ μ') (hflag : μ' fr = 0) : Ready31 G X Y aX aY fr μ' :=
  ⟨h.matX.congr_below hkept h.belowX, h.matY.congr_below hkept h.belowY, fun _ => hflag,
    fun hm' => absurd hm' (by omega)⟩

/-- From the threshold on a query needs the flag 1, the base address, and the data structure of
Theorem 30 for the padded matrices. -/
theorem PreInput31.ready_large (h : PreInput31 lim G X Y aX aY fr U μ) (hm : G.m₀ ≤ logFour D₀)
    (hkept : SameOn (· < fr) μ μ') (hflag : μ' fr = 1) (hbase : μ' (fr + 1) = blockAt N D₀ fr)
    (hDS : Built31 G X Y fr μ') : Ready31 G X Y aX aY fr μ' :=
  ⟨h.matX.congr_below hkept h.belowX, h.matY.congr_below hkept h.belowY,
    fun hm' => absurd hm (by omega), fun _ => ⟨hflag, hbase, hDS⟩⟩

/-- **Y with zero rows**: a copy of Y followed by zeros is the padded matrix. -/
theorem matAt_padInnerRows {F a : ℕ} (mY : MatAt μ aY Y)
    (hcopy : ∀ i < D₀ * N, μ' (a + i) = μ (aY + i))
    (hzero : ∀ i < (F - D₀) * N, μ' (a + D₀ * N + i) = 0) : MatAt μ' a (padInnerRows F Y) := by
  intro i j
  unfold padInnerRows
  by_cases hi : (i : ℕ) < D₀
  · rw [dif_pos hi, Nat.add_assoc, hcopy _ (Nat.mul_add_lt_mul hi j.isLt), ← Nat.add_assoc]
    exact mY ⟨i, hi⟩ j
  · have hrow : (i : ℕ) * N = D₀ * N + ((i : ℕ) - D₀) * N := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (not_lt.mp hi)]
    have hidx := Nat.mul_add_lt_mul (by have := i.isLt; omega : (i : ℕ) - D₀ < F - D₀) j.isLt
    rw [dif_neg hi, hrow, ← Nat.add_assoc, Nat.add_assoc (a + D₀ * N), hzero _ hidx]

/-! ## From the threshold on -/

/-- The areas from the free pointer on: fr, fr + 1, fr + 2 | X' | Y' | the block of Theorem 30 from
b0 on. F = 4^m is the padded inner dimension, and R the number of cells in the zero rows of Y'. -/
structure Areas31 (lim : Limits) (N D₀ fr F R : ℕ) : Prop where
  F_eq : F = D (logFour D₀)
  R_eq : R = (F - D₀) * N
  base : blockAt N D₀ fr = fr + 3 + N * F + N * F
  base_lt : blockAt N D₀ fr < lim.space
  D_le : D₀ ≤ F
  rows : D₀ * N + R = N * F
  F_le : F ≤ N * F

theorem PreInput31.areas (h : PreInput31 lim G X Y aX aY fr U μ) (hm : G.m₀ ≤ logFour D₀) :
    Areas31 lim N D₀ fr (D (logFour D₀)) ((D (logFour D₀) - D₀) * N) where
  F_eq := rfl
  R_eq := rfl
  base := rfl
  base_lt := (G.blockAt_lt_blockEnd N D₀ fr).trans_le (structEnd_large hm N fr ▸ h.lim.space)
  D_le := le_D_logFour D₀
  rows := by rw [← Nat.add_mul, Nat.add_sub_cancel' (le_D_logFour D₀), Nat.mul_comm]
  F_le := Nat.le_mul_of_pos_left _ h.one_le_N

/-- The time of prePad31. -/
def tPrePad31 (G : RatParams) (N D₀ : ℕ) : ℕ :=
  tCeilMul G.a (logFour D₀) + tCeilMul G.p (logFour D₀) + tPadX N (D (logFour D₀)) + tCopy (D₀ * N)
    + tFill ((D (logFour D₀) - D₀) * N) + 60

/-- The state after prePad31: the locals hold the parameters and the addresses, the padded matrices
stand at their places, and only cells between fr and b0 have changed. -/
def Padded31 (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (aX aY fr : ℕ) (μ : ℕ → ℤ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [N, D₀, aX, aY, fr, logFour D₀, (D (logFour D₀) : ℕ), (G.L (logFour D₀) : ℕ),
      (G.t (logFour D₀) : ℕ), (paddedXAt fr : ℕ), (paddedYAt N D₀ fr : ℕ), (blockAt N D₀ fr : ℕ), r,
      (N * D (logFour D₀) : ℕ)], μ'⟩ ∧
    MatAt μ' (paddedXAt fr) (padInnerCols (D (logFour D₀)) X) ∧
    MatAt μ' (paddedYAt N D₀ fr) (padInnerRows (D (logFour D₀)) Y) ∧
    SameOutside μ μ' fr (blockAt N D₀ fr - fr)

/-- **Setting up**: L, t, the addresses, and the padded matrices. The cell fr + 2 holds 4^m. -/
theorem prePad31_ends {c d : ℕ} (C : PreCalls31 lim P c G) (h : PreInput31 lim G X Y aX aY fr U μ)
    (hm : G.m₀ ≤ logFour D₀) (hd : d + (G.L (logFour D₀) + 7) ≤ lim.depth) :
    Ends lim P d prePad31
      ⟨frame [N, D₀, aX, aY, fr, logFour D₀], Function.update μ (fr + 2) ((D (logFour D₀) : ℕ) : ℤ)⟩
      (tPrePad31 G N D₀) (Padded31 G X Y aX aY fr μ) := by
  have A := h.areas hm
  unfold prePad31 tPrePad31 Padded31 paddedXAt paddedYAt
  rw [A.base]
  generalize D (logFour D₀) = F at A ⊢
  generalize (F - D₀) * N = R at A ⊢
  obtain ⟨μ₁, hμ₁⟩ : ∃ μ₁, μ₁ = Function.update μ (fr + 2) ((F : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hμ₁]
  obtain ⟨-, hR, hb0, hb0lt, hDF, hrows, hFN⟩ := A
  have hw := h.lim.std.space_le
  have h100 := h.lim.std.const_le
  have hD := h.one_le_D
  have hbX := h.belowX
  have hbY := h.belowY
  have hRZ : ((F : ℤ) - D₀) * N = R := by rw [hR]; push_cast [Nat.cast_sub hDF]; rfl
  have hread : μ₁ (fr + 2) = F := by rw [hμ₁]; exact Function.update_self ..
  have hout₁ : SameOutside μ μ₁ (fr + 2) 1 := hμ₁ ▸ SameOn.refl.write (by omega) _
  have hkept₁ : ∀ b < fr, μ₁ b = μ b := fun b hb => hout₁ b (.inl (by omega))
  have haddr : ((fr : ℤ) + 2).toNat = fr + 2 := by omega
  -- F := mem[fr + 2]
  light_set F using haddr, hread
  -- L := ⌈a m / b⌉
  light_call (C.levels (logFour D₀) μ₁ h.lim.wordL _ (by omega)) with _ μ₁ ⟨rfl, rfl⟩
  -- t := ⌈p m / q⌉
  light_call (C.switch (logFour D₀) μ₁ h.lim.wordT _ (by omega)) with _ μ₁ ⟨rfl, rfl⟩
  -- aX' := fr + 3 ; NF := N * F ; aY' := aX' + NF ; b0 := aY' + NF
  light_set (fr + 3 : ℕ)
  light_set (N * F : ℕ)
  light_set (fr + 3 + N * F : ℕ)
  light_set (fr + 3 + N * F + N * F : ℕ)
  -- padX(N, D, F, aX, aX')
  light_call (C.padX N D₀ F aX (fr + 3) X μ₁ hDF (by omega)
    (h.matX.congr_below hkept₁ hbX) (by omega) (by omega) _ (by omega)) with - μ₂ ⟨hpadX, hout₂⟩
  -- copy(aY, aY', D N)
  light_call (C.copy aY (fr + 3 + N * F) (D₀ * N) μ₂ (by omega) (by omega) (by omega)
    (.inl (by omega)) _ (by omega)) with - μ₃ ⟨hcopy, hout₃⟩
  -- fill(aY' + D N, (F - D) N, 0)
  light_call (C.fill (fr + 3 + N * F + D₀ * N) R 0 μ₃ (by omega) (by omega) _
    (by omega)) using hRZ with r μ₄ ⟨hfill, hout₄⟩
  refine ⟨r, μ₄, rfl, ?_, ?_, fun b hb => ?_⟩
  · exact hpadX.congr fun b _ hb => by rw [hout₄ b (.inl (by omega)), hout₃ b (.inl (by omega))]
  · refine matAt_padInnerRows (h.matY.congr_below hkept₁ hbY) (fun i hi => ?_) (hR ▸ hfill)
    rw [hout₄ _ (.inl (by omega)), hcopy i hi, hout₂ _ (.inl (by omega))]
  · rw [hout₄ b (by omega), hout₃ b (by omega), hout₂ b (by omega), hout₁ b (by omega)]

/-- **The preprocessing of Theorem 30** on the padded matrices, the base address and the flag 1. -/
theorem preBuild31_ends {c d : ℕ} (C : PreCalls31 lim P c G) (h : PreInput31 lim G X Y aX aY fr U μ)
    (hm : G.m₀ ≤ logFour D₀) (hd : d + (G.L (logFour D₀) + 7) ≤ lim.depth) {σ : State}
    (hσ : Padded31 G X Y aX aY fr μ σ) :
    Ends lim P d preBuild31 σ (tPreCore c (parOf G N D₀) (switchOf31 G D₀) + 60) fun σ' =>
      Ready31 G X Y aX aY fr σ'.mem ∧ SameOutside μ σ'.mem fr (structEnd G N D₀ fr - fr) := by
  obtain ⟨r, μ₄, rfl, mX, mY, hout₄⟩ := hσ
  have hb0 := (h.areas hm).base
  have hb0lt := (h.areas hm).base_lt
  have hw := h.lim.std.space_le
  have h100 := h.lim.std.const_le
  have hb0top := G.blockAt_lt_blockEnd N D₀ fr
  have hfr3 := add_three_le_structEnd G N D₀ fr
  unfold preBuild31
  -- preCore(L, m, t, N, F, aX', aY', b0)
  light_call (C.preCore (parOf G N D₀) (switchOf31 G D₀) (logFour_le_levels G N D₀) (paddedXAt fr)
      (paddedYAt N D₀ fr)
    (blockAt N D₀ fr) _ _ U μ₄ (G.t_le _) (h.lim.large hm) (abs_padInnerCols_le h.absX h.zero_le_U)
    (abs_padInnerRows_le h.absY h.zero_le_U) mX mY
    (by change fr + 3 + N * D (logFour D₀) ≤ _; omega)
    (by change fr + 3 + N * D (logFour D₀) + D (logFour D₀) * N ≤ _
        rw [Nat.mul_comm (D (logFour D₀)) N]; omega) _
    (by change d + 1 + (G.L (logFour D₀) + 6) ≤ _; omega)) using parOf, switchOf31, Sec2.Par.D
    with - μ₅ ⟨hDS, hout₅⟩
  have hout₅ : SameOutside μ₄ μ₅ (blockAt N D₀ fr) (G.blockEnd N D₀ fr - blockAt N D₀ fr) := hout₅
  -- mem[fr + 1] := b0
  light_store (fr + 1) (blockAt N D₀ fr)
  -- mem[fr] := 1
  light_store fr 1
  -- outside the cells from fr to the end of the block nothing has changed
  have hsame : SameOutside μ μ₅ fr (structEnd G N D₀ fr - fr) := by
    rw [structEnd_large hm]
    exact fun b hb => (hout₅ b (by omega)).trans (hout₄ b (by omega))
  dsimp only
  refine ⟨h.ready_large hm (fun b (hb : b < fr) => ?_) (Function.update_self ..) ?_
    (dsReady_congr hDS fun a ha => ?_), (hsame.write (by omega) _).write (by omega) _⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hsame b (.inl hb)]
  · rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

/-! ## The routine -/

theorem pre31_meets {c : ℕ} (G : RatParams) (hP : P[Proc.pre31]? = some (pre31Body G))
    (C : PreCalls31 lim P c G) : PreSpec31 lim P c G :=
        by
  intro N D₀ aX aY fr X Y U μ hin mX mY
  have h : PreInput31 lim G X Y aX aY fr U μ := ⟨hin, mX, mY⟩
  have hlim := hin.lim
  refine fun d hd => ⟨pre31Body G, hP, ?_⟩
  have hw := hlim.std.space_le
  have h100 := hlim.std.const_le
  have hfr3 := add_three_le_structEnd G N D₀ fr
  have hsp := hlim.space
  have hm₀word := hlim.m0word
  have hmword : (logFour D₀ : ℤ) ≤ lim.word := by
    have : logFour D₀ ≤ G.a * logFour D₀ := Nat.le_mul_of_pos_left _ (by have := G.hc; omega)
    exact le_trans (by exact_mod_cast (by omega :
      logFour D₀ ≤ G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q)) hlim.mword
  unfold pre31Body
  -- m := log4(D, fr + 2), which writes 4^m to the cell fr + 2
  refine Ends.callToThen (C.log4 D₀ (fr + 2) μ (by omega) hlim.pow hmword _ (by omega)) ?_
    (hT := by simp [tPre31, logFour]; omega)
  rintro _ _ ⟨rfl, rfl⟩
  -- if m < m₀
  refine Ends.iteLast (fun hsmall => ?_) (fun hlarge => ?_) (hT := by simp [tPre31, logFour]; omega)
  · -- mem[fr] := 0
    have hm : logFour D₀ < G.m₀ := by simpa [logFour] using hsmall
    have htop : structEnd G N D₀ fr - fr = 3 := by rw [structEnd_small hm]; omega
    refine Ends.storeTo fr 0 ⟨h.ready_small hm (fun b (hb : b < fr) => ?_)
      (Function.update_self ..), ?_⟩ (hT := by simp [tPre31, logFour]; omega)
    · change Function.update (Function.update μ _ _) fr 0 b = μ b
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · rw [htop]
      exact (SameOn.refl.write (by omega) _).write (by omega) _
  · have hm : G.m₀ ≤ logFour D₀ := by simpa [logFour] using hlarge
    -- the padded matrices, then the data structure of Theorem 30
    refine Ends.next (tPrePad31 G N D₀) ((prePad31_ends C h hm hd).mono le_rfl fun σ hσ =>
      (preBuild31_ends C h hm hd hσ).mono ?_ fun _ hQ => hQ) ?_
    all_goals
      simp only [tPre31, tPrePad31, if_neg (not_lt.mpr hm)]
      simp [logFour]
      omega

end Light.Sec4

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec4.ChoosingParameters.Layout` -/

section

/-!
# Section 4.4, the data structure: the two main procedures for the layout of the statements

The input is N, D, X, Y (`ThinPair.input []`), as in the statements of the corollaries; the free
pointer is the first cell after it. The texts `preMain31Body` and `queryMain31Body` serve all
rational parameters c and θ. Each reads N and D, computes the address of Y and the free pointer, and
calls the relocatable routine: `preMain31_meets` for the preprocessing, `queryMain31_meets` for a
query. Between them the memory satisfies `InputReady31`. The relocatable routines enter through
their specifications `PreSpec31` and `QuerySpec31`.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {G : RatParams} {N D₀ : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {aX aY fr : ℕ} {U : ℤ} {μ μ' : ℕ → ℤ}

/-! ## The texts -/

namespace Main31

/-- The locals of the two main procedures: the answer, which in a query is at first the row I, and
the column J; then N, D, the product N D, the address of Y, the free pointer, and in the
preprocessing the result of the call. -/
abbrev Ans : ℕ := 0
@[inherit_doc Ans] abbrev Col : ℕ := 1
@[inherit_doc Ans] abbrev Size : ℕ := 2
@[inherit_doc Ans] abbrev Dim : ℕ := 3
@[inherit_doc Ans] abbrev Area : ℕ := 4
@[inherit_doc Ans] abbrev MatY : ℕ := 5
@[inherit_doc Ans] abbrev Free : ℕ := 6
@[inherit_doc Ans] abbrev Res : ℕ := 7

end Main31

open Main31 in
/-- The main procedure of the preprocessing: read the sizes, compute the two addresses, call pre31,
answer 1. -/
def preMain31Body : Stmt :=
  .set Size (M (k 0)) ;; .set Dim (M (k 1)) ;; .set Area (v Size *' v Dim) ;;
  .set MatY (k 2 +' v Area) ;; .set Free (v MatY +' v Area) ;;
  .call Proc.pre31 [v Size, v Dim, k 2, v MatY, v Free] Res ;;
  .set Ans (k 1)

open Main31 in
/-- The main procedure of a query (I, J): the same five assignments, then call query31. -/
def queryMain31Body : Stmt :=
  .set Size (M (k 0)) ;; .set Dim (M (k 1)) ;; .set Area (v Size *' v Dim) ;;
  .set MatY (k 2 +' v Area) ;; .set Free (v MatY +' v Area) ;;
  .call Proc.query31 [v Ans, v Col, v Size, v Dim, k 2, v MatY, v Free] Ans

/-- The free pointer behind the input. -/
def inputEnd (N D₀ : ℕ) : ℕ := 2 + N * D₀ + N * D₀

/-! ## What they do -/

/-- **The memory holds the input and what a query needs.** -/
structure InputReady31 (G : RatParams) {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (μ : ℕ → ℤ) : Prop where
  cellN : μ 0 = N
  cellD : μ 1 = D₀
  ready : Ready31 G X Y 2 (2 + N * D₀) (inputEnd N D₀) μ

/-- **The main procedure of the preprocessing** leaves a memory that is ready for queries. -/
theorem preMain31_meets {c : ℕ} (hP : P[Proc.preMain31]? = some preMain31Body)
    (hpre : PreSpec31 lim P c G) (hD : 1 ≤ D₀) (hN : 1 ≤ N) (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ) (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U)
    (hlim : Lim31 lim G N D₀ (inputEnd N D₀) U) (hd : G.L (logFour D₀) + 9 ≤ lim.depth) (μ : ℕ → ℤ)
    (h0 : μ 0 = N) (h1 : μ 1 = D₀) (hmX : MatAt μ 2 X) (hmY : MatAt μ (2 + N * D₀) Y) :
    Meets lim P Proc.preMain31 1 [0, 0] μ (tPre31 c G N D₀ + 30) fun _ μ' => InputReady31 G X Y
        μ' := by
  have hw := hlim.std.space_le
  have hconst := hlim.std.const_le
  have hspace := hlim.space
  have hfr3 := add_three_le_structEnd G N D₀ (inputEnd N D₀)
  refine Meets.of_body hP ?_
  -- a name for the product N D
  obtain ⟨area, harea⟩ : ∃ area, area = N * D₀ := ⟨_, rfl⟩
  have hmul : (N : ℤ) * (D₀ : ℤ) = area := by rw [harea]; push_cast; rfl
  have hfr : inputEnd N D₀ = 2 + area + area := by rw [harea]; rfl
  -- Size := mem[0] ; Dim := mem[1] ; Area := Size * Dim
  light_set N using h0
  light_set D₀ using h1
  light_set area using hmul
  -- MatY := 2 + Area ; Free := MatY + Area
  light_set (2 + area : ℕ)
  light_set (inputEnd N D₀ : ℕ) using hfr
  -- Res := pre31(Size, Dim, 2, MatY, Free)
  light_call (hpre N D₀ 2 (2 + area) (inputEnd N D₀) X Y U μ
    { one_le_D := hD, one_le_N := hN, lim := hlim, absX := hX, absY := hY, belowX := by omega
      belowY := by rw [Nat.mul_comm D₀ N]; omega } hmX (harea ▸ hmY) _
      (by omega)) with r μ' ⟨hready, hsame⟩
  -- Ans := 1
  light_set 1
  subst harea
  exact ⟨(hsame 0 (Or.inl (by omega))).trans h0, (hsame 1 (Or.inl (by omega))).trans h1, hready⟩

/-- **The main procedure of a query** returns the entry and keeps the memory ready. -/
theorem queryMain31_meets (hP : P[Proc.queryMain31]? = some queryMain31Body)
    (hq : QuerySpec31 lim P G) (hD : 1 ≤ D₀) (X : Matrix (Fin N) (Fin D₀) ℤ)
    (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ) (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U)
    (hlim : Lim31 lim G N D₀ (inputEnd N D₀) U) (hd : 5 ≤ lim.depth) (μ : ℕ → ℤ)
    (hM : InputReady31 G X Y μ) (I J : Fin N) :
    Meets lim P Proc.queryMain31 1 [((I : ℕ) : ℤ), ((J : ℕ) : ℤ)] μ (tQuery31 G D₀ + 30)
      fun r μ' => r = (X * Y) I J ∧ InputReady31 G X Y μ' := by
  have hw := hlim.std.space_le
  have hconst := hlim.std.const_le
  have hspace := hlim.space
  have hfr3 := add_three_le_structEnd G N D₀ (inputEnd N D₀)
  refine Meets.of_body hP ?_
  obtain ⟨area, harea⟩ : ∃ area, area = N * D₀ := ⟨_, rfl⟩
  have hmul : (N : ℤ) * (D₀ : ℤ) = area := by rw [harea]; push_cast; rfl
  have hfr : inputEnd N D₀ = 2 + area + area := by rw [harea]; rfl
  -- Size := mem[0] ; Dim := mem[1] ; Area := Size * Dim
  light_set N using hM.cellN
  light_set D₀ using hM.cellD
  light_set area using hmul
  -- MatY := 2 + Area ; Free := MatY + Area
  light_set (2 + area : ℕ)
  light_set (inputEnd N D₀ : ℕ) using hfr
  -- Ans := query31(I, J, Size, Dim, 2, MatY, Free)
  light_call (hq N D₀ 2 (2 + area) (inputEnd N D₀) X Y U μ I J
    { one_le_D := hD, one_le_N := I.pos, lim := hlim, absX := hX, absY := hY, belowX := by omega
      belowY := by rw [Nat.mul_comm D₀ N]; omega }
    (harea ▸ hM.ready) _ (by omega)) with r μ' ⟨hr, hready, hsame⟩
  subst harea
  exact ⟨by simpa using hr, (hsame 0 (Or.inl (by omega))).trans hM.cellN,
    (hsame 1 (Or.inl (by omega))).trans hM.cellD, hready⟩

end Light.Sec4

end
end

/-! ### merged from `Submission.ThreeSumApsp.Sec4.Corollary31.RationalParameters` -/

section

/-!
# Rational parameters for Corollary 31

Corollary 31 has real parameters `c > 10` and `0 < θ < 0.9`, and a real `ε < R_c(γ)` with
`γ = θ ln(1/ρ_c)/ln 4`. A program can only contain rational numbers. This file shows that the
parameters can be replaced by rational ones without loss (`exists_rat_params`): first a rational
`c' > c` so close to `c` that `ε` is still below `R_{c'}(γ)`, by continuity (`continuousAt_Rc`);
then a rational `θ' < θ` so close to `θ` that the exponent `γ` of `c'` and `θ'` is still at least
that of `c` and `θ`. A smaller `θ` makes `q` smaller and `R_{c'}(γ)` larger. The file also writes
the numbers `⌈c m⌉` and `⌈θ m⌉` for rational parameters in integer arithmetic (`levelsOf_div`,
`switchOf_div`).
-/

@[expose] public section

namespace ThreeSumApsp

/-- Between two real numbers, the smaller of which is not negative, lies a quotient of two natural
numbers. -/
private lemma exists_nat_div_btwn {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ a b : ℕ, 1 ≤ b ∧ x < (a : ℝ) / b ∧ (a : ℝ) / b < y := by
  obtain ⟨r, hxr, hry⟩ := exists_rat_btwn hxy
  have hr : 0 ≤ r := by exact_mod_cast hx.trans hxr.le
  have hcast : ((r.num.toNat : ℕ) : ℝ) / (r.den : ℝ) = r := by
    rw [Rat.cast_def, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 hr)]
  exact ⟨r.num.toNat, r.den, r.den_pos, hcast ▸ hxr, hcast ▸ hry⟩

/-- With `θ` fixed, `R_c(γ)` is continuous in `c`. -/
private lemma continuousAt_Rc {c θ : ℝ} (hc : 10 < c) (hθ : 0 < θ) :
    ContinuousAt (fun x : ℝ => Rc x (gammaOf x θ)) c := by
  have hc0 : c ≠ 0 := by linarith
  have hc9 : (c - 1) / 9 ≠ 0 := by linarith
  have hgamma : ContinuousAt (fun x : ℝ => gammaOf x θ) c := by
    simp only [gammaOf, one_div_rhoC]
    exact (continuousAt_const.mul
      (((continuousAt_id.sub continuousAt_const).div_const 9).log hc9)).div_const _
  have hentropy : ContinuousAt (fun x : ℝ => entropy (1 / x)) c :=
    entropy_continuous.continuousAt.comp (continuousAt_const.div continuousAt_id hc0)
  have hlnΛ : ContinuousAt (fun x : ℝ => lnΛ x (gammaOf x θ)) c := by
    unfold lnΛ
    fun_prop
  exact continuousAt_const.div hlnΛ (lnΛ_pos c _ hc.le (corollary_31_gamma_pos c θ hc hθ).le).ne'

/-- The rational numbers `a/b` and `p/q` can take the place of the parameters `c` and `θ` of
Corollary 31, for the same `ε`. -/
structure RatApprox (c θ ε : ℝ) (a b p q : ℕ) : Prop where
  b_pos : 1 ≤ b
  q_pos : 1 ≤ q
  /-- `a/b > 10`, in the natural numbers. -/
  ratio_gt : 10 * b < a
  /-- `p/q > 0`, in the natural numbers. -/
  p_pos : 1 ≤ p
  /-- `p/q < 0.9`, in the natural numbers. -/
  switch_lt : 10 * p < 9 * q
  /-- The hypotheses of Corollary 31 hold for `a/b`, `p/q` and `ε`. -/
  admissible : Admissible ((a : ℝ) / b) ((p : ℝ) / q) ε
  /-- The exponent `γ` does not get smaller. -/
  gamma_le : gammaOf c θ ≤ gammaOf ((a : ℝ) / b) ((p : ℝ) / q)
  /-- The exponent `q` does not get larger. -/
  qOf_le : qOf ((p : ℝ) / q) ≤ qOf θ

/-- A rational `c' = a/b` above `c` for which `ε` is still below `R_{c'}(γ)`, at the same `θ`. -/
private lemma exists_rat_ratio {c θ ε : ℝ} (h : Admissible c θ ε) :
    ∃ a b : ℕ, 1 ≤ b ∧ c < (a : ℝ) / b ∧ ε < Rc ((a : ℝ) / b) (gammaOf ((a : ℝ) / b) θ) := by
  have hc := h.c_gt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((continuousAt_Rc hc h.θ_pos).tendsto.eventually_const_lt h.thin)
  obtain ⟨a, b, hb, hca, hac⟩ := exists_nat_div_btwn (x := c) (y := c + δ) (by linarith)
    (by linarith)
  exact ⟨a, b, hb, hca, hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)⟩

/-- **Rational parameters suffice.** For `c`, `θ`, `ε` as in Corollary 31 there are rational numbers
`c' = a/b > c` and `θ' = p/q < θ` that satisfy the hypotheses of the corollary with the same `ε`,
and whose exponents are no worse: `γ(c', θ') ≥ γ(c, θ)` and `q(θ') ≤ q(θ)`. -/
theorem exists_rat_params {c θ ε : ℝ} (h : Admissible c θ ε) :
    ∃ a b p q : ℕ, RatApprox c θ ε a b p q := by
  obtain ⟨a, b, hb, hca, hε'⟩ := exists_rat_ratio h
  obtain ⟨hc, hθ0, hθ1, -⟩ := h
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hc' : (10 : ℝ) < (a : ℝ) / b := hc.trans hca
  have hlog' := log_inv_rhoC_pos hc'
  -- a rational `θ'` between `θ ln(1/ρ_c)/ln(1/ρ_{c'})` and `θ`
  have hlow : θ * Real.log (1 / rhoC c) / Real.log (1 / rhoC ((a : ℝ) / b)) < θ :=
    (div_lt_iff₀ hlog').2 (mul_lt_mul_of_pos_left (log_inv_rhoC_lt hc hca) hθ0)
  obtain ⟨p, q, hq, hlp, hpθ⟩ := exists_nat_div_btwn
    (div_nonneg (mul_nonneg hθ0.le (log_inv_rhoC_pos hc).le) hlog'.le) hlow
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hθ'0 : (0 : ℝ) < (p : ℝ) / q :=
    (div_nonneg (mul_nonneg hθ0.le (log_inv_rhoC_pos hc).le) hlog'.le).trans_lt hlp
  have hθ'1 : (p : ℝ) / q < 0.9 := hpθ.trans hθ1
  -- `γ` gets smaller with `θ`, so `R_{c'}(γ)` gets larger
  have hγ' := corollary_31_gamma_pos _ _ hc' hθ'0
  have hγlt : gammaOf ((a : ℝ) / b) ((p : ℝ) / q) < gammaOf ((a : ℝ) / b) θ :=
    gammaOf_strictMono _ hc' hpθ
  have hthin := hε'.trans (Rc_strictAntiOn_right _ hc'.le (Set.mem_Ici.2 hγ'.le)
    (Set.mem_Ici.2 (hγ'.trans hγlt).le) hγlt)
  refine ⟨a, b, p, q, hb, hq, ?_, ?_, ?_, ⟨hc', hθ'0, hθ'1, hthin⟩, ?_,
    (qOf_strictMonoOn ⟨hθ'0.le, hθ'1.le⟩ ⟨hθ0.le, hθ1.le⟩ hpθ).le⟩
  · exact_mod_cast (lt_div_iff₀ hb').1 hc'
  · exact Nat.pos_of_ne_zero fun hp => by simp [hp] at hθ'0
  · have hpq : (10 : ℝ) * p < 9 * q := by linarith [(div_lt_iff₀ hq').1 hθ'1]
    exact_mod_cast hpq
  · exact div_le_div_of_nonneg_right ((div_lt_iff₀ hlog').1 hlp).le log_four_pos.le

/-- `L = ⌈c m⌉` for a rational `c = a/b`. -/
theorem levelsOf_div (a m : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    levelsOf ((a : ℝ) / b) m = (a * m + b - 1) / b := by
  unfold levelsOf
  rw [← Nat.ceilDiv_eq_add_pred_div, ← Nat.ceil_div_eq_ceilDiv (a * m) hb]
  congr 1
  push_cast
  ring

/-- `t = ⌈θ m⌉` for a rational `θ = p/q`. -/
theorem switchOf_div (p m : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    switchOf ((p : ℝ) / q) m = (p * m + q - 1) / q := by
  unfold switchOf
  rw [← Nat.ceilDiv_eq_add_pred_div, ← Nat.ceil_div_eq_ceilDiv (p * m) hq]
  congr 1
  push_cast
  ring

end ThreeSumApsp

end
end

-- ported by pkg/scripts/port.py

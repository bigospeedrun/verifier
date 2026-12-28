module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.Ring
public import Submission.M19
public import Submission.M20
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Exterior/Signs.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/Exterior/Exterior.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteFlattening.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteFlatteningOperations.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/SiteFlatteningProduct.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

/-!
# Section 2.4.4: the two consequences of `N ≥ D^18`

Here `L = 19m`, `D = 4^m`, `N₀ = 3^{18m}` and `K = binom(19m, m)`.

* First consequence: `K₀ N₀ ≤ K N₀ ≤ D^18 ≤ N` (`K_mul_N0_le`, `K0_mul_N0_le`), so the padding at
  most doubles `N` (`padN_le_two_mul_of_D_pow_le`).  It follows from `binom(L, m) ≤ (eL/m)^m`
  (`Nat.choose_le_exp_mul_div_pow`) and `19e · 3^18 < 4^18` (`nineteen_mul_exp_mul_three_pow_lt`).
* Second consequence, equation (6): `10^L ≤ 2^{-m/9} N N₀` (`eq_6`).  It follows from
  `10^19 · 2^{1/9} / 3^18 < 4^18` (`ten_pow_mul_two_rpow_div_three_pow_lt`), raised to the power `m`
  (`ten_pow_div_N0_le`).
-/

public section

open Finset

namespace ThreeSumApsp

/-- Section 2.4.4: "using the general bound binom(L, m) ≤ (eL/m)^m, we have
K = binom(19m, m) ≤ (19e)^m".  The general bound is `Nat.choose_le_exp_mul_div_pow`.

NOTE.  The printed bound divides by `m`.  In Lean a quotient by 0 is 0 and `0^0 = 1`, so for `m = 0`
both sides are 1 and no hypothesis `m ≥ 1` is needed. -/
theorem K_le_pow (m : ℕ) : (K (19 * m) m : ℝ) ≤ (19 * Real.exp 1) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [K]
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hbase : Real.exp 1 * ((19 * m : ℕ) : ℝ) / (m : ℝ) = 19 * Real.exp 1 := by
      push_cast
      field_simp
    exact hbase ▸ Nat.choose_le_exp_mul_div_pow (19 * m) m

/-- Section 2.4.4: "19e · 3^18 < 4^18". -/
theorem nineteen_mul_exp_mul_three_pow_lt : 19 * Real.exp 1 * (3 : ℝ) ^ 18 < (4 : ℝ) ^ 18 := by
  calc 19 * Real.exp 1 * (3 : ℝ) ^ 18 < 19 * 2.7182818286 * (3 : ℝ) ^ 18 := by
        gcongr
        exact Real.exp_one_lt_d9
    _ < (4 : ℝ) ^ 18 := by norm_num

/-- `4^{18m} = D^18`. -/
private theorem four_pow_eq (m : ℕ) : ((4 : ℝ) ^ 18) ^ m = (D m : ℝ) ^ 18 := by
  rw [D, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul, mul_comm]

/-- Section 2.4.4: "so K N₀ ≤ (19e · 3^18)^m ≤ 4^{18m}", and `4^{18m} = D^18`. -/
theorem K_mul_N0_le_D_pow (m : ℕ) : K (19 * m) m * N0 (19 * m) m ≤ D m ^ 18 := by
  have hK := K_le_pow m
  have key : (K (19 * m) m : ℝ) * (N0 (19 * m) m : ℝ) ≤ (D m : ℝ) ^ 18 := by
    calc (K (19 * m) m : ℝ) * (N0 (19 * m) m : ℝ)
        ≤ (19 * Real.exp 1) ^ m * ((3 : ℝ) ^ 18) ^ m := by
          rw [N0_nineteen_mul m]
          push_cast
          rw [pow_mul]
          exact mul_le_mul_of_nonneg_right hK (by positivity)
      _ = (19 * Real.exp 1 * (3 : ℝ) ^ 18) ^ m := (mul_pow _ _ _).symm
      _ ≤ ((4 : ℝ) ^ 18) ^ m :=
          pow_le_pow_left₀ (by positivity) nineteen_mul_exp_mul_three_pow_lt.le m
      _ = (D m : ℝ) ^ 18 := four_pow_eq m
  exact_mod_cast key

/-- Section 2.4.4, the first consequence of `N ≥ D^18`: "K N₀ ≤ D^18 ≤ N." -/
theorem K_mul_N0_le (m N : ℕ) (hN : D m ^ 18 ≤ N) : K (19 * m) m * N0 (19 * m) m ≤ N :=
  (K_mul_N0_le_D_pow m).trans hN

/-- Section 2.4.4, the first consequence of `N ≥ D^18`: "and hence K₀ N₀ ≤ K N₀ ≤ D^18 ≤ N." -/
theorem K0_mul_N0_le (m N : ℕ) (hN : D m ^ 18 ≤ N) : K0 (19 * m) m * N0 (19 * m) m ≤ N :=
  (Nat.mul_le_mul_right _ (Nat.sqrt_le_self _)).trans (K_mul_N0_le m N hN)

/-- Section 2.4.4: "This means the padding at most doubles N". -/
theorem padN_le_two_mul_of_D_pow_le (m N : ℕ) (hN : D m ^ 18 ≤ N) : padN (19 * m) m N ≤ 2 * N :=
  padN_le_two_mul (19 * m) m N (K0_mul_N0_le m N hN)

/-- Section 2.4.4: "10^19 · 2^{1/9} / 3^18 < 4^18". -/
theorem ten_pow_mul_two_rpow_div_three_pow_lt :
    (10 : ℝ) ^ 19 * (2 : ℝ) ^ (1 / 9 : ℝ) / (3 : ℝ) ^ 18 < (4 : ℝ) ^ 18 := by
  have htwo : (2 : ℝ) ^ (1 / 9 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 9 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  rw [div_lt_iff₀ (by positivity)]
  calc (10 : ℝ) ^ 19 * (2 : ℝ) ^ (1 / 9 : ℝ) ≤ (10 : ℝ) ^ 19 * 2 :=
        mul_le_mul_of_nonneg_left htwo (by positivity)
    _ < (4 : ℝ) ^ 18 * (3 : ℝ) ^ 18 := by norm_num

/-- Section 2.4.4: "so 10^L · 2^{m/9} / N₀ ≤ D^18", for `L = 19m`. -/
theorem ten_pow_div_N0_le (m : ℕ) :
    (10 : ℝ) ^ (19 * m) * (2 : ℝ) ^ ((m : ℝ) / 9) / (N0 (19 * m) m : ℝ) ≤ (D m : ℝ) ^ 18 := by
  have hroot : (2 : ℝ) ^ ((m : ℝ) / 9) = ((2 : ℝ) ^ (1 / 9 : ℝ)) ^ m := by
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  calc (10 : ℝ) ^ (19 * m) * (2 : ℝ) ^ ((m : ℝ) / 9) / (N0 (19 * m) m : ℝ)
      = ((10 : ℝ) ^ 19 * (2 : ℝ) ^ (1 / 9 : ℝ) / (3 : ℝ) ^ 18) ^ m := by
        rw [N0_nineteen_mul m, hroot]
        push_cast
        rw [pow_mul, pow_mul, div_pow, mul_pow]
    _ ≤ ((4 : ℝ) ^ 18) ^ m := pow_le_pow_left₀ (by positivity)
        ten_pow_mul_two_rpow_div_three_pow_lt.le m
    _ = (D m : ℝ) ^ 18 := four_pow_eq m

/-- **Equation (6)**, the second consequence of `N ≥ D^18`: "10^L ≤ 2^{-m/9} N N₀", for
`L = 19m`. -/
theorem eq_6 (m N : ℕ) (hN : D m ^ 18 ≤ N) :
    (10 : ℝ) ^ (19 * m) ≤ (2 : ℝ) ^ (-(m : ℝ) / 9) * (N : ℝ) * (N0 (19 * m) m : ℝ) := by
  have hN0 : (0 : ℝ) < (N0 (19 * m) m : ℝ) := by exact_mod_cast N0_pos _ _
  have hN' : (D m : ℝ) ^ 18 ≤ (N : ℝ) := by exact_mod_cast hN
  have h := (ten_pow_div_N0_le m).trans hN'
  rw [div_le_iff₀ hN0] at h
  calc (10 : ℝ) ^ (19 * m)
      = (10 : ℝ) ^ (19 * m) * (2 : ℝ) ^ ((m : ℝ) / 9) * saving m := by
        rw [mul_assoc, mul_comm _ (saving m), saving_mul_two_rpow, mul_one]
    _ ≤ (N : ℝ) * (N0 (19 * m) m : ℝ) * saving m :=
        mul_le_mul_of_nonneg_right h (saving_pos m).le
    _ = saving m * (N : ℝ) * (N0 (19 * m) m : ℝ) := by ring

end ThreeSumApsp

end
end

section

/-!
# Section 2.4.4: the remaining minutiae and the word size

* Minutiae.  The `K₀²` subsets, the tiles and the positions of `W` number `O(N² / D^{1/18})` in all
  (`minutiae_total_le`), because `K ≤ N` (`K_le_of_D_pow_le`), there are at most `4N²/N₀` tiles
  (`card_tiles_mul_N0_le`), `|W| ≤ 2^{-m} N²`, and `N, N₀ ≥ 2^{m/9}` (`two_rpow_le_of_D_pow_le`,
  `two_rpow_le_N0`).
* Word size.  An entry of an input array is an entry of `X` or `Y` or 0 (`abs_bandArrayL_le`,
  `abs_bandArrayR_le`); an encoded number is a `±1` combination of at most `7^L` of them
  (`abs_encodingL_le`, `abs_encodingR_le`); a value of `Pruned` is a sum of at most `10^L` products
  of two encoded numbers (`abs_Pruned_le`); and `10^L ≤ N²` by equation (6) (`ten_pow_le_sq`).
-/

public section

open Finset

namespace ThreeSumApsp

/-! ### The remaining minutiae -/

/-- `2^{m/9} ≤ 2^m`. -/
private theorem two_rpow_ninth_le (m : ℕ) : (2 : ℝ) ^ ((m : ℝ) / 9) ≤ (2 : ℝ) ^ m := by
  rw [← Real.rpow_natCast]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- A number that is at least `2^{m/9}` is at least 1 after multiplication by `2^{-m/9}`. -/
private theorem one_le_saving_mul {m : ℕ} {x : ℝ} (hx : (2 : ℝ) ^ ((m : ℝ) / 9) ≤ x) :
    1 ≤ saving m * x := by
  rw [← saving_mul_two_rpow m]
  exact mul_le_mul_of_nonneg_left hx (saving_pos m).le

/-- Section 2.4.4, in "the remaining minutiae": "K ≤ N". -/
theorem K_le_of_D_pow_le (m N : ℕ) (hN : D m ^ 18 ≤ N) : K (19 * m) m ≤ N :=
  (Nat.le_mul_of_pos_right _ (N0_pos _ _)).trans (K_mul_N0_le m N hN)

/-- Section 2.4.4, in "the remaining minutiae": "there are at most 4N²/N₀ tiles", where `N` is the
padded size. -/
theorem card_tiles_mul_N0_le {L m : ℕ} (hmL : m ≤ L) (N : ℕ) :
    (tiles L m N).card * N0 L m ≤ 4 * padN L m N ^ 2 := by
  -- `N₀ ≤ K N₀² = M`, and there are at most `4N²/M` tiles.
  refine le_trans (Nat.mul_le_mul_left _ ?_) (card_tiles_mul_M_le L m N)
  calc N0 L m = 1 * N0 L m ^ 1 := by ring
    _ ≤ K L m * N0 L m ^ 2 :=
        Nat.mul_le_mul (Nat.choose_pos hmL) (Nat.pow_le_pow_right (N0_pos L m) (by norm_num))

/-- Section 2.4.4, in "the remaining minutiae": `N ≥ 2^{m/9}`. -/
theorem two_rpow_le_of_D_pow_le (m N : ℕ) (hN : D m ^ 18 ≤ N) :
    (2 : ℝ) ^ ((m : ℝ) / 9) ≤ (N : ℝ) := by
  -- `2^{m/9} ≤ 2^m ≤ 4^{18m} = D^18 ≤ N`.
  have hpow : 2 ^ m ≤ N :=
    calc 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
      _ ≤ (4 ^ m) ^ 18 := Nat.le_self_pow (by norm_num) _
      _ ≤ N := hN
  exact (two_rpow_ninth_le m).trans (by exact_mod_cast hpow)

/-- Section 2.4.4, in "the remaining minutiae": `N₀ ≥ 2^{m/9}`. -/
theorem two_rpow_le_N0 (m : ℕ) : (2 : ℝ) ^ ((m : ℝ) / 9) ≤ (N0 (19 * m) m : ℝ) := by
  -- `2^{m/9} ≤ 2^m ≤ 3^{18m} = N₀`.
  have hpow : 2 ^ m ≤ N0 (19 * m) m :=
    calc 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) m
      _ ≤ 3 ^ (19 * m - m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (two_rpow_ninth_le m).trans (by exact_mod_cast hpow)

/-- The three counts of "the remaining minutiae" (Section 2.4.4), one by one: the subsets in the
table, the tiles, and the positions of `W`. -/
private theorem minutiae_parts (m N : ℕ) (W : Finset (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hW : W.card * 2 ^ m ≤ N ^ 2) :
    (K (19 * m) m : ℝ) ≤ saving m * (N : ℝ) ^ 2
      ∧ ((tiles (19 * m) m N).card : ℝ) ≤ 4 * saving m * (padN (19 * m) m N : ℝ) ^ 2
      ∧ (W.card : ℝ) ≤ saving m * (N : ℝ) ^ 2 := by
  have hc := saving_pos m
  refine ⟨?_, ?_, ?_⟩
  · -- The subsets in the table: `K ≤ N ≤ 2^{-m/9} N²`.
    calc (K (19 * m) m : ℝ) ≤ N := by exact_mod_cast K_le_of_D_pow_le m N hN
      _ ≤ saving m * N * N :=
          le_mul_of_one_le_left N.cast_nonneg (one_le_saving_mul (two_rpow_le_of_D_pow_le m N hN))
      _ = saving m * (N : ℝ) ^ 2 := by ring
  · -- The tiles: at most `4N²/N₀ ≤ 4 · 2^{-m/9} N²`.
    have hT : ((tiles (19 * m) m N).card : ℝ) * N0 (19 * m) m
        ≤ 4 * (padN (19 * m) m N : ℝ) ^ 2 := by
      exact_mod_cast card_tiles_mul_N0_le (show m ≤ 19 * m by omega) N
    calc ((tiles (19 * m) m N).card : ℝ)
        ≤ (tiles (19 * m) m N).card * (saving m * N0 (19 * m) m) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_saving_mul (two_rpow_le_N0 m))
      _ = saving m * ((tiles (19 * m) m N).card * N0 (19 * m) m) := by ring
      _ ≤ saving m * (4 * (padN (19 * m) m N : ℝ) ^ 2) := by gcongr
      _ = 4 * saving m * (padN (19 * m) m N : ℝ) ^ 2 := by ring
  · -- The positions: `|W| ≤ 2^{-m} N² ≤ 2^{-m/9} N²`.
    have hW' : (W.card : ℝ) * (2 : ℝ) ^ m ≤ (N : ℝ) ^ 2 := by exact_mod_cast hW
    calc (W.card : ℝ) = saving m * (W.card * (2 : ℝ) ^ ((m : ℝ) / 9)) := by
          rw [mul_left_comm, saving_mul_two_rpow, mul_one]
      _ ≤ saving m * (W.card * (2 : ℝ) ^ m) := by gcongr; exact two_rpow_ninth_le m
      _ ≤ saving m * (N : ℝ) ^ 2 := by gcongr

/-- Section 2.4.4: "O(L) operations per subset, per tile, and per position of W, which is
O(L 2^{-m/9} N²) in all": the number of these objects, with the `K₀²` subsets counted as at most
`K`, as the paper does ("as K ≤ N").  Here `N` is the size of the input.  The constant is
`18 = 1 + 16 + 1`, because the padding at most doubles `N`. -/
theorem minutiae_total_le (m N : ℕ) (W : Finset (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hW : W.card * 2 ^ m ≤ N ^ 2) :
    ((K (19 * m) m + (tiles (19 * m) m N).card + W.card : ℕ) : ℝ)
      ≤ 18 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by
  obtain ⟨hK, hT, hW'⟩ := minutiae_parts m N W hN hW
  have hc := saving_pos m
  have hpad : (padN (19 * m) m N : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast padN_le_two_mul_of_D_pow_le m N hN
  have hsq : saving m * (padN (19 * m) m N : ℝ) ^ 2 ≤ saving m * (2 * (N : ℝ)) ^ 2 := by gcongr
  rw [← saving_eq_D_rpow]
  push_cast
  -- `K + |tiles| + |W| ≤ c N² + 4 c (2N)² + c N² = 18 c N²` with `c = 2^{-m/9}`.
  linarith [hK, hT, hW', hsq]

/-! ### The word size -/

/-- The subsets in the table are distinct (Section 2.3.4), so a sum over the table that selects the
subset `Q` is one of its terms or 0. -/
private theorem sum_table_eq_zero_or {L m : ℕ} {A : Type*} [AddCommMonoid A] (lay : Layout L m)
    (F : Fin (K0 L m) × Fin (K0 L m) → A) (Q : Finset (Fin L)) :
    (∑ gh, if lay.table gh = Q then F gh else 0) = 0
      ∨ ∃ gh, (∑ gh', if lay.table gh' = Q then F gh' else 0) = F gh := by
  by_cases hQ : ∃ gh, lay.table gh = Q
  · obtain ⟨gh, rfl⟩ := hQ
    exact .inr ⟨gh, by simp [lay.table_injective.eq_iff]⟩
  · exact .inl (sum_eq_zero fun gh _ => if_neg (not_exists.mp hQ gh))

/-- Section 2.4.4, word size: "The input entries are of this size, by assumption." Every entry of
the input array of a row band is an entry of `X` or 0.

NOTE.  `0 ≤ A` is needed only when `N = 0`. -/
theorem abs_bandArrayL_le {L m N : ℕ} (lay : Layout L m) {X : Matrix (Fin N) (Fin (D m)) ℤ} {A : ℤ}
    (hA : 0 ≤ A) (hX : ∀ I k, |X I k| ≤ A) (β : ℕ) (u : LeftStr L) :
    |bandArrayL lay X β u| ≤ A := by
  unfold bandArrayL arrayL bandFamilyL
  split_ifs with h
  · rcases sum_table_eq_zero_or lay (fun gh => rowBlock lay X (β * K0 L m + gh.1)) (innerSetL u)
      with hzero | ⟨gh, hgh⟩
    · rw [hzero]
      simpa using hA
    · rw [hgh]
      unfold rowBlock padRows
      split_ifs
      · exact hX _ _
      · simpa using hA
  · simpa using hA

/-- Section 2.4.4, word size: "The input entries are of this size, by assumption." Every entry of
the input array of a column band is an entry of `Y` or 0.

NOTE.  `0 ≤ B` is needed only when `N = 0`. -/
theorem abs_bandArrayR_le {L m N : ℕ} (lay : Layout L m) {Y : Matrix (Fin (D m)) (Fin N) ℤ} {B : ℤ}
    (hB : 0 ≤ B) (hY : ∀ k J, |Y k J| ≤ B) (β : ℕ) (v : RightStr L) :
    |bandArrayR lay Y β v| ≤ B := by
  unfold bandArrayR arrayR bandFamilyR
  split_ifs with h
  · rcases sum_table_eq_zero_or lay (fun gh => colBlock lay Y (β * K0 L m + gh.2)) (innerSetR v)
      with hzero | ⟨gh, hgh⟩
    · rw [hzero]
      simpa using hB
    · rw [hgh]
      unfold colBlock padCols
      split_ifs
      · exact hY _ _
      · simpa using hB
  · simpa using hB

/-- A combination of the entries of an array, with a product of coefficients 0, 1 or -1 for each
entry, is at most the number of entries times the largest absolute value of an entry. -/
theorem abs_encodeWith_le {α : Type} [Fintype α] {c : Term → α → ℤ} (hc : ∀ lam s, |c lam s| ≤ 1)
    {L : ℕ} {a : (Fin L → α) → ℤ} {A : ℤ} (ha : ∀ u, |a u| ≤ A) (τ : Leaf L) :
    |encodeWith c τ a| ≤ Fintype.card (Fin L → α) * A := by
  have h := abs_sum_mul_le univ (c := fun u => ∏ ℓ, c (τ ℓ) (u ℓ))
    (fun u _ => abs_prod_le_one _ fun ℓ _ => hc _ _) fun u _ => ha u
  simpa only [encodeWith, mul_comm, card_univ] using h

/-- Section 2.4.4, word size: "Every number in an encoding […] is a ±1 combination of at most 7^L
input entries", so its absolute value is at most `7^L` times the largest absolute value of an input
entry.  For the encoding of `a`. -/
theorem abs_encodingL_le {L : ℕ} {a : LeftStr L → ℤ} {A : ℤ} (ha : ∀ u, |a u| ≤ A) (τ : Leaf L) :
    |encodingL a τ| ≤ 7 ^ L * A := by
  have h := abs_encodeWith_le abs_phi_le_one ha τ
  rw [card_leftStr] at h
  exact_mod_cast h

/-- Section 2.4.4, word size: "Every number in an encoding […] is a ±1 combination of at most 7^L
input entries".  For the encoding of `b`. -/
theorem abs_encodingR_le {L : ℕ} {b : RightStr L → ℤ} {B : ℤ} (hb : ∀ v, |b v| ≤ B) (τ : Leaf L) :
    |encodingR b τ| ≤ 7 ^ L * B := by
  have h := abs_encodeWith_le abs_psi_le_one hb τ
  rw [card_rightStr] at h
  exact_mod_cast h

/-- Section 2.4.4, word size: "every value computed by Pruned is a sum of at most 10^L products of
two encoded numbers". -/
theorem abs_Pruned_le {n : ℕ} (encA encB : Leaf n → ℤ) (A B : ℤ) (hA : ∀ τ, |encA τ| ≤ A)
    (hB : ∀ τ, |encB τ| ≤ B) (S : Finset (OutStr n)) (w : OutStr n) :
    |Pruned n encA encB S w| ≤ 10 ^ n * (A * B) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA fun _ => Term.P0)
  have hAB : 0 ≤ A * B := mul_nonneg hA0 ((abs_nonneg _).trans (hB fun _ => Term.P0))
  -- The value is 0, or the sum over some of the `10^n` leaves of the product of the two numbers
  -- looked up there.
  rw [Pruned_eq_restrictTo_sum]
  simp only [restrictTo]
  split_ifs
  · calc |∑ τ : Leaf n with Leaf.Contributes τ w, encA τ * encB τ|
        ≤ (univ.filter fun τ : Leaf n => Leaf.Contributes τ w).card * (A * B) :=
          abs_sum_le_card_mul _ fun τ _ => by
            rw [abs_mul]
            exact mul_le_mul (hA τ) (hB τ) (abs_nonneg _) hA0
      _ ≤ 10 ^ n * (A * B) := by
          gcongr
          exact_mod_cast (card_le_univ _).trans_eq (card_vertex n)
  · rw [abs_zero]
    positivity

/-- Section 2.4.4, word size: "10^L ≤ N² by (6)", for `L = 19m` and `N ≥ D^18`. -/
theorem ten_pow_le_sq (m N : ℕ) (hN : D m ^ 18 ≤ N) : 10 ^ (19 * m) ≤ N ^ 2 := by
  -- `N₀ ≤ K N₀ ≤ N` and `2^{-m/9} ≤ 1`, so equation (6) gives `10^L ≤ N N₀ ≤ N²`.
  have hN0 : (N0 (19 * m) m : ℝ) ≤ N := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))).trans
      (K_mul_N0_le m N hN)
  have hc := saving_le_one m
  have hreal : (10 : ℝ) ^ (19 * m) ≤ (N : ℝ) ^ 2 :=
    calc (10 : ℝ) ^ (19 * m) ≤ saving m * N * N0 (19 * m) m := eq_6 m N hN
      _ ≤ 1 * N * N := by gcongr
      _ = (N : ℝ) ^ 2 := by ring
  exact_mod_cast hreal

end ThreeSumApsp

end
end

section

/-!
# Section 2.4.4: the algorithm of Theorem 5, its correctness and its three totals

The algorithm encodes the input arrays of all bands and then runs `Pruned(W_T)` on every tile `T`
with `W_T ≠ ∅`, where `W_T` is the set of the output strings of the wanted positions in `T`.

* Correctness (`Theorem5.correctness`): by Lemmas 10 and 7 the run on a tile returns the output of
  `Full` at the strings of `W_T`, and by Lemma 9, through the tiling, that output is the entry of
  `XY`.
* The encodings have `O(N² / D^{1/18})` entries in all, by equation (6)
  (`encodings_total_le`).
* The runs visit `O(N² / D^{1/18})` leaves in all (`Theorem5.total_leaves`): sum the second
  inequality of Lemma 11 over the tiles (`sum_card_Leaves_le`), with `∑_T |W_T| ≤ |W|`
  (`sum_card_wantedStrings_le`) and `∑_T M ≤ 4N²` (`sum_M_le`).
* The sets passed to the calls have total size at most `L + 1` times that, by Lemma 10
  (`Theorem5.total_sets`; no later proof uses this).
-/

public section

open Finset

namespace ThreeSumApsp

/-- Section 2.4.4: "Each wanted position (I, J) ∈ W lies in one tile T": the tile of a position is
one of the tiles. -/
theorem tile_mem_tiles {L m N : ℕ} (hmL : m ≤ L) (I J : Fin N) :
    (bandOf L m I, bandOf L m J) ∈ tiles L m N :=
  mem_product.mpr ⟨mem_range.mpr (bandOf_lt_numBands hmL N I I.2),
    mem_range.mpr (bandOf_lt_numBands hmL N J J.2)⟩

/-- Section 2.4.4: a wanted position "is indexed by one output string of T": its output string is in
the set `W_T` of its tile. -/
theorem outStrOfPos_mem_wantedStrings {L m N : ℕ} (lay : Layout L m) (W : Finset (Fin N × Fin N))
    {I J : Fin N} (hIJ : (I, J) ∈ W) :
    outStrOfPos lay I J ∈ wantedStrings lay W (bandOf L m I) (bandOf L m J) :=
  mem_image.mpr ⟨(I, J), mem_filter.mpr ⟨hIJ, rfl, rfl⟩, rfl⟩

/-- Section 2.4.3: the sets passed to `Pruned` "consist only of […] output strings of length L whose
inner sets […] have exactly m elements". -/
theorem card_innerSetO_of_mem_wantedStrings {L m N : ℕ} (lay : Layout L m)
    (W : Finset (Fin N × Fin N)) (β β' : ℕ) (w : OutStr L) (hw : w ∈ wantedStrings lay W β β') :
    (innerSetO w).card = m := by
  obtain ⟨IJ, -, rfl⟩ := mem_image.mp hw
  exact card_innerSetO_outStrOfPos lay IJ.1 IJ.2

/-- **Proof of Theorem 5**, correctness of the algorithm.  "for each tile T with W_T ≠ ∅,
we run Pruned(W_T), and report, for each (I, J) ∈ W, the value at its output string. This is correct
by Lemmas 9 and 10." The run on the tile of `(I, J)` reads the encodings of the input arrays of its
row band and its column band.  This holds for all `m ≤ L`. -/
theorem Theorem5.correctness {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (W : Finset (Fin N × Fin N)) (I J : Fin N)
    (hIJ : (I, J) ∈ W) :
    Pruned L (encodingL (bandArrayL lay X (bandOf L m I)))
        (encodingR (bandArrayR lay Y (bandOf L m J)))
        (wantedStrings lay W (bandOf L m I) (bandOf L m J)) (outStrOfPos lay I J)
      = (X * Y) I J := by
  -- Lemma 10, with Lemma 7: `Pruned` returns the output of `Full` restricted to the set passed to
  -- it.
  rw [Pruned_eq_restrictTo_Full, restrictTo_of_mem (outStrOfPos_mem_wantedStrings lay W hIJ)]
  -- Lemma 9, through the tiling of Section 2.3.4.
  exact Full_bandArray_eq_mul lay X Y I J

/-- Theorem 5 and Section 2.4.4: "|W| ≤ N²/√D = 2^{-m} N²".  In the statements below this
hypothesis is written without a square root, as `|W| · 2^m ≤ N²`. -/
theorem le_sq_div_sqrt_D_iff (m N w : ℕ) :
    (w : ℝ) ≤ (N : ℝ) ^ 2 / Real.sqrt (D m) ↔ w * 2 ^ m ≤ N ^ 2 := by
  rw [← two_pow_eq_sqrt_D, le_div_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

/-- The number of bands times `N₀` is at most the padded size, because `K₀ ≥ 1`. -/
private theorem numBands_mul_N0_le {L m : ℕ} (hmL : m ≤ L) (N : ℕ) :
    numBands L m N * N0 L m ≤ padN L m N :=
  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (K0_pos hmL))

/-- Section 2.4.4: "By (6), the encodings cost (2N/K₀N₀) · O(10^L) = O(2^{-m/9} N²) operations": the
encodings of the input arrays of all row bands and all column bands have at most `4 N² / D^{1/18}`
entries in all.  Here `N` is the size of the input, which the padding at most doubles. -/
theorem encodings_total_le (m N : ℕ) (hN : D m ^ 18 ≤ N) :
    ((2 * numBands (19 * m) m N * 10 ^ (19 * m) : ℕ) : ℝ)
      ≤ 4 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by
  have hbands : (numBands (19 * m) m N : ℝ) * N0 (19 * m) m ≤ 2 * N := by
    exact_mod_cast (numBands_mul_N0_le (by omega) N).trans (padN_le_two_mul_of_D_pow_le m N hN)
  have heq6 : (10 : ℝ) ^ (19 * m) ≤ saving m * N * N0 (19 * m) m := eq_6 m N hN
  have hc := saving_pos m
  rw [← saving_eq_D_rpow]
  push_cast
  calc 2 * (numBands (19 * m) m N : ℝ) * 10 ^ (19 * m)
      ≤ 2 * numBands (19 * m) m N * (saving m * N * N0 (19 * m) m) := by gcongr
    _ = 2 * saving m * (N * (numBands (19 * m) m N * N0 (19 * m) m)) := by ring
    _ ≤ 2 * saving m * (N * (2 * N)) := by gcongr
    _ = 4 * saving m * (N : ℝ) ^ 2 := by ring

/-- Section 2.4.4: "Each position of W lands in one set W_T, so ∑_T |W_T| ≤ |W|". -/
theorem sum_card_wantedStrings_le {L m N : ℕ} (lay : Layout L m) (W : Finset (Fin N × Fin N)) :
    ∑ T ∈ tiles L m N, (wantedStrings lay W T.1 T.2).card ≤ W.card := by
  have hmap : ∀ IJ ∈ W, (bandOf L m IJ.1, bandOf L m IJ.2) ∈ tiles L m N := fun IJ _ =>
    tile_mem_tiles lay.hmL IJ.1 IJ.2
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_le_sum fun T _ => ?_
  refine card_image_le.trans (le_of_eq ?_)
  congr 1
  refine filter_congr fun IJ _ => ?_
  exact (Prod.ext_iff (x := (bandOf L m IJ.1, bandOf L m IJ.2)) (y := T)).symm

/-- Section 2.4.4: "there are at most 4N²/M tiles, so ∑_T M ≤ 4N²", where `N` is the padded size. -/
theorem sum_M_le (L m N : ℕ) : ∑ _T ∈ tiles L m N, M L m ≤ 4 * padN L m N ^ 2 := by
  rw [sum_const, smul_eq_mul]
  exact card_tiles_mul_M_le L m N

/-- Section 2.4.4, the display: "by Lemma 11 summed over the tiles",
`∑_T |Leaves(W_T)| ≤ 2^{-m/9} (2^m |W| + 2 ∑_T M)`. -/
theorem sum_card_Leaves_le {m N : ℕ} (lay : Layout (19 * m) m) (W : Finset (Fin N × Fin N)) :
    ((∑ T ∈ tiles (19 * m) m N, (Leaves (wantedStrings lay W T.1 T.2)).card : ℕ) : ℝ)
      ≤ saving m * ((2 : ℝ) ^ m * (W.card : ℝ)
          + 2 * ((∑ _T ∈ tiles (19 * m) m N, M (19 * m) m : ℕ) : ℝ)) := by
  have hc := saving_pos m
  have hsum : ((∑ T ∈ tiles (19 * m) m N, (wantedStrings lay W T.1 T.2).card : ℕ) : ℝ)
      ≤ (W.card : ℝ) := by
    exact_mod_cast sum_card_wantedStrings_le lay W
  push_cast at hsum ⊢
  calc ∑ T ∈ tiles (19 * m) m N, ((Leaves (wantedStrings lay W T.1 T.2)).card : ℝ)
      ≤ ∑ T ∈ tiles (19 * m) m N, saving m
          * ((2 : ℝ) ^ m * ((wantedStrings lay W T.1 T.2).card : ℝ) + 2 * (M (19 * m) m : ℝ)) :=
        sum_le_sum fun T _ =>
          Lemma11.second_inequality _ (card_innerSetO_of_mem_wantedStrings lay W T.1 T.2)
    _ = saving m
          * ((2 : ℝ) ^ m * ∑ T ∈ tiles (19 * m) m N, ((wantedStrings lay W T.1 T.2).card : ℝ)
              + 2 * ∑ _T ∈ tiles (19 * m) m N, (M (19 * m) m : ℝ)) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by gcongr

/-- **Proof of Theorem 5**, the number of leaves in terms of the `N` and `D` of the theorem (`N` is
the size of the input, not the padded size).  Since `N ≥ D^18 ≥ K₀ N₀`, the padding at most doubles
`N`, so `2^m |W| + 2 ∑_T M ≤ N² + 32 N²`. -/
theorem Theorem5.total_leaves {m N : ℕ} (lay : Layout (19 * m) m) (W : Finset (Fin N × Fin N))
    (hN : D m ^ 18 ≤ N) (hW : W.card * 2 ^ m ≤ N ^ 2) :
    ((∑ T ∈ tiles (19 * m) m N, (Leaves (wantedStrings lay W T.1 T.2)).card : ℕ) : ℝ)
      ≤ 33 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by
  have hc := saving_pos m
  have hWN : (2 : ℝ) ^ m * (W.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    rw [mul_comm]
    exact_mod_cast hW
  have hM : ((∑ _T ∈ tiles (19 * m) m N, M (19 * m) m : ℕ) : ℝ) ≤ 16 * (N : ℝ) ^ 2 := by
    have hpad := Nat.pow_le_pow_left (padN_le_two_mul_of_D_pow_le m N hN) 2
    exact_mod_cast (sum_M_le (19 * m) m N).trans (by linarith)
  refine (sum_card_Leaves_le lay W).trans ?_
  rw [← saving_eq_D_rpow]
  calc saving m
          * ((2 : ℝ) ^ m * (W.card : ℝ) + 2 * ((∑ _T ∈ tiles (19 * m) m N, M (19 * m) m : ℕ) : ℝ))
      ≤ saving m * ((N : ℝ) ^ 2 + 2 * (16 * (N : ℝ) ^ 2)) := by gcongr
    _ = 33 * saving m * (N : ℝ) ^ 2 := by ring

/-- Lemma 10 summed over the tiles: the total size of the sets handled by the pruned recursions is
at most `L + 1` times the total number of leaves. -/
private theorem sum_totalSize_le {m N : ℕ} (lay : Layout (19 * m) m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (W : Finset (Fin N × Fin N)) :
    ((∑ T ∈ tiles (19 * m) m N,
        Pruned.totalSize (encodingL (bandArrayL lay X T.1)) (encodingR (bandArrayR lay Y T.2))
          (wantedStrings lay W T.1 T.2) : ℕ) : ℝ)
      ≤ ((19 * m + 1 : ℕ) : ℝ)
        * ((∑ T ∈ tiles (19 * m) m N, (Leaves (wantedStrings lay W T.1 T.2)).card : ℕ) : ℝ) := by
  have h : ∑ T ∈ tiles (19 * m) m N,
        Pruned.totalSize (encodingL (bandArrayL lay X T.1)) (encodingR (bandArrayR lay Y T.2))
          (wantedStrings lay W T.1 T.2)
      ≤ (19 * m + 1) * ∑ T ∈ tiles (19 * m) m N, (Leaves (wantedStrings lay W T.1 T.2)).card := by
    rw [mul_sum]
    exact sum_le_sum fun T _ => Lemma10.total_size _ _ _
  exact_mod_cast h

/-- **Proof of Theorem 5**, the total size of the sets, in the `N` and `D` of the theorem. -/
theorem Theorem5.total_sets {m N : ℕ} (lay : Layout (19 * m) m) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (W : Finset (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hW : W.card * 2 ^ m ≤ N ^ 2) :
    ((∑ T ∈ tiles (19 * m) m N,
        Pruned.totalSize (encodingL (bandArrayL lay X T.1)) (encodingR (bandArrayR lay Y T.2))
          (wantedStrings lay W T.1 T.2) : ℕ) : ℝ)
      ≤ ((19 * m + 1 : ℕ) : ℝ) * (33 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2) :=
  (sum_totalSize_le lay X Y W).trans
    (mul_le_mul_of_nonneg_left (Theorem5.total_leaves lay W hN hW) (Nat.cast_nonneg _))

end ThreeSumApsp

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-! # Signs of exterior creation and contraction on subset coordinates -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Exterior

variable (K : Type*) [CommRing K] {Q : ℕ}

/-- Sign for inserting or removing an index in the ordered exterior monomial. -/
def sign (i : Fin Q) (S : Finset (Fin Q)) : K :=
  (-1) ^ (S.filter (· < i)).card

@[simp] theorem sign_sq (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i S * sign K i S = 1 := by
  simp [sign, ← mul_pow]

@[simp] theorem sign_erase_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (S.erase i) = sign K i S := by
  simp [sign, Finset.filter_erase]

@[simp] theorem sign_insert_self (i : Fin Q) (S : Finset (Fin Q)) :
    sign K i (insert i S) = sign K i S := by
  simp [sign, Finset.filter_insert]

theorem sign_insert (i j : Fin Q) (S : Finset (Fin Q)) (hi : i ∉ S) :
    sign K j (insert i S) = if i < j then -sign K j S else sign K j S := by
  by_cases h : i < j <;> simp [sign, Finset.filter_insert, h, hi, pow_succ]

/-- The two orders of creation at one index and contraction at another
give opposite coefficients, including in characteristic two. -/
theorem sign_cancel {i j : Fin Q} {S : Finset (Fin Q)} (hij : i ≠ j)
    (hi : i ∉ S) (hj : j ∈ S) :
    sign K i S * sign K j (insert i S) + sign K j S * sign K i (S.erase j) = 0 := by
  have he := sign_insert K j i (S.erase j) (Finset.notMem_erase j S)
  rw [Finset.insert_erase hj] at he
  rw [sign_insert K i j S hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring
  · simp only [h, not_lt_of_gt h, ite_true, ite_false] at he ⊢
    rw [he]
    ring

end Exterior

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Creation and contraction in the ordered subset basis

The two orders of creation and contraction give the identity in the
wire-transport appendix, over any commutative ring.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Exterior

open scoped BigOperators

/-- Ordered exterior basis of degree `b` on `Q` generators. -/
abbrev Level (Q b : ℕ) := {S : Finset (Fin Q) // S.card = b}

theorem card_level (Q b : ℕ) : Fintype.card (Level Q b) = Q.choose b := by
  simp [Level, Fintype.card_finset_len]

variable (K : Type*) [CommRing K] {Q b : ℕ}

/-- Matrix of left exterior multiplication by the `i`th coordinate vector. -/
def create (i : Fin Q) : Matrix (Level Q (b + 1)) (Level Q b) K :=
  fun U S => if i ∉ S.val ∧ U.val = insert i S.val then sign K i S.val else 0

/-- Matrix of contraction with the `j`th dual coordinate vector. -/
def contract (j : Fin Q) : Matrix (Level Q b) (Level Q (b + 1)) K :=
  fun R S => if j ∈ S.val ∧ R.val = S.val.erase j then sign K j S.val else 0

private theorem contract_create_entry (i j : Fin Q) (R S : Level Q b) :
    (contract (b := b) K j * create (b := b) K i) R S =
      if i ∉ S.val ∧ j ∈ insert i S.val ∧ R.val = (insert i S.val).erase j then
        sign K i S.val * sign K j (insert i S.val) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S.val
  · simp [create, hi]
  let U : Level Q (b + 1) := ⟨insert i S.val, by simp [hi, S.property]⟩
  rw [Finset.sum_eq_single U]
  · dsimp [U, create, contract]
    split_ifs <;> simp_all [mul_comm]
  · intro V _ hV
    have hne : V.val ≠ insert i S.val := fun h => hV (Subtype.ext h)
    simp [create, hne]
  · simp

private theorem create_contract_entry (i j : Fin Q) (R S : Level Q (b + 1)) :
    (create (b := b) K i * contract (b := b) K j) R S =
      if j ∈ S.val ∧ i ∉ S.val.erase j ∧ R.val = insert i (S.val.erase j) then
        sign K j S.val * sign K i (S.val.erase j) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ S.val
  · let U : Level Q b := ⟨S.val.erase j, by rw [Finset.card_erase_of_mem hj, S.property]; rfl⟩
    rw [Finset.sum_eq_single U]
    · dsimp [U, create, contract]
      split_ifs <;> simp_all [mul_comm]
    · intro V _ hV
      have hne : V.val ≠ S.val.erase j := fun h => hV (Subtype.ext h)
      simp [contract, hne]
    · simp
  · simp [contract, hj]

/-- The creation/contraction anticommutator on degree `b + 1`. Its two
summands factor through degrees `b + 2` and `b` respectively. -/
theorem anticommutator (i j : Fin Q) :
    contract K j * create K i + create K i * contract K j =
      (if i = j then 1 else 0 : Matrix (Level Q (b + 1)) (Level Q (b + 1)) K) := by
  ext R S
  rw [Matrix.add_apply, contract_create_entry, create_contract_entry]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S.val
    · simp [hi, Finset.insert_erase hi, Matrix.one_apply,
        Subtype.ext_iff]
    · simp [hi, Finset.erase_insert hi, Matrix.one_apply,
        Subtype.ext_iff]
  · have hji := Ne.symm hij
    by_cases hi : i ∈ S.val <;> by_cases hj : j ∈ S.val
    all_goals simp [hij, hji, hi, hj, Finset.erase_insert_of_ne hij]
    by_cases he : R.val = insert i (S.val.erase j)
    · simpa [he] using sign_cancel K hij hi hj
    · simp [he]

/-- Splitting a marked coefficient vector into the two exterior orders
introduces a diagonal pair of basis labels. -/
theorem split_coeff (v : Fin Q → K) (i : Fin Q) (R S : Level Q (b + 1)) :
    (∑ j, (contract (b := b + 1) K j * create (b := b + 1) K i) R S * v j) +
      (∑ j, (create (b := b) K i * contract (b := b) K j) R S * v j) =
        (if R = S then 1 else 0) * v i := by
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_mul, ← Matrix.add_apply]
  simp_rw [anticommutator]
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply]
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

end Exterior

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-! # Matrix flattenings of finite-party coefficient tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped BigOperators Classical

namespace Crossing

variable {I : Type*} (s : I → Prop) [DecidablePred s]

/-- Separate the indices across the two sides of a cut. -/
abbrev cutEquiv (B : I → Type*) := Equiv.piEquivPiSubtypeProd s B

private theorem cut_symm_left {D : I → Type*} (u : ∀ i : {i // s i}, D i)
      (v : ∀ i : {i // ¬ s i}, D i) (i : {i // s i}) :
      (cutEquiv s D).symm (u,v) i = u i := by
    simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]
private theorem cut_symm_right {D : I → Type*} (u : ∀ i : {i // s i}, D i)
      (v : ∀ i : {i // ¬ s i}, D i) (i : {i // ¬ s i}) :
      (cutEquiv s D).symm (u,v) i = v i := by
    simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, i.property]

/-- Flattening places the indices from the first side of the cut in the rows
and those from the other side in the columns. -/
def cutMatrix {K : Type*} {B : I → Type*} (T : (∀ i, B i) → K) :
    Matrix (∀ i : {i // s i}, B i) (∀ i : {i // ¬ s i}, B i) K :=
  fun r c ↦ T ((cutEquiv s B).symm (r, c))

variable {K : Type*} [Field K] [Fintype I] {A B : I → Type*}
variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

omit [∀ i, Fintype (B i)] in
/-- Local linear maps multiply the flattened matrix on its left and right.
Both multipliers are products of the local entries on their respective sides. -/
theorem cutMatrix_factor_of_restriction (X : (∀ i, B i) → K) (Y : (∀ i, A i) → K)
    (h : IsRestriction X Y) :
    ∃ P Q, cutMatrix s X = P * cutMatrix s Y * Q := by
  classical
  obtain ⟨M, hm⟩ := h
  let P : Matrix (∀ i : {i // s i}, B i) (∀ i : {i // s i}, A i) K :=
    fun r a ↦ ∏ i : {i // s i}, M i.val (r i) (a i)
  let Q : Matrix (∀ i : {i // ¬ s i}, A i) (∀ i : {i // ¬ s i}, B i) K :=
    fun a c ↦ ∏ i : {i // ¬ s i}, M i.val (c i) (a i)
  refine ⟨P, Q, ?_⟩
  ext r c
  rw [cutMatrix, hm, ← Equiv.sum_comp (cutEquiv s A).symm, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype s]
  simp only [cut_symm_left, cut_symm_right, P, Q, cutMatrix]
  ring
/-- Matrix rank across any cut decreases under tensor restriction. -/
theorem cutMatrix_rank_le_of_restriction (X : (∀ i, B i) → K) (Y : (∀ i, A i) → K)
    (h : IsRestriction X Y) : (cutMatrix s X).rank ≤ (cutMatrix s Y).rank := by
  obtain ⟨P, Q, e⟩ := cutMatrix_factor_of_restriction s X Y h
  rw [e]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Crossing

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Additivity of bipartite flattening rank

Rows and columns of a tensor direct sum have tags at each site. Across a proper
cut the two homogeneous tags on each side select a block diagonal submatrix.
All remaining rows and columns vanish.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

noncomputable section

section

/-- Deleting all-zero rows and columns preserves the rank. -/
private theorem rank_eq_rank_on_support {K R C R' C' : Type*} [Field K]
    [Fintype R'] [Fintype C'] [Fintype C] (M : Matrix R C K)
    (r : R' ↪ R) (c : C' ↪ C)
    (hr : ∀ x ∉ Set.range r, ∀ y, M x y = 0)
    (hc : ∀ y ∉ Set.range c, ∀ x, M x y = 0) :
    M.rank = (M.submatrix r c).rank := by
  classical
  let P : Matrix R R' K := fun i a => if i = r a then 1 else 0
  let Q : Matrix C' C K := fun b j => if c b = j then 1 else 0
  have left (x : R) (b : C') : (P * M.submatrix r c) x b = M x (c b) := by
    rw [Matrix.mul_apply]
    by_cases hx : x ∈ Set.range r
    · obtain ⟨a, rfl⟩ := hx
      simp [P, Matrix.submatrix, r.injective.eq_iff, ite_mul]
    · have h (a : R') : x ≠ r a := fun e => hx ⟨a, e.symm⟩
      simp [P, h, hr _ hx]
  have eq : M = P * M.submatrix r c * Q := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [left]
    by_cases hy : y ∈ Set.range c
    · obtain ⟨b, rfl⟩ := hy
      simp [Q, c.injective.eq_iff, mul_ite]
    · have h (b : C') : c b ≠ y := fun e => hy ⟨b, e⟩
      simp [Q, h, hc _ hy]
  exact le_antisymm (calc
    M.rank = (P * M.submatrix r c * Q).rank := congrArg Matrix.rank eq
    _ ≤ (P * M.submatrix r c).rank := Matrix.rank_mul_le_left _ _
    _ ≤ _ := Matrix.rank_mul_le_right _ _) (Matrix.rank_submatrix_le M r c)

namespace SiteTensor

/-- Include the two homogeneous tag assignments in all assignments on one side. -/
def homogeneousTags {J : Type*} [Nonempty J] (A B : J → Type*) :
    ((∀ j, A j) ⊕ (∀ j, B j)) ↪ (∀ j, A j ⊕ B j) where
  toFun := Sum.elim (fun a j => Sum.inl (a j)) (fun b j => Sum.inr (b j))
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (funext fun j => Sum.inl.inj (congrFun h j))
    · cases congrFun h (Classical.arbitrary J)
    · cases congrFun h (Classical.arbitrary J)
    · exact congrArg Sum.inr (funext fun j => Sum.inr.inj (congrFun h j))

@[simp] private theorem homogeneousTags_inl {J : Type*} [Nonempty J] (A B : J → Type*)
    (a : ∀ j, A j) (j : J) : homogeneousTags A B (Sum.inl a) j = Sum.inl (a j) := rfl

@[simp] private theorem homogeneousTags_inr {J : Type*} [Nonempty J] (A B : J → Type*)
    (b : ∀ j, B j) (j : J) : homogeneousTags A B (Sum.inr b) j = Sum.inr (b j) := rfl

variable {I K : Type*} {A B : I → Type*}
variable (s : I → Prop) [DecidablePred s] [Fintype I] [Field K]
variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

open Crossing

/-- Across a cut with sites on each side the two summands give independent
diagonal blocks. -/
theorem cutMatrix_rank_sumCoeff [Nonempty {i // s i}] [Nonempty {i // ¬ s i}]
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    (cutMatrix s (sumCoeff T U)).rank = (cutMatrix s T).rank + (cutMatrix s U).rank := by
  classical
  let : Nonempty I := ⟨(Classical.arbitrary {i // s i}).val⟩
  let r := homogeneousTags (fun i : {i // s i} => A i) (fun i => B i)
  let c := homogeneousTags (fun i : {i // ¬ s i} => A i) (fun i => B i)
  let M := cutMatrix s (sumCoeff T U)
  have support (x y) (h : x ∉ Set.range r ∨ y ∉ Set.range c) : M x y = 0 := by
    apply sumCoeff_mixed
    · intro a he
      have e := (cutEquiv s (fun i => A i ⊕ B i)).apply_symm_apply (x,y)
      rw [← he] at e
      exact h.elim (fun hx => hx ⟨Sum.inl (fun i => a i), congrArg Prod.fst e⟩)
        (fun hy => hy ⟨Sum.inl (fun i => a i), congrArg Prod.snd e⟩)
    · intro b he
      have e := (cutEquiv s (fun i => A i ⊕ B i)).apply_symm_apply (x,y)
      rw [← he] at e
      exact h.elim (fun hx => hx ⟨Sum.inr (fun i => b i), congrArg Prod.fst e⟩)
        (fun hy => hy ⟨Sum.inr (fun i => b i), congrArg Prod.snd e⟩)
  have block : M.submatrix r c = Matrix.fromBlocks (cutMatrix s T) 0 0 (cutMatrix s U) := by
    ext x y
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        change sumCoeff T U _ = T _
        convert sumCoeff_inl T U ((cutEquiv s A).symm (x,y)) using 1
        congr 1
        funext i
        by_cases hi : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
          r, c, hi]
      | inr y =>
        apply sumCoeff_mixed
        · intro a he
          have h := congrFun he (Classical.arbitrary {i // ¬ s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // ¬ s i}).property] at h
        · intro b he
          have h := congrFun he (Classical.arbitrary {i // s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // s i}).property] at h
    | inr x =>
      cases y with
      | inl y =>
        apply sumCoeff_mixed
        · intro a he
          have h := congrFun he (Classical.arbitrary {i // s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // s i}).property] at h
        · intro b he
          have h := congrFun he (Classical.arbitrary {i // ¬ s i}).val
          simp [r, c, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
            (Classical.arbitrary {i // ¬ s i}).property] at h
      | inr y =>
        change sumCoeff T U _ = U _
        convert sumCoeff_inr T U ((cutEquiv s B).symm (x,y)) using 1
        congr 1
        funext i
        by_cases hi : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply,
          r, c, hi]
  change M.rank = _
  rw [rank_eq_rank_on_support M r c (fun x hx y => support x y (Or.inl hx))
    (fun y hy x => support x y (Or.inr hy)), block, rank_fromBlocks_diagonal]

namespace Raw

universe v

/-- The zero tensor gives the zero matrix across every cut. -/
theorem cutMatrix_rank_zero (F : Type*) [Field F] :
    (cutMatrix s (zero.{v} I F).coeff).rank = 0 :=
  Matrix.rank_zero

/-- Each side of the scalar unit has just one coordinate tuple. -/
theorem cutMatrix_rank_one (F : Type*) [Field F] :
    (cutMatrix s (one.{v} I F).coeff).rank = 1 := by
  classical
  let r : ({i // s i} → PUnit.{v+1}) ≃ Unit := Equiv.ofUnique _ _
  let c : ({i // ¬s i} → PUnit.{v+1}) ≃ Unit := Equiv.ofUnique _ _
  have eq : cutMatrix s (one.{v} I F).coeff = (1 : Matrix Unit Unit F).submatrix r c := by
    ext x y
    change 1 = (1 : Matrix Unit Unit F) (r x) (c y)
    simp
  rw [eq]
  exact (Matrix.rank_submatrix (1 : Matrix Unit Unit F) r c).trans
    ((Matrix.rank_one (R := F)).trans Fintype.card_unit)

end Raw

end SiteTensor

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-! # Multiplicativity of matrix rank across a cut of tensor sites -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped Classical Kronecker
noncomputable section

namespace SiteTensor

open Crossing

variable {I K : Type*} (s : I → Prop) [DecidablePred s]
  {A B : I → Type*}

/-- Flattening a sitewise tensor product pairs the row coordinates of its two
factors, and likewise pairs their column coordinates. -/
theorem cutMatrix_product [Mul K] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    cutMatrix s (fun z : ∀ i, A i × B i ↦ T (fun i ↦ (z i).1) * U (fun i ↦ (z i).2)) =
      ((cutMatrix s T) ⊗ₖ (cutMatrix s U)).submatrix
        (Equiv.arrowProdEquivProdArrow {i // s i} (fun i ↦ A i.val) (fun i ↦ B i.val))
        (Equiv.arrowProdEquivProdArrow {i // ¬s i} (fun i ↦ A i.val) (fun i ↦ B i.val)) := by
  ext r c
  change T _ * U _ = T _ * U _
  apply congrArg₂ (· * ·)
  · apply congrArg T
    funext i
    by_cases h : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, h,
      Equiv.arrowProdEquivProdArrow]
  · apply congrArg U
    funext i
    by_cases h : s i <;> simp [cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply, h,
      Equiv.arrowProdEquivProdArrow]

/-- The flattening rank across any fixed cut is multiplicative under sitewise
tensor product. -/
theorem cutMatrix_rank_product [Field K] [Fintype I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) :
    (cutMatrix s (fun z : ∀ i, A i × B i ↦ T (fun i ↦ (z i).1) * U (fun i ↦ (z i).2))).rank =
      (cutMatrix s T).rank * (cutMatrix s U).rank := by
  rw [cutMatrix_product, Matrix.rank_submatrix, rank_kronecker]

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

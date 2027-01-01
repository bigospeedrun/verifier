module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.MinMax
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Basic
public import Submission.M13
public import Submission.M5
public import Submission.M9
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/Tensor/ComplexTensor.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/PermutationStretch.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/StretchPrice.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/PermutationControl.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/StretchProducts.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/MatrixMultiplication/Tensor/ComplexTensorBatching.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

/-!
# The answer of a decision problem as a number

A routine for a decision problem returns 1 for yes and 0 for no: `flag p` is this number for the
proposition `p`.
-/

@[expose] public section

namespace ThreeSumApsp

open Classical in
/-- The answer of a decision problem as a number: 1 for yes, 0 for no. -/
noncomputable def flag (p : Prop) : ℤ := if p then 1 else 0

/-- The answer yes is written as 1. -/
theorem flag_of {p : Prop} (h : p) : flag p = 1 := if_pos h

/-- The answer no is written as 0. -/
theorem flag_of_not {p : Prop} (h : ¬ p) : flag p = 0 := if_neg h

/-- The number 1 means yes. -/
theorem flag_eq_one_iff {p : Prop} : flag p = 1 ↔ p := by
  by_cases h : p
  · exact iff_of_true (flag_of h) h
  · exact iff_of_false (by rw [flag_of_not h]; decide) h

/-- Equivalent questions have the same answer. -/
theorem flag_congr {p q : Prop} (h : p ↔ q) : flag p = flag q := by
  rw [propext h]

/-- An answer is 0 or 1. -/
theorem flag_mem (p : Prop) : 0 ≤ flag p ∧ flag p < 2 := by
  by_cases h : p
  · simp [flag_of h]
  · simp [flag_of_not h]

end ThreeSumApsp

end
end

section

/-!
# The problems for Section 3.4, read from lists of integers

A routine has its input in arrays.  Here an array is a list of integers, a matrix is stored row by
row, and a cell is read with `List.getD _ _ 0` (`entry`).  This file says which instance of Exact
Triangle, Negative Triangle, Convolution-3SUM, 3SUM or APSP such lists hold (`vecOf`, `triOf`,
`graphOf`), and what the (min,+)-product of two lists is (`minPlusEntry`, `minPlusList`).  Two
operations on matrices serve several reductions: `affL m c` replaces each entry `x` by `m x + c`,
and `subMat` cuts out a block.

An entry of the (min,+)-product is computed as a running minimum.  It is at most each of the sums
`A[i,k] + B[k,j]` (`minPlusEntry_le`) and it is one of them (`exists_minPlusEntry_eq`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Instances -/

/-- The entry `(i, j)` of a matrix with `n` columns that is stored in the list `L`, row by row. -/
abbrev entry (n : ℕ) (L : List ℤ) (i j : ℕ) : ℤ := L.getD (i * n + j) 0

/-- A bound on the numbers of the list is a bound on the entries of the matrix. -/
theorem abs_entry_le (n : ℕ) {L : List ℤ} {U : ℤ} (hU : 0 ≤ U) (hL : AbsLe L U) (i j : ℕ) :
    |entry n L i j| ≤ U :=
  AbsLe.abs_getD_le hU hL _

/-- The `N` numbers in a list. -/
def vecOf (N : ℕ) (x : List ℤ) : Fin N → ℤ := fun i => x.getD i 0

/-- The complete tripartite graph with `n` vertices per part whose three weight matrices are in
three lists, row by row: the weight of `(a, b)` at `a n + b` of the first, of `(b, c)` at `b n + c`
of the second, of `(a, c)` at `a n + c` of the third. -/
def triOf (n : ℕ) (AB BC AC : List ℤ) : TriangleInstance ℤ n where
  wAB a b := AB.getD (a * n + b) 0
  wBC b c := BC.getD (b * n + c) 0
  wAC a c := AC.getD (a * n + c) 0

/-- The weight matrix of a directed graph on `n` vertices: the weight of the edge `(i, j)` is in
cell `i n + j` of `w` if cell `i n + j` of `adj` holds 1, and there is no edge otherwise. -/
def graphOf (n : ℕ) (adj w : List ℤ) : Fin n → Fin n → WithTop ℤ := fun i j =>
  if adj.getD (i * n + j) 0 = 1 then ((w.getD (i * n + j) 0 : ℤ) : WithTop ℤ) else ⊤

/-- The weights of the instance read from three lists are bounded if the numbers of the lists
are. -/
theorem triOf_bounded {n U : ℕ} {AB BC AC : List ℤ} (hAB : AbsLe AB U) (hBC : AbsLe BC U)
    (hAC : AbsLe AC U) : (triOf n AB BC AC).WeightsBoundedBy (U : ℤ) :=
  ⟨fun _ _ => AbsLe.abs_getD_le (Int.natCast_nonneg U) hAB _,
    fun _ _ => AbsLe.abs_getD_le (Int.natCast_nonneg U) hBC _,
    fun _ _ => AbsLe.abs_getD_le (Int.natCast_nonneg U) hAC _⟩

/-! ## Operations on matrices -/

/-- The list of the numbers `m x + c`. -/
def affL (m c : ℤ) (l : List ℤ) : List ℤ := l.map fun x => m * x + c

/-- The list of the numbers `m x + c` is as long as the list of the `x`. -/
@[simp] theorem length_affL (m c : ℤ) (l : List ℤ) : (affL m c l).length = l.length := by
  simp [affL]

/-- The `h × h` block of an `s × s` matrix whose upper left corner is `(r0, c0)`; both row by
row. -/
def subMat (s h r0 c0 : ℕ) (L : List ℤ) : List ℤ :=
  (List.range (h * h)).map fun q => entry s L (r0 + q / h) (c0 + q % h)

/-- A block has `h²` entries. -/
@[simp] theorem length_subMat (s h r0 c0 : ℕ) (L : List ℤ) :
    (subMat s h r0 c0 L).length = h * h := by
  simp [subMat]

/-- The entry `(i, j)` of a block is the entry `(r0 + i, c0 + j)` of the matrix. -/
theorem entry_subMat {s h r0 c0 : ℕ} {L : List ℤ} {i j : ℕ} (hi : i < h) (hj : j < h) :
    entry h (subMat s h r0 c0 L) i j = entry s L (r0 + i) (c0 + j) := by
  rw [entry, subMat, List.getD_map_range _ (Nat.mul_add_lt_mul hi hj), Nat.mul_add_div_of_lt hj,
    Nat.mul_add_mod_of_lt hj]

/-- A bound on the entries of a matrix is a bound on the entries of its blocks. -/
theorem abs_le_of_mem_subMat {s h r0 c0 : ℕ} {L : List ℤ} {U : ℤ} (hU : 0 ≤ U) (hL : AbsLe L U) :
    AbsLe (subMat s h r0 c0 L) U :=
  List.forall_mem_map.2 fun _ _ => AbsLe.abs_getD_le hU hL _

/-! ## The (min,+)-product -/

/-- The smallest of `A[i,k] + B[k,j]` over `k < n`, by one pass, for `n ≥ 1`. -/
def minPlusEntry (n : ℕ) (A B : List ℤ) (i j : ℕ) : ℤ :=
  (List.range (n - 1)).foldl
    (fun acc k => min acc (entry n A i (k + 1) + entry n B (k + 1) j))
    (entry n A i 0 + entry n B 0 j)

/-- The (min,+)-product of two `n × n` matrices, row by row. -/
def minPlusList (n : ℕ) (A B : List ℤ) : List ℤ :=
  (List.range (n * n)).map fun q => minPlusEntry n A B (q / n) (q % n)

/-- The (min,+)-product has `n²` entries. -/
theorem length_minPlusList (n : ℕ) (A B : List ℤ) : (minPlusList n A B).length = n * n := by
  simp [minPlusList]

/-- An entry of the product is at most each of the sums. -/
theorem minPlusEntry_le (n : ℕ) (A B : List ℤ) (i j : ℕ) {k : ℕ} (hk : k < n) :
    minPlusEntry n A B i j ≤ entry n A i k + entry n B k j :=
  List.foldl_min_le (fun k => entry n A i k + entry n B k j) (n - 1) (by omega)

/-- An entry of the product is one of the sums. -/
theorem exists_minPlusEntry_eq {n : ℕ} (hn : 1 ≤ n) (A B : List ℤ) (i j : ℕ) :
    ∃ k < n, minPlusEntry n A B i j = entry n A i k + entry n B k j := by
  obtain ⟨k, hk, he⟩ :=
    List.exists_foldl_min_eq (fun k => entry n A i k + entry n B k j) (n - 1)
  exact ⟨k, by omega, he⟩

/-- The entries of the product of two matrices with entries of absolute value at most `U` have
absolute value at most `2U`. -/
theorem abs_minPlusEntry_le {n : ℕ} (hn : 1 ≤ n) {A B : List ℤ} {U : ℤ} (hU : 0 ≤ U)
    (hA : AbsLe A U) (hB : AbsLe B U) (i j : ℕ) : |minPlusEntry n A B i j| ≤ 2 * U := by
  obtain ⟨k, -, he⟩ := exists_minPlusEntry_eq hn A B i j
  have ha := AbsLe.abs_getD_le hU hA (i * n + k)
  have hb := AbsLe.abs_getD_le hU hB (k * n + j)
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

/-- The entry `(i, j)` of the product stands at the place `i n + j`. -/
theorem entry_minPlusList {n : ℕ} (A B : List ℤ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    entry n (minPlusList n A B) i j = minPlusEntry n A B i j := by
  rw [entry, minPlusList, List.getD_map_range _ (Nat.mul_add_lt_mul hi hj),
    Nat.mul_add_div_of_lt hj,
    Nat.mul_add_mod_of_lt hj]

end ThreeSumApsp.Spec

end
end

section

/-!
# Negative Triangle from Exact Triangle, on lists of integers

For Theorem 21(b), after [VW13, Proposition 3.4]: whether a triangle has negative weight is
expressed by O(log U) equations between binary prefixes of the shifted weights.

* The weights in `[-U, U]` are shifted to the natural numbers `x = w(a,b) + U`, `y = w(b,c) + U`,
  `v = 2U - w(a,c)`, so that a triangle is negative exactly if `x + y < v`.  The routine computes
  the prefixes `⌊z/2^ℓ⌋` (`prefQ`) of all the numbers `2x`, `2y`, `2v`, which are at most `6U`, at
  once (`negStart`, `bounds_of_mem_negStart`, `zipWith_shiftQ`, `map_shiftR`).
* For each level `ℓ` and for `e = 2` and `e = 3` the reduction makes the instance of Exact Triangle
  with the weights `⌊2x/2^ℓ⌋`, `⌊2y/2^ℓ⌋` and `e - ⌊2v/2^ℓ⌋` (`negThird`, `triOf_level`).  There is
  a negative triangle if and only if one of these instances, at a level `ℓ < L` where `3U < 2^L`,
  has a zero triangle (`hasNegativeTriangle_iff_exists_level`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## The instances of the levels -/

/-- At the top level the prefixes are zero. -/
theorem map_prefQ_start {L : ℕ} {Z : List ℤ} (h : ∀ z ∈ Z, 0 ≤ z ∧ z < 2 ^ L) :
    Z.map (prefQ L) = affL 0 0 Z :=
  List.map_congr_left fun z hz => by simp [prefQ_start (h z hz).1 (h z hz).2]

/-- The shifted and doubled weights: `2x = 2 (w(a,b) + U)`, `2y = 2 (w(b,c) + U)`,
`2v = 2 (2U - w(a,c))`, one list after the other. -/
def negStart (U : ℕ) (AB BC AC : List ℤ) : List ℤ :=
  affL 2 (2 * U) AB ++ (affL 2 (2 * U) BC ++ affL (-2) (4 * U) AC)

/-- The third list of the instance for the level `ℓ` and the number `e`: the weights
`e - ⌊2v/2^ℓ⌋`.  A zero triangle is a triple with `⌊2v/2^ℓ⌋ = ⌊2x/2^ℓ⌋ + ⌊2y/2^ℓ⌋ + e`. -/
def negThird (U ℓ : ℕ) (e : ℤ) (AC : List ℤ) : List ℤ :=
  affL (-1) e ((affL (-2) (4 * U) AC).map (prefQ ℓ))

section Bounded

variable {n U : ℕ} {AB BC AC : List ℤ}

/-- The numbers of the start are between 0 and `6U`. -/
theorem bounds_of_mem_negStart (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U) :
    ∀ z ∈ negStart U AB BC AC, 0 ≤ z ∧ z ≤ 6 * (U : ℤ) := by
  intro z hz
  simp only [negStart, affL, List.mem_append, List.mem_map] at hz
  rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · have := abs_le.1 (hAB x hx); omega
  · have := abs_le.1 (hBC x hx); omega
  · have := abs_le.1 (hAC x hx); omega

/-- The numbers of the third list are at most `6U` in absolute value. -/
theorem abs_le_of_mem_negThird (hU : 1 ≤ U) (hAC : AbsLe AC U) (ℓ : ℕ) {e : ℤ}
    (he : e = 2 ∨ e = 3) : AbsLe (negThird U ℓ e AC) (6 * U) := by
  intro x hx
  simp only [negThird, affL, List.map_map, List.mem_map, Function.comp] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  have hwU := abs_le.1 (hAC w hw)
  have hv : 0 ≤ -2 * w + 4 * (U : ℤ) := by omega
  have hlow := prefQ_nonneg hv ℓ
  have hhigh := prefQ_le hv ℓ
  rcases he with rfl | rfl <;> exact abs_le.2 ⟨by omega, by omega⟩

/-- The prefix of twice a natural number that is written as an integer. -/
private theorem prefQ_two_mul {x : ℤ} (hx : 0 ≤ x) (ℓ : ℕ) :
    prefQ ℓ (2 * x) = ((2 * x.toNat / 2 ^ ℓ : ℕ) : ℤ) := by
  rw [← prefQ_natCast, Nat.cast_mul, Int.toNat_of_nonneg hx, Nat.cast_ofNat]

/-- An entry of a matrix to whose entries a function has been applied. -/
private theorem getD_map_entry {l : List ℤ} (hl : l.length = n * n) (f : ℤ → ℤ) (a b : Fin n) :
    (l.map f).getD (a * n + b) 0 = f (l.getD (a * n + b) 0) :=
  List.getD_map_of_lt f (hl ▸ Nat.mul_add_lt_mul a.isLt b.isLt) 0 0

/-- The instance made of the lists of the level `ℓ` is the instance of the reduction. -/
theorem triOf_level (lAB : AB.length = n * n) (lBC : BC.length = n * n) (lAC : AC.length = n * n)
    (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U) (ℓ : ℕ) (e : ℤ) :
    triOf n ((affL 2 (2 * U) AB).map (prefQ ℓ)) ((affL 2 (2 * U) BC).map (prefQ ℓ))
        (negThird U ℓ e AC) =
      (triOf n AB BC AC).mapWeights (Theorem21.negToExact U ℓ e) := by
  have hU : (0 : ℤ) ≤ U := Int.natCast_nonneg U
  simp only [triOf, TriangleInstance.mapWeights, Theorem21.negToExact, negThird, affL, List.map_map]
  congr 1 <;> funext a b
  · have hw := abs_le.1 (AbsLe.abs_getD_le hU hAB (a * n + b))
    rw [getD_map_entry lAB, Function.comp_apply, ← prefQ_two_mul (by omega)]
    exact congrArg _ (by ring)
  · have hw := abs_le.1 (AbsLe.abs_getD_le hU hBC (a * n + b))
    rw [getD_map_entry lBC, Function.comp_apply, ← prefQ_two_mul (by omega)]
    exact congrArg _ (by ring)
  · have hw := abs_le.1 (AbsLe.abs_getD_le hU hAC (a * n + b))
    rw [getD_map_entry lAC, ← prefQ_two_mul (by omega)]
    simp only [Function.comp_apply]
    rw [show -2 * AC.getD (a * n + b) 0 + 4 * (U : ℤ) = 2 * (2 * U - AC.getD (a * n + b) 0) by ring]
    ring

/-- **Negative Triangle by prefixes.**  If `3U < 2^L`, then there is a negative triangle if and only
if, at one of the levels `ℓ < L` and for `e = 2` or `e = 3`, the instance made of the prefixes has a
zero triangle. -/
theorem hasNegativeTriangle_iff_exists_level {L : ℕ} (lAB : AB.length = n * n)
    (lBC : BC.length = n * n) (lAC : AC.length = n * n) (hAB : AbsLe AB U) (hBC : AbsLe BC U)
    (hAC : AbsLe AC U) (hL : 3 * U < 2 ^ L) :
    (triOf n AB BC AC).HasNegativeTriangle ↔ ∃ ℓ < L, ∃ e : ℤ, (e = 2 ∨ e = 3) ∧
      (triOf n ((affL 2 (2 * U) AB).map (prefQ ℓ)) ((affL 2 (2 * U) BC).map (prefQ ℓ))
        (negThird U ℓ e AC)).HasZeroTriangle := by
  simp only [triOf_level lAB lBC lAC hAB hBC hAC]
  exact Theorem21.hasNegativeTriangle_iff _ (triOf_bounded hAB hBC hAC) hL

end Bounded

end ThreeSumApsp.Spec

end
end

section

/-!
# The number of chunks, on lists and on sets of pairs (proof of Theorem 17)

The routines work with lists of places: `classIdx` lists the places `a n + b` of the pairs of a
class, and the table `chunkTab` has one entry for each chunk.  The paper's class `W_ϱ` is a set of
pairs (`residueClass`).  The map `(a, b) ↦ a n + b` is a bijection between the set and the list, so
both have the same number of elements (`length_classIdx_eq_card`), and the table has as many entries
as there are chunks "in all" (`length_chunkTab_eq_totalChunks`).  The instance is
`triOf n AB BC AC`, whose weights `w(a,b)` are read from the list `AB`, row by row.
-/

public section

namespace ThreeSumApsp.Spec

variable (n : ℕ) {p : ℕ} (AB BC AC : List ℤ)

/-- The list of the places of a class has one entry for each pair of the class `W_ϱ`. -/
theorem length_classIdx_eq_card (hp : p ≠ 0) (ϱ : Fin p) :
    (classIdx n (residList p AB) ϱ).length = ((triOf n AB BC AC).residueClass p ϱ).card := by
  have hnodup : (classIdx n (residList p AB) ϱ).Nodup := List.nodup_range.filter _
  have hmem : ∀ q : Fin n × Fin n,
      pairIndex q ∈ (classIdx n (residList p AB) ϱ).toFinset ↔
        q ∈ (triOf n AB BC AC).residueClass p ϱ := fun q => by
    rw [List.mem_toFinset, mem_classIdx, getD_residList, TriangleInstance.residueClass,
      Finset.mem_filter, ← resid_eq_iff hp _ ϱ.isLt, and_iff_right (Finset.mem_univ q)]
    exact and_iff_right (Nat.mul_add_lt_mul q.1.isLt q.2.isLt)
  rw [← List.toFinset_card_of_nodup hnodup]
  refine (Finset.card_bij (fun q _ => pairIndex q) (fun q hq => (hmem q).2 hq)
    (fun q _ q' _ h => ?_) fun x hx => ?_).symm
  · obtain ⟨hrow, hcol⟩ := Nat.mul_add_inj_of_lt q.2.isLt q'.2.isLt h
    exact Prod.ext (Fin.ext hrow) (Fin.ext hcol)
  · obtain ⟨a, ha, b, hb, rfl⟩ :=
    Nat.exists_eq_mul_add_of_lt_mul (mem_classIdx.1 (List.mem_toFinset.1 hx)).1
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), (hmem _).1 hx, rfl⟩

/-- The table has one entry for each chunk. -/
theorem length_chunkTab_eq_totalChunks (hp : p ≠ 0) {D : ℕ} (hD : 1 ≤ D)
    (hcap : 1 ≤ queryCapNat n D) :
    (chunkTab n p (queryCapNat n D) (residList p AB)).length =
      (triOf n AB BC AC).totalChunks D p := by
  rw [length_chunkTab, List.sum_map_range, Finset.sum_range, TriangleInstance.totalChunks]
  refine Finset.sum_congr rfl fun ϱ _ => ?_
  rw [← queryCapNat_eq n hD, numChunks_eq _ hcap, ← length_classIdx_eq_card n AB BC AC hp ϱ]

end ThreeSumApsp.Spec

end
end

section

/-!
# Strassen's algorithm on lists, and the count of the proof of Theorem 17

Proof of Theorem 17: "Computing PQ takes […] O(n^{log₂ 7}) with Strassen's algorithm".
`strassenList` multiplies two `2^K × 2^K` matrices over `ℤ[x]/(x^p - 1)`, given as lists in Z-order,
and `countOf` reads the number of triples `(a,b,c)` with `S(a,b,c) = w(a,b) + w(b,c) + w(a,c) ≡ 0
(mod p)` off the product.

1. `zRing hp K α` is the list of the matrix `α` over the ring.  The operations on lists are the
   operations of the ring, entry by entry (`zRing_add`, `zRing_sub`), and the quadrants of a matrix
   are the quarters of its list (`quarter_zRing`, `zRing_succ`).
2. `strassenList_zRing`: the algorithm computes the product.  By induction on `K`; Strassen's seven
   products give the four quadrants of the product by an identity that holds summand by summand.
   It makes `7^K` multiplications in the ring, which is `O(n^{log₂ 7})` (`seven_pow_clog_le`).
3. The lists that the routine fills are the matrices `P` and `Q` of the proof of Theorem 17, padded
   with zeros to `2^K` rows and columns (`matPList_eq_zRing`, `matQList_eq_zRing`), and the padding
   does not change the entries of the product (`sum_padP_mul_padQ`).
4. `countOf_eq`: the count is the count of the proof of Theorem 17.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

open Finset

/-! ## Matrices over the ring, as lists -/

section Ring

variable {p : ℕ} (hp : p ≠ 0) (K : ℕ)

/-- A matrix over the ring as a list in Z-order. -/
noncomputable def zRing (α : ℕ → ℕ → CyclicRing p) : List ℤ :=
  zList K fun a c => cycVec hp (α a c)

/-- The list of a sum of matrices. -/
theorem zRing_add (α β : ℕ → ℕ → CyclicRing p) :
    vadd (zRing hp K α) (zRing hp K β) = zRing hp K fun a c => α a c + β a c := by
  unfold zRing zList vadd
  rw [List.zipWith_flatMap_range _ _ _ _ (fun _ => length_cycVec hp _) fun _ => length_cycVec hp _]
  exact List.flatMap_congr fun z _ => (cycVec_add hp _ _).symm

/-- The list of a difference of matrices. -/
theorem zRing_sub (α β : ℕ → ℕ → CyclicRing p) :
    vsub (zRing hp K α) (zRing hp K β) = zRing hp K fun a c => α a c - β a c := by
  unfold zRing zList vsub
  rw [List.zipWith_flatMap_range _ _ _ _ (fun _ => length_cycVec hp _) fun _ => length_cycVec hp _]
  exact List.flatMap_congr fun z _ => (cycVec_sub hp _ _).symm

/-- The quadrants of a matrix are the quarters of its list. -/
theorem quarter_zRing (α : ℕ → ℕ → CyclicRing p) {t : ℕ} (ht : t < 4) :
    quarter (4 ^ K * p) t (zRing hp (K + 1) α) =
      zRing hp K fun a c => α (a + t / 2 * 2 ^ K) (c + t % 2 * 2 ^ K) :=
  quarter_zList _ (fun _ _ => length_cycVec hp _) ht

/-- A matrix is put together from its four quadrants. -/
theorem zRing_succ (α : ℕ → ℕ → CyclicRing p) :
    zRing hp (K + 1) α =
      zRing hp K (fun a c => α a c) ++ zRing hp K (fun a c => α a (c + 2 ^ K)) ++
      zRing hp K (fun a c => α (a + 2 ^ K) c) ++ zRing hp K fun a c => α (a + 2 ^ K) (c + 2 ^ K) :=
  zList_succ _ fun _ _ => length_cycVec hp _

end Ring

/-! ## Strassen's algorithm -/

/-- Strassen's algorithm [Str69] for `2^j × 2^j` matrices over `ℤ[x]/(x^p - 1)` in Z-order. -/
def strassenList (p : ℕ) : ℕ → List ℤ → List ℤ → List ℤ
  | 0, A, B => cconv p A B
  | j + 1, A, B =>
    let q := 4 ^ j * p
    let a11 := quarter q 0 A; let a12 := quarter q 1 A
    let a21 := quarter q 2 A; let a22 := quarter q 3 A
    let b11 := quarter q 0 B; let b12 := quarter q 1 B
    let b21 := quarter q 2 B; let b22 := quarter q 3 B
    let m1 := strassenList p j (vadd a11 a22) (vadd b11 b22)
    let m2 := strassenList p j (vadd a21 a22) b11
    let m3 := strassenList p j a11 (vsub b12 b22)
    let m4 := strassenList p j a22 (vsub b21 b11)
    let m5 := strassenList p j (vadd a11 a12) b22
    let m6 := strassenList p j (vsub a21 a11) (vadd b11 b12)
    let m7 := strassenList p j (vsub a12 a22) (vadd b21 b22)
    vadd (vsub (vadd m1 m4) m5) m7 ++ vadd m3 m5 ++ vadd m2 m4 ++ vadd (vadd (vsub m1 m2) m3) m6

/-- A sum over twice as many indices. -/
private theorem sum_range_two_pow_succ {R : Type} [AddCommMonoid R] (K : ℕ) (f : ℕ → R) :
    ∑ c ∈ range (2 ^ (K + 1)), f c =
      ∑ c ∈ range (2 ^ K), f c + ∑ c ∈ range (2 ^ K), f (c + 2 ^ K) := by
  rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
  simp only [Nat.add_comm]

/-- **Strassen's algorithm computes the product**, for matrices over the ring. -/
theorem strassenList_zRing {p : ℕ} (hp : p ≠ 0) (K : ℕ) (α β : ℕ → ℕ → CyclicRing p) :
    strassenList p K (zRing hp K α) (zRing hp K β) =
      zRing hp K fun a b => ∑ c ∈ range (2 ^ K), α a c * β c b := by
  induction K generalizing α β with
  | zero => simp [strassenList, zRing, zList, zRow_zero, zCol_zero, cycVec_mul]
  | succ K ih =>
    -- The quarters of the two lists are the quadrants, and the seven products are products.
    have hq0 := fun γ => quarter_zRing hp K γ (show 0 < 4 by norm_num)
    have hq1 := fun γ => quarter_zRing hp K γ (show 1 < 4 by norm_num)
    have hq2 := fun γ => quarter_zRing hp K γ (show 2 < 4 by norm_num)
    have hq3 := fun γ => quarter_zRing hp K γ (show 3 < 4 by norm_num)
    simp only [Nat.reduceDiv, Nat.reduceMod, Nat.zero_mul, Nat.one_mul, Nat.add_zero]
      at hq0 hq1 hq2 hq3
    simp only [strassenList, hq0, hq1, hq2, hq3, zRing_add, zRing_sub, ih]
    -- Strassen's identities, one for each quadrant of the product, summand by summand.
    rw [zRing_succ]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_ <;>
      refine congrArg (zRing hp K) (funext₂ fun a b => ?_) <;>
      rw [sum_range_two_pow_succ] <;>
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
      exact Finset.sum_congr rfl fun c _ => by ring

/-- `strassenList p K` calls `cconv` seven times per level, `7^K` times in all.  For `K = ⌈log₂ n⌉`
this is the `O(n^{log₂ 7})` of the proof of Theorem 17: `7^{⌈log₂ n⌉} ≤ 7 n^{log₂ 7}`. -/
theorem seven_pow_clog_le {n : ℕ} (hn : 1 ≤ n) :
    (7 : ℝ) ^ Nat.clog 2 n ≤ 7 * (n : ℝ) ^ Real.logb 2 7 := by
  simpa using Real.pow_clog_le_mul_rpow_logb 2 hn (c := 7) (by norm_num)

/-! ## The count of the proof of Theorem 17 -/

/-- The zero vector. -/
abbrev zeros (len : ℕ) : List ℤ := List.replicate len 0

/-- Proof of Theorem 17: `P[a,c] := x^{w(a,c) mod p}`, padded with zeros to `2^K` rows and columns;
`RAC` holds the residues. -/
def matPList (n p K : ℕ) (RAC : List ℕ) : List ℤ :=
  zList K fun a c => if a < n ∧ c < n then vunit p (RAC.getD (a * n + c) 0) else zeros p

/-- Proof of Theorem 17: `Q[c,b] := x^{w(b,c) mod p}`. -/
def matQList (n p K : ℕ) (RBC : List ℕ) : List ℤ :=
  zList K fun c b => if c < n ∧ b < n then vunit p (RBC.getD (b * n + c) 0) else zeros p

/-- Proof of Theorem 17: "the sum over the pairs (a,b) ∈ A × B of the coefficient of x^{-w(a,b) mod
p} in (PQ)[a,b]"; `RM` is `PQ` in Z-order. -/
def countBy (n p : ℕ) (RM : List ℤ) (RAB : List ℕ) : ℤ :=
  ((List.range (n * n)).map fun i =>
    RM.getD (zIdx (i / n) (i % n) * p + (p - RAB.getD i 0) % p) 0).sum

/-- The number `F(p) + Z₀` of triples with `p ∣ S(a,b,c)`, computed as in the proof of Theorem 17.
-/
def countOf (n p : ℕ) (AB BC AC : List ℤ) : ℤ :=
  let K := Nat.clog 2 n
  countBy n p (strassenList p K (matPList n p K (residList p AC)) (matQList n p K (residList p BC)))
    (residList p AB)

section Count

variable {n : ℕ} (T : TriangleInstance ℤ n) {p : ℕ}

/-- The matrix `P` of the proof of Theorem 17, padded with zeros. -/
noncomputable def padP (p : ℕ) (a c : ℕ) : CyclicRing p :=
  if h : a < n ∧ c < n then T.matP p ⟨a, h.1⟩ ⟨c, h.2⟩ else 0

/-- The matrix `Q` of the proof of Theorem 17, padded with zeros. -/
noncomputable def padQ (p : ℕ) (c b : ℕ) : CyclicRing p :=
  if h : c < n ∧ b < n then T.matQ p ⟨c, h.1⟩ ⟨b, h.2⟩ else 0

/-- The padding does not change the entries of the product. -/
theorem sum_padP_mul_padQ (p : ℕ) {N : ℕ} (hN : n ≤ N) (a b : Fin n) :
    ∑ c ∈ range N, padP T p a c * padQ T p c b = (T.matP p * T.matQ p) a b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hpad : ∑ x ∈ range k, padP T p a (n + x) * padQ T p (n + x) b = 0 :=
    Finset.sum_eq_zero fun x _ => by simp [padP]
  rw [Finset.sum_range_add, hpad, add_zero, Matrix.mul_apply, Finset.sum_range]
  exact Finset.sum_congr rfl fun c _ => by simp [padP, padQ]

variable (n) (AB BC AC : List ℤ)

/-- The first list that the routine fills is the matrix `P`, padded. -/
theorem matPList_eq_zRing (hp : p ≠ 0) (K : ℕ) :
    matPList n p K (residList p AC) = zRing hp K (padP (triOf n AB BC AC) p) := by
  refine congrArg (zList K) (funext₂ fun a c => ?_)
  rw [padP]
  split_ifs with h
  · rw [cycVec_matP, getD_residList]
    rfl
  · exact (cycVec_zero hp).symm

/-- The second list that the routine fills is the matrix `Q`, padded. -/
theorem matQList_eq_zRing (hp : p ≠ 0) (K : ℕ) :
    matQList n p K (residList p BC) = zRing hp K (padQ (triOf n AB BC AC) p) := by
  refine congrArg (zList K) (funext₂ fun c b => ?_)
  rw [padQ]
  split_ifs with h
  · rw [cycVec_matQ, getD_residList]
    rfl
  · exact (cycVec_zero hp).symm

/-- **The count of the proof of Theorem 17**: `countOf`, computed with Strassen's algorithm from the
three lists of weights, is the number of triples `(a,b,c)` with `S(a,b,c) ≡ 0 (mod p)`. -/
theorem countOf_eq (hp : p ≠ 0) :
    countOf n p AB BC AC = (triOf n AB BC AC).countZeroMod p := by
  have hnK : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  -- The two lists are `P` and `Q`, padded (step 3), and Strassen's algorithm gives their product
  -- (step 2); both sides become sums over the pairs `(a, b)`.
  rw [countZeroMod_eq _ hp, countOf, matPList_eq_zRing n AB BC AC hp,
    matQList_eq_zRing n AB BC AC hp, strassenList_zRing, countBy, List.sum_map_range, sum_range_mul,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  -- The place `a n + b` has row `a` and column `b`; `(p - r) % p` is the residue of `-w(a,b)`; the
  -- number read from the list is that coefficient of `(PQ)[a,b]`.
  rw [Nat.mul_add_div_of_lt b.isLt, Nat.mul_add_mod_of_lt b.isLt, getD_residList, ← resid_neg hp,
    zRing,
    getD_zList _ (fun _ _ => length_cycVec hp _) (a.isLt.trans_le hnK) (b.isLt.trans_le hnK)
      (resid_lt hp _),
    sum_padP_mul_padQ _ p hnK a b]
  rfl

end Count

end ThreeSumApsp.Spec

end
end

section

/-!
# The prime that is chosen (proof of Theorem 17)

`chosenPrime n D AB BC AC` is the first prime of the window `√D/2 ≤ p < √D` at which the count,
computed with Strassen's algorithm from the three lists of weights, is smallest.  Here
`triOf n AB BC AC` is the instance of Exact Triangle whose weights are read from the three lists:
`w(a,b)` at `a n + b` of `AB`, `w(b,c)` at `b n + c` of `BC`, `w(a,c)` at `a n + c` of `AC`.

* The computed count is the count of the proof of Theorem 17 at every prime of the window
  (`countOf_eq`), so the chosen prime is a selected prime in the sense of the proof of Theorem 17,
  "We select the prime with the smallest count" (`chosenPrime_isSelected`).  It lies between 2 and
  `⌊√D⌋` (`two_le_chosenPrime`, `chosenPrime_le_sqrt`).
* A program finds it in one pass over the primes: `bestOf f L i` is the best of the first `i`
  elements of a list (`bestOf_one`, `bestOf_succ`, `bestOf_length`).
* The paper bounds the weights by `n^ν`; a program has a bound `U`.  `kappaOf n U` is the least
  exponent `κ ≥ 1` with `U ≤ n^κ`, and with it the bound of the proof of Theorem 17 on the number
  `F(p)` of false positives, that is, of triples with `S(a,b,c) ≠ 0` and `p ∣ S(a,b,c)`, holds for
  the chosen prime (`F_chosenPrime_le`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## The chosen prime -/

/-- "We select the prime with the smallest count" (the first such prime; 0 if the window has no
prime). -/
def chosenPrime (n D : ℕ) (AB BC AC : List ℤ) : ℕ :=
  ((primesList D).argmin fun p => (countOf n p AB BC AC).toNat).getD 0

section Chosen

variable {n D : ℕ} (AB BC AC : List ℤ)

/-- **The chosen prime is a selected prime** (proof of Theorem 17: "We select the prime with the
smallest count"). -/
theorem chosenPrime_isSelected (hD : 16 ≤ D) :
    (triOf n AB BC AC).IsSelectedPrime D (chosenPrime n D AB BC AC) := by
  -- The window has a prime `p₀`, so `List.argmin` returns `some m`, and the default 0 of
  -- `chosenPrime` is never used.
  obtain ⟨p₀, hp₀, -⟩ := TriangleInstance.exists_isSelectedPrime (triOf n AB BC AC) D hD
  rw [primesInRange_eq, List.mem_toFinset] at hp₀
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1
    (mt (List.argmin_eq_none (f := fun p => (countOf n p AB BC AC).toNat)).1
      (List.ne_nil_of_mem hp₀))
  -- The computed count is the count of the proof of Theorem 17 at every prime of the window.
  have hcount : ∀ q ∈ primesList D,
      (triOf n AB BC AC).countZeroMod q = (countOf n q AB BC AC).toNat := fun q hq => by
    rw [countOf_eq n AB BC AC (mem_primesList.1 hq).1.ne_zero, Int.toNat_natCast]
  rw [chosenPrime, hm, Option.getD_some, TriangleInstance.IsSelectedPrime, primesInRange_eq]
  refine ⟨List.mem_toFinset.2 (List.argmin_mem hm), fun q hq => ?_⟩
  rw [hcount m (List.argmin_mem hm), hcount q (List.mem_toFinset.1 hq)]
  exact List.le_of_mem_argmin (f := fun p => (countOf n p AB BC AC).toNat)
    (List.mem_toFinset.1 hq) hm

/-- The chosen prime is a prime of the window. -/
theorem chosenPrime_mem (hD : 16 ≤ D) : chosenPrime n D AB BC AC ∈ primesInRange D :=
  (chosenPrime_isSelected AB BC AC hD).1

/-- The chosen number is in the list of the primes of the window. -/
private theorem chosenPrime_mem_primesList (hD : 16 ≤ D) :
    chosenPrime n D AB BC AC ∈ primesList D := by
  have hmem := chosenPrime_mem (n := n) AB BC AC hD
  rwa [primesInRange_eq, List.mem_toFinset] at hmem

/-- The chosen prime is at least 2. -/
theorem two_le_chosenPrime (hD : 16 ≤ D) : 2 ≤ chosenPrime n D AB BC AC :=
  (mem_primesList.1 (chosenPrime_mem_primesList AB BC AC hD)).1.two_le

/-- The chosen prime is at most `⌊√D⌋`. -/
theorem chosenPrime_le_sqrt (hD : 16 ≤ D) : chosenPrime n D AB BC AC ≤ Nat.sqrt D :=
  le_sqrt_of_mem_primesList (chosenPrime_mem_primesList AB BC AC hD)

end Chosen

/-! ## The smallest count, by one pass -/

/-- The first of the first `i` elements of a list at which `f` is smallest; 0 for `i = 0`. -/
def bestOf (f : ℕ → ℕ) (L : List ℕ) (i : ℕ) : ℕ := ((L.take i).argmin f).getD 0

/-- The first element is the best of one. -/
theorem bestOf_one (f : ℕ → ℕ) (L : List ℕ) : bestOf f L 1 = L.getD 0 0 := by
  cases L <;> simp [bestOf]

/-- One more element: it is the best so far exactly if `f` is smaller there. -/
theorem bestOf_succ (f : ℕ → ℕ) (L : List ℕ) {i : ℕ} (hi : 1 ≤ i) (hiL : i < L.length) :
    bestOf f L (i + 1) = if f L[i] < f (bestOf f L i) then L[i] else bestOf f L i := by
  rw [bestOf, bestOf, List.take_succ_eq_append_getElem hiL, List.argmin_concat]
  cases h : (L.take i).argmin f with
  | none => exact absurd (List.argmin_eq_none.1 h) (List.ne_nil_of_length_pos (by simp; omega))
  | some c => simp only [Option.getD_some]; split_ifs <;> rfl

/-- The best of all the elements is what `List.argmin` returns. -/
theorem bestOf_length (f : ℕ → ℕ) (L : List ℕ) : (L.argmin f).getD 0 = bestOf f L L.length := by
  rw [bestOf, List.take_length]

/-! ## False positives, in terms of a bound on the weights -/

/-- The least exponent `κ ≥ 1` with `U ≤ n^κ`. -/
noncomputable def kappaOf (n U : ℕ) : ℝ := max 1 (Real.log U / Real.log n)

/-- The exponent is at least 1. -/
theorem one_le_kappaOf (n U : ℕ) : 1 ≤ kappaOf n U := le_max_left _ _

/-- `U ≤ n^κ` for this exponent. -/
theorem le_rpow_kappaOf {n U : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) :
    (U : ℝ) ≤ (n : ℝ) ^ kappaOf n U := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  calc (U : ℝ) = (n : ℝ) ^ Real.logb n U := (Real.rpow_logb (by linarith) hn1.ne' hU0).symm
    _ ≤ (n : ℝ) ^ kappaOf n U := Real.rpow_le_rpow_of_exponent_le hn1.le (le_max_right _ _)

/-- It is the least such exponent. -/
theorem kappaOf_le {n U : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) {κ' : ℝ} (h1 : 1 ≤ κ')
    (h : (U : ℝ) ≤ (n : ℝ) ^ κ') : kappaOf n U ≤ κ' := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hU0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  refine max_le h1 ?_
  rw [div_le_iff₀ (Real.log_pos hn1), ← Real.log_rpow (by linarith)]
  exact Real.log_le_log hU0 h

/-- Weights of absolute value at most `U` are at most `n^κ`. -/
theorem weightsPolyBounded_kappaOf {n U : ℕ} (hn : 2 ≤ n) (hU : 1 ≤ U) {AB BC AC : List ℤ}
    (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U) :
    (triOf n AB BC AC).WeightsPolyBounded (kappaOf n U) := by
  have key : ∀ l : List ℤ, AbsLe l U → ∀ i,
      ((|l.getD i 0| : ℤ) : ℝ) ≤ (n : ℝ) ^ kappaOf n U := fun l hl i =>
    le_trans (by exact_mod_cast AbsLe.abs_getD_le (Int.natCast_nonneg U) hl i)
      (le_rpow_kappaOf hn hU)
  exact ⟨fun a b => key AB hAB _, fun b c => key BC hBC _, fun a c => key AC hAC _⟩

/-- **The number of false positives of the chosen prime** (proof of Theorem 17:
"F(p) = O(n³ log(3n^ν)/√D) = O(ν n³ log n/√D)"), with the constant `Hashing.falsePositiveConst`. -/
theorem F_chosenPrime_le {n D U : ℕ} (hD : 16 ≤ D) (hDn : D ≤ n) (hU : 1 ≤ U) {AB BC AC : List ℤ}
    (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U) :
    ((triOf n AB BC AC).F (chosenPrime n D AB BC AC) : ℝ) ≤
      Hashing.falsePositiveConst * (kappaOf n U * (n : ℝ) ^ 3 * Real.log n / Real.sqrt D) :=
  Hashing.F_le_falsePositiveConst_mul hD hDn (one_le_kappaOf n U) _
    (weightsPolyBounded_kappaOf (by omega) hU hAB hBC hAC) (chosenPrime_isSelected AB BC AC hD)

end ThreeSumApsp.Spec

end
end

section

/-!
# All pairs with a witness, by marking

The middle step of [VW18, Theorem 4.2], one of the reductions behind Theorem 21(b).
Given three `n × n` matrices `X`, `Y`, `V`, the task is to mark all pairs `(i, j)` for which some
`k` has `X[i,k] + Y[k,j] < V[i,j]` (`Witness`, `PairHit`).  The three ranges are cut into blocks of
`s` indices.

* The last block of a range is moved back so that it ends at `n`; blocks may overlap, and there are
  no padding vertices (`blockOff`, `blockCount`, `exists_block`).
* For a triple of blocks, the `s × s × s` instance `blockTri` has the weights `X[i,k]`, `Y[k,j]` and
  `-V[i,j]`; a pair that is already marked gets the weight `F = 2U + 1` instead of `-V[i,j]`
  (`maskNeg`), which is too large for a negative triangle.
* So every negative triangle that is found is an unmarked pair with a witness (`unmarked_of_neg`),
  marking it keeps the marks right (`Marks.set`) and lowers the number of unmarked pairs
  (`count_set_one`).  If the instance of a triple has no negative triangle, then every pair of the
  triple with a witness in the middle block is marked (`BlockDone`, `blockDone_of_not`), and this
  stays so when more pairs are marked (`BlockDone.set`).
* When all triples are done, the marks are the answer (`Marks.complete`).
* `tripleIdx p I K J` is the position of a triple in the order in which the triples are visited.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Blocks -/

/-- The offset of block number `I`: `I s`, or `n - s` if the block would otherwise go beyond `n`. -/
def blockOff (n s I : ℕ) : ℕ := if I * s + s ≤ n then I * s else n - s

/-- The number of blocks: `⌈n/s⌉`. -/
def blockCount (n s : ℕ) : ℕ := (n + s - 1) / s

/-- A block ends at `n` or before. -/
theorem blockOff_add_le {n s : ℕ} (hs : s ≤ n) (I : ℕ) : blockOff n s I + s ≤ n := by
  unfold blockOff
  split_ifs <;> omega

/-- `i` blocks do not cover the range exactly if `i` is less than the number of blocks. -/
theorem lt_blockCount_iff {n s : ℕ} (hs : 1 ≤ s) (i : ℕ) : i < blockCount n s ↔ i * s < n :=
  Nat.lt_ceilDiv_iff hs

/-- The blocks overshoot the range by less than one block. -/
theorem blockCount_mul_lt {n s : ℕ} (hs : 1 ≤ s) : blockCount n s * s < n + s :=
  Nat.ceilDiv_mul_lt hs

/-- The blocks cover the range. -/
theorem le_blockCount_mul {n s : ℕ} (hs : 1 ≤ s) : n ≤ blockCount n s * s :=
  Nat.le_ceilDiv_mul hs

/-- A range that is not empty has a block. -/
theorem blockCount_pos {n s : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) : 1 ≤ blockCount n s :=
  (lt_blockCount_iff hs 0).2 (by omega)

/-- There are at most `n` blocks. -/
theorem blockCount_le {n s : ℕ} (hs : 1 ≤ s) : blockCount n s ≤ n :=
  (Nat.ceilDiv_le_iff hs).2 (Nat.le_mul_of_pos_right n hs)

/-- Every index lies in a block. -/
theorem exists_block {n s i : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) (hi : i < n) :
    ∃ I < blockCount n s, ∃ a < s, i = blockOff n s I + a := by
  have hdiv : i / s * s + i % s = i := Nat.div_add_mod' i s
  have hmod : i % s < s := Nat.mod_lt _ hs1
  refine ⟨i / s, (lt_blockCount_iff hs1 _).2 (by omega), ?_⟩
  unfold blockOff
  split_ifs with h
  · exact ⟨i % s, hmod, hdiv.symm⟩
  · exact ⟨i - (n - s), by omega, by omega⟩

/-! ## The order of the triples -/

/-- The position of the triple `(I, K, J)` of numbers below `p` in the lexicographic order. -/
def tripleIdx (p I K J : ℕ) : ℕ := (I * p + K) * p + J

/-- The position determines the triple. -/
theorem tripleIdx_inj {p I K J I' K' J' : ℕ} (hK : K < p) (hJ : J < p) (hK' : K' < p)
    (hJ' : J' < p) (h : tripleIdx p I K J = tripleIdx p I' K' J') : I = I' ∧ K = K' ∧ J = J' := by
  obtain ⟨hIK, hJJ⟩ := Nat.mul_add_inj_of_lt hJ hJ' h
  obtain ⟨hII, hKK⟩ := Nat.mul_add_inj_of_lt hK hK' hIK
  exact ⟨hII, hKK, hJJ⟩

/-- The positions are below `p³`. -/
theorem tripleIdx_lt {p I K J : ℕ} (hI : I < p) (hK : K < p) (hJ : J < p) :
    tripleIdx p I K J < p * p * p :=
  Nat.mul_add_lt_mul (Nat.mul_add_lt_mul hI hK) hJ

/-- The next triple, when only `J` moves. -/
theorem tripleIdx_succ_J (p I K J : ℕ) : tripleIdx p I K (J + 1) = tripleIdx p I K J + 1 := rfl

/-- The next triple, when `J` starts again and `K` moves. -/
theorem tripleIdx_succ_K (p I K : ℕ) :
    tripleIdx (p + 1) I (K + 1) 0 = tripleIdx (p + 1) I K p + 1 := by
  unfold tripleIdx
  ring

/-- The next triple, when `J` and `K` start again and `I` moves. -/
theorem tripleIdx_succ_I (p I : ℕ) :
    tripleIdx (p + 1) (I + 1) 0 0 = tripleIdx (p + 1) I p p + 1 := by
  unfold tripleIdx
  ring

/-- The position after the last triple. -/
theorem tripleIdx_top (p : ℕ) : tripleIdx p p 0 0 = p * p * p := by
  simp [tripleIdx]

/-! ## The third matrix of a block instance -/

/-- The weights of the pairs `(a, c)`: `F` for a marked pair, and `-V` otherwise. -/
def maskNeg (F : ℤ) (O V : List ℤ) : List ℤ := List.zipWith (fun o v => if o = 1 then F else -v) O V

/-- The third matrix is as long as the shorter of the two lists. -/
@[simp] theorem length_maskNeg (F : ℤ) (O V : List ℤ) :
    (maskNeg F O V).length = min O.length V.length := by
  simp [maskNeg]

/-- An entry of the third matrix. -/
theorem getElem_maskNeg {F : ℤ} {O V : List ℤ} {i : ℕ} (hO : i < O.length) (hV : i < V.length)
    (h : i < (maskNeg F O V).length) : (maskNeg F O V)[i] = if O[i] = 1 then F else -V[i] := by
  simp [maskNeg]

/-- An entry of the third matrix, read with a default. -/
theorem getD_maskNeg {F : ℤ} {O V : List ℤ} {i : ℕ} (hO : i < O.length) (hV : i < V.length) :
    (maskNeg F O V).getD i 0 = if O.getD i 0 = 1 then F else -V.getD i 0 := by
  have h : i < (maskNeg F O V).length := by
    rw [length_maskNeg]
    omega
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ hO, List.getD_eq_getElem _ _ hV,
    getElem_maskNeg hO hV]

/-- A bound on `F` and on the entries of `V` is a bound on the entries of the third matrix. -/
theorem abs_le_of_mem_maskNeg {F U : ℤ} {O V : List ℤ} (hF : |F| ≤ U) (hV : AbsLe V U) :
    AbsLe (maskNeg F O V) U := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < O.length ∧ i < V.length := by simpa using hi
  rw [getElem_maskNeg hi'.1 hi'.2]
  split_ifs
  · exact hF
  · rw [abs_neg]
    exact hV _ (List.getElem_mem _)

/-! ## Marks -/

/-- The index `k` is a witness for the pair `(i, j)`: `X[i,k] + Y[k,j] < V[i,j]`. -/
def Witness (n : ℕ) (X Y V : List ℤ) (i k j : ℕ) : Prop :=
  entry n X i k + entry n Y k j < entry n V i j

/-- The pair `(i, j)` has a witness `k < n`. -/
def PairHit (n : ℕ) (X Y V : List ℤ) (i j : ℕ) : Prop := ∃ k < n, Witness n X Y V i k j

/-- The list `O` of `n²` marks is right as far as it goes: every entry is 0 or 1, and every pair
marked 1 has a witness. -/
structure Marks (n : ℕ) (X Y V O : List ℤ) : Prop where
  len : O.length = n * n
  sound : ∀ i < n, ∀ j < n, entry n O i j = 0 ∨ (entry n O i j = 1 ∧ PairHit n X Y V i j)

/-- The triple of blocks at the offsets `oI`, `oK`, `oJ` is done: every pair of the first and the
third block that has a witness in the middle block is marked. -/
def BlockDone (n s : ℕ) (X Y V O : List ℤ) (oI oK oJ : ℕ) : Prop :=
  ∀ a < s, ∀ b < s, ∀ c < s,
    Witness n X Y V (oI + a) (oK + b) (oJ + c) → entry n O (oI + a) (oJ + c) = 1

/-- The instance for a triple of blocks. -/
def blockTri (n s : ℕ) (F : ℤ) (X Y V O : List ℤ) (oI oK oJ : ℕ) : TriangleInstance ℤ s :=
  triOf s (subMat n s oI oK X) (subMat n s oK oJ Y)
    (maskNeg F (subMat n s oI oJ O) (subMat n s oI oJ V))

/-- The weight of a triangle of the instance for a triple of blocks. -/
theorem blockTri_S (n s : ℕ) (F : ℤ) (X Y V O : List ℤ) (oI oK oJ : ℕ) (a b c : Fin s) :
    (blockTri n s F X Y V O oI oK oJ).S a b c =
      entry n X (oI + a) (oK + b) + entry n Y (oK + b) (oJ + c) +
        if entry n O (oI + a) (oJ + c) = 1 then F else -entry n V (oI + a) (oJ + c) := by
  have h : a.val * s + c.val < s * s := Nat.mul_add_lt_mul a.2 c.2
  simp only [blockTri, TriangleInstance.S, triOf, entry_subMat a.2 b.2, entry_subMat b.2 c.2,
    getD_maskNeg (O := subMat n s oI oJ O) (V := subMat n s oI oJ V) (by simpa using h)
      (by simpa using h), entry_subMat a.2 c.2]

/-- If the instance of a triple of blocks has no negative triangle, then the triple is done. -/
theorem blockDone_of_not {n s : ℕ} {F : ℤ} {X Y V O : List ℤ} {oI oK oJ : ℕ}
    (h : ¬ (blockTri n s F X Y V O oI oK oJ).HasNegativeTriangle) :
    BlockDone n s X Y V O oI oK oJ := by
  intro a ha b hb c hc hlt
  by_contra hO
  refine h ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ?_⟩
  rw [blockTri_S, if_neg hO]
  exact Int.sub_neg_of_lt hlt

/-- A negative triangle of the instance of a triple of blocks is an unmarked pair with a
witness. -/
theorem unmarked_of_neg {n s : ℕ} {U : ℕ} {X Y V O : List ℤ} {oI oK oJ : ℕ}
    (hX : AbsLe X U) (hY : AbsLe Y U) {a b c : Fin s}
    (h : (blockTri n s (2 * U + 1) X Y V O oI oK oJ).S a b c < 0) :
    entry n O (oI + a) (oJ + c) ≠ 1 ∧ Witness n X Y V (oI + a) (oK + b) (oJ + c) := by
  have hx := abs_le.1 (abs_entry_le n (Int.natCast_nonneg U) hX (oI + a) (oK + b))
  have hy := abs_le.1 (abs_entry_le n (Int.natCast_nonneg U) hY (oK + b) (oJ + c))
  rw [blockTri_S] at h
  split_ifs at h with hO
  · -- a marked pair: `X + Y ≥ -2U` and `F = 2U + 1`, so the weight would be positive
    omega
  · -- an unmarked pair: the weight is `X + Y - V < 0`
    exact ⟨hO, by unfold Witness; omega⟩

/-- Marking a pair that has a witness keeps the marks right. -/
theorem Marks.set {n : ℕ} {X Y V O : List ℤ} (h : Marks n X Y V O) {i j : ℕ} (hi : i < n)
    (hj : j < n) (hit : PairHit n X Y V i j) : Marks n X Y V (O.set (i * n + j) 1) := by
  refine ⟨by simp [h.len], fun i' hi' j' hj' => ?_⟩
  rw [entry, List.getD_set_of_lt (h.len ▸ Nat.mul_add_lt_mul hi hj)]
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := Nat.mul_add_inj_of_lt hj' hj e
    exact Or.inr ⟨rfl, hit⟩
  · exact h.sound i' hi' j' hj'

/-- Marking an unmarked pair makes the number of unmarked pairs smaller. -/
theorem count_set_one {O : List ℤ} {q : ℕ} (hq : q < O.length) (h0 : O.getD q 0 = 0) :
    (O.set q 1).count 0 + 1 = O.count 0 := by
  rw [List.getD_eq_getElem _ _ hq] at h0
  have hpos : 0 < O.count 0 := List.count_pos_iff.2 (h0 ▸ List.getElem_mem hq)
  rw [List.count_set hq, h0, if_pos (by decide), if_neg (by decide)]
  omega

/-- A triple of blocks that is done stays so when another pair is marked. -/
theorem BlockDone.set {n s : ℕ} {X Y V O : List ℤ} {oI oK oJ : ℕ}
    (h : BlockDone n s X Y V O oI oK oJ) {q : ℕ} (hq : q < O.length) :
    BlockDone n s X Y V (O.set q 1) oI oK oJ := by
  intro a ha b hb c hc hlt
  rw [entry, List.getD_set_of_lt hq]
  split_ifs
  · rfl
  · exact h a ha b hb c hc hlt

/-- **When all triples of blocks are done, the marks are the answer.** -/
theorem Marks.complete {n s : ℕ} {X Y V O : List ℤ} (h : Marks n X Y V O) (hs1 : 1 ≤ s)
    (hs : s ≤ n)
    (hdone : ∀ I < blockCount n s, ∀ K < blockCount n s, ∀ J < blockCount n s,
      BlockDone n s X Y V O (blockOff n s I) (blockOff n s K) (blockOff n s J))
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    entry n O i j = flag (PairHit n X Y V i j) := by
  by_cases hit : PairHit n X Y V i j
  · rw [flag_of hit]
    obtain ⟨k, hk, hlt⟩ := hit
    obtain ⟨I, hI, a, ha, rfl⟩ := exists_block hs1 hs hi
    obtain ⟨K, hK, b, hb, rfl⟩ := exists_block hs1 hs hk
    obtain ⟨J, hJ, c, hc, rfl⟩ := exists_block hs1 hs hj
    exact hdone I hI K hK J hJ a ha b hb c hc hlt
  · rw [flag_of_not hit]
    exact (h.sound i hi j hj).resolve_right fun hmark => hit hmark.2

/-- At the beginning no pair is marked. -/
theorem marks_replicate (n : ℕ) (X Y V : List ℤ) : Marks n X Y V (List.replicate (n * n) 0) :=
  ⟨List.length_replicate, fun _ _ _ _ => Or.inl (by simp)⟩

end ThreeSumApsp.Spec

end
end

section

/-!
# The entries of a (min,+)-product, found bit by bit

Theorem 21(b), after [VW18, Theorem 4.2]: the (min,+)-product is computed
by a binary search for all entries at once.  An entry `c` with `-2U ≤ c ≤ 2U` is approached from
below: `bitLo U t c` is `c` with the lowest `t` bits of `c + 2U` cleared.

* The search starts at `t = R`, where `4U < 2^R`, with `-2U` (`bitLo_top`), and it ends at `t = 0`
  with `c` (`bitLo_zero`).
* One round goes from `t + 1` to `t`: it asks whether `c < bitLo U (t + 1) c + 2^t` and adds `2^t`
  if not (`bitLo_step`).
* The question is whether the pair `(i, j)` has a witness: `c` is below a number exactly if one of
  the sums `A[i,k] + B[k,j]` is (`exists_sum_lt_iff`).  So one round for all entries is one call of
  a routine that finds all pairs with a witness.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-- Some sum `A[i,k] + B[k,j]` is below `z` exactly if the entry `(i, j)` of the product is. -/
theorem exists_sum_lt_iff {n : ℕ} (hn : 1 ≤ n) (A B : List ℤ) (i j : ℕ) (z : ℤ) :
    (∃ k < n, entry n A i k + entry n B k j < z) ↔ minPlusEntry n A B i j < z := by
  constructor
  · rintro ⟨k, hk, h⟩
    exact (minPlusEntry_le n A B i j hk).trans_lt h
  · intro h
    obtain ⟨k, hk, he⟩ := exists_minPlusEntry_eq hn A B i j
    exact ⟨k, hk, he ▸ h⟩

/-- `c` with the lowest `t` bits of `c + 2U` cleared. -/
def bitLo (U : ℤ) (t : ℕ) (c : ℤ) : ℤ := -(2 * U) + (((c + 2 * U).toNat / 2 ^ t * 2 ^ t : ℕ) : ℤ)

/-- With no bit cleared the number is `c`: the end of the search. -/
theorem bitLo_zero {U c : ℤ} (h : -(2 * U) ≤ c) : bitLo U 0 c = c := by
  rw [bitLo, pow_zero, Nat.div_one, Nat.mul_one, Int.toNat_of_nonneg (by linarith)]
  ring

/-- With all bits cleared the number is `-2U`: the start of the search. -/
theorem bitLo_top {U c : ℤ} {R : ℕ} (h : c + 2 * U < 2 ^ R) : bitLo U R c = -(2 * U) := by
  have hlt : (c + 2 * U).toNat < 2 ^ R := by
    rw [Int.toNat_lt' (by positivity)]
    exact_mod_cast h
  simp [bitLo, Nat.div_eq_of_lt hlt]

/-- The search never goes below `-2U`. -/
theorem le_bitLo (U : ℤ) (t : ℕ) (c : ℤ) : -(2 * U) ≤ bitLo U t c :=
  le_add_of_nonneg_right (Int.natCast_nonneg _)

/-- The search never goes above `c`. -/
theorem bitLo_le {U c : ℤ} (h : -(2 * U) ≤ c) (t : ℕ) : bitLo U t c ≤ c := by
  have hle : (c + 2 * U).toNat / 2 ^ t * 2 ^ t ≤ (c + 2 * U).toNat := Nat.div_mul_le_self _ _
  have hcast : ((c + 2 * U).toNat : ℤ) = c + 2 * U := Int.toNat_of_nonneg (by linarith)
  rw [bitLo]
  linarith [Int.ofNat_le.2 hle]

/-- Clearing one bit less: the bit number `t` of `y` is 0 exactly if `y` is less than `2^t` above
`y` with its lowest `t + 1` bits cleared. -/
private theorem div_mul_pow_step (y t : ℕ) :
    y / 2 ^ t * 2 ^ t = y / 2 ^ (t + 1) * 2 ^ (t + 1) +
      if y < y / 2 ^ (t + 1) * 2 ^ (t + 1) + 2 ^ t then 0 else 2 ^ t := by
  have hp : 0 < 2 ^ t := by positivity
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  generalize 2 ^ t = p at hp
  have hlow : y / p * p ≤ y := Nat.div_mul_le_self y p
  have hhigh : y < y / p * p + p := Nat.lt_div_mul_add hp
  generalize y / p = q at hlow hhigh
  rcases Nat.even_or_odd' q with ⟨b, rfl | rfl⟩
  · rw [show 2 * b / 2 = b by omega, show b * (p * 2) = 2 * b * p by ring, if_pos hhigh,
      Nat.add_zero]
  · have hle : b * (p * 2) + p ≤ y := (show _ = (2 * b + 1) * p by ring).trans_le hlow
    rw [show (2 * b + 1) / 2 = b by omega, if_neg (not_lt.2 hle)]
    ring

/-- **One round of the search**: `bitLo U t c` is `bitLo U (t + 1) c`, plus `2^t` unless
`c < bitLo U (t + 1) c + 2^t`. -/
theorem bitLo_step {U c : ℤ} (h : -(2 * U) ≤ c) (t : ℕ) :
    bitLo U t c = bitLo U (t + 1) c + 2 ^ t * (1 - flag (c < bitLo U (t + 1) c + 2 ^ t)) := by
  have hy : ((c + 2 * U).toNat : ℤ) = c + 2 * U := Int.toNat_of_nonneg (by linarith)
  have hstep := div_mul_pow_step (c + 2 * U).toNat t
  have hpow : ((2 ^ t : ℕ) : ℤ) = 2 ^ t := by push_cast; rfl
  simp only [bitLo, hstep]
  generalize (c + 2 * U).toNat = y at hy
  generalize y / 2 ^ (t + 1) * 2 ^ (t + 1) = z
  rw [← hpow]
  generalize 2 ^ t = p
  -- With `y = c + 2U` the question is whether `y < z + 2^t`.
  split_ifs with hlt
  · rw [flag_of (by omega)]
    push_cast
    ring
  · rw [flag_of_not (by omega)]
    push_cast
    ring

end ThreeSumApsp.Spec

end
end

section

/-!
# Finding a negative triangle by halving

[VW18, Lemma 4.1], one of the reductions behind Theorem 21(b): an algorithm that
decides whether a graph has a negative triangle also finds one.  The search keeps three offsets and
a side length `h` such that the `h × h × h` sub-instance at these offsets has a negative triangle
(`NegAt`), and replaces `h` by `⌈h/2⌉`.

* The sub-instance is an instance of its own, made of three blocks of the matrices (`subMat`,
  `hasNegativeTriangle_subMat_iff`), so the decision algorithm can be asked about it.
* Each of the three ranges `[o, o + h)` is covered by its two halves `[o, o + ⌈h/2⌉)` and
  `[o + h - ⌈h/2⌉, o + h)`, which overlap in one place if `h` is odd.  So one of the eight triples
  of halves (`octants`) has a negative triangle (`NegAt.split`).
* At side length 1 the sub-instance is the triangle (`NegAt.triangle`).
* The side lengths `⌈n/2⌉, ⌈⌈n/2⌉/2⌉, …, 1` that the search goes through (`halvingChain`) add up to
  at most `2n` (`sum_halvingChain_le`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Sub-instances -/

/-- The sub-instance on the vertices `a0 + a`, `b0 + b`, `c0 + c` with `a, b, c < h` has a negative
triangle. -/
def NegAt (n : ℕ) (AB BC AC : List ℤ) (a0 b0 c0 h : ℕ) : Prop :=
  ∃ a < h, ∃ b < h, ∃ c < h,
    entry n AB (a0 + a) (b0 + b) + entry n BC (b0 + b) (c0 + c) +
      entry n AC (a0 + a) (c0 + c) < 0

/-- A negative triangle of an instance read from three lists, with the vertices as numbers. -/
private theorem hasNegativeTriangle_triOf_iff (h : ℕ) (AB BC AC : List ℤ) :
    (triOf h AB BC AC).HasNegativeTriangle ↔ ∃ a < h, ∃ b < h, ∃ c < h,
      entry h AB a b + entry h BC b c + entry h AC a c < 0 :=
  ⟨fun ⟨a, b, c, hS⟩ => ⟨a, a.2, b, b.2, c, c.2, hS⟩,
    fun ⟨a, ha, b, hb, c, hc, hS⟩ => ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, hS⟩⟩

/-- The instance made of the three blocks has a negative triangle if and only if the sub-instance
has one. -/
theorem hasNegativeTriangle_subMat_iff (n : ℕ) (AB BC AC : List ℤ) (a0 b0 c0 h : ℕ) :
    (triOf h (subMat n h a0 b0 AB) (subMat n h b0 c0 BC)
      (subMat n h a0 c0 AC)).HasNegativeTriangle ↔ NegAt n AB BC AC a0 b0 c0 h := by
  rw [hasNegativeTriangle_triOf_iff, NegAt]
  constructor <;> rintro ⟨a, ha, b, hb, c, hc, hS⟩ <;> refine ⟨a, ha, b, hb, c, hc, ?_⟩ <;>
    simpa only [entry_subMat ha hb, entry_subMat hb hc, entry_subMat ha hc] using hS

/-- The whole instance is the sub-instance at the offsets 0 with side `n`. -/
theorem hasNegativeTriangle_iff_negAt (n : ℕ) (AB BC AC : List ℤ) :
    (triOf n AB BC AC).HasNegativeTriangle ↔ NegAt n AB BC AC 0 0 0 n := by
  simp only [hasNegativeTriangle_triOf_iff, NegAt, Nat.zero_add]

/-- A sub-instance of side 1 that has a negative triangle is a negative triangle. -/
theorem NegAt.triangle {n : ℕ} {AB BC AC : List ℤ} {a0 b0 c0 : ℕ}
    (h : NegAt n AB BC AC a0 b0 c0 1) (ha : a0 < n) (hb : b0 < n) (hc : c0 < n) :
    (triOf n AB BC AC).S ⟨a0, ha⟩ ⟨b0, hb⟩ ⟨c0, hc⟩ < 0 := by
  obtain ⟨a, ha', b, hb', c, hc', hS⟩ := h
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 0 := by omega
  obtain rfl : c = 0 := by omega
  simpa only [TriangleInstance.S, triOf, Nat.add_zero] using hS

/-! ## The step of the search -/

/-- The eight triples of halves: 0 stands for the lower half of a range and 1 for the upper
half. -/
def octants : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]

/-- The entries of an octant are 0 or 1. -/
theorem le_one_of_mem_octants {t : ℕ × ℕ × ℕ} (ht : t ∈ octants) :
    t.1 ≤ 1 ∧ t.2.1 ≤ 1 ∧ t.2.2 ≤ 1 := by
  simp only [octants, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- A number below `h` lies in the lower or in the upper half of `[0, h)`. -/
private theorem exists_half {h h' a : ℕ} (ha : a < h) (hle : h' ≤ h) (hhalf : h ≤ 2 * h') :
    ∃ x a', (x = 0 ∨ x = 1) ∧ a' < h' ∧ a = x * (h - h') + a' := by
  by_cases hlow : a < h'
  · exact ⟨0, a, Or.inl rfl, hlow, by simp⟩
  · exact ⟨1, a - (h - h'), Or.inr rfl, by omega, by omega⟩

/-- **The step of the search.**  If the sub-instance of side `h` has a negative triangle and
`h/2 ≤ h' ≤ h`, then so has one of the eight sub-instances of side `h'` made of lower and upper
halves. -/
theorem NegAt.split {n : ℕ} {AB BC AC : List ℤ} {a0 b0 c0 h h' : ℕ}
    (hn : NegAt n AB BC AC a0 b0 c0 h) (hle : h' ≤ h) (hhalf : h ≤ 2 * h') :
    ∃ t ∈ octants, NegAt n AB BC AC (a0 + t.1 * (h - h')) (b0 + t.2.1 * (h - h'))
      (c0 + t.2.2 * (h - h')) h' := by
  obtain ⟨a, ha, b, hb, c, hc, hS⟩ := hn
  obtain ⟨x, a', hx, ha', rfl⟩ := exists_half ha hle hhalf
  obtain ⟨y, b', hy, hb', rfl⟩ := exists_half hb hle hhalf
  obtain ⟨z, c', hz, hc', rfl⟩ := exists_half hc hle hhalf
  refine ⟨(x, y, z), ?_, a', ha', b', hb', c', hc', ?_⟩
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      simp [octants]
  · simpa only [Nat.add_assoc] using hS

/-! ## The chain of side lengths -/

/-- The side lengths after `n`: `⌈n/2⌉`, then `⌈⌈n/2⌉/2⌉`, and so on down to 1.  Empty for `n ≤ 1`.
-/
def halvingChain (n : ℕ) : List ℕ :=
  if 2 ≤ n then (n + 1) / 2 :: halvingChain ((n + 1) / 2) else []
termination_by n
decreasing_by omega

/-- The chain is empty for `n ≤ 1`. -/
theorem halvingChain_of_lt {n : ℕ} (h : n < 2) : halvingChain n = [] := by
  rw [halvingChain, if_neg (by omega)]

/-- The chain starts with `⌈n/2⌉` for `n ≥ 2`. -/
theorem halvingChain_of_le {n : ℕ} (h : 2 ≤ n) :
    halvingChain n = (n + 1) / 2 :: halvingChain ((n + 1) / 2) := by
  rw [halvingChain, if_pos h]

/-- Every side length of the chain is at least 1 and smaller than `n`. -/
theorem bounds_of_mem_halvingChain {n h : ℕ} (hh : h ∈ halvingChain n) : 1 ≤ h ∧ h < n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : 2 ≤ n
    · rw [halvingChain_of_le hn, List.mem_cons] at hh
      rcases hh with rfl | hh
      · omega
      · have := ih _ (by omega) hh
        omega
    · rw [halvingChain_of_lt (by omega)] at hh
      exact absurd hh List.not_mem_nil

/-- The side lengths of the chain add up to at most `2n` (to at most `2n - 2`, for `n ≥ 1`). -/
theorem sum_halvingChain_le (n : ℕ) : (halvingChain n).sum ≤ 2 * n := by
  suffices h : ∀ n, 1 ≤ n → (halvingChain n).sum + 2 ≤ 2 * n by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [halvingChain_of_lt]
    · exact (Nat.le_add_right _ 2).trans (h n hn)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1
    by_cases hn : 2 ≤ n
    · -- With `m = ⌈n/2⌉` the sum is `m` plus at most `2m - 2`, and `3m ≤ 2n` for `n ≥ 2`.
      have hrest := ih ((n + 1) / 2) (by omega) (by omega)
      rw [halvingChain_of_le hn, List.sum_cons]
      omega
    · rw [halvingChain_of_lt (by omega), List.sum_nil]
      omega

end ThreeSumApsp.Spec

end
end

section

@[expose] public section


namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

open scoped BigOperators

namespace MatrixMultiplication.Foundation

abbrev Tensor (K X Y Z : Type*) := X → Y → Z → K

namespace Tensor

section Algebra

variable {K X Y Z X' Y' Z' : Type*} [CommSemiring K]

def rankOne (a : X → K) (b : Y → K) (c : Z → K) : Tensor K X Y Z :=
  fun x y z => a x * b y * c z

def RankAtMost (T : Tensor K X Y Z) (r : ℕ) : Prop :=
  ∃ (a : Fin r → X → K) (b : Fin r → Y → K) (c : Fin r → Z → K),
    T = fun x y z => ∑ i, rankOne (a i) (b i) (c i) x y z

def restrict [Fintype X] [Fintype Y] [Fintype Z]
    (A : X' → X → K) (B : Y' → Y → K) (C : Z' → Z → K)
    (T : Tensor K X Y Z) : Tensor K X' Y' Z' :=
  fun x' y' z' => ∑ x, ∑ y, ∑ z,
    A x' x * B y' y * C z' z * T x y z


def product {U V W : Type*} (T : Tensor K X Y Z) (S : Tensor K U V W) :
    Tensor K (X × U) (Y × V) (Z × W) :=
  fun x y z => T x.1 y.1 z.1 * S x.2 y.2 z.2

def directSum {ι : Type*} [DecidableEq ι] (T : ι → Tensor K X Y Z) :
    Tensor K (ι × X) (ι × Y) (ι × Z) :=
  fun x y z => if x.1 = y.1 ∧ x.1 = z.1 then T x.1 x.2 y.2 z.2 else 0


@[simp] theorem directSum_matching {ι : Type*} [DecidableEq ι]
    (T : ι → Tensor K X Y Z) (i : ι) (x : X) (y : Y) (z : Z) :
    directSum T (i, x) (i, y) (i, z) = T i x y z := by
  simp [directSum]


@[simp] theorem rankAtMost_zero : RankAtMost (0 : Tensor K X Y Z) 0 := by
  refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
  funext x y z
  simp


theorem RankAtMost.map {L : Type*} [CommSemiring L]
    (f : K →+* L) {T : Tensor K X Y Z} {r : ℕ} (h : RankAtMost T r) :
    RankAtMost (fun x y z => f (T x y z)) r := by
  rcases h with ⟨a, b, c, rfl⟩
  refine ⟨fun i x => f (a i x), fun i y => f (b i y), fun i z => f (c i z), ?_⟩
  funext x y z
  simp [rankOne]


theorem rankAtMost_sum_rankOne {ι : Type*} [Fintype ι]
    (a : ι → X → K) (b : ι → Y → K) (c : ι → Z → K) :
    RankAtMost (fun x y z => ∑ i, rankOne (a i) (b i) (c i) x y z)
      (Fintype.card ι) := by
  classical
  refine ⟨fun i => a ((Fintype.equivFin ι).symm i),
    fun i => b ((Fintype.equivFin ι).symm i),
    fun i => c ((Fintype.equivFin ι).symm i), ?_⟩
  funext x y z
  exact ((Fintype.equivFin ι).symm.sum_comp
    (fun i => rankOne (a i) (b i) (c i) x y z)).symm



variable [Fintype X] [Fintype Y] [Fintype Z]




end Algebra

section Pullback
variable {K X Y Z X' Y' Z' : Type*} [CommSemiring K]

def pullback (fx : X' → X) (fy : Y' → Y) (fz : Z' → Z)
    (T : Tensor K X Y Z) : Tensor K X' Y' Z' :=
  fun x y z => T (fx x) (fy y) (fz z)



end Pullback

section ComplexTopology

variable {X Y Z X' Y' Z' : Type*}











end ComplexTopology

end Tensor
end MatrixMultiplication.Foundation

end OAI

end
end

section

@[expose] public section


/-!
# The independent diagonals in the permutation stretch

Write the sites as a common site `u` and two families `B`, `C`. The other sites
carry one-dimensional spaces. We keep the coordinates at *each* site of each
family. A tagged permutation acts on the power factors at all sites of `C`.
A local map at `u` reads the tag chosen for a pair of words and completes the
permutation of the private `C` tensor. This yields equation `doubling-independent`.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open scoped BigOperators Classical
open MatrixMultiplication.Foundation

section

variable {K B C : Type*} [CommSemiring K]

/-- An ordinary restriction, with a separate matrix at every site of `B` and `C`. -/
def SiteRestriction [Fintype B] [Fintype C]
    {U U' : Type*} {X X' : B → Type*} {Y Y' : C → Type*}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    (target : Tensor K U' (∀ b, X' b) (∀ c, Y' c))
    (source : Tensor K U (∀ b, X b) (∀ c, Y c)) : Prop :=
  ∃ (A : U' → U → K) (L : ∀ b, X' b → X b → K) (R : ∀ c, Y' c → Y c → K),
    target = Tensor.restrict A (fun x' x => ∏ b, L b (x' b) (x b))
      (fun y' y => ∏ c, R c (y' c) (y c)) source


namespace PermutationStretch

variable {M R W Tag UB UC : Type*} {X : B → Type*} {Y : C → Type*}



/-- A common diagonal on the center and every site of one side of the book. -/
noncomputable def diagonalCoeff (w : W) (x : B → W) : K := by
  classical
  exact if ∀ b, x b = w then 1 else 0







end PermutationStretch
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Log prices on tensor coefficients at the sites of the stretch

An evaluation on restriction classes can be read on any finite set of local
coordinates. We record the monotonicity and finite ordinary-sum laws of this
coordinate evaluation for use in selecting one common summand.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

/-- The coordinate evaluation of a price on the sites `u`, `B`, `C`. The
ordinary-sum coefficient is the log price of a binary diagonal on these sites.
At the zero tensor the conventional extension of a nonnegative log price is zero. -/
structure SitePriceEval (K : Type*) [CommSemiring K] (B C : Type) [Fintype B] [Fintype C] where
  value : {U : Type} → {X : B → Type} → {Y : C → Type} → [Fintype U] →
    [∀ b, Fintype (X b)] → [∀ c, Fintype (Y c)] → Tensor K U (∀ b, X b) (∀ c, Y c) → ℝ
  mono : ∀ {U U' : Type} {X X' : B → Type} {Y Y' : C → Type}
    [Fintype U] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]
    [Fintype U'] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y' c)]
    {T : Tensor K U (∀ b, X b) (∀ c, Y c)} {T' : Tensor K U' (∀ b, X' b) (∀ c, Y' c)},
    SiteRestriction T' T → value T' ≤ value T


end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # The two upper restrictions for permutation stretch

Tensor coordinates are ordered as the common site, the sites of `B`, and the sites
of `C`. A tag selects a permutation of the tensor factors. For the first restriction
each site of `C` reads its own copy of the tag. For the collapsed placements the maps
act on one grouped site. Distinct tags with the same reordered sequence come from a
single copy of that product tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

namespace PermutationControl

open MatrixMultiplication.Foundation
open scoped BigOperators Classical

noncomputable section

variable {K U B C Tag : Type*} [CommSemiring K]

/-- Coefficients of the tagged sum `𝓟(T)`, with the tag in the first slot. -/
def tagged (readC : Tag → C → C) (T : Tensor K U B C) :
    Tensor K (Tag × U) B C :=
  fun x b c => T x.2 b (readC x.1 c)


section LocalControl

variable {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (V i)] [Fintype Tag] [Fintype U] [Fintype B]




end LocalControl


/-- When `u,C` are grouped, the entire tagged sum is one linear map on that site. -/
def groupedCMap (readC : Tag → C → C) :
    ((U × C) → K) →ₗ[K] (((Tag × U) × C) → K) where
  toFun v := fun x => v (x.1.2, readC x.1.1 x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tagged_groupedC (readC : Tag → C → C) (T : Tensor K U B C) (b : B) :
    (fun x : (Tag × U) × C => tagged readC T x.1 b x.2) =
      groupedCMap readC (fun x => T x.1 b x.2) := rfl

section Product

variable {J L H I : Type*} [Fintype J] {X : H → Type*} {Y : I → Type*}










end Product
end
end PermutationControl

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Pricing the independent diagonals

The common target and the restriction produced by the permutation stretch factor
into private tensors and diagonals. All changes in the order of coordinates
take place separately at each original site.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

open MatrixMultiplication.Foundation
open scoped Classical BigOperators

section

variable {K : Type*} [Field K] {B C : Type} [Fintype B] [Fintype C]

namespace SitePriceEval

/-- Sitewise tensor product in the common-site/two-family coordinates. -/
def splitProduct {U V : Type} {X X' : B → Type} {Y Y' : C → Type}
    (A : Tensor K U (∀ b, X b) (∀ c, Y c)) (S : Tensor K V (∀ b, X' b) (∀ c, Y' c)) :
    Tensor K (U × V) (∀ b, X b × X' b) (∀ c, Y c × Y' c) :=
  fun u x y => A u.1 (fun b => (x b).1) (fun c => (y c).1) *
    S u.2 (fun b => (x b).2) (fun c => (y c).2)

/-- Additivity of log price on binary products of nonzero tensors. -/
def BinaryProductAdditive (p : SitePriceEval K B C) : Prop :=
  ∀ {U V : Type} {X X' : B → Type} {Y Y' : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ b, Fintype (X' b)] [∀ c, Fintype (Y c)] [∀ c, Fintype (Y' c)]
    (A : Tensor K U (∀ b, X b) (∀ c, Y c)) (S : Tensor K V (∀ b, X' b) (∀ c, Y' c)),
    A ≠ 0 → S ≠ 0 → p.value (splitProduct A S) = p.value A + p.value S



end SitePriceEval

namespace PermutationStretch

variable {R W M UB UC : Type} {X : B → Type} {Y : C → Type}
















variable [Fintype UB] [Fintype UC] [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]








end PermutationStretch
end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


namespace OAI

/-! Finite coefficient tensors and their algebraic transformations. -/

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

variable {K X Y Z U V W : Type*} [CommSemiring K]

def diagonal (ι : Type*) [DecidableEq ι] : Tensor K ι ι ι :=
  fun i j k => if i = j ∧ i = k then 1 else 0





end Tensor
end MatrixMultiplication.Foundation

end OAI

end
end

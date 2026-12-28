module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Subadditive
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.NNReal.Basic
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Zorn
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public meta import Submission.M4
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeroen Zuiddam
-/

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/- Vendored from https://github.com/harfe/fixed-point-theorems-lean4 (FixedPointTheorems/cubical_sperner_prep.lean)
   commit 770940ddf9878cf61952ed53d910b92bca841838. License: MIT, Copyright (c) 2026 harfe (see HarfeFP/LICENSE). -/

/- Vendored from https://github.com/harfe/fixed-point-theorems-lean4 (FixedPointTheorems/convex_homeos.lean)
   commit 770940ddf9878cf61952ed53d910b92bca841838. License: MIT, Copyright (c) 2026 harfe (see HarfeFP/LICENSE). -/

-- Base copy of `ModA1sIncPackets` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1sIncPackets` itself is unchanged.

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

/-!
# Strassen Preorders

This file defines Strassen preorders on commutative semirings, following
Strassen (1988) "The asymptotic spectrum of tensors".

## Main Definitions

* `StrassenPreorder` - A preorder on a semiring compatible with the semiring structure
* `AsympRel` - The asymptotic preorder derived from a Strassen preorder

## References

* Strassen (1988), The asymptotic spectrum of tensors
-/

namespace AsymptoticSpectrumDuality

open scoped NNReal

variable {S : Type*}

/-! ### Strassen Preorders -/

/-- A Strassen preorder on a commutative semiring S (with ℕ ⊆ S via the natural map)
    is a preorder satisfying three conditions:
    1. Compatibility with ℕ: n ≤ m in ℕ iff n ≤ m in S
    2. Monotonicity: a ≤ b and c ≤ d implies a+c ≤ b+d and ac ≤ bd
    3. Archimedean: for all a,b with b ≠ 0, there exists r ∈ ℕ with a ≤ r·b -/
structure StrassenPreorder (S : Type*) [CommSemiring S] where
  /-- The underlying relation -/
  rel : S → S → Prop
  /-- Reflexivity -/
  refl : ∀ a, rel a a
  /-- Transitivity -/
  trans : ∀ a b c, rel a b → rel b c → rel a c
  /-- Zero is least -/
  zero_le : ∀ a, rel 0 a
  /-- Compatibility with natural numbers -/
  nat_compat : ∀ n m : ℕ, n ≤ m ↔ rel (n : S) (m : S)
  /-- Monotonicity under addition -/
  add_mono : ∀ a b s, rel a b → rel (a + s) (b + s)
  /-- Monotonicity under multiplication -/
  mul_mono : ∀ a b s, rel a b → rel (a * s) (b * s)
  /-- Archimedean property -/
  archimedean : ∀ a b, b ≠ 0 → ∃ r : ℕ, rel a (r * b)

namespace StrassenPreorder

variable [CommSemiring S] (p : StrassenPreorder S)


/-- Addition is monotone in both arguments -/
theorem add_mono_both {a b c d : S} (hab : p.rel a b) (hcd : p.rel c d) :
    p.rel (a + c) (b + d) := by
  have h1 : p.rel (a + c) (b + c) := p.add_mono a b c hab
  have h2 : p.rel (b + c) (b + d) := by
    rw [add_comm b c, add_comm b d]
    exact p.add_mono c d b hcd
  exact p.trans _ _ _ h1 h2

/-- Multiplication is monotone in both arguments -/
theorem mul_mono_both {a b c d : S} (hab : p.rel a b) (hcd : p.rel c d) :
    p.rel (a * c) (b * d) := by
  have h1 : p.rel (a * c) (b * c) := p.mul_mono a b c hab
  have h2 : p.rel (b * c) (b * d) := by
    rw [mul_comm b c, mul_comm b d]
    exact p.mul_mono c d b hcd
  exact p.trans _ _ _ h1 h2

/-- Natural number scalar multiplication is monotone -/
theorem nsmul_mono {a b : S} (n : ℕ) (hab : p.rel a b) : p.rel (n • a) (n • b) := by
  induction n with
  | zero => simp only [zero_smul]; exact p.refl 0
  | succ n ih =>
    simp only [succ_nsmul]
    exact p.add_mono_both ih hab

/-- Power is monotone -/
theorem pow_mono {a b : S} (n : ℕ) (hab : p.rel a b) : p.rel (a ^ n) (b ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact p.refl 1
  | succ n ih =>
    simp only [pow_succ]
    exact p.mul_mono_both ih hab

/-- One is not less than or equal to zero -/
theorem not_rel_one_zero : ¬ p.rel 1 0 := by
  intro h
  have hnat : (1 : ℕ) ≤ 0 := (p.nat_compat 1 0).mpr (by simp only [Nat.cast_one, Nat.cast_zero, h])
  omega

end StrassenPreorder

/-! ### Asymptotic Preorder -/

/-- The asymptotic relation: a ≲ b if there exists a sequence (xₙ) with
    inf_{n≥1} xₙ^(1/n) = 1 such that aⁿ ≤ bⁿ · xₙ for all n ≥ 1.

    Following Strassen (1988). By Fekete's lemma, for submultiplicative sequences
    (x_{n+m} ≤ x_n · x_m), we have inf = lim. The witnesses are submultiplicative
    since a^{n+m} ≤ b^{n+m} · x_n · x_m follows from the individual bounds. -/
def AsympRel [CommSemiring S] (p : StrassenPreorder S) (a b : S) : Prop :=
  ∃ x : ℕ → ℕ, (∀ n, n ≥ 1 → p.rel (a ^ n) ((b ^ n) * (x n))) ∧
    sInf ((fun n => (x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) = 1

namespace AsympRel

variable [CommSemiring S] {p : StrassenPreorder S}

/-- The asymptotic relation is reflexive -/
theorem refl (a : S) : AsympRel p a a := by
  use fun _ => 1
  constructor
  · intro n _
    simp only [Nat.cast_one, mul_one]
    exact p.refl _
  · -- sInf of constant 1 sequence is 1
    have himg : (fun n : ℕ => ((1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n} = {1} := by
      ext x
      simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, _, rfl⟩
        simp only [Nat.cast_one, Real.one_rpow]
      · intro hx
        exact ⟨1, Nat.le_refl 1, by simp [hx]⟩
    rw [himg]
    exact csInf_singleton 1

/-- If a ≤ b then a ≲ b -/
theorem of_le {a b : S} (hab : p.rel a b) : AsympRel p a b := by
  use fun _ => 1
  constructor
  · intro n _
    simp only [Nat.cast_one, mul_one]
    exact p.pow_mono n hab
  · -- sInf of constant 1 sequence is 1
    have himg : (fun n : ℕ => ((1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n} = {1} := by
      ext x
      simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, _, rfl⟩
        simp only [Nat.cast_one, Real.one_rpow]
      · intro hx
        exact ⟨1, Nat.le_refl 1, by simp [hx]⟩
    rw [himg]
    exact csInf_singleton 1

end AsympRel

/-! ### Submultiplicative Closure -/

/-- The submultiplicative closure of x : ℕ → ℕ.
    For n ≥ 1: y_n = min over all compositions k₁+...+kₘ=n of ∏ x_{kᵢ}.
    Defined recursively: y_n = min(x_n, min_{1≤k<n} y_k * y_{n-k}).

    Key properties (proved below):
    - y is submultiplicative: y_{n+m} ≤ y_n * y_m
    - y ≤ x pointwise: y_n ≤ x_n
    - If p.rel (a^n) (b^n * x_n), then p.rel (a^n) (b^n * y_n) -/
def submultClosure (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => x 1
  | n + 2 =>
    -- For n+2, compute min of x(n+2) and min over k=1,...,n+1 of y_k * y_{n+2-k}
    -- Use Fin to carry the bound k < n+1
    min (x (n + 2))
      ((Finset.univ : Finset (Fin (n + 1))).inf'
        ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_univ _⟩
        (fun k : Fin (n + 1) =>
          submultClosure x (k.val + 1) * submultClosure x (n + 1 - k.val)))
  termination_by n => n
  decreasing_by all_goals omega

@[simp] theorem submultClosure_zero (x : ℕ → ℕ) : submultClosure x 0 = 1 := by
  unfold submultClosure; rfl
@[simp] theorem submultClosure_one (x : ℕ → ℕ) : submultClosure x 1 = x 1 := by
  unfold submultClosure; rfl

/-- Helper: The inf' in submultClosure x 2 equals x 1 * x 1 -/
private theorem submultClosure_two_inf' (x : ℕ → ℕ) :
    (Finset.univ : Finset (Fin 1)).inf' ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩
      (fun k : Fin 1 => submultClosure x (k.val + 1) * submultClosure x (1 - k.val)) =
      x 1 * x 1 := by
  -- Fin 1 has exactly one element: 0
  have huniv : (Finset.univ : Finset (Fin 1)) = {⟨0, Nat.zero_lt_one⟩} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Fin.mk.injEq, true_iff]
    omega
  simp only [huniv, Finset.inf'_singleton, zero_add, Nat.sub_zero, submultClosure_one]

/-- The submultiplicative closure is submultiplicative -/
theorem submultClosure_submult (x : ℕ → ℕ) :
    ∀ n m, n ≥ 1 → m ≥ 1 → submultClosure x (n + m) ≤ submultClosure x n * submultClosure x m := by
  intro n m hn hm
  -- The key: submultClosure x n * submultClosure x m is one of the candidates in the min
  -- when computing submultClosure x (n+m). The partition at index k = n-1 gives this product.
  -- Case split on n and m to handle the definition's structure
  match n, m with
  | 1, 1 =>
    -- submultClosure x 2 = min(x 2, x 1 * x 1)
    -- submultClosure x 1 * submultClosure x 1 = x 1 * x 1
    simp only [submultClosure_one]
    conv_lhs => unfold submultClosure
    rw [submultClosure_two_inf']
    exact min_le_right (x 2) (x 1 * x 1)
  | 1, m + 2 =>
    -- submultClosure x (m+3) = min(x(m+3), inf'_{Fin(m+2)} f)
    -- At k=0: submultClosure x 1 * submultClosure x (m+2)
    have hLHS : submultClosure x (1 + (m + 2)) = submultClosure x (m + 3) := by ring_nf
    simp only [hLHS, submultClosure_one]
    conv_lhs => unfold submultClosure
    apply le_trans (min_le_right _ _)
    have hmem : (⟨0, Nat.zero_lt_succ (m + 1)⟩ : Fin (m + 2)) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.inf'_le (s := Finset.univ) (f :=
      fun k : Fin (m + 2) => submultClosure x (k.val + 1) *
        submultClosure x (m + 1 + 1 - k.val)) hmem
    simp only [show (m + 1 + 1 : ℕ) - 0 = m + 2 from by omega, zero_add, submultClosure_one] at hle
    exact hle
  | n + 2, 1 =>
    -- submultClosure x (n+3) = min(x(n+3), inf'_{Fin(n+2)} f)
    -- At k=n+1: submultClosure x (n+2) * submultClosure x 1
    have hLHS : submultClosure x (n + 2 + 1) = submultClosure x (n + 3) := by ring_nf
    simp only [hLHS, submultClosure_one, mul_comm]
    conv_lhs => unfold submultClosure
    apply le_trans (min_le_right _ _)
    -- The definition unfolds to Fin (n + 2) with indices (k + 1) and (n + 1 + 1 - k)
    -- At k = n + 1: get submultClosure x (n + 2) * submultClosure x 1
    have hmem : (⟨n + 1, by omega⟩ : Fin (n + 2)) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.inf'_le (s := Finset.univ) (f :=
      fun k : Fin (n + 2) => submultClosure x (k.val + 1) *
        submultClosure x (n + 1 + 1 - k.val)) hmem
    simp only [show n + 1 + 1 - (n + 1) = 1 from by omega, submultClosure_one,
      show (n + 1 : ℕ) + 1 = n + 2 from by omega] at hle
    calc (Finset.univ.inf' _ fun k : Fin (n + 2) =>
            submultClosure x (k.val + 1) * submultClosure x (n + 1 + 1 - k.val))
        ≤ submultClosure x (n + 2) * x 1 := hle
      _ = x 1 * submultClosure x (n + 2) := mul_comm _ _
  | n + 2, m + 2 =>
    -- submultClosure x (n+m+4) = min(x(n+m+4), inf'_{Fin(n+m+3)} f)
    -- At k=n+1: submultClosure x (n+2) * submultClosure x (m+2)
    have hLHS : submultClosure x (n + 2 + (m + 2)) = submultClosure x (n + m + 4) := by ring_nf
    rw [hLHS]
    conv_lhs => unfold submultClosure
    apply le_trans (min_le_right _ _)
    have hk : n + 1 < n + m + 3 := by omega
    have hmem : (⟨n + 1, hk⟩ : Fin (n + m + 3)) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.inf'_le (s := Finset.univ) (f :=
      fun k : Fin (n + m + 3) => submultClosure x (k.val + 1) *
        submultClosure x (n + m + 2 + 1 - k.val)) hmem
    simp only [show (n + 1 : ℕ) + 1 = n + 2 from by omega,
      show n + m + 2 + 1 - (n + 1) = m + 2 from by omega] at hle
    exact hle

/-- The submultiplicative closure is at most x -/
theorem submultClosure_le (x : ℕ → ℕ) : ∀ n, n ≥ 1 → submultClosure x n ≤ x n := by
  intro n hn
  match n with
  | 1 => simp only [submultClosure_one, le_refl]
  | n + 2 =>
    -- submultClosure x (n+2) = min(x(n+2), ...)
    unfold submultClosure
    exact min_le_left _ _

/-- The bound holds for submultiplicative closure when it holds for x -/
theorem submultClosure_bound [CommSemiring S] (p : StrassenPreorder S) (a b : S) (x : ℕ → ℕ)
    (hx_rel : ∀ n, n ≥ 1 → p.rel (a ^ n) (b ^ n * x n)) :
    ∀ n, n ≥ 1 → p.rel (a ^ n) (b ^ n * submultClosure x n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n with
    | 1 =>
      -- submultClosure x 1 = x 1
      simp only [submultClosure_one]
      exact hx_rel 1 hn
    | n + 2 =>
      -- submultClosure x (n+2) = min(x(n+2), inf' ...)
      -- Either equals x(n+2) or some product
      unfold submultClosure
      -- The min is ≤ both arguments, so submultClosure x (n+2) ≤ x (n+2)
      -- and submultClosure x (n+2) ≤ some product
      -- We show the bound holds for EACH candidate, so it holds for their min
      -- Since min c₁ c₂ = c₁ or c₂, and we have bounds for both, we're done.
      -- The key: submultClosure ≤ x, so p.rel ... (submultClosure) follows from p.rel ... (x)
      -- via nat_compat and transitivity
      have hsub_le := submultClosure_le x (n + 2) (by omega : n + 2 ≥ 1)
      have hx_bound := hx_rel (n + 2) (by omega : n + 2 ≥ 1)
      -- From hsub_le : submultClosure x (n + 2) ≤ x (n + 2)
      -- Get p.rel (submultClosure x (n + 2)) (x (n + 2))
      have hnat := (p.nat_compat (submultClosure x (n + 2)) (x (n + 2))).mp hsub_le
      -- Get p.rel (b^(n+2) * submultClosure x (n + 2)) (b^(n+2) * x (n + 2))
      have hmul := p.mul_mono _ _ (b ^ (n + 2)) hnat
      simp only [mul_comm] at hmul
      -- Now chain: a^(n+2) ≤ b^(n+2) * x(n+2) ≤ ... wait, wrong direction
      -- We have: p.rel (b^n * submultClosure) (b^n * x) and p.rel (a^n) (b^n * x)
      -- We need p.rel (a^n) (b^n * submultClosure)
      -- This requires p.rel (b^n * submultClosure) (b^n * x) in the OPPOSITE direction
      -- or we need a different approach

      -- CORRECT APPROACH: submultClosure x (n+2) equals min(x(n+2), inf ...)
      -- Case 1: If min chooses x(n+2), use hx_rel directly (but rewriting submultClosure)
      -- Case 2: If min chooses inf ..., use induction on the product

      -- Since we can't case split on which min is taken, we use that
      -- submultClosure ≤ x means the bound for x implies the bound for submultClosure
      -- Hmm, but that's still the wrong direction.

      -- Actually, we need to prove this by induction on the structure,
      -- showing each candidate satisfies the bound, and the closure is one of them.
      -- The key lemma is: if p.rel a c for all candidates c, and y = min of candidates,
      -- then y is one of the candidates, so p.rel a y.

      -- Let's use that min a b ∈ {a, b}, and show the bound for each:
      by_cases hcase : x (n + 2) ≤ (Finset.univ.inf' ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_univ _⟩
        (fun k : Fin (n + 1) => submultClosure x (k.val + 1) * submultClosure x (n + 1 - k.val)))
      · -- Case: min = x (n + 2)
        simp only [min_eq_left hcase]
        exact hx_rel (n + 2) (by omega)
      · -- Case: min = inf' ...
        push_neg at hcase
        simp only [min_eq_right (le_of_lt hcase)]
        -- The inf' is achieved at some k₀
        have hnonempty : (Finset.univ : Finset (Fin (n + 1))).Nonempty :=
          ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_univ _⟩
        obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_inf' hnonempty
          (fun k : Fin (n + 1) => submultClosure x (k.val + 1) * submultClosure x (n + 1 - k.val))
        -- Rewrite using hk_eq - the nonempty proofs are proof-irrelevant
        suffices h : p.rel (a ^ (n + 2)) (b ^ (n + 2) *
            ↑(submultClosure x (k.val + 1) * submultClosure x (n + 1 - k.val))) by
          convert h using 2
          simp only [← hk_eq]
        -- Need: p.rel (a ^ (n+2)) (b ^ (n+2) * (submultClosure x (k+1) * submultClosure x (n+1-k)))
        have hk1 : k.val + 1 ≥ 1 := by omega
        have hk2 : n + 1 - k.val ≥ 1 := by omega
        have hk1_lt : k.val + 1 < n + 2 := by omega
        have hk2_lt : n + 1 - k.val < n + 2 := by omega
        have h1 := ih (k.val + 1) hk1_lt hk1
        have h2 := ih (n + 1 - k.val) hk2_lt hk2
        -- h1: p.rel (a ^ (k+1)) (b ^ (k+1) * submultClosure x (k+1))
        -- h2: p.rel (a ^ (n+1-k)) (b ^ (n+1-k) * submultClosure x (n+1-k))
        -- Multiply: p.rel (a^(n+2)) (b^(n+2) * sc(k+1) * sc(n+1-k))
        have hmul1 := p.mul_mono _ _ (a ^ (n + 1 - k.val)) h1
        have hmul2 := p.mul_mono _ _ (b ^ (k.val + 1) * ↑(submultClosure x (k.val + 1))) h2
        -- hmul1: p.rel (a^(k+1) * a^(n+1-k)) ((b^(k+1) * sc(k+1)) * a^(n+1-k))
        -- hmul2: p.rel (a^(n+1-k) * (b^(k+1) * sc(k+1)))
        --              ((b^(n+1-k) * sc(n+1-k)) * (b^(k+1) * sc(k+1)))
        -- The RHS of hmul1 is (b^(k+1) * sc(k+1)) * a^(n+1-k)
        -- The LHS of hmul2 is a^(n+1-k) * (b^(k+1) * sc(k+1))
        -- These are equal by commutativity
        have heq_mid : b ^ (k.val + 1) * ↑(submultClosure x (k.val + 1)) * a ^ (n + 1 - k.val) =
            a ^ (n + 1 - k.val) * (b ^ (k.val + 1) * ↑(submultClosure x (k.val + 1))) := by ring
        have hchain := p.trans _ _ _ hmul1 (heq_mid ▸ hmul2)
        -- hchain: p.rel (a^(k+1) * a^(n+1-k)) ((b^(n+1-k) * sc(n+1-k)) * (b^(k+1) * sc(k+1)))
        -- Simplify to get b^(n+2) * (sc(k+1) * sc(n+1-k))
        have heq_lhs : a ^ (n + 2) = a ^ (k.val + 1) * a ^ (n + 1 - k.val) := by
          rw [← pow_add]; congr 1; omega
        have heq_rhs : b ^ (n + 1 - k.val) * ↑(submultClosure x (n + 1 - k.val)) *
            (b ^ (k.val + 1) * ↑(submultClosure x (k.val + 1))) =
            b ^ (n + 2) *
              (↑(submultClosure x (k.val + 1)) * ↑(submultClosure x (n + 1 - k.val))) := by
          have hpow : b ^ (n + 1 - k.val) * b ^ (k.val + 1) = b ^ (n + 2) := by
            rw [← pow_add]; congr 1; omega
          calc b ^ (n + 1 - k.val) * ↑(submultClosure x (n + 1 - k.val)) *
                  (b ^ (k.val + 1) * ↑(submultClosure x (k.val + 1)))
              = b ^ (n + 1 - k.val) * b ^ (k.val + 1) *
                  (↑(submultClosure x (n + 1 - k.val)) *
                   ↑(submultClosure x (k.val + 1))) := by ring
            _ = b ^ (n + 2) * (↑(submultClosure x (n + 1 - k.val)) *
                  ↑(submultClosure x (k.val + 1))) := by rw [hpow]
            _ = b ^ (n + 2) * (↑(submultClosure x (k.val + 1)) *
                  ↑(submultClosure x (n + 1 - k.val))) := by ring
        simp only [Nat.cast_mul]
        rw [heq_lhs, ← heq_rhs]
        exact hchain

/-- If x_n ≥ 1 for n ≥ 1, then submultClosure x_n ≥ 1 -/
theorem submultClosure_ge_one (x : ℕ → ℕ) (hx : ∀ n, n ≥ 1 → x n ≥ 1) :
    ∀ n, n ≥ 1 → submultClosure x n ≥ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n with
    | 1 => simp only [submultClosure_one]; exact hx 1 (le_refl 1)
    | n + 2 =>
      unfold submultClosure
      apply le_min
      · exact hx (n + 2) (by omega)
      · apply Finset.le_inf'
        intro k _
        have h1 : k.val + 1 ≥ 1 := by omega
        have h2 : n + 1 - k.val ≥ 1 := by omega
        have hk1 : k.val + 1 < n + 2 := by omega
        have hk2 : n + 1 - k.val < n + 2 := by omega
        exact one_le_mul (ih (k.val + 1) hk1 h1) (ih (n + 1 - k.val) hk2 h2)

/-- sInf of submultClosure ≤ sInf of x (since submultClosure ≤ x pointwise) -/
theorem submultClosure_sInf_le (x : ℕ → ℕ) (hx_ge1 : ∀ n, n ≥ 1 → x n ≥ 1) :
    sInf ((fun n => (submultClosure x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) ≤
    sInf ((fun n => (x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) := by
  let S := (fun n => (submultClosure x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}
  let T := (fun n => (x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}
  have hS_ne : S.Nonempty := ⟨_, 1, le_refl 1, rfl⟩
  have hT_ne : T.Nonempty := ⟨_, 1, le_refl 1, rfl⟩
  have hS_bdd : BddBelow S := by
    use 1
    intro z hz
    simp only [Set.mem_image, Set.mem_setOf_eq, S] at hz
    obtain ⟨n, hn, rfl⟩ := hz
    have := submultClosure_ge_one x hx_ge1 n hn
    have hn_pos : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
    calc 1 = 1 ^ (1 / (n : ℝ)) := by simp
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (Nat.one_le_cast.mpr this)
                (div_nonneg (by norm_num) (le_of_lt hn_pos))
  apply le_csInf hT_ne
  intro t ht
  simp only [Set.mem_image, Set.mem_setOf_eq, T] at ht
  obtain ⟨n, hn, rfl⟩ := ht
  have hs : (submultClosure x n : ℝ) ^ (1 / n : ℝ) ∈ S := ⟨n, hn, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
  calc sInf S ≤ (submultClosure x n : ℝ) ^ (1 / n : ℝ) := csInf_le hS_bdd hs
    _ ≤ (x n : ℝ) ^ (1 / n : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (submultClosure_le x n hn)) (div_nonneg (by norm_num) (le_of_lt hn_pos))

/-- Both infima are ≥ 1 (since values are ≥ 1) -/
theorem submultClosure_sInf_ge_one (x : ℕ → ℕ) (hx_ge1 : ∀ n, n ≥ 1 → x n ≥ 1) :
    1 ≤ sInf ((fun n => (submultClosure x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) := by
  have hne : ((fun n => (submultClosure x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}).Nonempty :=
    ⟨_, 1, le_refl 1, rfl⟩
  apply le_csInf hne
  intro z hz
  simp only [Set.mem_image, Set.mem_setOf_eq] at hz
  obtain ⟨n, hn, rfl⟩ := hz
  have := submultClosure_ge_one x hx_ge1 n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
  calc 1 = 1 ^ (1 / (n : ℝ)) := by simp
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) (Nat.one_le_cast.mpr this)
              (div_nonneg (by norm_num) (le_of_lt hn_pos))


/-- The key implication: sInf of x = 1 implies sInf of submultClosure = 1 -/
theorem submultClosure_sInf_eq_one_of (x : ℕ → ℕ) (hx_ge1 : ∀ n, n ≥ 1 → x n ≥ 1)
    (h : sInf ((fun n => (x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) = 1) :
    sInf ((fun n => (submultClosure x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) = 1 := by
  -- 1 ≤ sInf submult ≤ sInf x = 1, so sInf submult = 1
  have hle := submultClosure_sInf_le x hx_ge1
  have hge := submultClosure_sInf_ge_one x hx_ge1
  rw [h] at hle
  exact le_antisymm hle hge


/-! ### Fekete's Lemma and inf = lim equivalence -/

/-- Fekete's lemma (additive form): For subadditive sequences (x_{n+m} ≤ x_n + x_m),
    we have lim_{n→∞} x_n/n = inf_n x_n/n.

    Reference: Fekete (1923), Pólya-Szegő Problem 98. -/
theorem fekete_additive {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n)
    (hx_subadditive : ∀ n m, x (n + m) ≤ x n + x m) :
    Filter.Tendsto (fun n => x n / n) Filter.atTop
      (nhds (sInf ((fun n => x n / n) '' {n : ℕ | 1 ≤ n}))) := by
  -- Use mathlib's Subadditive.tendsto_lim (Fekete's lemma)
  have hsub : Subadditive x := hx_subadditive
  have hbdd : BddBelow (Set.range fun n => x n / n) := by
    refine ⟨0, fun y hy => ?_⟩
    obtain ⟨n, rfl⟩ := hy
    exact div_nonneg (hx_nonneg n) (Nat.cast_nonneg n)
  have htend := hsub.tendsto_lim hbdd
  -- Subadditive.lim is defined as sInf over Set.Ici 1, which equals our set
  convert htend using 2
  unfold Subadditive.lim
  congr 1

/-- Fekete's lemma (multiplicative form): For submultiplicative sequences (y_{n+m} ≤ y_n · y_m)
    with y_n ≥ 1, we have lim_{n→∞} y_n^{1/n} = inf_n y_n^{1/n}. -/
theorem fekete_multiplicative {y : ℕ → ℝ} (hy_ge1 : ∀ n, 1 ≤ y n)
    (hy_submult : ∀ n m, y (n + m) ≤ y n * y m) :
    Filter.Tendsto (fun n => (y n) ^ (1 / (n : ℝ))) Filter.atTop
      (nhds (sInf ((fun n => (y n) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}))) := by
  -- Apply additive Fekete to log(y_n)
  set x := fun n => Real.log (y n) with hx_def
  have hx_nonneg : ∀ n, 0 ≤ x n := fun n => Real.log_nonneg (hy_ge1 n)
  have hx_subadditive : ∀ n m, x (n + m) ≤ x n + x m := by
    intro n m
    calc x (n + m) = Real.log (y (n + m)) := rfl
      _ ≤ Real.log (y n * y m) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (hy_ge1 (n + m))) (hy_submult n m)
      _ = Real.log (y n) + Real.log (y m) :=
          Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos (hy_ge1 n)))
            (ne_of_gt (lt_of_lt_of_le one_pos (hy_ge1 m)))
      _ = x n + x m := rfl
  -- By additive Fekete: lim x_n/n = inf x_n/n
  have hfek := fekete_additive hx_nonneg hx_subadditive
  -- y_n^{1/n} = exp(log(y_n)/n) = exp(x_n/n)
  have heq : ∀ n : ℕ, n ≠ 0 → (y n) ^ (1 / (n : ℝ)) = Real.exp (x n / n) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hy_pos : 0 < y n := lt_of_lt_of_le one_pos (hy_ge1 n)
    rw [Real.rpow_def_of_pos hy_pos, one_div, hx_def]
    ring_nf
  -- The infimum also transforms: inf y_n^{1/n} = exp(inf x_n/n)
  have hinf_eq : sInf ((fun n => (y n) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}) =
                 Real.exp (sInf ((fun n => x n / n) '' {n : ℕ | 1 ≤ n})) := by
    -- Transform the set via exp
    have himg_eq : (fun n => (y n) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n} =
                   Real.exp '' ((fun n => x n / n) '' {n : ℕ | 1 ≤ n}) := by
      ext z
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨n, hn, rfl⟩
        have hn' : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
        exact ⟨x n / n, ⟨n, hn, rfl⟩, (heq n hn').symm⟩
      · rintro ⟨w, ⟨n, hn, rfl⟩, rfl⟩
        have hn' : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
        exact ⟨n, hn, heq n hn'⟩
    rw [himg_eq]
    -- Use monotone + continuous exp preserves sInf
    have hne : ((fun n => x n / n) '' {n : ℕ | 1 ≤ n}).Nonempty := by
      refine ⟨x 1 / 1, 1, le_refl 1, ?_⟩; simp
    have hbdd : BddBelow ((fun n => x n / n) '' {n : ℕ | 1 ≤ n}) := by
      refine ⟨0, fun z hz => ?_⟩
      obtain ⟨n, _, rfl⟩ := hz
      exact div_nonneg (hx_nonneg n) (Nat.cast_nonneg n)
    -- exp maps infimum to infimum for continuous strictly monotone functions on bounded below sets
    apply le_antisymm
    · -- sInf (exp '' S) ≤ exp (sInf S)
      -- Use continuity: exp(sInf) is the limit of exp(elements approaching sInf)
      apply le_of_forall_pos_lt_add
      intro ε hε
      -- By continuity, ∃ δ > 0 such that |exp(x) - exp(sInf)| < ε when |x - sInf| < δ
      have hcont := Real.continuous_exp.continuousAt
          (x := sInf ((fun n => x n / n) '' {n : ℕ | 1 ≤ n}))
      obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp hcont ε hε
      -- By definition of sInf, ∃ element in set with value < sInf + δ
      have hexists := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ_pos : sInf _ < sInf _ + δ)
      obtain ⟨w, hw_mem, hw_lt⟩ := hexists
      -- exp(w) is in exp '' S
      have hmem_exp : Real.exp w ∈ Real.exp '' ((fun n => x n / n) '' {n : ℕ | 1 ≤ n}) :=
        Set.mem_image_of_mem _ hw_mem
      -- sInf (exp '' S) ≤ exp(w) < exp(sInf) + ε
      have hbdd_exp : BddBelow (Real.exp '' ((fun n => x n / n) '' {n : ℕ | 1 ≤ n})) := by
        refine ⟨1, fun z hz => ?_⟩
        obtain ⟨v, hv_mem, rfl⟩ := hz
        obtain ⟨n, hn, rfl⟩ := hv_mem
        exact Real.one_le_exp (div_nonneg (hx_nonneg n) (Nat.cast_nonneg n))
      have hw_ge : sInf ((fun n => x n / n) '' {n : ℕ | 1 ≤ n}) ≤ w := csInf_le hbdd hw_mem
      have hdist : dist w (sInf ((fun n => x n / n) '' {n : ℕ | 1 ≤ n})) < δ := by
        simp only [Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith
      calc sInf (Real.exp '' ((fun n => x n / n) '' {n : ℕ | 1 ≤ n})) ≤ Real.exp w :=
            csInf_le hbdd_exp hmem_exp
        _ < Real.exp (sInf ((fun n => x n / n) '' {n : ℕ | 1 ≤ n})) + ε := by
            have := hδ_spec hdist
            simp only [Real.dist_eq] at this
            linarith [abs_lt.mp this]
    · -- exp (sInf S) ≤ sInf (exp '' S)
      apply le_csInf
      · exact hne.image _
      · intro z hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact Real.exp_le_exp.mpr (csInf_le hbdd hw)
  -- Combine: exp is continuous, so Tendsto exp ∘ (x/n) = Tendsto y^{1/n}
  rw [hinf_eq]
  have htend_exp : Filter.Tendsto (fun n => Real.exp (x n / n)) Filter.atTop
      (nhds (Real.exp (sInf ((fun n => x n / n) '' {n : ℕ | 1 ≤ n})))) := hfek.rexp
  -- Need to show the composed function matches
  refine Filter.Tendsto.congr' ?_ htend_exp
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨{n : ℕ | 1 ≤ n}, ?_, ?_⟩
  · exact Filter.eventually_atTop.mpr ⟨1, fun n hn => hn⟩
  · intro n hn
    exact (heq n (Nat.one_le_iff_ne_zero.mp hn)).symm



/-- Alternative characterization of AsympRel using limit instead of infimum.
    Valid because witnesses can be assumed submultiplicative. -/
theorem AsympRel_iff_tendsto [CommSemiring S] (p : StrassenPreorder S) (a b : S) :
    AsympRel p a b ↔
    ∃ x : ℕ → ℕ, (∀ n, n ≥ 1 → p.rel (a ^ n) ((b ^ n) * (x n))) ∧
      Filter.Tendsto (fun n => (x n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  constructor
  · -- sInf version implies Tendsto version
    intro ⟨x, hx_rel, hx_sInf⟩
    -- Key insight (Strassen): Replace x by its submultiplicative closure y.
    -- For any partition k₁+...+kₘ=n, multiplying a^{kᵢ} ≤ b^{kᵢ}·x_{kᵢ} gives
    -- a^n ≤ b^n·∏x_{kᵢ}, so the bound holds for any such product.
    -- y_n = min over partitions is submultiplicative, y ≤ x, bound holds.
    -- By Fekete, Tendsto(y^{1/n}) = sInf(y^{1/n}) = 1.

    -- First establish x_n ≥ 1 for n ≥ 1 (from sInf = 1)
    have hx_ge1 : ∀ n, n ≥ 1 → x n ≥ 1 := by
      intro n hn
      by_contra hlt
      push_neg at hlt
      -- x n < 1 and x n : ℕ implies x n = 0
      have hxn0 : x n = 0 := Nat.lt_one_iff.mp hlt
      -- (x n)^{1/n} = 0^{1/n} = 0 (since 1/n ≠ 0 for n ≥ 1)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      have h1n_ne : (1 : ℝ) / n ≠ 0 := one_div_ne_zero hn_ne
      have hval : (x n : ℝ) ^ ((1 : ℝ) / n) = 0 := by
        simp only [hxn0, Nat.cast_zero, Real.zero_rpow h1n_ne]
      have hmem : (0 : ℝ) ∈ (fun m => (x m : ℝ) ^ (1 / m : ℝ)) '' {m : ℕ | 1 ≤ m} :=
        ⟨n, hn, hval⟩
      have hbdd : BddBelow ((fun m => (x m : ℝ) ^ (1 / m : ℝ)) '' {m : ℕ | 1 ≤ m}) := by
        use 0
        intro z hz
        obtain ⟨m, _, rfl⟩ := hz
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hle := csInf_le hbdd hmem
      rw [hx_sInf] at hle; linarith
    -- The full proof defines y_n = min over compositions of n of ∏ x_{kᵢ}.
    -- Then y is submultiplicative, y ≤ x, and a^n ≤ b^n · y_n holds.
    -- By Fekete, Tendsto(y^{1/n}) = sInf(y^{1/n}) ≤ sInf(x^{1/n}) = 1.
    -- Since y_n ≥ 1 (product of x's which are ≥ 1), sInf(y^{1/n}) ≥ 1.
    -- So sInf(y^{1/n}) = 1, and by Fekete, Tendsto = 1.
    --
    -- Use the submultiplicative closure of x
    let y := submultClosure x
    use y
    constructor
    · -- The bound holds for y by submultClosure_bound
      exact submultClosure_bound p a b x hx_rel
    · -- Tendsto (y n)^{1/n} → 1 by Fekete (y is submultiplicative with y ≥ 1)
      -- y is submultiplicative: submultClosure_submult
      -- y ≥ 1: submultClosure_ge_one (since x ≥ 1 by hx_ge1)
      -- sInf(y^{1/n}) = sInf(x^{1/n}) = 1: submultClosure_sInf
      -- By Fekete, Tendsto = sInf = 1
      have hy_ge1 := submultClosure_ge_one x hx_ge1
      have hy_submult := submultClosure_submult x
      have hy_sInf : sInf ((fun n => (y n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) = 1 :=
        submultClosure_sInf_eq_one_of x hx_ge1 hx_sInf
      -- Apply Fekete to get Tendsto = sInf
      have hy_ge1_all : ∀ n, 1 ≤ (y n : ℝ) := by
        intro n
        by_cases hn : n = 0
        · subst hn; change (1 : ℝ) ≤ (submultClosure x 0 : ℕ); simp [submultClosure_zero]
        · exact Nat.one_le_cast.mpr (hy_ge1 n (Nat.one_le_iff_ne_zero.mpr hn))
      have hy_submult_cast : ∀ n m, (y (n + m) : ℝ) ≤ (y n : ℝ) * (y m : ℝ) := by
        intro n m
        -- Unfold y to submultClosure x
        change (submultClosure x (n + m) : ℝ) ≤ (submultClosure x n : ℝ) * (submultClosure x m : ℝ)
        by_cases hn : n = 0
        · subst hn
          simp only [zero_add, submultClosure_zero, Nat.cast_one, one_mul, le_refl]
        · by_cases hm : m = 0
          · subst hm
            simp only [add_zero, submultClosure_zero, Nat.cast_one, mul_one, le_refl]
          · have hn1 : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr hn
            have hm1 : m ≥ 1 := Nat.one_le_iff_ne_zero.mpr hm
            have h := Nat.cast_le (α := ℝ).mpr (hy_submult n m hn1 hm1)
            simp only [Nat.cast_mul] at h
            exact h
      have hfekete := fekete_multiplicative hy_ge1_all hy_submult_cast
      rw [hy_sInf] at hfekete
      exact hfekete
  · -- Tendsto version implies sInf version
    intro ⟨x, hx_rel, hx_tendsto⟩
    -- Use y = x + 1 as the witness, since y_n ≥ 1 ensures sInf ≥ 1
    use fun n => x n + 1
    constructor
    · -- p.rel (a^n) (b^n * (x n + 1))
      intro n hn
      have hx := hx_rel n hn
      -- b^n * (x n + 1) = b^n * x n + b^n ≥ b^n * x n (using add_mono and zero_le)
      have heq : (b ^ n) * ((x n + 1 : ℕ) : S) = (b ^ n) * (x n : S) + b ^ n := by
        simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [heq]
      have hadd : p.rel ((b ^ n) * (x n : S)) ((b ^ n) * (x n : S) + b ^ n) := by
        have h0 := p.zero_le (b ^ n)
        have h1 := p.add_mono 0 (b ^ n) ((b ^ n) * (x n : S)) h0
        simp only [zero_add] at h1
        rwa [add_comm] at h1
      exact p.trans _ _ _ hx hadd
    · -- sInf{(x n + 1)^{1/n}} = 1
      -- Since x n + 1 ≥ 1, we have (x n + 1)^{1/n} ≥ 1, so sInf ≥ 1
      -- Tendsto (x n + 1)^{1/n} → 1 since (x+c)^{1/n} → 1 when x^{1/n} → 1
      have hy_ge1 : ∀ n, 1 ≤ x n + 1 := fun n => Nat.le_add_left 1 (x n)
      have htendsto_y : Filter.Tendsto (fun n => ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)))
          Filter.atTop (nhds 1) := by
        -- (x n + 1)^{1/n} is squeezed between 1 and (2 * x n)^{1/n} → 1
        rw [Metric.tendsto_atTop] at hx_tendsto ⊢
        intro ε hε
        -- Use δ = min(ε/4, 1) so that (1+δ)^2 ≤ 1 + ε always holds
        set δ := min (ε / 4) 1 with hδ_def
        have hδ_pos : 0 < δ := lt_min (by linarith) one_pos
        have hδ_le1 : δ ≤ 1 := min_le_right _ _
        have hδ_le_ε4 : δ ≤ ε / 4 := min_le_left _ _
        obtain ⟨N₁, hN₁⟩ := hx_tendsto δ hδ_pos
        have h2 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
          have hinv : Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
            simp only [one_div]
            exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          have hcont : Continuous (fun y : ℝ => (2 : ℝ) ^ y) :=
            Real.continuous_const_rpow (by norm_num)
          have h0 : (2 : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero 2
          have htend0 : Filter.Tendsto (fun y : ℝ => (2 : ℝ) ^ y) (nhds 0) (nhds 1) := by
            rw [← h0]; exact hcont.continuousAt.tendsto
          exact htend0.comp hinv
        rw [Metric.tendsto_atTop] at h2
        obtain ⟨N₂, hN₂⟩ := h2 δ hδ_pos
        use max (max N₁ N₂) 1
        intro n hn
        have hn_ge1 : 1 ≤ n := le_of_max_le_right hn
        have hn_ge_N1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
        have hn_ge_N2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
        have hn_pos : (0 : ℝ) < n :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn_ge1))
        have hxn_dist := hN₁ n hn_ge_N1
        have h2n_dist := hN₂ n hn_ge_N2
        rw [Real.dist_eq] at hxn_dist h2n_dist ⊢
        by_cases hxn0 : x n = 0
        · -- If x n = 0, then (x n + 1) = 1, so (x n + 1)^{1/n} = 1
          simp only [hxn0, zero_add, Nat.cast_one, Real.one_rpow, sub_self, abs_zero]
          exact hε
        · -- x n ≥ 1 (since x n > 0 and x n : ℕ)
          have hxn_ge1 : 1 ≤ x n := Nat.one_le_iff_ne_zero.mpr hxn0
          -- Bounds from the distance conditions
          have h2_bound : (2 : ℝ) ^ (1 / (n : ℝ)) < 1 + δ := by linarith [(abs_lt.mp h2n_dist).2]
          have hxn_upper : (x n : ℝ) ^ (1 / (n : ℝ)) < 1 + δ := by linarith [(abs_lt.mp hxn_dist).2]
          have hxn_lower : 1 - δ < (x n : ℝ) ^ (1 / (n : ℝ)) := by linarith [(abs_lt.mp hxn_dist).1]
          -- (x n + 1)^{1/n} ≤ (2 * x n)^{1/n} = 2^{1/n} * (x n)^{1/n}
          have hupper : ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) ≤
              (2 : ℝ) ^ (1 / (n : ℝ)) * (x n : ℝ) ^ (1 / (n : ℝ)) := by
            have h1 : ((x n + 1 : ℕ) : ℝ) ≤ 2 * (x n : ℕ) := by
              simp only [Nat.cast_add, Nat.cast_one]
              have : (x n : ℝ) ≥ 1 := Nat.one_le_cast.mpr hxn_ge1
              linarith
            calc ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))
                ≤ (2 * (x n : ℝ)) ^ (1 / (n : ℝ)) := by
                    apply Real.rpow_le_rpow (Nat.cast_nonneg _) h1
                    exact div_nonneg (by norm_num) (le_of_lt hn_pos)
              _ = (2 : ℝ) ^ (1 / (n : ℝ)) * (x n : ℝ) ^ (1 / (n : ℝ)) := by
                    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _)]
          -- Lower bound: (x n + 1)^{1/n} ≥ (x n)^{1/n} ≥ 1 - δ > 1 - ε
          have hlower : ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) ≥ (x n : ℝ) ^ (1 / (n : ℝ)) := by
            apply Real.rpow_le_rpow (Nat.cast_nonneg _)
            · simp only [Nat.cast_add, Nat.cast_one]; linarith
            · exact div_nonneg (by norm_num) (le_of_lt hn_pos)
          -- Upper bound: 2^{1/n} * x_n^{1/n} < (1 + δ)^2 ≤ 1 + 4δ ≤ 1 + ε
          have h2_pos : 0 < (2 : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
          have hxn_pos : 0 < (x n : ℝ) ^ (1 / (n : ℝ)) :=
            Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxn0)) _
          have hprod_upper : (2 : ℝ) ^ (1 / (n : ℝ)) * (x n : ℝ) ^ (1 / (n : ℝ)) < 1 + ε := by
            have hprod_sq : (2 : ℝ) ^ (1 / (n : ℝ)) * (x n : ℝ) ^ (1 / (n : ℝ)) < (1 + δ) ^ 2 := by
              calc (2 : ℝ) ^ (1 / (n : ℝ)) * (x n : ℝ) ^ (1 / (n : ℝ))
                  < (1 + δ) * (1 + δ) := by
                      apply mul_lt_mul h2_bound (le_of_lt hxn_upper) hxn_pos (by linarith)
                _ = (1 + δ) ^ 2 := by ring
            -- (1 + δ)^2 = 1 + 2δ + δ^2 ≤ 1 + 2δ + δ = 1 + 3δ ≤ 1 + 3(ε/4) ≤ 1 + ε
            have hsq_bound : (1 + δ) ^ 2 ≤ 1 + ε := by
              have hδ2 : δ ^ 2 ≤ δ := by nlinarith
              calc (1 + δ) ^ 2 = 1 + 2 * δ + δ ^ 2 := by ring
                _ ≤ 1 + 2 * δ + δ := by linarith
                _ = 1 + 3 * δ := by ring
                _ ≤ 1 + 3 * (ε / 4) := by linarith
                _ ≤ 1 + ε := by linarith
            linarith
          rw [abs_lt]
          constructor
          · calc -ε < -δ := by linarith
              _ < (x n : ℝ) ^ (1 / (n : ℝ)) - 1 := by linarith
              _ ≤ ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) - 1 := by linarith [hlower]
          · calc ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) - 1
                ≤ (2 : ℝ) ^ (1 / (n : ℝ)) * (x n : ℝ) ^ (1 / (n : ℝ)) - 1 := by linarith [hupper]
              _ < 1 + ε - 1 := by linarith [hprod_upper]
              _ = ε := by ring
      -- Now prove sInf = 1
      apply le_antisymm
      · -- sInf ≤ 1: use the limit
        apply le_of_forall_pos_lt_add
        intro δ hδ
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htendsto_y δ hδ
        have hmem : ((x (max N 1) + 1 : ℕ) : ℝ) ^ (1 / ((max N 1 : ℕ) : ℝ)) ∈
            (fun n => ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n} := by
          refine ⟨max N 1, le_max_right N 1, rfl⟩
        have hbdd : BddBelow
            ((fun n => ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}) := by
          refine ⟨1, fun z hz => ?_⟩
          obtain ⟨n, hn, rfl⟩ := hz
          have hn_pos : (0 : ℝ) < n :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
          calc 1 = (1 : ℝ) ^ (1 / (n : ℝ)) := by simp
            _ ≤ ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) := by
                apply Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
                · exact Nat.one_le_cast.mpr (hy_ge1 n)
                · exact div_nonneg (by norm_num) (le_of_lt hn_pos)
        have hdist := hN (max N 1) (le_max_left _ _)
        rw [Real.dist_eq] at hdist
        calc sInf _ ≤ ((x (max N 1) + 1 : ℕ) : ℝ) ^ (1 / ((max N 1 : ℕ) : ℝ)) :=
            csInf_le hbdd hmem
          _ < 1 + δ := by linarith [(abs_lt.mp hdist).2]
      · -- 1 ≤ sInf: all values ≥ 1 since x n + 1 ≥ 1
        have hne :
            ((fun n => ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}).Nonempty := by
          use ((x 1 + 1 : ℕ) : ℝ) ^ (1 / (1 : ℝ))
          simp only [Set.mem_image, Set.mem_setOf_eq]
          exact ⟨1, le_refl 1, by simp⟩
        apply le_csInf hne
        intro z hz
        obtain ⟨n, hn, rfl⟩ := hz
        have hn_pos : (0 : ℝ) < n :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
        calc 1 = (1 : ℝ) ^ (1 / (n : ℝ)) := by simp
          _ ≤ ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) := by
              apply Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
              · exact Nat.one_le_cast.mpr (hy_ge1 n)
              · exact div_nonneg (by norm_num) (le_of_lt hn_pos)

/-! ### Transitivity of Asymptotic Relation -/

/-- The asymptotic relation is transitive.

    The key insight from Strassen: witnesses can be assumed submultiplicative
    (x_{n+m} ≤ x_n · x_m). By Fekete's lemma, for such sequences inf = lim.
    With lim, we get lim(x·y) = lim(x) · lim(y) = 1.

    Proof strategy:
    1. Convert to Tendsto formulation via AsympRel_iff_tendsto
    2. Use product witness z_n = x_n * y_n
    3. Chain of transitivity gives p.rel (a^n) (c^n * z_n)
    4. Product of limits gives Tendsto z^{1/n} → 1 -/
theorem AsympRel.trans [CommSemiring S] {p : StrassenPreorder S} {a b c : S}
    (hab : AsympRel p a b) (hbc : AsympRel p b c) : AsympRel p a c := by
  -- Convert to Tendsto formulation
  rw [AsympRel_iff_tendsto] at hab hbc ⊢
  obtain ⟨x, hx_rel, hx_tendsto⟩ := hab
  obtain ⟨y, hy_rel, hy_tendsto⟩ := hbc
  -- Use product witness z_n = x_n * y_n
  use fun n => x n * y n
  constructor
  · -- Show p.rel (a^n) (c^n * (x n * y n)) for n ≥ 1
    intro n hn
    -- From hab: p.rel (a^n) (b^n * x_n)
    have h1 := hx_rel n hn
    -- From hbc: p.rel (b^n) (c^n * y_n)
    have h2 := hy_rel n hn
    -- Multiply h2 by x_n: p.rel (b^n * x_n) (c^n * y_n * x_n)
    have h3 : p.rel (b ^ n * (x n : S)) (c ^ n * (y n : S) * (x n : S)) :=
      p.mul_mono _ _ (x n : S) h2
    -- Rewrite RHS
    have heq : c ^ n * (y n : S) * (x n : S) = c ^ n * ((x n * y n : ℕ) : S) := by
      simp only [Nat.cast_mul]; ring
    rw [heq] at h3
    -- Chain: a^n ≤ b^n * x_n ≤ c^n * (x_n * y_n)
    exact p.trans _ _ _ h1 h3
  · -- Show Tendsto (x n * y n)^{1/n} → 1
    -- (x n * y n)^{1/n} = x_n^{1/n} * y_n^{1/n}
    have hprod : ∀ n : ℕ, n ≥ 1 → ((x n * y n : ℕ) : ℝ) ^ (1 / (n : ℝ)) =
        (x n : ℝ) ^ (1 / (n : ℝ)) * (y n : ℝ) ^ (1 / (n : ℝ)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
      have hexp_pos : (0 : ℝ) < 1 / n := div_pos one_pos hn_pos
      simp only [Nat.cast_mul]
      exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    -- Filter.Tendsto for products
    have htend_prod := Filter.Tendsto.mul hx_tendsto hy_tendsto
    simp only [mul_one] at htend_prod
    -- Need to show the sequences are eventually equal
    rw [Metric.tendsto_atTop] at htend_prod ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend_prod ε hε
    use max N 1
    intro n hn
    have hn_ge1 : 1 ≤ n := le_of_max_le_right hn
    have hn_ge_N : N ≤ n := le_of_max_le_left hn
    rw [hprod n hn_ge1]
    exact hN n hn_ge_N

/-! ### Inclusion of Strassen Preorders -/

/-- One Strassen preorder contains another -/
def StrassenPreorder.le [CommSemiring S] (p q : StrassenPreorder S) : Prop :=
  ∀ a b, p.rel a b → q.rel a b

instance [CommSemiring S] : LE (StrassenPreorder S) where
  le := StrassenPreorder.le

/-- Strassen preorders form a partial order under inclusion -/
theorem StrassenPreorder.le_refl [CommSemiring S] (p : StrassenPreorder S) : p ≤ p :=
  fun _ _ h => h

theorem StrassenPreorder.le_trans [CommSemiring S] {p q r : StrassenPreorder S}
    (hpq : p ≤ q) (hqr : q ≤ r) : p ≤ r :=
  fun a b h => hqr a b (hpq a b h)

/-! ### Total Preorders -/

/-- A preorder is total if for all a, b: a ≤ b or b ≤ a -/
def StrassenPreorder.IsTotal [CommSemiring S] (p : StrassenPreorder S) : Prop :=
  ∀ a b : S, p.rel a b ∨ p.rel b a

/-! ### Maximality -/

/-- A Strassen preorder is maximal if it cannot be properly extended -/
def StrassenPreorder.IsMaximal [CommSemiring S] (p : StrassenPreorder S) : Prop :=
  ∀ q : StrassenPreorder S, p ≤ q → q ≤ p

/-! ### Monotone Envelope Convergence

The monotone envelope `y_n = max(1, x_1, ..., x_n)` of a sequence x with x^{1/n} → 1
also satisfies y^{1/n} → 1. This is used in the proof of add_mono. -/

/-- The monotone envelope of a sequence -/
def monotoneEnvelope (x : ℕ → ℕ) : ℕ → ℕ := fun n =>
  if n = 0 then 1 else Finset.sup' (Finset.range (n + 1))
    (by simp only [Finset.nonempty_range_iff]; omega)
    (fun k => if k = 0 then 1 else x k)

theorem monotoneEnvelope_ge_one (x : ℕ → ℕ) : ∀ n, monotoneEnvelope x n ≥ 1 := by
  intro n
  by_cases hn : n = 0
  · simp [hn, monotoneEnvelope]
  · simp only [monotoneEnvelope, hn, ↓reduceIte]
    have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have h1_eq : (fun k : ℕ => if k = 0 then 1 else x k) 0 = 1 := by simp
    have : 1 ≤ Finset.sup' (Finset.range (n + 1)) hne (fun k => if k = 0 then 1 else x k) := by
      calc (1 : ℕ) = (fun k : ℕ => if k = 0 then 1 else x k) 0 := h1_eq.symm
        _ ≤ Finset.sup' (Finset.range (n + 1)) hne (fun k => if k = 0 then 1 else x k) :=
            Finset.le_sup' (fun k => if k = 0 then 1 else x k) h0_mem
    exact this

/-- Key lemma: If x^{1/n} → 1 and x_n ≥ 1, then (monotoneEnvelope x)^{1/n} → 1.
    Proof: The monotone envelope y_n = max{1, x_1, ..., x_n} satisfies:
    - Lower bound: y_n ≥ 1, so y_n^{1/n} ≥ 1
    - Upper bound: For large n, y_n ≤ max(C, (1+ε)^n), so y_n^{1/n} ≤ max(C^{1/n}, 1+ε) → 1+ε

    The proof follows this outline:
    1. For ε > 0, get K from hx_tendsto such that ∀k ≥ K, x_k^{1/k} < 1 + ε/2
    2. Let C = monotoneEnvelope x K (the prefix constant)
    3. Get N₁ such that C^{1/n} < 1 + ε/2 for n ≥ N₁
    4. For n ≥ max(K, N₁), show:
       - Lower: (monotoneEnvelope x n)^{1/n} ≥ 1 (since monotoneEnvelope ≥ 1)
       - Upper: (monotoneEnvelope x n)^{1/n} ≤ max(C^{1/n}, 1+ε/2) < 1+ε -/
theorem monotoneEnvelope_tendsto (x : ℕ → ℕ)
    (_ : ∀ n, n ≥ 1 → x n ≥ 1)
    (hx_tendsto : Filter.Tendsto (fun n => (x n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => (monotoneEnvelope x n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  -- We use the squeeze theorem: 1 ≤ y_n^{1/n} ≤ upper_bound → 1
  rw [Metric.tendsto_atTop] at hx_tendsto ⊢
  intro ε hε
  -- Get K such that ∀k ≥ K, |x_k^{1/k} - 1| < ε/2
  obtain ⟨K, hK⟩ := hx_tendsto (ε / 2) (by linarith)
  -- Let C = monotoneEnvelope x (max K 1)
  let C := monotoneEnvelope x (max K 1)
  have hC_ge1 : C ≥ 1 := monotoneEnvelope_ge_one x (max K 1)
  -- Get N₁ such that C^{1/n} < 1 + ε/2 for n ≥ N₁
  -- C^{1/n} = exp(log(C)/n) → exp(0) = 1 as n → ∞
  have hC_pow : Filter.Tendsto (fun n : ℕ => (C : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
    have hC_pos : (0 : ℝ) < C := by positivity
    -- C^{1/n} = exp(log(C) * (1/n)) → exp(0) = 1
    have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (Real.log C / n)) Filter.atTop
        (nhds 1) := by
      have htend_zero : Filter.Tendsto (fun n : ℕ => Real.log C / (n : ℝ)) Filter.atTop
          (nhds 0) := by
        exact tendsto_const_div_atTop_nhds_zero_nat (Real.log C)
      have hexp_cont := Real.continuous_exp.tendsto 0
      simp only [Real.exp_zero] at hexp_cont
      exact hexp_cont.comp htend_zero
    convert hexp using 1
    ext n
    by_cases hn : n = 0
    · simp [hn]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [Real.rpow_def_of_pos hC_pos, one_div, div_eq_mul_inv]
  rw [Metric.tendsto_atTop] at hC_pow
  obtain ⟨N₁, hN₁⟩ := hC_pow (ε / 2) (by linarith)
  -- For n ≥ max(max K 1, N₁), the monotone envelope satisfies the bound
  use max (max K 1) N₁
  intro n hn
  have hn_ge_K : n ≥ max K 1 := Nat.le_trans (le_max_left _ _) hn
  have hn_ge_N₁ : n ≥ N₁ := Nat.le_trans (le_max_right _ _) hn
  have hn_ge1 : n ≥ 1 := Nat.le_trans (le_max_right K 1) hn_ge_K
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn_ge1))
  have hy_ge1 := monotoneEnvelope_ge_one x n
  -- Lower bound: y_n^{1/n} ≥ 1
  have hlower : 1 ≤ (monotoneEnvelope x n : ℝ) ^ (1 / (n : ℝ)) := by
    calc 1 = 1 ^ (1 / (n : ℝ)) := by simp
      _ ≤ (monotoneEnvelope x n : ℝ) ^ (1 / (n : ℝ)) := by
          apply Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1)
          · exact Nat.one_le_cast.mpr hy_ge1
          · exact div_nonneg (by norm_num) (le_of_lt hn_pos)
  -- Upper bound: y_n ≤ max(C, max over k in [max K 1, n] of x_k)
  -- For k ≥ max K 1, x_k^{1/k} < 1 + ε/2, so x_k < (1 + ε/2)^k ≤ (1 + ε/2)^n
  have hupper : (monotoneEnvelope x n : ℝ) ^ (1 / (n : ℝ)) ≤
      max ((C : ℝ) ^ (1 / (n : ℝ))) (1 + ε / 2) := by
    -- Step 1: Show monotoneEnvelope x n ≤ max(C, (1+ε/2)^n)
    have hε2_pos : 1 + ε / 2 > 1 := by linarith
    have hε2_ge1 : 1 + ε / 2 ≥ 1 := le_of_lt hε2_pos
    -- For k with max K 1 < k ≤ n: x_k < (1+ε/2)^k ≤ (1+ε/2)^n
    have hxk_bound : ∀ k, max K 1 < k → k ≤ n → (x k : ℝ) < (1 + ε / 2) ^ n := by
      intro k hk_lo hk_hi
      have hk_ge_K : k ≥ K := Nat.le_trans (le_max_left K 1) (le_of_lt hk_lo)
      have hk_ge1 : k ≥ 1 := Nat.le_trans (le_max_right K 1) (le_of_lt hk_lo)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
          (Nat.one_le_iff_ne_zero.mp hk_ge1))
      -- From hK: |x_k^{1/k} - 1| < ε/2
      have hdist := hK k hk_ge_K
      rw [Real.dist_eq] at hdist
      have hxk_lt : (x k : ℝ) ^ (1 / (k : ℝ)) < 1 + ε / 2 := by
        have := abs_sub_lt_iff.mp hdist
        linarith
      -- x_k < (1+ε/2)^k
      have hxk_lt_pow : (x k : ℝ) < (1 + ε / 2) ^ k := by
        have h1 : (x k : ℝ) = ((x k : ℝ) ^ (1 / (k : ℝ))) ^ (k : ℝ) := by
          have hxk_nonneg : (0 : ℝ) ≤ x k := Nat.cast_nonneg _
          rw [← Real.rpow_mul hxk_nonneg]
          simp only [one_div, inv_mul_cancel₀ (ne_of_gt hk_pos), Real.rpow_one]
        rw [h1]
        calc ((x k : ℝ) ^ (1 / (k : ℝ))) ^ (k : ℝ)
            < (1 + ε / 2) ^ (k : ℝ) := by
                apply Real.rpow_lt_rpow
                · apply Real.rpow_nonneg (Nat.cast_nonneg _)
                · exact hxk_lt
                · exact hk_pos
          _ = (1 + ε / 2) ^ k := Real.rpow_natCast _ _
      -- (1+ε/2)^k ≤ (1+ε/2)^n since k ≤ n and 1+ε/2 > 1
      calc (x k : ℝ) < (1 + ε / 2) ^ k := hxk_lt_pow
        _ ≤ (1 + ε / 2) ^ n := by
            exact pow_le_pow_right₀ hε2_ge1 hk_hi
    -- monotoneEnvelope x n ≤ max(C, (1+ε/2)^n)
    have henv_bound : (monotoneEnvelope x n : ℝ) ≤ max (C : ℝ) ((1 + ε / 2) ^ n) := by
      simp only [monotoneEnvelope]
      split_ifs with hn0
      · -- n = 0 case
        simp only [hn0, Nat.cast_one]
        apply le_max_of_le_left
        exact Nat.one_le_cast.mpr hC_ge1
      · -- n ≠ 0 case
        have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
        -- The sup' is the max of (if k=0 then 1 else x k) over k in {0,...,n}
        -- We'll show each element ≤ max C ((1+ε/2)^n), then sup' ≤ max
        have helem_bound : ∀ k ∈ Finset.range (n + 1),
            ((fun j => if j = 0 then 1 else x j) k : ℝ) ≤ max (C : ℝ) ((1 + ε / 2) ^ n) := by
          intro k hk_mem
          have hk_le_n : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
          by_cases hk0 : k = 0
          · -- k = 0: value is 1
            simp only [hk0, ↓reduceIte, Nat.cast_one]
            apply le_max_of_le_left
            exact Nat.one_le_cast.mpr hC_ge1
          · -- k ≠ 0: value is x k
            simp only [hk0, ↓reduceIte]
            by_cases hk_small : k ≤ max K 1
            · -- k ≤ max K 1: x k ≤ C since C = monotoneEnvelope x (max K 1)
              apply le_max_of_le_left
              -- x k ≤ monotoneEnvelope x (max K 1) for k ≤ max K 1, k ≠ 0
              have hmaxK1_ne0 : max K 1 ≠ 0 := by omega
              have hne' : (Finset.range (max K 1 + 1)).Nonempty :=
                  ⟨0, Finset.mem_range.mpr (by omega)⟩
              have hk_mem' : k ∈ Finset.range (max K 1 + 1) :=
                  Finset.mem_range.mpr (by omega)
              have hC_unfold : C = (Finset.range (max K 1 + 1)).sup' hne'
                  (fun j => if j = 0 then 1 else x j) := by
                change monotoneEnvelope x (max K 1) = _
                simp only [monotoneEnvelope, hmaxK1_ne0, ↓reduceIte]
              rw [hC_unfold]
              apply Nat.cast_le.mpr
              have hle : x k ≤ (Finset.range (max K 1 + 1)).sup' hne'
                  (fun j => if j = 0 then 1 else x j) := by
                have h1 : (fun j => if j = 0 then 1 else x j) k = x k := by simp [hk0]
                rw [← h1]
                exact Finset.le_sup' (fun j => if j = 0 then 1 else x j) hk_mem'
              exact hle
            · -- k > max K 1: x k < (1+ε/2)^n
              push_neg at hk_small
              apply le_max_of_le_right
              exact le_of_lt (hxk_bound k hk_small hk_le_n)
        -- The goal is: (sup' (...) : ℝ) ≤ max C ((1+ε/2)^n)
        -- For each k ∈ [0..n], f(k) is bounded. We show sup' ≤ bound.
        -- The sup' of ℕ values equals some value f(k_max), so cast and use helem_bound.
        let f := fun k => if k = 0 then 1 else x k
        -- The sup' is the max of f over the range, which equals f(some index)
        -- For finite linearly ordered types, sup' = max element = f(argmax)
        -- We use that casting preserves ≤ for each element
        have hcast_bound : ∀ k ∈ Finset.range (n + 1),
            (f k : ℝ) ≤ max (C : ℝ) ((1 + ε / 2) ^ n) := by
          intro k' hk'
          exact helem_bound k' hk'
        -- Now use Finset.sup'_le for ℕ → ℝ
        -- Actually we need to show ↑(sup' f) ≤ bound
        -- For ℕ with usual order, sup' f = f(argmax)
        -- So ↑(sup' f) = ↑(f(argmax)) ≤ bound by hcast_bound
        -- Get the index where sup' is achieved
        have hmax_exists := Finset.exists_max_image (Finset.range (n + 1)) f
            ⟨0, Finset.mem_range.mpr (by omega)⟩
        obtain ⟨k_max, hk_max_mem, hk_max_prop⟩ := hmax_exists
        have hsup_eq_fmax : (Finset.range (n + 1)).sup' hne f = f k_max := by
          apply le_antisymm
          · apply Finset.sup'_le hne
            intro k' hk'
            exact hk_max_prop k' hk'
          · exact Finset.le_sup' f hk_max_mem
        rw [hsup_eq_fmax]
        exact hcast_bound k_max hk_max_mem
    -- Step 2: Taking 1/n power
    have hdiv_pos : 0 < 1 / (n : ℝ) := by positivity
    calc (monotoneEnvelope x n : ℝ) ^ (1 / (n : ℝ))
        ≤ (max (C : ℝ) ((1 + ε / 2) ^ n)) ^ (1 / (n : ℝ)) := by
            apply Real.rpow_le_rpow (Nat.cast_nonneg _) henv_bound (le_of_lt hdiv_pos)
      _ = max ((C : ℝ) ^ (1 / (n : ℝ))) (((1 + ε / 2) ^ n) ^ (1 / (n : ℝ))) := by
          rw [Real.rpow_max (Nat.cast_nonneg _) (by positivity : (0:ℝ) ≤ (1+ε/2)^n)
              (le_of_lt hdiv_pos)]
      _ = max ((C : ℝ) ^ (1 / (n : ℝ))) (1 + ε / 2) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + ε / 2)]
          simp [Nat.one_le_iff_ne_zero.mp hn_ge1]
  -- Combine: |y_n^{1/n} - 1| < ε
  have hC_bound : |((C : ℝ) ^ (1 / (n : ℝ))) - 1| < ε / 2 := hN₁ n hn_ge_N₁
  have hC_lt : (C : ℝ) ^ (1 / (n : ℝ)) < 1 + ε / 2 := by
    have := abs_sub_lt_iff.mp hC_bound
    linarith
  have hmax_lt : max ((C : ℝ) ^ (1 / (n : ℝ))) (1 + ε / 2) ≤ 1 + ε / 2 := by
    simp only [max_le_iff]
    exact ⟨le_of_lt hC_lt, le_refl _⟩
  calc |(monotoneEnvelope x n : ℝ) ^ (1 / (n : ℝ)) - 1|
      = (monotoneEnvelope x n : ℝ) ^ (1 / (n : ℝ)) - 1 := by
          apply abs_of_nonneg; linarith
    _ ≤ max ((C : ℝ) ^ (1 / (n : ℝ))) (1 + ε / 2) - 1 := by linarith [hupper]
    _ ≤ (1 + ε / 2) - 1 := by linarith [hmax_lt]
    _ = ε / 2 := by ring
    _ < ε := by linarith

end AsymptoticSpectrumDuality

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

set_option linter.style.emptyLine false

/-!
# Properties of Strassen Preorders

This file proves key properties of Strassen preorders, following Lemma str_props
from Strassen (1988).

## Main Results

* `asymp_of_add_cancel` : If a + b ≤ a' + b then a ≲ a' (Lemma str_props (i))
* `asymp_of_mul_cancel` : If ab ≤ a'b with b ≠ 0 then a ≲ a' (Lemma str_props (ii))
* `asymp_idempotent` : ≲≲ = ≲ (Lemma str_props (iii))

## References

* Strassen (1988), The asymptotic spectrum of tensors, Lemma str_props
-/

namespace AsymptoticSpectrumDuality

open StrassenPreorder

variable {S : Type*} [CommSemiring S]

/-! ### Properties from Lemma str_props -/

/-- Lemma str_props (ii): If ab ≤ a'b with b ≠ 0 then a ≲ a'.
    Proof: By induction, (ab)^N ≤ (a'b)^N, i.e., a^N · b^N ≤ a'^N · b^N.
    Then find m, r with 1 ≤ mb ≤ r, giving a^N ≤ a'^N · r. -/
theorem StrassenPreorder.asymp_of_mul_cancel (p : StrassenPreorder S)
    {a a' b : S} (hb : b ≠ 0) (h : p.rel (a * b) (a' * b)) :
    AsympRel p a a' := by
  -- Step 1: By induction, a^N * b ≤ a'^N * b for all N
  have hpow : ∀ N : ℕ, p.rel (a ^ N * b) (a' ^ N * b) := by
    intro N
    induction N with
    | zero => simp only [pow_zero, one_mul]; exact p.refl b
    | succ N ih =>
      -- a^{N+1} * b = a * (a^N * b) ≤ a * (a'^N * b) by ih
      have h1 : p.rel (a ^ N * b * a) (a' ^ N * b * a) := p.mul_mono _ _ a ih
      have eq1 : a ^ N * b * a = a ^ (N + 1) * b := by ring
      have eq1' : a' ^ N * b * a = a * a' ^ N * b := by ring
      rw [eq1, eq1'] at h1
      -- a * (a'^N * b) ≤ a' * (a'^N * b) = a'^{N+1} * b by h
      have h2 : p.rel (a * b * a' ^ N) (a' * b * a' ^ N) := p.mul_mono _ _ (a' ^ N) h
      have eq2 : a * b * a' ^ N = a * a' ^ N * b := by ring
      have eq2' : a' * b * a' ^ N = a' ^ (N + 1) * b := by ring
      rw [eq2, eq2'] at h2
      exact p.trans _ _ _ h1 h2
  -- Step 2: Find m, r with 1 ≤ mb ≤ r using archimedean
  have hone : (1 : S) ≠ 0 := by
    intro h
    -- If 1 = 0 in S, then p.rel (1 : S) (0 : S) by reflexivity (both are 0)
    have hrel : p.rel (1 : S) (0 : S) := by rw [h]; exact p.refl 0
    -- By nat_compat, this means 1 ≤ 0 as naturals
    exact p.not_rel_one_zero hrel
  obtain ⟨m, hm⟩ := p.archimedean 1 b hb
  obtain ⟨r, hr⟩ := p.archimedean (m * b) 1 hone
  simp only [mul_one] at hr
  -- Step 3: Construct witness: a^N ≤ a'^N * r
  use fun _ => r
  constructor
  · intro N _
    have h1 : p.rel (a ^ N) (a ^ N * (m * b)) := by
      have := p.mul_mono _ _ (a ^ N) hm
      simp only [one_mul] at this
      convert this using 1; ring
    have h2 : p.rel (a ^ N * (m * b)) (a' ^ N * (m * b)) := by
      have := p.mul_mono _ _ m (hpow N)
      convert this using 1 <;> ring
    have h3 : p.rel (a' ^ N * (m * b)) (a' ^ N * r) := by
      have := p.mul_mono _ _ (a' ^ N) hr
      convert this using 1 <;> ring
    exact p.trans _ _ _ (p.trans _ _ _ h1 h2) h3
  · -- sInf {r^{1/N} | N ≥ 1} = 1 (constant sequence)
    -- For constant r, r^{1/N} is decreasing and → 1 as N → ∞
    by_cases hr0 : r = 0
    · -- 0^{1/n} = 0 for n ≥ 1
      -- But this case is impossible: if r = 0 and 1 ≤ mb ≤ r = 0, then 1 ≤ 0
      exfalso
      have h1 : p.rel 1 (m * b) := hm
      have h2 : p.rel (m * b) 0 := by simp only [hr0, Nat.cast_zero] at hr; exact hr
      have h3 : p.rel 1 0 := p.trans _ _ _ h1 h2
      exact p.not_rel_one_zero h3
    · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
      -- Show sInf {r^{1/N} | N ≥ 1} = 1
      apply le_antisymm
      · -- sInf ≤ 1: Since r^{1/N} → 1 as N → ∞, for any ε > 0 there's N with r^{1/N} < 1 + ε
        -- First establish the tendsto result
        have htend : Filter.Tendsto (fun n : ℕ => (r : ℝ) ^ (1 / (n : ℝ)))
            Filter.atTop (nhds 1) := by
          have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
            simp only [one_div]
            exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          have h2 : ContinuousAt (fun x : ℝ => (r : ℝ) ^ x) 0 :=
            Real.continuousAt_const_rpow (ne_of_gt hr_pos)
          have h3 := h2.tendsto.comp h1
          simp only [Function.comp_def, Real.rpow_zero] at h3
          exact h3
        -- sInf ≤ 1 via le_of_forall_pos_lt_add
        apply le_of_forall_pos_lt_add
        intro ε hε
        -- There exists N with r^{1/N} < 1 + ε
        have hnear := Metric.tendsto_atTop.mp htend ε hε
        obtain ⟨N, hN⟩ := hnear
        specialize hN (max N 1) (le_max_left _ _)
        simp only [Real.dist_eq] at hN
        have habs := (abs_lt.mp hN).2
        have hN_ge1 : 1 ≤ max N 1 := le_max_right _ _
        -- sInf ≤ r^{1/(max N 1)} < 1 + ε
        have hmem : (r : ℝ) ^ (1 / ((max N 1 : ℕ) : ℝ)) ∈
            (fun n : ℕ => (r : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n} :=
          ⟨max N 1, hN_ge1, rfl⟩
        calc sInf ((fun n : ℕ => (r : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n})
            ≤ (r : ℝ) ^ (1 / ((max N 1 : ℕ) : ℝ)) := by
              apply csInf_le
              · refine ⟨0, fun x hx => ?_⟩
                obtain ⟨n, _, rfl⟩ := hx
                apply Real.rpow_nonneg (Nat.cast_nonneg _)
              · exact hmem
          _ < 1 + ε := by linarith
      · -- 1 ≤ sInf: All values r^{1/N} ≥ 1 when r ≥ 1
        apply le_csInf
        · exact ⟨_, ⟨1, Nat.le_refl 1, rfl⟩⟩
        · intro x hx
          obtain ⟨n, hn, rfl⟩ := hx
          -- r^{1/n} ≥ 1 when r ≥ 1
          -- Actually we need r ≥ 1 for this. Let's check: we have 1 ≤ mb ≤ r
          -- so r ≥ 1
          have hr_ge1 : (1 : ℝ) ≤ r := by
            have h1 : p.rel 1 (m * b) := hm
            have h2 : p.rel (m * b) r := hr
            have h3 : p.rel 1 r := p.trans _ _ _ h1 h2
            rw [← Nat.cast_one] at h3
            have hnat := (p.nat_compat 1 r).mpr h3
            exact Nat.one_le_cast.mpr hnat
          calc (1 : ℝ) = 1 ^ (1 / (n : ℝ)) := by simp
            _ ≤ (r : ℝ) ^ (1 / (n : ℝ)) := by
                apply Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hr_ge1
                apply div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (Nat.cast_nonneg n)

/-- Sum of terms bounded in the Strassen preorder is bounded -/
lemma StrassenPreorder.sum_rel (p : StrassenPreorder S) {ι : Type*} (s : Finset ι)
    (f g : ι → S) (h : ∀ i ∈ s, p.rel (f i) (g i)) : p.rel (s.sum f) (s.sum g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact p.refl 0
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    apply p.add_mono_both
    · exact h a (Finset.mem_insert_self a s')
    · apply ih
      intro i hi
      exact h i (Finset.mem_insert_of_mem hi)

/-- The asymptotic preorder associated to p -/
def asympPreorder (p : StrassenPreorder S) : StrassenPreorder S where
  rel := AsympRel p
  refl := AsympRel.refl
  trans := fun a b c hab hbc => AsympRel.trans hab hbc
  zero_le := fun a => AsympRel.of_le (p.zero_le a)
  nat_compat := by
    intro n m
    constructor
    · intro hnm
      exact AsympRel.of_le ((p.nat_compat n m).mp hnm)
    · intro hasymp
      by_contra hlt
      push_neg at hlt
      obtain ⟨x, hx_rel, hx_lim⟩ := hasymp
      have h1 := hx_rel 1 (le_refl 1)
      simp only [pow_one] at h1
      have hnat : (n : ℕ) ≤ m * x 1 := by
        have h2 : p.rel (n : S) ((m : S) * (x 1 : S)) := h1
        have h3 : (m : S) * (x 1 : S) = ((m * x 1 : ℕ) : S) := by simp [Nat.cast_mul]
        rw [h3] at h2
        exact (p.nat_compat n (m * x 1)).mpr h2
      by_cases hm0 : m = 0
      · have hn_pos : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
          (Nat.lt_of_le_of_lt (Nat.zero_le m) hlt))
        subst hm0
        have h1' := hx_rel 1 (le_refl 1)
        simp only [pow_one, Nat.cast_zero, zero_mul] at h1'
        have hcontra : (n : ℕ) ≤ 0 := by
          have h1'' : p.rel (n : S) ((0 : ℕ) : S) := by convert h1' using 2; simp
          exact (p.nat_compat n 0).mpr h1''
        omega
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m) hlt
        have hratio : 1 < (n : ℝ) / m := by
          rw [one_lt_div₀ (Nat.cast_pos.mpr hm_pos)]
          exact Nat.cast_lt.mpr hlt
        set r := (n : ℝ) / m with hr_def
        have hr_pos : 0 < r := by positivity
        have heps : 0 < r - 1 := by linarith
        have hsInf := hx_lim
        have hnear : ∃ k, k ≥ 1 ∧ (x k : ℝ) ^ (1 / (k : ℝ)) < r := by
          have hlt_r : sInf ((fun n => (x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) < r := by
            rw [hsInf]; exact hratio
          have hne : ((fun n => (x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}).Nonempty :=
            ⟨_, ⟨1, Nat.le_refl 1, rfl⟩⟩
          obtain ⟨y, hy_mem, hy_lt⟩ := exists_lt_of_csInf_lt hne hlt_r
          obtain ⟨k, hk_ge, rfl⟩ := hy_mem
          exact ⟨k, hk_ge, hy_lt⟩
        obtain ⟨k, hk_ge, hxk_lt⟩ := hnear
        have hk_ne : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk_ge
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
        have hxk_lt' : (x k : ℝ) < r ^ k := by
          have h2 : ((x k : ℝ) ^ (1 / (k : ℝ))) ^ (k : ℝ) < r ^ (k : ℝ) := by
            apply Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hxk_lt hk_pos
          rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div, inv_mul_cancel₀ (ne_of_gt hk_pos),
              Real.rpow_one, Real.rpow_natCast] at h2
          exact h2
        have hrel := hx_rel k hk_ge
        have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ k := by positivity
        have hnat' : (n : ℕ) ^ k ≤ m ^ k * x k := by
          have h' : p.rel ((n ^ k : ℕ) : S) ((m ^ k * x k : ℕ) : S) := by
            simp only [Nat.cast_pow, Nat.cast_mul] at hrel ⊢
            convert hrel using 2
          exact (p.nat_compat (n ^ k) (m ^ k * x k)).mpr h'
        have hbound : r ^ k ≤ (x k : ℝ) := by
          calc r ^ k = ((n : ℝ) / m) ^ k := by rfl
            _ = (n : ℝ) ^ k / (m : ℝ) ^ k := by rw [div_pow]
            _ ≤ (x k : ℝ) := by
                rw [div_le_iff₀ hm_pow_pos]
                calc (n : ℝ) ^ k = ((n ^ k : ℕ) : ℝ) := by push_cast; ring
                  _ ≤ ((m ^ k * x k : ℕ) : ℝ) := by exact mod_cast hnat'
                  _ = (x k : ℝ) * (m : ℝ) ^ k := by push_cast; ring
        linarith
  add_mono := by
    intro a b s hab
    obtain ⟨x, hx_rel, hx_lim⟩ := hab
    -- First prove x n ≥ 1 for n ≥ 1 (from sInf = 1)
    have hx_ge1 : ∀ n, n ≥ 1 → x n ≥ 1 := by
      intro n hn
      by_contra h_neg
      push_neg at h_neg
      -- x n < 1 for ℕ means x n = 0
      have hxn0 : x n = 0 := by omega
      -- x n = 0 means (x n : ℝ)^{1/n} = 0, so sInf ≤ 0 < 1, contradiction
      have hn_pos : (1 : ℝ) / n ≠ 0 := by positivity
      have h0_mem : (0 : ℝ) ∈ ((fun m => (x m : ℝ) ^ (1 / (m : ℝ))) '' {m : ℕ | 1 ≤ m}) :=
        ⟨n, hn, by simp only [hxn0, Nat.cast_zero, Real.zero_rpow hn_pos]⟩
      have hbdd : BddBelow ((fun m => (x m : ℝ) ^ (1 / (m : ℝ))) '' {m : ℕ | 1 ≤ m}) := by
        use 0; intro c hc; obtain ⟨k, _, rfl⟩ := hc; positivity
      have hsInf_le : sInf ((fun m => (x m : ℝ) ^ (1 / (m : ℝ))) '' {m : ℕ | 1 ≤ m}) ≤ 0 :=
        csInf_le hbdd h0_mem
      linarith
    -- Use submultClosure for the witness (submultiplicative, same sInf, Fekete applies)
    let x' := submultClosure x
    have hx'_rel : ∀ n, n ≥ 1 → p.rel (a ^ n) (b ^ n * x' n) :=
      submultClosure_bound p a b x hx_rel
    have hx'_lim : sInf ((fun n => (x' n : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}) = 1 :=
      submultClosure_sInf_eq_one_of x hx_ge1 hx_lim
    have hx'_ge1 : ∀ n, n ≥ 1 → x' n ≥ 1 := submultClosure_ge_one x hx_ge1
    -- Witness: y_n = max(1, x'_1, ..., x'_n) for n ≥ 1
    let y : ℕ → ℕ := fun n => if n = 0 then 1 else Finset.sup' (Finset.range (n + 1))
        (by simp only [Finset.nonempty_range_iff]; omega)
        (fun k => if k = 0 then 1 else x' k)
    refine ⟨y, ?_, ?_⟩
    · -- Bound: (a+s)^n ≤ (b+s)^n * y_n via binomial expansion
      intro n hn
      have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
      let f : ℕ → ℕ := fun i => if i = 0 then 1 else x' i
      -- y_n ≥ 1
      have hy_ge_1 : 1 ≤ y n := by
        simp only [y, hn_ne, ↓reduceIte]
        have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        calc 1 = f 0 := by simp [f]
          _ ≤ _ := Finset.le_sup' f h0_mem
      -- x'_m ≤ y_n for all m ∈ [1, n]
      have hxm_le : ∀ m, 1 ≤ m → m ≤ n → x' m ≤ y n := by
        intro m hm_ge hm_le
        simp only [y, hn_ne, ↓reduceIte]
        have hm_mem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have hm_ne : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm_ge
        calc x' m = f m := by simp [f, hm_ne]
          _ ≤ _ := Finset.le_sup' f hm_mem
      -- Use binomial expansion and compare termwise
      rw [add_pow a s n, add_pow b s n]
      have hfactor : (Finset.range (n + 1)).sum (fun m => b ^ m * s ^ (n - m) * (n.choose m)) *
          (y n : S) = (Finset.range (n + 1)).sum
          (fun m => b ^ m * s ^ (n - m) * (n.choose m) * (y n : S)) := by rw [Finset.sum_mul]
      rw [hfactor]
      apply p.sum_rel
      intro m hm
      simp only [Finset.mem_range] at hm
      by_cases hm0 : m = 0
      · -- m = 0 case: s^n ≤ s^n * y_n since y_n ≥ 1
        subst hm0
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        have hrel : p.rel (1 : S) (y n : S) := by
          rw [← Nat.cast_one]; exact (p.nat_compat 1 (y n)).mp hy_ge_1
        have h := p.mul_mono 1 (y n : S) (s ^ n) hrel
        simp only [one_mul] at h; rw [mul_comm] at h; exact h
      · -- m ≥ 1 case: a^m * stuff ≤ b^m * x'_m * stuff ≤ b^m * y_n * stuff
        have hm_ge : m ≥ 1 := Nat.one_le_iff_ne_zero.mpr hm0
        have hm_le : m ≤ n := by omega
        have ha_bound := hx'_rel m hm_ge
        have hxm := hxm_le m hm_ge hm_le
        have hxm_rel : p.rel (x' m : S) (y n : S) := (p.nat_compat (x' m) (y n)).mp hxm
        have h1 : p.rel (a ^ m * (s ^ (n - m) * (n.choose m)))
            (b ^ m * (x' m : S) * (s ^ (n - m) * (n.choose m))) :=
          p.mul_mono _ _ _ ha_bound
        have h2 : p.rel (b ^ m * (x' m : S) * (s ^ (n - m) * (n.choose m)))
                        (b ^ m * (y n : S) * (s ^ (n - m) * (n.choose m))) := by
          have := p.mul_mono (x' m : S) (y n : S) (b ^ m) hxm_rel
          rw [mul_comm (x' m : S) (b ^ m), mul_comm (y n : S) (b ^ m)] at this
          exact p.mul_mono _ _ _ this
        have htrans := p.trans _ _ _ h1 h2
        have eq1 : a ^ m * s ^ (n - m) * (n.choose m) =
            a ^ m * (s ^ (n - m) * (n.choose m)) := by ring
        have eq2 : b ^ m * s ^ (n - m) * (n.choose m) * (y n : S) =
                   b ^ m * (y n : S) * (s ^ (n - m) * (n.choose m)) := by ring
        rw [eq1, eq2]; exact htrans
    · -- sInf(y^{1/n}) = 1
      -- Strategy: sInf ≥ 1 since y_n ≥ 1, and sInf ≤ 1 by showing y_n^{1/n} → 1
      let f : ℕ → ℕ := fun i => if i = 0 then 1 else x' i
      apply le_antisymm
      · -- sInf ≤ 1: Use Tendsto to show values get arbitrarily close to 1
        -- Key: x' is submultiplicative, so Fekete's lemma gives lim = sInf = 1.
        -- The monotone envelope y_n of x' inherits convergence: y_n^{1/n} → 1.
        -- Key insight: x' is submultiplicative with sInf = 1, so by Fekete, x'^{1/n} → 1.
        -- The monotone envelope y_n = max{x'_k : k ≤ n} satisfies y^{1/n} → 1 as well.
        have htendsto : Filter.Tendsto (fun n : ℕ => (y n : ℝ) ^ (1 / (n : ℝ)))
            Filter.atTop (nhds 1) := by
          -- By Fekete, x' has Tendsto (x'^{1/n}) → 1 (since x' submultiplicative, sInf = 1)
          have hx'_submult := submultClosure_submult x
          have hx'_ge1_all : ∀ n, 1 ≤ (x' n : ℝ) := by
            intro n
            rcases Nat.eq_or_lt_of_le (Nat.zero_le n) with hn | hn
            · subst hn; simp only [x', submultClosure_zero, Nat.cast_one]; exact le_rfl
            · exact Nat.one_le_cast.mpr (hx'_ge1 n hn)
          have hx'_submult_cast : ∀ n m, (x' (n + m) : ℝ) ≤ (x' n : ℝ) * (x' m : ℝ) := by
            intro n m
            rcases Nat.eq_or_lt_of_le (Nat.zero_le n) with hn | hn
            · subst hn
              simp only [zero_add, x', submultClosure_zero, Nat.cast_one, one_mul]
              exact le_rfl
            · rcases Nat.eq_or_lt_of_le (Nat.zero_le m) with hm | hm
              · subst hm
                simp only [add_zero, x', submultClosure_zero, Nat.cast_one, mul_one]
                exact le_rfl
              · exact_mod_cast Nat.cast_le.mpr (hx'_submult n m hn hm)
          have hfekete := fekete_multiplicative hx'_ge1_all hx'_submult_cast
          rw [hx'_lim] at hfekete
          -- y is the monotone envelope of x'. Apply monotoneEnvelope_tendsto.
          -- Note: y n = monotoneEnvelope x' n by definition
          have hy_eq : ∀ n, y n = monotoneEnvelope x' n := by
            intro n
            simp only [y, monotoneEnvelope]
          simp_rw [hy_eq]
          exact monotoneEnvelope_tendsto x' hx'_ge1 hfekete
        have hbdd : BddBelow ((fun n => (y n : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}) := by
          use 0; intro c hc; obtain ⟨n, _, rfl⟩ := hc
          apply Real.rpow_nonneg (Nat.cast_nonneg _)
        rw [csInf_le_iff hbdd ⟨_, ⟨1, Nat.le_refl 1, rfl⟩⟩]
        intro b hb
        by_contra h_neg
        push_neg at h_neg
        have heps : 0 < b - 1 := by linarith
        have := htendsto.eventually (Metric.ball_mem_nhds 1 heps)
        simp only [Real.dist_eq] at this
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp this
        set M := max N 1 with hM_def
        have hM_ge : M ≥ 1 := le_max_right _ _
        specialize hN M (le_max_left _ _)
        have hb_le : b ≤ (y M : ℝ) ^ (1 / (M : ℝ)) := hb ⟨M, hM_ge, rfl⟩
        have h_bound := abs_sub_lt_iff.mp hN
        linarith
      · -- sInf ≥ 1: Since y_n ≥ 1, we have y_n^{1/n} ≥ 1
        have hne : ((fun n => (y n : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}).Nonempty :=
          ⟨_, ⟨1, Nat.le_refl 1, rfl⟩⟩
        apply le_csInf hne
        intro c hc
        obtain ⟨n, hn, rfl⟩ := hc
        have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
        have hy_ge : 1 ≤ y n := by
          simp only [y, hn_ne, ↓reduceIte]
          have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          calc 1 = f 0 := by simp [f]
            _ ≤ _ := Finset.le_sup' f h0_mem
        apply Real.one_le_rpow (mod_cast hy_ge)
        positivity
  mul_mono := by
    intro a b s hab
    obtain ⟨x, hx_rel, hx_lim⟩ := hab
    refine ⟨x, ?_, hx_lim⟩
    intro n hn
    have h := hx_rel n hn
    have h1 : p.rel (a ^ n * s ^ n) (b ^ n * x n * s ^ n) := p.mul_mono _ _ (s ^ n) h
    have eq1 : a ^ n * s ^ n = (a * s) ^ n := (mul_pow a s n).symm
    have eq2 : b ^ n * (x n : S) * s ^ n = (b * s) ^ n * (x n : S) := by
      rw [mul_pow b s n]; ring
    rw [eq1, eq2] at h1
    exact h1
  archimedean := by
    intro a b hb
    obtain ⟨r, hr⟩ := p.archimedean a b hb
    exact ⟨r, AsympRel.of_le hr⟩

/-- Lemma str_props (iii): (≲)≲ = ≲.
    That is, the asymptotic preorder is idempotent.
    Proof uses diagonal argument following Strassen (1988):
    If a ≲≲ b, then a^{NM} ≤ b^{NM} * x_N^M * y_{N,M}.
    Choose M_N such that y_{N,M_N}^{1/M_N} ≤ 2.
    Then (x_N^{M_N} * y_{N,M_N})^{1/(NM_N)} = x_N^{1/N} * 2^{1/N} → 1. -/
theorem asymp_asymp_eq_asymp (p : StrassenPreorder S) :
    AsympRel (asympPreorder p) = AsympRel p := by
  ext a b
  constructor
  · intro h
    obtain ⟨x, hx_rel, hx_lim⟩ := h
    have hinner : ∀ N, N ≥ 1 → ∃ y : ℕ → ℕ,
        (∀ M, M ≥ 1 → p.rel (a ^ (N * M)) (b ^ (N * M) * x N ^ M * y M)) ∧
        sInf ((fun m => (y m : ℝ) ^ (1 / m : ℝ)) '' {m : ℕ | 1 ≤ m}) = 1 := by
      intro N hN
      have hr := hx_rel N hN
      obtain ⟨y, hy_rel, hy_lim⟩ := hr
      refine ⟨y, ?_, hy_lim⟩
      intro M hM
      have hyM := hy_rel M hM
      simp only [← pow_mul] at hyM ⊢
      have eq1 : (b ^ N * (x N : S)) ^ M = b ^ (N * M) * (x N : S) ^ M := by
        rw [mul_pow, pow_mul]
      rw [eq1] at hyM
      exact hyM
    by_cases hb : b = 0
    · subst hb
      use fun _ => 1
      constructor
      · intro n hn
        have haN := hx_rel n hn
        obtain ⟨z, hz_rel, _⟩ := haN
        have h1 := hz_rel 1 (le_refl 1)
        have hn' : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
        simp only [pow_one, zero_pow hn', zero_mul] at h1
        simp only [Nat.cast_one, mul_one, zero_pow hn']
        exact h1
      · have himg : (fun n : ℕ => ((1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n} = {1} := by
          ext x
          simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨n, _, rfl⟩
            simp only [Nat.cast_one, Real.one_rpow]
          · intro hx
            exact ⟨1, Nat.le_refl 1, by simp [hx]⟩
        rw [himg]
        exact csInf_singleton 1
    · obtain ⟨C, hC⟩ := p.archimedean a b hb
      -- Following tex proof: use diagonal argument.
      -- For each N ≥ 1, find M_N such that (y_N)_{M_N}^{1/M_N} ≤ 2.
      -- Then z at index N*M_N = x_N^{M_N} * y_{N,M_N} has z^{1/(N*M_N)} → 1.

      -- Step 1: For each N ≥ 1, find M_N with (y_N)_M^{1/M} ≤ 2
      have hM_exists : ∀ N (hN : N ≥ 1), ∃ M, M ≥ 1 ∧
          ((hinner N hN).choose M : ℝ) ^ (1 / (M : ℝ)) ≤ 2 := by
        intro N hN
        let y := (hinner N hN).choose
        have hy_lim := (hinner N hN).choose_spec.2
        -- sInf = 1 < 2, so ∃ M ≥ 1 with y_M^{1/M} < 2
        -- Use: sInf + 1 = 2, and Real.lt_sInf_add_pos gives element < sInf + 1
        have hbdd : BddBelow ((fun m => (y m : ℝ) ^ (1 / (m : ℝ))) '' {m : ℕ | 1 ≤ m}) := by
          use 0; intro c hc; obtain ⟨k, _, rfl⟩ := hc; positivity
        have hne : ((fun m => (y m : ℝ) ^ (1 / (m : ℝ))) '' {m : ℕ | 1 ≤ m}).Nonempty :=
          ⟨(y 1 : ℝ) ^ (1 / (1 : ℝ)), ⟨1, Nat.le_refl 1, by simp⟩⟩
        have hex := Real.lt_sInf_add_pos hne (by norm_num : (0 : ℝ) < 1)
        -- hex : ∃ a ∈ set, a < sInf set + 1. Since sInf = 1, this gives a < 2.
        obtain ⟨v, hv_mem, hv_lt⟩ := hex
        obtain ⟨M, hM_ge1, hM_eq⟩ := hv_mem
        refine ⟨M, hM_ge1, ?_⟩
        -- Goal: (y M)^(1/M) ≤ 2. We have hM_eq: (y M)^(1/M) = v and v < 2.
        rw [hy_lim] at hv_lt
        have hv_lt2 : v < 2 := by linarith
        calc ((hinner N hN).choose M : ℝ) ^ (1 / (M : ℝ))
            = (y M : ℝ) ^ (1 / (M : ℝ)) := by rfl
          _ = v := hM_eq
          _ ≤ 2 := le_of_lt hv_lt2

      -- Step 2: Define M_N for each N
      let M_of : ∀ N, N ≥ 1 → ℕ := fun N hN => (hM_exists N hN).choose
      have hM_ge1 : ∀ N hN, M_of N hN ≥ 1 := fun N hN => (hM_exists N hN).choose_spec.1
      have hM_bound : ∀ N hN,
          ((hinner N hN).choose (M_of N hN) : ℝ) ^ (1 / ((M_of N hN) : ℝ)) ≤ 2 :=
        fun N hN => (hM_exists N hN).choose_spec.2

      -- Step 3: Define the witness using the DIAGONAL: at index N*M_N, use
      -- x_N^{M_N} * y_{N,M_N}. For non-diagonal indices, use the factorization k = k*1.
      -- Key insight: witness only needs sInf = 1, not that every z_k^{1/k} → 1.
      -- The diagonal indices provide sInf ≤ 1, and z_k ≥ 1 gives sInf ≥ 1.

      -- Define z using the MINIMUM over factorizations.
      -- For each k ≥ 1, z_k = min { x_n^m * y_{n,m} | n*m = k, n ≥ 1, m ≥ 1 }
      -- This ensures:
      -- 1. The bound holds: min is attained at some factorization
      -- 2. sInf = 1: at diagonal k = N*M_N, z_k ≤ diagonal value, diagonal → 1

      -- Helper: compute the value at a factorization (n, m) where n divides k and m = k/n
      let factorVal : (k : ℕ) → (n : ℕ) → (hn : n ∈ k.divisors) → ℕ := fun k n hn =>
        let m := k / n
        -- n ∈ k.divisors means n ∣ k and k ≠ 0, so n ≥ 1
        have hdiv : n ∣ k ∧ k ≠ 0 := Nat.mem_divisors.mp hn
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr
          (fun h => hdiv.2 (Nat.eq_zero_of_zero_dvd (h ▸ hdiv.1)))
        x n ^ m * (hinner n hn1).choose m

      -- The witness z using Finset.min' over all factorizations
      let z : ℕ → ℕ := fun k =>
        if hk : k ≥ 1 then
          -- k.divisors is nonempty since k ≥ 1 (it contains 1 and k)
          have hne : k.divisors.Nonempty := Nat.nonempty_divisors.mpr (Nat.one_le_iff_ne_zero.mp hk)
          -- Use attach to carry membership proofs, then image to get values
          let valsAttach := k.divisors.attach.image (fun ⟨n, hn⟩ => factorVal k n hn)
          have hne' : valsAttach.Nonempty := by
            rw [Finset.image_nonempty, Finset.attach_nonempty_iff]
            exact hne
          valsAttach.min' hne'
        else 1

      use z
      constructor
      · -- Prove the bound: a^n ≤ b^n * z_n
        -- z_n is the min over factorizations (d, n/d) of x_d^(n/d) * y_{d, n/d}
        -- The min is attained at some factorization, and that factorization satisfies the bound
        intro n hn
        simp only [z, hn, dite_true]

        have hne : n.divisors.Nonempty := Nat.nonempty_divisors.mpr (Nat.one_le_iff_ne_zero.mp hn)
        let valsAttach := n.divisors.attach.image (fun ⟨d, hd⟩ => factorVal n d hd)
        have hne' : valsAttach.Nonempty := by
          rw [Finset.image_nonempty, Finset.attach_nonempty_iff]
          exact hne

        -- The min is achieved at some element
        have hmin_mem : valsAttach.min' hne' ∈ valsAttach := Finset.min'_mem _ hne'
        rw [Finset.mem_image] at hmin_mem
        obtain ⟨⟨d, hd_mem⟩, _, hmin_eq⟩ := hmin_mem

        -- Get the bound from inner witness at index d
        have hdiv : d ∣ n ∧ n ≠ 0 := Nat.mem_divisors.mp hd_mem
        have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr
          (fun h => hdiv.2 (Nat.eq_zero_of_zero_dvd (h ▸ hdiv.1)))
        have hd_pos : 0 < d := Nat.one_le_iff_ne_zero.mp hd1 |> Nat.pos_of_ne_zero
        let m := n / d
        have hm1 : 1 ≤ m := Nat.one_le_div_iff hd_pos |>.mpr
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hdiv.2) hdiv.1)
        have hnm : d * m = n := Nat.mul_div_cancel' hdiv.1

        -- Inner witness y at index d gives: p.rel (a^(d*m)) (b^(d*m) * x d ^ m * y_d m)
        have hy := (hinner d hd1).choose_spec
        have hy_rel := hy.1 m hm1

        -- factorVal n d hd_mem = x d ^ m * y_d m
        have hfv : (⟨d, hd_mem⟩ : n.divisors).1 = d := rfl
        simp only [] at hmin_eq
        -- Rewrite using d * m = n
        have hpow_a : a ^ n = a ^ (d * m) := by rw [← hnm]
        have hpow_b : b ^ n = b ^ (d * m) := by rw [← hnm]

        have hfv2 : factorVal n d hd_mem = x d ^ m * (hinner d hd1).choose m := by
          simp only [factorVal, m]

        rw [← hmin_eq, hfv2]
        have hcast : (b ^ n : S) * ((x d ^ m * (hinner d hd1).choose m : ℕ) : S) =
                     b ^ (d * m) * (x d : S) ^ m * ((hinner d hd1).choose m : S) := by
          rw [← hnm]; simp only [Nat.cast_mul, Nat.cast_pow]; ring
        rw [hpow_a, hcast]
        exact hy_rel

      · -- Prove sInf(z^{1/k}) = 1 using the diagonal argument from Strassen (tex lines 577-589).
        -- PROOF OUTLINE:
        -- Lower bound (sInf ≥ 1): z_k ≥ 1 for all k, so z_k^{1/k} ≥ 1
        -- Upper bound (sInf ≤ 1): At diagonal k = N*M_N:
        --   z_k ≤ x_N^{M_N} * y_{N,M_N}, so
        --   z_k^{1/k} ≤ x_N^{1/N} * (y_{N,M_N}^{1/M_N})^{1/N} ≤ x_N^{1/N} * 2^{1/N} → 1
        --
        -- Technical steps (each uses standard analysis):
        -- 1. sInf(x^{1/n}) = 1 implies ∃ N₁ with x_{N₁}^{1/N₁} < 1 + ε/2
        -- 2. sInf(2^{1/n}) = 1 implies ∃ N₂ with 2^{1/N₂} < 1 + ε/2
        -- 3. At k = N*M where N = max(N₁, N₂): z_k^{1/k} < (1+ε/2)² < 1+ε
        -- 4. z_k ≥ 1 follows from x_d, y_{d,m} ≥ 1 (each has sInf = 1 ≥ 1)
        apply le_antisymm

        -- Upper bound (sInf ≤ 1):
        · apply le_of_forall_pos_lt_add
          intro ε hε
          -- From hx_lim (sInf = 1), find N₁ with x_{N₁}^{1/N₁} < 1 + ε/4
          have hx_set_ne : ((fun n => (x n : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}).Nonempty :=
            ⟨(x 1 : ℝ) ^ 1, 1, Nat.le_refl 1, by simp⟩
          have hex := Real.lt_sInf_add_pos hx_set_ne (by linarith : (0 : ℝ) < ε / 4)
          rw [hx_lim] at hex
          obtain ⟨v, ⟨N₁, hN₁_ge1, hN₁_eq⟩, hv_lt⟩ := hex
          -- v = x_{N₁}^{1/N₁} < 1 + ε/4

          -- APPROACH: Split on ε to use appropriate bounds.
          -- For ε ≥ 2: use M_of (with y^{1/M} ≤ 2), bound (1+ε/4)*2 ≤ 1+ε
          -- For ε < 2: use M from ε/4 sInf (with y^{1/M} < 1+ε/4), bound (1+ε/4)² < 1+ε

          -- Use N = N₁ from the ε/4 bound (always works)
          let N := N₁
          have hN_ge1 : N ≥ 1 := hN₁_ge1

          -- x_N^{1/N} < 1 + ε/4
          have hx_N_bound : (x N : ℝ) ^ (1 / (N : ℝ)) < 1 + ε / 4 := by
            have : (x N : ℝ) ^ (1 / (N : ℝ)) = v := hN₁_eq
            rw [this]; exact hv_lt

          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
              (Nat.one_le_iff_ne_zero.mp hN_ge1))

          -- Common helper: y witness set is nonempty
          have hy_set_ne : ((fun m => ((hinner N hN_ge1).choose m : ℝ) ^ (1 / (m : ℝ))) ''
              {m : ℕ | 1 ≤ m}).Nonempty :=
            ⟨((hinner N hN_ge1).choose 1 : ℝ) ^ 1, 1, Nat.le_refl 1, by simp⟩
          have hy_lim : sInf ((fun m => ((hinner N hN_ge1).choose m : ℝ) ^ (1 / (m : ℝ))) ''
              {m : ℕ | 1 ≤ m}) = 1 := (hinner N hN_ge1).choose_spec.2

          -- x_N ≥ 1 (from sInf = 1)
          have hx_ge1 : x N ≥ 1 := by
            by_contra hc; push_neg at hc
            have hxn0 : x N = 0 := Nat.lt_one_iff.mp hc
            have hmem' : (x N : ℝ) ^ (1 / (N : ℝ)) ∈
                (fun j => (x j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j} := ⟨N, hN_ge1, rfl⟩
            have hbdd' : BddBelow ((fun j => (x j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j}) := by
              use 0; intro c hc'; obtain ⟨m, _, rfl⟩ := hc'; positivity
            have hge := csInf_le hbdd' hmem'
            rw [hx_lim] at hge
            have h1_div_ne : 1 / (N : ℝ) ≠ 0 := one_div_ne_zero (ne_of_gt hN_pos)
            have h0_rpow : (0 : ℝ) ^ (1 / (N : ℝ)) = 0 := Real.zero_rpow h1_div_ne
            simp only [hxn0, Nat.cast_zero, h0_rpow] at hge
            linarith

          have hx_pos : (0 : ℝ) < x N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
              (Nat.one_le_iff_ne_zero.mp hx_ge1))

          -- Split on ε to choose appropriate M
          by_cases hε2 : ε ≥ 2
          · -- Case ε ≥ 2: Use M_of with y^{1/M} ≤ 2
            let M := M_of N hN_ge1
            have hM1 : M ≥ 1 := hM_ge1 N hN_ge1
            have hy_M_le2 : ((hinner N hN_ge1).choose M : ℝ) ^ (1 / (M : ℝ)) ≤ 2 :=
              hM_bound N hN_ge1

            let k := N * M
            have hk_ge1 : k ≥ 1 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
                (Nat.one_le_iff_ne_zero.mp hN_ge1) (Nat.one_le_iff_ne_zero.mp hM1))

            have hmem : (z k : ℝ) ^ (1 / (k : ℝ)) ∈
                (fun j => (z j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j} := ⟨k, hk_ge1, rfl⟩
            have hbdd : BddBelow ((fun j => (z j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j}) := by
              use 0; intro c hc; obtain ⟨m, _, rfl⟩ := hc; positivity

            have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
                (Nat.one_le_iff_ne_zero.mp hM1))
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
                (Nat.one_le_iff_ne_zero.mp hk_ge1))

            -- z_k ≤ x_N^M * y_{N,M}
            have hz_le : z k ≤ x N ^ M * (hinner N hN_ge1).choose M := by
              have hdiv : N ∣ k ∧ k ≠ 0 := ⟨⟨M, rfl⟩, Nat.mul_ne_zero
                  (Nat.one_le_iff_ne_zero.mp hN_ge1) (Nat.one_le_iff_ne_zero.mp hM1)⟩
              have hN_mem : N ∈ k.divisors := Nat.mem_divisors.mpr hdiv
              have hm_eq : k / N = M := Nat.mul_div_cancel_left M
                  (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN_ge1))
              simp only [z, dif_pos hk_ge1]
              apply Finset.min'_le
              simp only [Finset.mem_image]
              use ⟨N, hN_mem⟩
              constructor
              · exact Finset.mem_attach _ _
              · simp only [factorVal, hm_eq]

            -- z_k^{1/k} ≤ x_N^{1/N} * (y^{1/M})^{1/N}
            -- Use abbreviation for the long witness expression
            set y_N_M := (hinner N hN_ge1).choose M with hy_def
            have hz_rpow_le : (z k : ℝ) ^ (1 / (k : ℝ)) ≤
                (x N : ℝ) ^ (1 / (N : ℝ)) *
                  ((y_N_M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) := by
              have hcast : ((x N ^ M * y_N_M : ℕ) : ℝ) =
                  (x N : ℝ) ^ M * (y_N_M : ℝ) := by
                simp [Nat.cast_mul, Nat.cast_pow]
              calc (z k : ℝ) ^ (1 / (k : ℝ))
                  ≤ ((x N ^ M * y_N_M : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by
                      apply Real.rpow_le_rpow (Nat.cast_nonneg _)
                        (Nat.cast_le.mpr hz_le)
                      exact div_nonneg (by norm_num) (le_of_lt hk_pos)
                _ = ((x N : ℝ) ^ M * (y_N_M : ℝ)) ^ (1 / (k : ℝ)) := by
                    rw [hcast]
                _ = (x N : ℝ) ^ ((M : ℝ) / (k : ℝ)) *
                    (y_N_M : ℝ) ^ (1 / (k : ℝ)) := by
                    rw [Real.mul_rpow (pow_nonneg (Nat.cast_nonneg _) _)
                      (Nat.cast_nonneg _)]
                    congr 1
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
                    ring_nf
                _ = (x N : ℝ) ^ (1 / (N : ℝ)) * (y_N_M : ℝ) ^ (1 / (k : ℝ)) := by
                    congr 1
                    have hk_eq : (k : ℝ) = (N : ℝ) * (M : ℝ) := by
                      simp [k, Nat.cast_mul]
                    rw [hk_eq]; field_simp
                _ = (x N : ℝ) ^ (1 / (N : ℝ)) *
                    ((y_N_M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) := by
                    congr 1; rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1
                    have hk_eq : (k : ℝ) = (N : ℝ) * (M : ℝ) := by
                      simp [k, Nat.cast_mul]
                    rw [hk_eq]; field_simp

            -- (y^{1/M})^{1/N} ≤ 2 since y^{1/M} ≤ 2 and N ≥ 1
            have hy_rpow_le2 :
                ((y_N_M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) ≤ 2 := by
              have hN_ge1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
              have hexp_le1 : 1 / (N : ℝ) ≤ 1 := by
                rw [div_le_one hN_pos]; exact hN_ge1_real
              have hbase_ge1 : (1 : ℝ) ≤ (y_N_M : ℝ) ^ (1 / (M : ℝ)) := by
                have hmem' : (y_N_M : ℝ) ^ (1 / (M : ℝ)) ∈
                    (fun m => ((hinner N hN_ge1).choose m : ℝ) ^
                      (1 / (m : ℝ))) '' {m : ℕ | 1 ≤ m} :=
                  ⟨M, hM1, rfl⟩
                have hbdd' : BddBelow ((fun m =>
                    ((hinner N hN_ge1).choose m : ℝ) ^
                      (1 / (m : ℝ))) '' {m : ℕ | 1 ≤ m}) := by
                  use 0; intro c hc'; obtain ⟨m, _, rfl⟩ := hc'; positivity
                have hge := csInf_le hbdd' hmem'
                rw [hy_lim] at hge; linarith
              calc (((hinner N hN_ge1).choose M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ))
                  ≤ (((hinner N hN_ge1).choose M : ℝ) ^ (1 / (M : ℝ))) ^ (1 : ℝ) := by
                    apply Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le1
                _ = ((hinner N hN_ge1).choose M : ℝ) ^ (1 / (M : ℝ)) := Real.rpow_one _
                _ ≤ 2 := hy_M_le2

            calc sInf _ ≤ (z k : ℝ) ^ (1 / (k : ℝ)) := csInf_le hbdd hmem
              _ ≤ (x N : ℝ) ^ (1 / (N : ℝ)) *
                  (((hinner N hN_ge1).choose M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) := hz_rpow_le
              _ ≤ (x N : ℝ) ^ (1 / (N : ℝ)) * 2 := by
                  apply mul_le_mul_of_nonneg_left hy_rpow_le2
                  exact le_of_lt (Real.rpow_pos_of_pos hx_pos _)
              _ < (1 + ε / 4) * 2 := by
                  apply mul_lt_mul_of_pos_right hx_N_bound (by norm_num : (0:ℝ) < 2)
              _ ≤ 1 + ε := by linarith  -- (1+ε/4)*2 = 2+ε/2 ≤ 1+ε iff ε ≥ 2

          · -- Case ε < 2: Use M from ε/4 sInf bound with y^{1/M} < 1+ε/4
            push_neg at hε2
            have hy_ex := Real.lt_sInf_add_pos hy_set_ne (by linarith : (0 : ℝ) < ε / 4)
            rw [hy_lim] at hy_ex
            obtain ⟨_, ⟨M, hM_ge1, hM_eq⟩, hM_lt⟩ := hy_ex

            have hM1 : M ≥ 1 := hM_ge1
            have hy_M_bound : ((hinner N hN_ge1).choose M : ℝ) ^ (1 / (M : ℝ)) < 1 + ε / 4 := by
              simp only [] at hM_eq; rw [hM_eq]; exact hM_lt
            let k := N * M
            have hk_ge1 : k ≥ 1 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
                (Nat.one_le_iff_ne_zero.mp hN_ge1) (Nat.one_le_iff_ne_zero.mp hM1))

            have hmem : (z k : ℝ) ^ (1 / (k : ℝ)) ∈
                (fun j => (z j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j} := ⟨k, hk_ge1, rfl⟩
            have hbdd : BddBelow ((fun j => (z j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j}) := by
              use 0; intro c hc; obtain ⟨m, _, rfl⟩ := hc; positivity

            have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
                (Nat.one_le_iff_ne_zero.mp hM1))
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
                (Nat.one_le_iff_ne_zero.mp hk_ge1))

            -- z_k ≤ x_N^M * y_{N,M}
            have hz_le : z k ≤ x N ^ M * (hinner N hN_ge1).choose M := by
              have hdiv : N ∣ k ∧ k ≠ 0 := ⟨⟨M, rfl⟩, Nat.mul_ne_zero
                  (Nat.one_le_iff_ne_zero.mp hN_ge1) (Nat.one_le_iff_ne_zero.mp hM1)⟩
              have hN_mem : N ∈ k.divisors := Nat.mem_divisors.mpr hdiv
              have hm_eq : k / N = M := Nat.mul_div_cancel_left M
                  (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN_ge1))
              simp only [z, dif_pos hk_ge1]
              apply Finset.min'_le
              simp only [Finset.mem_image]
              use ⟨N, hN_mem⟩
              constructor
              · exact Finset.mem_attach _ _
              · simp only [factorVal, hm_eq]

            -- z_k^{1/k} ≤ x_N^{1/N} * (y^{1/M})^{1/N}
            -- Use abbreviation for the long witness expression
            set y_N_M := (hinner N hN_ge1).choose M with hy_def
            have hz_rpow_le : (z k : ℝ) ^ (1 / (k : ℝ)) ≤
                (x N : ℝ) ^ (1 / (N : ℝ)) *
                  ((y_N_M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) := by
              have hcast : ((x N ^ M * y_N_M : ℕ) : ℝ) =
                  (x N : ℝ) ^ M * (y_N_M : ℝ) := by
                simp [Nat.cast_mul, Nat.cast_pow]
              calc (z k : ℝ) ^ (1 / (k : ℝ))
                  ≤ ((x N ^ M * y_N_M : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by
                      apply Real.rpow_le_rpow (Nat.cast_nonneg _)
                        (Nat.cast_le.mpr hz_le)
                      exact div_nonneg (by norm_num) (le_of_lt hk_pos)
                _ = ((x N : ℝ) ^ M * (y_N_M : ℝ)) ^ (1 / (k : ℝ)) := by
                    rw [hcast]
                _ = (x N : ℝ) ^ ((M : ℝ) / (k : ℝ)) *
                    (y_N_M : ℝ) ^ (1 / (k : ℝ)) := by
                    rw [Real.mul_rpow (pow_nonneg (Nat.cast_nonneg _) _)
                      (Nat.cast_nonneg _)]
                    congr 1
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
                    ring_nf
                _ = (x N : ℝ) ^ (1 / (N : ℝ)) * (y_N_M : ℝ) ^ (1 / (k : ℝ)) := by
                    congr 1
                    have hk_eq : (k : ℝ) = (N : ℝ) * (M : ℝ) := by
                      simp [k, Nat.cast_mul]
                    rw [hk_eq]; field_simp
                _ = (x N : ℝ) ^ (1 / (N : ℝ)) *
                    ((y_N_M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) := by
                    congr 1; rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1
                    have hk_eq : (k : ℝ) = (N : ℝ) * (M : ℝ) := by
                      simp [k, Nat.cast_mul]
                    rw [hk_eq]; field_simp

            -- (y^{1/M})^{1/N} < (1+ε/4)^{1/N} ≤ 1+ε/4
            have hy_final : ((y_N_M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) <
                (1 + ε / 4) ^ (1 / (N : ℝ)) := by
              apply Real.rpow_lt_rpow (by positivity) hy_M_bound
              exact div_pos (by norm_num : (0 : ℝ) < 1) hN_pos

            have hexp_bound : (1 + ε / 4) ^ (1 / (N : ℝ)) ≤ 1 + ε / 4 := by
              have hN_ge1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
              have hexp_le1 : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; exact hN_ge1_real
              have hbase_ge1 : (1 : ℝ) ≤ 1 + ε / 4 := by linarith
              calc (1 + ε / 4) ^ (1 / (N : ℝ)) ≤ (1 + ε / 4) ^ (1 : ℝ) := by
                      apply Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le1
                _ = 1 + ε / 4 := Real.rpow_one _

            -- (1+ε/4)² < 1+ε since ε < 8
            have hsq_bound : (1 + ε / 4) * (1 + ε / 4) < 1 + ε := by
              have h1 : (1 + ε / 4) * (1 + ε / 4) = 1 + ε / 2 + (ε / 4) ^ 2 := by ring
              have h3 : (ε / 4) ^ 2 < ε / 2 := by
                have hε4 : ε / 4 < 2 := by linarith
                have hε4_pos : 0 < ε / 4 := by linarith
                calc (ε / 4) ^ 2 = (ε / 4) * (ε / 4) := sq _
                  _ < (ε / 4) * 2 := by apply mul_lt_mul_of_pos_left hε4 hε4_pos
                  _ = ε / 2 := by ring
              linarith

            calc sInf _ ≤ (z k : ℝ) ^ (1 / (k : ℝ)) := csInf_le hbdd hmem
              _ ≤ (x N : ℝ) ^ (1 / (N : ℝ)) *
                  (((hinner N hN_ge1).choose M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) := hz_rpow_le
              _ < (x N : ℝ) ^ (1 / (N : ℝ)) * (1 + ε / 4) := by
                  apply mul_lt_mul_of_pos_left (lt_of_lt_of_le hy_final hexp_bound)
                  exact Real.rpow_pos_of_pos hx_pos _
              _ < (1 + ε / 4) * (1 + ε / 4) := by
                  apply mul_lt_mul_of_pos_right hx_N_bound (by linarith)
              _ < 1 + ε := hsq_bound

        -- Lower bound (1 ≤ sInf):
        -- z_k ≥ 1 for all k ≥ 1, so z_k^{1/k} ≥ 1.
        · have hne : ((fun j => (z j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j}).Nonempty :=
            ⟨(z 1 : ℝ) ^ 1, 1, Nat.le_refl 1, by simp⟩
          apply le_csInf hne
          intro v hv
          obtain ⟨k, hk, rfl⟩ := hv
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
              (Nat.one_le_iff_ne_zero.mp hk))
          -- Need z k ≥ 1
          -- First establish x_n ≥ 1 for n ≥ 1 (from sInf = 1)
          have hx_ge1 : ∀ n, n ≥ 1 → x n ≥ 1 := by
            intro n hn
            by_contra hc; push_neg at hc
            have hxn0 : x n = 0 := Nat.lt_one_iff.mp hc
            have hmem : (x n : ℝ) ^ (1 / (n : ℝ)) ∈
                (fun j => (x j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j} := ⟨n, hn, rfl⟩
            have hbdd : BddBelow ((fun j => (x j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j}) := by
              use 0; intro c hc'; obtain ⟨m, _, rfl⟩ := hc'; positivity
            have hge := csInf_le hbdd hmem
            rw [hx_lim] at hge
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
                (Nat.one_le_iff_ne_zero.mp hn))
            have h1_div_ne : 1 / (n : ℝ) ≠ 0 := one_div_ne_zero (ne_of_gt hn_pos)
            have h0_rpow : (0 : ℝ) ^ (1 / (n : ℝ)) = 0 := Real.zero_rpow h1_div_ne
            simp only [hxn0, Nat.cast_zero, h0_rpow] at hge
            linarith

          -- Similarly, y_{d,m} ≥ 1 for m ≥ 1 (from each inner sInf = 1)
          have hy_ge1 : ∀ d (hd1 : d ≥ 1) m, m ≥ 1 → (hinner d hd1).choose m ≥ 1 := by
            intro d hd1 m hm
            let y := (hinner d hd1).choose
            have hy_lim := (hinner d hd1).choose_spec.2
            by_contra hc; push_neg at hc
            have hym0 : y m = 0 := Nat.lt_one_iff.mp hc
            have hmem : (y m : ℝ) ^ (1 / (m : ℝ)) ∈
                (fun j => (y j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j} := ⟨m, hm, rfl⟩
            have hbdd : BddBelow ((fun j => (y j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j}) := by
              use 0; intro c hc'; obtain ⟨j, _, rfl⟩ := hc'; positivity
            have hge := csInf_le hbdd hmem
            rw [hy_lim] at hge
            have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
                (Nat.one_le_iff_ne_zero.mp hm))
            have h1_div_ne : 1 / (m : ℝ) ≠ 0 := one_div_ne_zero (ne_of_gt hm_pos)
            have h0_rpow : (0 : ℝ) ^ (1 / (m : ℝ)) = 0 := Real.zero_rpow h1_div_ne
            simp only [hym0, Nat.cast_zero, h0_rpow] at hge
            linarith

          have hz_ge1 : z k ≥ 1 := by
            -- z k = min' over factorizations of x_d^m * y_{d,m}
            -- Each product ≥ 1, so min ≥ 1
            have hk1 : k ≥ 1 := hk
            simp only [z, hk1, dite_true]
            have hne : k.divisors.Nonempty := Nat.nonempty_divisors.mpr
                (Nat.one_le_iff_ne_zero.mp hk1)
            let valsAttach := k.divisors.attach.image (fun ⟨d, hd⟩ => factorVal k d hd)
            have hne' : valsAttach.Nonempty := by
              rw [Finset.image_nonempty, Finset.attach_nonempty_iff]; exact hne
            -- Every element in valsAttach is ≥ 1
            have hall_ge1 : ∀ v ∈ valsAttach, v ≥ 1 := by
              intro v hv
              rw [Finset.mem_image] at hv
              obtain ⟨⟨d, hd_mem⟩, _, rfl⟩ := hv
              -- factorVal k d hd_mem = x d ^ m * (hinner d hd1).choose m
              simp only [factorVal]
              have hdiv : d ∣ k ∧ k ≠ 0 := Nat.mem_divisors.mp hd_mem
              have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr
                  (fun h => hdiv.2 (Nat.eq_zero_of_zero_dvd (h ▸ hdiv.1)))
              let m := k / d
              have hm1 : 1 ≤ m := by
                have hd_pos : 0 < d := Nat.one_le_iff_ne_zero.mp hd1 |> Nat.pos_of_ne_zero
                exact Nat.one_le_div_iff hd_pos |>.mpr
                    (Nat.le_of_dvd (Nat.pos_of_ne_zero hdiv.2) hdiv.1)
              have hxd : x d ≥ 1 := hx_ge1 d hd1
              have hym : (hinner d hd1).choose m ≥ 1 := hy_ge1 d hd1 m hm1
              calc x d ^ m * (hinner d hd1).choose m
                  ≥ 1 ^ m * 1 := Nat.mul_le_mul (Nat.pow_le_pow_left hxd m) hym
                _ = 1 := by simp
            exact Finset.le_min' valsAttach hne' 1 hall_ge1
          calc 1 = 1 ^ (1 / (k : ℝ)) := by simp
            _ ≤ (z k : ℝ) ^ (1 / (k : ℝ)) := by
                apply Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
                · exact Nat.one_le_cast.mpr hz_ge1
                · exact div_nonneg (by norm_num) (le_of_lt hk_pos)
  · intro h; exact AsympRel.of_le h

/-- Lemma str_props (iv): If ∀n ∈ ℕ, na ≤ na' + s, then a ≲ a'.

    Proof from Strassen (tex file):
    1. Assume a' ≠ 0. Find k with s ≤ k·a' (archimedean).
    2. Substitute m = k·n in the original bound:
       (kn)·a ≤ (kn)·a' + s ≤ (kn)·a' + k·a' = k·(n+1)·a'.
       This is: (n·a)·k ≤ ((n+1)·a')·k.
    3. Apply asymp_of_mul_cancel (ii) with b = k to get: n·a ≲ (n+1)·a'.
    4. By induction using transitivity of ≲:
       a^N ≲ a^{N-1}·a'·2 ≲ ... ≲ (a')^N·(N+1).
    5. Since (N+1)^{1/N} → 1, we get a ≲≲ a' (double asymptotic).
    6. Apply asymp_asymp_eq_asymp (iii) to collapse to a ≲ a'. -/
theorem StrassenPreorder.asymp_of_bounded_diff (p : StrassenPreorder S)
    {a a' : S} (s : S) (ha' : a' ≠ 0) (h : ∀ n : ℕ, p.rel (n • a) (n • a' + s)) :
    AsympRel p a a' := by
  -- Following tex proof of str_props (iv): "We may assume a_1 ≠ 0"
  obtain ⟨k, hk⟩ := p.archimedean s a' ha'
  -- Step 1: Substitute m = k·n in the original bound to get (n·a)·k ≤ ((n+1)·a')·k
  -- From h applied to m = k·n: (k·n)·a ≤ (k·n)·a' + s ≤ (k·n)·a' + k·a' = k·(n+1)·a'
  have hlinear : ∀ n : ℕ, p.rel ((n • a) * k) (((n + 1) • a') * k) := by
      intro n
      -- Apply h with m = k * n
      have h1 := h (k * n)
      -- h1 : (k*n)•a ≤ (k*n)•a' + s
      -- Since s ≤ k*a', we have (k*n)•a' + s ≤ (k*n)•a' + k*a' = (k*n + k)•a' = k*(n+1)•a'
      have h2 : p.rel ((k * n) • a' + s) ((k * n) • a' + k * a') := by
        have hks : p.rel s (k * a') := hk
        have := p.add_mono s (k * a') ((k * n) • a') hks
        simp only [add_comm ((k * n) • a')] at this ⊢
        exact this
      have h3 : (k * n) • a' + k * a' = (k * (n + 1)) • a' := by
        rw [Nat.mul_add, Nat.mul_one, add_smul]
        simp only [nsmul_eq_mul, Nat.cast_mul]
      rw [h3] at h2
      have hbound : p.rel ((k * n) • a) ((k * (n + 1)) • a') := p.trans _ _ _ h1 h2
      -- Rewrite (k*n)•a = (n•a)·k and (k*(n+1))•a' = ((n+1)•a')·k
      have eq1 : (k * n) • a = (n • a) * k := by
        simp only [nsmul_eq_mul, Nat.cast_mul]; ring
      have eq2 : (k * (n + 1)) • a' = ((n + 1) • a') * k := by
        simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
      rw [eq1, eq2] at hbound
      exact hbound
  -- Step 2: Apply asymp_of_mul_cancel to get n·a ≲ (n+1)·a' for each n
  -- This requires k ≠ 0 in S. Handle the case k = 0 separately.
  by_cases hk0 : (k : S) = 0
  · -- If k = 0 in S, then s ≤ 0 in the preorder (since s ≤ k*a' = 0*a' = 0).
    -- Combined with 0 ≤ s (zero_le), this means s ≈ 0.
    -- Then the original bound becomes n•a ≤ n•a' + 0 = n•a'.
    -- From 1•a ≤ 1•a', i.e., a ≤ a', gives a ≲ a' via AsympRel.of_le.
    have hs0 : p.rel s 0 := by
      have hks : p.rel s (k * a') := hk
      simp only [hk0, zero_mul] at hks
      exact hks
    have hbound_simple : ∀ n : ℕ, p.rel (n • a) (n • a') := by
      intro n
      have := h n
      have h0 : p.rel (n • a' + s) (n • a' + 0) := by
        have h0s := p.add_mono s 0 (n • a') hs0
        simp only [add_comm (n • a')] at h0s ⊢
        exact h0s
      simp only [add_zero] at h0
      exact p.trans _ _ _ this h0
    -- From 1•a ≤ 1•a', i.e., a ≤ a'
    have ha_le_a' : p.rel a a' := by
      have := hbound_simple 1
      simp only [one_smul] at this
      exact this
    exact AsympRel.of_le ha_le_a'
  · -- k ≠ 0 in S: Apply asymp_of_mul_cancel
    have hasym_step : ∀ n : ℕ, AsympRel p (n • a) ((n + 1) • a') := by
      intro n
      have hrel := hlinear n
      exact p.asymp_of_mul_cancel hk0 hrel
    -- Step 3: By induction, show a ≲≲ a' using hasym_step
    -- The tex proof: a^N ≲ a^{N-1}·a'·2 ≲ ... ≲ (a')^N·(N+1)
    -- This is a double asymptotic: outer witness (N+1), inner from each step
    have hasym2 : AsympRel (asympPreorder p) a a' := by
      -- Use witness (N+1) for the outer relation
      -- At each N: (asympPreorder p).rel (a^N) ((a')^N * (N+1))
      -- means AsympRel p (a^N) ((a')^N * (N+1))
      use fun N => N + 1
      constructor
      · -- Show AsympRel p (a^N) ((a')^N * (N+1)) for N ≥ 1
        -- By induction: a^N ≲ a^{N-1}·a'·2 ≲ ... ≲ (a')^N·(N+1)
        -- Each step uses hasym_step: k·a ≲ (k+1)·a'
        intro N hN
        -- Induction on N
        induction N with
        | zero => omega
        | succ N ih =>
          by_cases hN' : N = 0
          · -- Base: a^1 ≲ a'·2
            subst hN'
            have hbase := hasym_step 1
            simp only [one_smul, nsmul_eq_mul] at hbase
            -- hbase : AsympRel p a (↑(1+1) * a')
            -- Need: (asympPreorder p).rel (a^1) (a'^1 * 2)
            change (asympPreorder p).rel (a^1) (a'^1 * ↑2)
            simp only [pow_one]
            -- ↑(1+1) * a' = a' * ↑2
            have heq : (↑(1 + 1 : ℕ) : S) * a' = a' * ↑(2 : ℕ) := by norm_cast; ring
            rw [heq] at hbase
            exact hbase
          · -- Inductive: a^{N+1} ≲ (a')^{N+1}·(N+2)
            -- From IH: a^N ≲ (a')^N·(N+1)
            -- From hasym_step(N+1): (N+1)·a ≲ (N+2)·a'
            --
            -- The tex approach: a^{N+1} = a · a^N
            -- Chain: a·a^N ≲ a·(a')^N·(N+1) = (a')^N·((N+1)·a)
            --        ≲ (a')^N·((N+2)·a') = (a')^{N+1}·(N+2)
            have hN1 : N ≥ 1 := Nat.one_le_iff_ne_zero.mpr hN'
            have hih := ih hN1
            -- Step 1: a * a^N ≲ a * (a')^N * (N+1)
            have hmul_ih : AsympRel p (a * a^N) (a * (a'^N * ↑(N + 1))) := by
              have := (asympPreorder p).mul_mono (a^N) (a'^N * ↑(N + 1)) a hih
              simp only [mul_comm a] at this ⊢
              exact this
            -- Rewrite: a * (a')^N * (N+1) = (a')^N * ((N+1) * a)
            have hmul_ih' : AsympRel p (a * a^N) (a'^N * (↑(N + 1) * a)) := by
              have heq : a * (a'^N * ↑(N + 1)) = a'^N * (↑(N + 1) * a) := by ring
              rw [← heq]; exact hmul_ih
            -- Step 2: (a')^N * ((N+1)*a) ≲ (a')^N * ((N+2)*a')
            have hstep := hasym_step (N + 1)
            simp only [nsmul_eq_mul] at hstep
            have hmul_step : AsympRel p (a'^N * (↑(N + 1) * a)) (a'^N * (↑(N + 2) * a')) := by
              have := (asympPreorder p).mul_mono (↑(N + 1) * a) (↑(N + 2) * a') (a'^N) hstep
              have heq1 : (↑(N + 1) * a) * a'^N = a'^N * (↑(N + 1) * a) := by ring
              have heq2 : (↑(N + 2) * a') * a'^N = a'^N * (↑(N + 2) * a') := by ring
              rw [heq1, heq2] at this; exact this
            -- Chain the two
            have hchain := AsympRel.trans hmul_ih' hmul_step
            -- Now show a^{N+1} = a * a^N and (a')^{N+1}*(N+2) = (a')^N * (N+2) * a'
            change (asympPreorder p).rel (a^(N+1)) (a'^(N+1) * ↑(N + 2))
            have hlhs : a^(N+1) = a * a^N := by rw [pow_succ]; ring
            have hrhs : a'^(N+1) * ↑(N + 2) = a'^N * (↑(N + 2) * a') := by
              rw [pow_succ]; ring
            rw [hlhs, hrhs]; exact hchain
      · -- sInf((N+1)^{1/N}) = 1
        -- Standard analysis: (N+1)^{1/N} → 1 as N → ∞
        have htendsto : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)))
            Filter.atTop (nhds 1) := by
          have hreal : Filter.Tendsto (fun x : ℝ => x ^ (1 / (1 * x + (-1))))
              Filter.atTop (nhds 1) := tendsto_rpow_div_mul_add 1 1 (-1) (by norm_num)
          simp only [one_mul] at hreal
          have hnat : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ))
              Filter.atTop Filter.atTop := by
            rw [Filter.tendsto_atTop_atTop]
            intro b
            use max 0 ⌈b⌉₊
            intro n hn
            simp only [Nat.cast_add, Nat.cast_one]
            calc b ≤ max 0 (⌈b⌉₊ : ℝ) := by simp only [le_max_iff, or_true, Nat.le_ceil]
              _ ≤ (n : ℝ) := by exact_mod_cast hn
              _ ≤ n + 1 := by linarith
          have hcomp := hreal.comp hnat
          simp only [Function.comp_def] at hcomp
          refine hcomp.congr ?_
          intro n
          simp only [Nat.cast_add, Nat.cast_one]
          congr 1; ring
        apply le_antisymm
        · apply le_of_forall_pos_lt_add
          intro ε hε
          rw [Metric.tendsto_atTop] at htendsto
          obtain ⟨N, hN⟩ := htendsto ε hε
          let M := max N 1
          have hM1 : M ≥ 1 := le_max_right N 1
          have hMN : M ≥ N := le_max_left N 1
          have hmem : ((M + 1 : ℕ) : ℝ) ^ (1 / (M : ℝ)) ∈
              (fun n => ((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n} := by
            use M; exact ⟨hM1, rfl⟩
          have hbdd : BddBelow ((fun n => ((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) ''
              {n : ℕ | 1 ≤ n}) := by
            use 1; intro z hz; obtain ⟨n, hn, rfl⟩ := hz
            have hn_pos : (0 : ℝ) < n :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
            calc 1 = 1 ^ (1 / (n : ℝ)) := by simp
              _ ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) := by
                  apply Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
                  · simp only [Nat.cast_add, Nat.cast_one]; linarith
                  · exact div_nonneg (by norm_num) (le_of_lt hn_pos)
          have hdist := hN M hMN
          rw [Real.dist_eq] at hdist
          calc sInf _ ≤ ((M + 1 : ℕ) : ℝ) ^ (1 / (M : ℝ)) := csInf_le hbdd hmem
            _ < 1 + ε := by linarith [(abs_lt.mp hdist).2]
        · have hne : ((fun n => ((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) ''
              {n : ℕ | 1 ≤ n}).Nonempty := by
            use ((1 + 1 : ℕ) : ℝ) ^ (1 / (1 : ℝ)); use 1; simp
          apply le_csInf hne
          intro z hz; obtain ⟨n, hn, rfl⟩ := hz
          have hn_pos : (0 : ℝ) < n :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
          calc 1 = 1 ^ (1 / (n : ℝ)) := by simp
            _ ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) := by
                apply Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
                · simp only [Nat.cast_add, Nat.cast_one]; linarith
                · exact div_nonneg (by norm_num) (le_of_lt hn_pos)
    -- Apply asymp_asymp_eq_asymp to collapse ≲≲ to ≲
    rw [asymp_asymp_eq_asymp] at hasym2
    exact hasym2

/-- Lemma str_props (i): If a + b ≤ a' + b then a ≲ a'.
    Proof: From add_cancel_induction, ∀n, na + b ≤ na' + b, i.e., na ≤ na' + b.
    Then apply asymp_of_bounded_diff.
    Special case when a' = 0: Either a = 0 (trivial) or we get contradiction via 2r ≤ r. -/
theorem StrassenPreorder.asymp_of_add_cancel (p : StrassenPreorder S)
    {a a' b : S} (h : p.rel (a + b) (a' + b)) :
    AsympRel p a a' := by
  -- Case split on a' = 0
  by_cases ha' : a' = 0
  · -- Case a' = 0: From a + b ≤ b, either a = 0 or we get contradiction
    subst ha'
    simp only [zero_add] at h
    -- h : a + b ≤ b
    by_cases ha : a = 0
    · -- If a = 0: 0 ≲ 0 by reflexivity
      subst ha; exact AsympRel.refl 0
    · -- If a ≠ 0: Derive contradiction via tex proof
      -- From a + b ≤ b, by induction: ∀q, q•a + b ≤ b
      have hq : ∀ q : ℕ, p.rel (q • a + b) b := by
        intro q
        induction q with
        | zero => simp only [zero_smul, zero_add]; exact p.refl b
        | succ q ih =>
          -- (q+1)a + b = qa + (a + b) ≤ qa + b [by h] ≤ b [by ih]
          have h1 : p.rel (q • a + (a + b)) (q • a + b) := by
            have := p.add_mono (a + b) b (q • a) h
            simp only [add_comm (q • a)] at this ⊢; exact this
          have h12 : p.rel (q • a + (a + b)) b := p.trans _ _ _ h1 ih
          simp only [succ_nsmul] at h12 ⊢
          convert h12 using 1; ring
      -- By archimedean on b and 1: ∃r, b ≤ r
      by_cases h1 : (1 : S) = 0
      · -- If 1 = 0 in S, then S is trivial and everything is 0
        have ha0 : a = 0 := by
          have : a = a * 1 := by ring
          rw [this, h1, mul_zero]
        exact absurd ha0 ha
      · -- 1 ≠ 0: Use archimedean
        obtain ⟨r, hr⟩ := p.archimedean b 1 h1
        simp only [mul_one] at hr
        -- By archimedean on 2r and a: ∃q, 2r ≤ q•a
        obtain ⟨q, hq2r⟩ := p.archimedean (2 * r) a ha
        -- From hq: q•a + b ≤ b ≤ r
        have hqab_le_r : p.rel (q • a + b) r := p.trans _ _ _ (hq q) hr
        -- q•a ≤ q•a + b (by zero_le on b)
        have hqa_le_qab : p.rel (q • a) (q • a + b) := by
          have hzero := p.zero_le b
          have h1 : p.rel (0 + q • a) (b + q • a) := p.add_mono 0 b (q • a) hzero
          simp only [zero_add] at h1
          have eq : b + q • a = q • a + b := by ring
          rw [eq] at h1; exact h1
        -- Chain: 2r ≤ q*a ≤ q•a + b ≤ r (where q•a = q*a)
        -- First, note that hq2r gives rel (2 * ↑r) (↑q * a)
        -- And q•a = ↑q * a, so hqa_le_qab gives rel (↑q * a) (↑q * a + b)
        simp only [nsmul_eq_mul] at hqa_le_qab hqab_le_r
        -- Now chain: 2↑r ≤ ↑q*a ≤ ↑q*a + b ≤ ↑r
        have h2r_le_r : p.rel ((2 : ℕ) * r : S) (r : S) := by
          have h1 : p.rel (2 * (r : S)) (↑q * a) := hq2r
          have h2 : p.rel (↑q * a) (↑q * a + b) := hqa_le_qab
          have h3 : p.rel (↑q * a + b) (r : S) := hqab_le_r
          exact p.trans _ _ _ h1 (p.trans _ _ _ h2 h3)
        -- 2r ≤ r in S means 2r ≤ r in ℕ by nat_compat
        have hcast : ((2 : ℕ) * r : S) = ((2 * r : ℕ) : S) := by simp [Nat.cast_mul]
        rw [hcast] at h2r_le_r
        have hnat := (p.nat_compat (2 * r) r).mpr h2r_le_r
        -- 2r ≤ r in ℕ means r = 0 (since 2r > r for r ≥ 1)
        have hr0 : r = 0 := by omega
        -- If r = 0, then b ≤ 0 and 0 ≤ q * a, giving 0 ≤ q * a ≤ q * a + b ≤ 0
        subst hr0
        simp only [Nat.cast_zero, mul_zero] at hr hq2r
        -- hr : b ≤ 0, hq2r : 0 ≤ q * a, hqab_le_r : q * a + b ≤ 0
        simp only [Nat.cast_zero] at hqab_le_r
        -- From 0 ≤ a (zero_le) and q * a + b ≤ 0
        -- We have 0 ≤ q * a (from hq2r) and q * a ≤ q * a + b (from zero_le b)
        -- And q * a + b ≤ 0. So if q ≥ 1, we get a ≤ q * a ≤ 0, giving a ≤ 0.
        -- Combined with 0 ≤ a, we have 0 ≈ a.
        -- But we need a = 0. In the semiring, from 0 ≤ a ≤ 0, use nat_compat...
        -- Actually, we can't prove a = 0 without antisymmetry.
        -- But from a + b ≤ b ≤ 0 and 0 ≤ 1*a = a, if we take q = 1:
        -- From hq 1: 1*a + b ≤ b, i.e., a + b ≤ b
        -- This gives a + b ≤ b ≤ 0 and 0 ≤ a ≤ a + b (by zero_le on b)
        -- So a ≤ a + b ≤ 0, giving a ≤ 0, i.e., p.rel a 0
        have ha_le_0 : p.rel a 0 := by
          -- From hq2r: 0 ≤ q * a, i.e., p.rel 0 (q * a)
          -- Need: p.rel a 0
          -- Chain: a ≤ a + b (zero_le on b) and a + b ≤ b (from hq 1) and b ≤ 0 (hr)
          have hab_le_b := hq 1
          simp only [one_smul] at hab_le_b
          -- hab_le_b : a + b ≤ b
          have hb_le_0 : p.rel b 0 := hr
          have hab_le_0 : p.rel (a + b) 0 := p.trans _ _ _ hab_le_b hb_le_0
          -- a ≤ a + b (via zero_le on b and add)
          have ha_le_ab : p.rel a (a + b) := by
            have h0b := p.zero_le b
            have := p.add_mono 0 b a h0b
            simp only [zero_add, add_comm b a] at this; exact this
          exact p.trans _ _ _ ha_le_ab hab_le_0
        -- Now we have both p.rel 0 a (zero_le) and p.rel a 0
        -- But a ≠ 0 by assumption. This seems like we can't get a true contradiction
        -- without antisymmetry. Let's use nat_compat on 0 and 1.
        -- If p.rel 1 0, then by nat_compat, 1 ≤ 0 in ℕ, contradiction.
        -- From a ≤ 0 and 0 ≤ a, can we derive 1 ≤ 0?
        -- Not directly... but we can use archimedean on a.
        -- Since a ≠ 0, ∃m, 1 ≤ m * a. Then 1 ≤ m * a ≤ m * 0 = 0 gives 1 ≤ 0.
        obtain ⟨m, hm⟩ := p.archimedean 1 a ha
        have hma_le_0 : p.rel (m * a) 0 := by
          have := p.mul_mono a 0 m ha_le_0
          simp only [zero_mul] at this
          rw [mul_comm a (m : S)] at this; exact this
        have h1_le_0 : p.rel (1 : S) 0 := p.trans _ _ _ hm hma_le_0
        exact (p.not_rel_one_zero h1_le_0).elim
  · -- Case a' ≠ 0: Use asymp_of_bounded_diff
    -- Step 1: Prove ∀q, qa + b ≤ qa' + b by induction
    have hq : ∀ q : ℕ, p.rel (q • a + b) (q • a' + b) := by
      intro q
      induction q with
      | zero => simp only [zero_smul, zero_add]; exact p.refl b
      | succ q ih =>
        have h1 : p.rel (q • a + (a + b)) (q • a + (a' + b)) := by
          have := p.add_mono (a + b) (a' + b) (q • a) h
          simp only [add_comm (q • a)] at this ⊢; exact this
        have h2 : p.rel (q • a + (a' + b)) ((q • a' + b) + a') := by
          have h_ih : p.rel ((q • a + b) + a') ((q • a' + b) + a') := p.add_mono _ _ a' ih
          have eq1 : q • a + (a' + b) = (q • a + b) + a' := by ring
          rw [eq1]; exact h_ih
        have h3 : p.rel ((q • a' + b) + a') ((q + 1) • a' + b) := by
          have eq : (q • a' + b) + a' = (q + 1) • a' + b := by simp only [succ_nsmul]; ring
          rw [eq]; exact p.refl _
        have h12 : p.rel (q • a + (a + b)) ((q • a' + b) + a') := p.trans _ _ _ h1 h2
        have h123 : p.rel (q • a + (a + b)) ((q + 1) • a' + b) := p.trans _ _ _ h12 h3
        simp only [succ_nsmul] at h123 ⊢
        convert h123 using 1; ring
    -- Step 2: Get ∀n, na ≤ na' + b
    have hbounded : ∀ n : ℕ, p.rel (n • a) (n • a' + b) := by
      intro n
      have hle : p.rel (n • a) (n • a + b) := by
        have hzero := p.zero_le b
        have h1 : p.rel (0 + n • a) (b + n • a) := p.add_mono 0 b (n • a) hzero
        simp only [zero_add] at h1
        have eq : b + n • a = n • a + b := by ring
        rw [eq] at h1; exact h1
      exact p.trans _ _ _ hle (hq n)
    -- Step 3: Apply asymp_of_bounded_diff
    exact asymp_of_bounded_diff p b ha' hbounded

end AsymptoticSpectrumDuality

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

/-!
# Maximal Strassen Preorders

This file proves the existence of maximal Strassen preorders using Zorn's lemma,
and establishes their key properties: totality and closure under asymptotic.

## Main Results

* `exists_maximal_strassen` : Every Strassen preorder extends to a maximal one
* `maximal_is_total` : Maximal Strassen preorders are total (Lemma str_total)
* `maximal_eq_asymp` : Maximal preorders are closed under asymptotic (Lemma str_maxisclos)
* `extend_strassen` : Extension lemma for non-comparable pairs (Lemma str_extend)

## References

* Strassen (1988), The asymptotic spectrum of tensors
-/

namespace AsymptoticSpectrumDuality

open StrassenPreorder

variable {S : Type*} [CommSemiring S]

/-! ### The Poset of Strassen Preorders -/

/-- The set of Strassen preorders containing p, ordered by inclusion -/
def StrassenPoset (p : StrassenPreorder S) :=
  { q : StrassenPreorder S // p ≤ q }

instance (p : StrassenPreorder S) : LE (StrassenPoset p) where
  le q r := q.val ≤ r.val

instance (p : StrassenPreorder S) : Preorder (StrassenPoset p) where
  le := (· ≤ ·)
  le_refl q := le_refl q.val
  le_trans q r s hqr hrs := le_trans hqr hrs

/-- The union of a chain of Strassen preorders is a Strassen preorder -/
theorem chain_sup_strassen (p : StrassenPreorder S)
    (c : Set (StrassenPoset p)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    ∃ q : StrassenPreorder S, p ≤ q ∧ ∀ r ∈ c, r.val ≤ q := by
  -- Define the union relation: a ≤_∪ b iff ∃ r ∈ c, a ≤_r b
  let unionRel : S → S → Prop := fun a b => ∃ r ∈ c, r.val.rel a b
  -- Prove this is a Strassen preorder
  have hrefl : ∀ a, unionRel a a := by
    intro a
    obtain ⟨r, hr⟩ := hne
    exact ⟨r, hr, r.val.refl a⟩
  have htrans : ∀ a b d, unionRel a b → unionRel b d → unionRel a d := by
    intro a b d ⟨r1, hr1, hab⟩ ⟨r2, hr2, hbd⟩
    -- r1 and r2 are comparable in the chain
    rcases hc.total hr1 hr2 with hle | hge
    · -- r1 ≤ r2, so use r2
      exact ⟨r2, hr2, r2.val.trans a b d (hle a b hab) hbd⟩
    · -- r2 ≤ r1, so use r1
      exact ⟨r1, hr1, r1.val.trans a b d hab (hge b d hbd)⟩
  have hzero : ∀ a, unionRel 0 a := by
    intro a
    obtain ⟨r, hr⟩ := hne
    exact ⟨r, hr, r.val.zero_le a⟩
  have hnat : ∀ n m : ℕ, n ≤ m ↔ unionRel (n : S) (m : S) := by
    intro n m
    constructor
    · intro hnm
      obtain ⟨r, hr⟩ := hne
      exact ⟨r, hr, (r.val.nat_compat n m).mp hnm⟩
    · intro ⟨r, _, hr⟩
      exact (r.val.nat_compat n m).mpr hr
  have hadd : ∀ a b s, unionRel a b → unionRel (a + s) (b + s) := by
    intro a b s ⟨r, hr, hab⟩
    exact ⟨r, hr, r.val.add_mono a b s hab⟩
  have hmul : ∀ a b s, unionRel a b → unionRel (a * s) (b * s) := by
    intro a b s ⟨r, hr, hab⟩
    exact ⟨r, hr, r.val.mul_mono a b s hab⟩
  have harch : ∀ a b, b ≠ 0 → ∃ r : ℕ, unionRel a (r * b) := by
    intro a b hb
    obtain ⟨s, hs⟩ := hne
    obtain ⟨r, hr⟩ := s.val.archimedean a b hb
    exact ⟨r, s, hs, hr⟩
  -- Package into StrassenPreorder
  let q : StrassenPreorder S := {
    rel := unionRel
    refl := hrefl
    trans := htrans
    zero_le := hzero
    nat_compat := hnat
    add_mono := hadd
    mul_mono := hmul
    archimedean := harch
  }
  refine ⟨q, ?_, ?_⟩
  · -- p ≤ q
    intro a b hab
    obtain ⟨r, hr⟩ := hne
    have hpr : p ≤ r.val := r.property
    exact ⟨r, hr, hpr a b hab⟩
  · -- ∀ r ∈ c, r.val ≤ q
    intro r hr a b hab
    exact ⟨r, hr, hab⟩

/-- Every Strassen preorder extends to a maximal one (Zorn's lemma) -/
theorem exists_maximal_strassen (p : StrassenPreorder S) :
    ∃ q : StrassenPreorder S, p ≤ q ∧ q.IsMaximal := by
  -- Apply Zorn's lemma
  have hzorn : ∃ m : StrassenPoset p, IsMax m := zorn_le ?_
  · obtain ⟨m, hmmax⟩ := hzorn
    refine ⟨m.val, m.property, fun r hr => ?_⟩
    -- r ≥ m.val and we want r ≤ m.val
    -- First show p ≤ r
    have hpr : p ≤ r := StrassenPreorder.le_trans m.property hr
    -- Form r as element of StrassenPoset p
    let r' : StrassenPoset p := ⟨r, hpr⟩
    -- r' ≥ m in StrassenPoset
    have hr' : m ≤ r' := hr
    -- By maximality of m, r' ≤ m
    exact hmmax hr'
  · -- Every chain has an upper bound
    intro c hc
    by_cases hne : c.Nonempty
    · obtain ⟨q, hpq, hq⟩ := chain_sup_strassen p c hc hne
      exact ⟨⟨q, hpq⟩, fun r hr => hq r hr⟩
    · -- Empty chain: use p itself
      simp only [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨⟨p, StrassenPreorder.le_refl p⟩, fun r hr => (hne ▸ hr : r ∈ (∅ : Set _)).elim⟩

/-! ### Extension Lemma -/

/-- Lemma str_extend: If p = p≲ and a ̸≤_p b, then there exists q ⊇ p with b ≤_q a.
    Construction: x ≤_{a,b} y iff ∃ s, x + sa ≤_p y + sb -/
theorem extend_strassen (p : StrassenPreorder S)
    (hp : p.rel = (asympPreorder p).rel) (a b : S) (hnab : ¬ p.rel a b) :
    ∃ q : StrassenPreorder S, p ≤ q ∧ q.rel b a := by
  -- Define the extended relation
  let extRel : S → S → Prop := fun x y => ∃ s : S, p.rel (x + s * a) (y + s * b)
  -- Prove it's reflexive
  have hrefl : ∀ x, extRel x x := by
    intro x
    exact ⟨0, by simp only [zero_mul, add_zero]; exact p.refl x⟩
  -- Prove it's transitive
  have htrans : ∀ x y z, extRel x y → extRel y z → extRel x z := by
    intro x y z ⟨s, hs⟩ ⟨t, ht⟩
    use s + t
    -- From hs: x + s*a ≤ y + s*b
    -- From ht: y + t*a ≤ z + t*b
    -- Want: x + (s+t)*a ≤ z + (s+t)*b
    -- Strategy: add t*a to hs, add s*b to ht, then chain
    have hs' : p.rel (x + s * a + t * a) (y + s * b + t * a) := p.add_mono _ _ (t * a) hs
    have ht' : p.rel (y + t * a + s * b) (z + t * b + s * b) := p.add_mono _ _ (s * b) ht
    -- Note: y + s*b + t*a = y + t*a + s*b by commutativity
    have eq1 : y + s * b + t * a = y + t * a + s * b := by ring
    rw [eq1] at hs'
    -- Now hs': x + s*a + t*a ≤ y + t*a + s*b
    --     ht': y + t*a + s*b ≤ z + t*b + s*b
    have hchain : p.rel (x + s * a + t * a) (z + t * b + s * b) := p.trans _ _ _ hs' ht'
    -- Simplify: x + s*a + t*a = x + (s+t)*a and z + t*b + s*b = z + (s+t)*b
    have eq2 : x + s * a + t * a = x + (s + t) * a := by ring
    have eq3 : z + t * b + s * b = z + (s + t) * b := by ring
    rw [eq2, eq3] at hchain
    exact hchain
  -- Prove zero_le
  have hzero : ∀ x, extRel 0 x := by
    intro x
    exact ⟨0, by simp only [zero_mul, add_zero]; exact p.zero_le x⟩
  -- Other properties
  have hnat : ∀ n m : ℕ, n ≤ m ↔ extRel (n : S) (m : S) := by
    intro n m
    constructor
    · intro hnm
      exact ⟨0, by simp only [zero_mul, add_zero]; exact (p.nat_compat n m).mp hnm⟩
    · intro ⟨s, hs⟩
      -- Key: if n + sa ≤ m + sb but a ̸≤ b, then we must have n ≤ m
      -- This uses that p = p≲ (asymptotically closed)
      by_cases hs0 : s = 0
      · simp only [hs0, zero_mul, add_zero] at hs
        exact (p.nat_compat n m).mpr hs
      · -- When s ≠ 0, the argument uses asymptotic cancellation:
        -- From (n + sa) ≤_p (m + sb) and a ̸≤_p b, if n > m, then
        -- iterating would give a ≲ b (contradiction with hnab).
        by_contra hgt
        push_neg at hgt
        -- hgt : m < n, so m + 1 ≤ n
        have hmn : m + 1 ≤ n := hgt
        -- Step 1: p.rel (↑(m + 1)) (↑n) from nat_compat
        have hrel_mn : p.rel (↑(m + 1) : S) (↑n : S) := (p.nat_compat (m + 1) n).mp hmn
        -- Step 2: Add (n + s*a) to both sides of hrel_mn
        -- p.rel ((m + 1) + (n + s*a)) (n + (n + s*a))
        have h1 : p.rel ((↑(m + 1) : S) + (↑n + s * a)) ((↑n : S) + (↑n + s * a)) :=
          p.add_mono _ _ (↑n + s * a) hrel_mn
        -- Step 3: Add n to both sides of hs : p.rel (n + s*a) (m + s*b)
        -- p.rel (n + (n + s*a)) (n + (m + s*b))
        have h2 : p.rel ((↑n : S) + (↑n + s * a)) ((↑n : S) + (↑m + s * b)) := by
          have := p.add_mono _ _ (↑n : S) hs
          simp only [add_comm (↑n : S)] at this ⊢
          exact this
        -- Step 4: By transitivity: p.rel ((m + 1) + n + s*a) (n + m + s*b)
        have h3 : p.rel ((↑(m + 1) : S) + (↑n + s * a)) ((↑n : S) + (↑m + s * b)) :=
          p.trans _ _ _ h1 h2
        -- Rewrite to: p.rel ((1 + s*a) + (n + m)) ((s*b) + (n + m))
        have eq1 : (↑(m + 1) : S) + (↑n + s * a) = (1 + s * a) + (↑n + ↑m) := by
          simp only [Nat.cast_add, Nat.cast_one]; ring
        have eq2 : (↑n : S) + (↑m + s * b) = (s * b) + (↑n + ↑m) := by ring
        rw [eq1, eq2] at h3
        -- Step 5: Apply asymp_of_add_cancel: from (1 + s*a) + C ≤ (s*b) + C, get (1 + s*a) ≲ s*b
        have hasym1 : AsympRel p (1 + s * a) (s * b) := p.asymp_of_add_cancel h3
        -- Since p = p≲ (by hp), p.rel = AsympRel p, so hasym1 gives p.rel
        -- hp : p.rel = (asympPreorder p).rel, and (asympPreorder p).rel = AsympRel p
        have hasym1' : p.rel (1 + s * a) (s * b) := by rw [hp]; exact hasym1
        -- Step 6: From 0 ≤ 1 and add_mono, get s*a ≤ 1 + s*a
        have h4 : p.rel (s * a) (1 + s * a) := by
          have h0 := p.zero_le 1
          have h := p.add_mono 0 1 (s * a) h0
          -- h : p.rel (0 + s * a) (1 + s * a)
          simp only [zero_add] at h
          exact h
        -- Step 7: By transitivity: p.rel (s*a) (s*b)
        have h5 : p.rel (s * a) (s * b) := p.trans _ _ _ h4 hasym1'
        -- Rewrite using commutativity for asymp_of_mul_cancel (needs a*s not s*a)
        have h5' : p.rel (a * s) (b * s) := by
          simp only [mul_comm a s, mul_comm b s] at h5 ⊢; exact h5
        -- Step 8: Apply asymp_of_mul_cancel with s ≠ 0: a ≲ b
        have hasym2 : AsympRel p a b := p.asymp_of_mul_cancel hs0 h5'
        -- Since p = p≲, we have p.rel a b
        have hasym2' : p.rel a b := by rw [hp]; exact hasym2
        -- This contradicts hnab
        exact hnab hasym2'
  have hadd : ∀ x y t, extRel x y → extRel (x + t) (y + t) := by
    intro x y t ⟨s, hs⟩
    use s
    have h1 : (x + t + s * a) = (x + s * a + t) := by ring
    have h2 : (y + t + s * b) = (y + s * b + t) := by ring
    rw [h1, h2]
    exact p.add_mono _ _ t hs
  have hmul : ∀ x y t, extRel x y → extRel (x * t) (y * t) := by
    intro x y t ⟨s, hs⟩
    use s * t
    have h1 : (x * t + s * t * a) = (x + s * a) * t := by ring
    have h2 : (y * t + s * t * b) = (y + s * b) * t := by ring
    rw [h1, h2]
    exact p.mul_mono _ _ t hs
  have harch : ∀ x y, y ≠ 0 → ∃ r : ℕ, extRel x (r * y) := by
    intro x y hy
    obtain ⟨r, hr⟩ := p.archimedean x y hy
    exact ⟨r, 0, by simp only [zero_mul, add_zero]; exact hr⟩
  -- Package
  let q : StrassenPreorder S := {
    rel := extRel
    refl := hrefl
    trans := htrans
    zero_le := hzero
    nat_compat := hnat
    add_mono := hadd
    mul_mono := hmul
    archimedean := harch
  }
  refine ⟨q, ?_, ?_⟩
  · -- p ≤ q
    intro x y hxy
    exact ⟨0, by simp only [zero_mul, add_zero]; exact hxy⟩
  · -- q.rel b a
    exact ⟨1, by simp only [one_mul]; rw [add_comm a b]; exact p.refl (b + a)⟩

/-! ### Properties of Maximal Preorders -/

/-- Lemma str_maxisclos: If p is maximal, then p = p≲ (asymptotically closed) -/
theorem maximal_eq_asymp (p : StrassenPreorder S) (hmax : p.IsMaximal) :
    p.rel = (asympPreorder p).rel := by
  ext a b
  constructor
  · -- p.rel a b → (asympPreorder p).rel a b
    exact AsympRel.of_le
  · -- (asympPreorder p).rel a b → p.rel a b
    -- Since ≲ ⊇ ≤ and p is maximal, we have ≲ ⊆ ≤
    intro hasym
    have hle : p ≤ asympPreorder p := fun x y hxy => AsympRel.of_le hxy
    have hge : asympPreorder p ≤ p := hmax (asympPreorder p) hle
    exact hge a b hasym

/-- Lemma str_total: If p is maximal, then p is total -/
theorem maximal_is_total (p : StrassenPreorder S) (hmax : p.IsMaximal) :
    p.IsTotal := by
  intro a b
  by_contra h
  push_neg at h
  obtain ⟨hnab, hnba⟩ := h
  -- Use extend_strassen to get q ⊇ p with b ≤_q a
  have hpeq := maximal_eq_asymp p hmax
  obtain ⟨q, hpq, hqba⟩ := extend_strassen p hpeq a b hnab
  -- But then q > p, contradicting maximality
  have hqp : q ≤ p := hmax q hpq
  -- So p.rel b a, contradiction with hnba
  exact hnba (hqp b a hqba)

end AsymptoticSpectrumDuality

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

/-!
# Homomorphism Construction from Strassen Preorders

This file constructs the semiring homomorphism φ from a total Strassen preorder
to the nonnegative reals, following Lemma str_exis in Strassen (1988).

## Main Definitions

* `phiFromPreorder` : φ(a) = inf { r/s : sa ≤ r }
* `psiFromPreorder` : ψ(a) = sup { u/v : u ≤ va }

## Main Results

* `psi_le_phi` : ψ(a) ≤ φ(a)
* `phi_eq_psi_of_total` : For total preorders, φ = ψ
* `phi_is_hom_of_total` : For total preorders, φ is a semiring homomorphism
* `phi_monotone` : φ is monotone under the preorder
* `phi_reflects_of_maximal` : For maximal preorders, a ≤ b ↔ φ(a) ≤ φ(b)

## References

* Strassen (1988), The asymptotic spectrum of tensors, Lemma str_exis
-/

namespace AsymptoticSpectrumDuality

open StrassenPreorder

variable {S : Type*} [CommSemiring S]

/-! ### The φ and ψ Functions -/

/-- The set of ratios r/s where sa ≤ r -/
def phiSet (p : StrassenPreorder S) (a : S) : Set ℝ :=
  { x : ℝ | ∃ (r s : ℕ) (_ : s ≠ 0), p.rel (s • a) r ∧ x = (r : ℝ) / s }

/-- The set of ratios u/v where u ≤ va -/
def psiSet (p : StrassenPreorder S) (a : S) : Set ℝ :=
  { x : ℝ | ∃ (u v : ℕ) (_ : v ≠ 0), p.rel u (v • a) ∧ x = (u : ℝ) / v }

/-- φ(a) = inf { r/s : sa ≤ r } -/
noncomputable def phiFromPreorder (p : StrassenPreorder S) (a : S) : ℝ :=
  sInf (phiSet p a)

/-- ψ(a) = sup { u/v : u ≤ va } -/
noncomputable def psiFromPreorder (p : StrassenPreorder S) (a : S) : ℝ :=
  sSup (psiSet p a)

/-! ### Basic Properties of φ and ψ -/

/-- The phiSet is nonempty (by Archimedean property) -/
theorem phiSet_nonempty (p : StrassenPreorder S) (a : S) : (phiSet p a).Nonempty := by
  -- By archimedean property: for any a and b ≠ 0, there exists r with a ≤ r*b
  -- We need to find some nonzero b. Use b = 1 + a (which is nonzero by archimedean property
  -- of 1 with respect to b, or use zero_le differently)
  -- Actually simpler: by archimedean on (1•a) with respect to b = 1+1 = 2:
  -- First check if 1 = 0 in S (trivial ring) or not
  by_cases h : (1 : S) = 0
  · -- Trivial ring case: everything is 0, so 1•a = 0 ≤ 0
    use 0
    refine ⟨0, 1, Nat.one_ne_zero, ?_, by simp⟩
    simp only [one_smul, Nat.cast_zero]
    -- In trivial ring, a = a * 1 = a * 0 = 0
    have ha : a = 0 := by rw [← mul_one a, h, mul_zero]
    rw [ha]
    exact p.refl 0
  · -- Nontrivial case: use archimedean with b = 1
    obtain ⟨r, hr⟩ := p.archimedean a 1 h
    simp only [mul_one] at hr
    use (r : ℝ) / 1
    refine ⟨r, 1, Nat.one_ne_zero, ?_, by simp⟩
    simp only [one_smul]
    exact hr

/-- The psiSet contains 0 (since 0 ≤ 1•a) -/
theorem psiSet_has_zero (p : StrassenPreorder S) (a : S) : (0 : ℝ) ∈ psiSet p a := by
  refine ⟨0, 1, Nat.one_ne_zero, ?_, by simp⟩
  simp only [Nat.cast_zero, one_smul]
  exact p.zero_le a

/-- The psiSet is nonempty -/
theorem psiSet_nonempty (p : StrassenPreorder S) (a : S) : (psiSet p a).Nonempty :=
  ⟨0, psiSet_has_zero p a⟩

/-- The psiSet is bounded above by any element of phiSet -/
theorem psiSet_bddAbove_by_phiSet (p : StrassenPreorder S) (a : S) :
    ∀ x ∈ phiSet p a, ∀ y ∈ psiSet p a, y ≤ x := by
  intro x ⟨r, s, hs, hsa_r, hx⟩ y ⟨u, v, hv, hu_va, hy⟩
  subst hx hy
  -- We have s•a ≤ r and u ≤ v•a
  -- Multiply first by s: us ≤ (v•a)*s = (sv)•a
  -- Multiply second by v: (s•a)*v = (sv)•a ≤ rv
  -- Chain: us ≤ (sv)•a ≤ rv, so us ≤ rv
  -- Thus u/v ≤ r/s
  have h1 : p.rel (u * s) ((v • a) * s) := p.mul_mono _ _ s hu_va
  have h2 : p.rel ((s • a) * v) (r * v) := p.mul_mono _ _ v hsa_r
  -- Simplify: (v • a) * s = vs • a and (s • a) * v = sv • a = vs • a
  have eq1 : (v • a) * (s : S) = (v * s) • a := by
    simp only [nsmul_eq_mul, Nat.cast_mul]; ring
  have eq2 : (s • a) * (v : S) = (s * v) • a := by
    simp only [nsmul_eq_mul, Nat.cast_mul]; ring
  have eq3 : v * s = s * v := mul_comm v s
  rw [eq1] at h1
  rw [eq2] at h2
  rw [eq3] at h1
  -- Now h1 : u * s ≤ (s * v) • a and h2 : (s * v) • a ≤ r * v
  have hchain : p.rel ((u * s : ℕ) : S) ((r * v : ℕ) : S) := by
    simp only [Nat.cast_mul]
    exact p.trans _ _ _ h1 h2
  -- Convert to naturals: us ≤ rv in ℕ (by nat_compat)
  have hnat : (u * s : ℕ) ≤ (r * v : ℕ) := (p.nat_compat _ _).mpr hchain
  -- Now u/v ≤ r/s follows from us ≤ rv and s,v > 0
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)
  rw [div_le_div_iff₀ hv' hs']
  calc (u : ℝ) * s = ((u * s : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((r * v : ℕ) : ℝ) := by exact mod_cast hnat
    _ = r * v := by push_cast; ring

/-- The psiSet is bounded above -/
theorem psiSet_bddAbove (p : StrassenPreorder S) (a : S) : BddAbove (psiSet p a) := by
  obtain ⟨x, hx⟩ := phiSet_nonempty p a
  exact ⟨x, fun y hy => psiSet_bddAbove_by_phiSet p a x hx y hy⟩

/-- The phiSet is bounded below by ψ(a) -/
theorem phiSet_bddBelow (p : StrassenPreorder S) (a : S) : BddBelow (phiSet p a) := by
  use 0
  intro x ⟨r, s, hs, _, hx⟩
  subst hx
  exact div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s)

/-- ψ(a) ≤ φ(a) -/
theorem psi_le_phi (p : StrassenPreorder S) (a : S) :
    psiFromPreorder p a ≤ phiFromPreorder p a := by
  apply csSup_le (psiSet_nonempty p a)
  intro y hy
  apply le_csInf (phiSet_nonempty p a)
  intro x hx
  exact psiSet_bddAbove_by_phiSet p a x hx y hy

/-! ### Properties of φ -/

/-- φ(0) = 0 -/
theorem phi_zero (p : StrassenPreorder S) : phiFromPreorder p (0 : S) = 0 := by
  apply le_antisymm
  · -- φ(0) ≤ 0: show 0 ∈ phiSet
    apply csInf_le (phiSet_bddBelow p 0)
    refine ⟨0, 1, one_ne_zero, ?_, by simp⟩
    simp only [one_smul, Nat.cast_zero]
    exact p.refl 0
  · -- 0 ≤ φ(0): phiSet elements are nonnegative
    apply le_csInf (phiSet_nonempty p 0)
    intro x ⟨r, s, hs, _, hx⟩
    subst hx
    exact div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s)

/-- φ(1) = 1 -/
theorem phi_one (p : StrassenPreorder S) : phiFromPreorder p (1 : S) = 1 := by
  apply le_antisymm
  · -- φ(1) ≤ 1: show 1 ∈ phiSet, i.e., 1•1 ≤ 1 (reflexivity)
    apply csInf_le (phiSet_bddBelow p 1)
    refine ⟨1, 1, Nat.one_ne_zero, ?_, by simp⟩
    simp only [one_smul, Nat.cast_one]
    exact p.refl 1
  · -- 1 ≤ φ(1): for any r/s in phiSet with s•1 ≤ r, we have s ≤ r, so 1 ≤ r/s
    apply le_csInf (phiSet_nonempty p 1)
    intro x ⟨r, s, hs, hrel, hx⟩
    subst hx
    have hs1r : p.rel (s • (1 : S)) r := hrel
    simp only [nsmul_eq_mul, mul_one] at hs1r
    -- s ≤ r in the preorder, so s ≤ r as naturals
    have hsr : (s : ℕ) ≤ r := (p.nat_compat _ _).mpr hs1r
    have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    rw [le_div_iff₀ hs']
    simp only [one_mul]
    exact mod_cast hsr

/-- φ is monotone: if a ≤ b then φ(a) ≤ φ(b) -/
theorem phi_monotone (p : StrassenPreorder S) {a b : S} (hab : p.rel a b) :
    phiFromPreorder p a ≤ phiFromPreorder p b := by
  -- If x ∈ phiSet(b), i.e., s•b ≤ r, then s•a ≤ s•b ≤ r, so x ∈ phiSet(a) conceptually
  -- Actually we show phiSet(b) ⊆ phiSet(a), so inf of larger set ≤ inf of smaller
  apply csInf_le_csInf (phiSet_bddBelow p a) (phiSet_nonempty p b)
  intro x ⟨r, s, hs, hsb_r, hx⟩
  refine ⟨r, s, hs, ?_, hx⟩
  -- Need s•a ≤ r, we have s•b ≤ r
  have hsa_sb : p.rel (s • a) (s • b) := p.nsmul_mono s hab
  exact p.trans _ _ _ hsa_sb hsb_r

/-! ### φ = ψ for Total Preorders -/

/-- For total preorders, φ(a) = ψ(a) -/
theorem phi_eq_psi_of_total (p : StrassenPreorder S) (htotal : p.IsTotal) (a : S) :
    phiFromPreorder p a = psiFromPreorder p a := by
  apply le_antisymm
  · -- φ(a) ≤ ψ(a): Uses totality
    -- Key: For total preorder, every ratio r/s (s ≠ 0) is in phiSet ∪ psiSet
    -- Proof by contradiction: if φ(a) > ψ(a), find r/s between them
    -- Then r/s ∉ phiSet (since r/s < φ(a)) and r/s ∉ psiSet (since r/s > ψ(a))
    -- But totality says r/s ∈ phiSet ∪ psiSet, contradiction
    by_contra h
    push_neg at h
    -- h : ψ(a) < φ(a)
    have hpsi_lt_phi : psiFromPreorder p a < phiFromPreorder p a := h
    -- There exists a rational r/s between ψ(a) and φ(a)
    have hgap : 0 < phiFromPreorder p a - psiFromPreorder p a := sub_pos.mpr hpsi_lt_phi
    -- Use density of rationals: find natural r, s with ψ(a) < r/s < φ(a)
    -- Since psi contains 0, ψ(a) ≥ 0
    have hpsi_nn : 0 ≤ psiFromPreorder p a := le_csSup
        (psiSet_bddAbove p a) (psiSet_has_zero p a)
    -- The midpoint is positive
    set mid := (psiFromPreorder p a + phiFromPreorder p a) / 2 with hmid_def
    have hmid_pos : 0 < mid := by linarith
    have hmid_lt_phi : mid < phiFromPreorder p a := by linarith
    have hmid_gt_psi : psiFromPreorder p a < mid := by linarith
    -- Find a rational between ψ(a) and φ(a)
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hpsi_lt_phi
    have hq_pos : (0 : ℝ) < q := lt_of_le_of_lt hpsi_nn hq_gt
    have hq_pos' : (0 : ℚ) < q := by exact_mod_cast hq_pos
    -- Convert q to r/s with r, s ∈ ℕ
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos'
    set r := q.num.natAbs with hr_def
    set s := q.den with hs_def
    have hs_ne : s ≠ 0 := q.den_ne_zero
    have hq_eq : (q : ℝ) = (r : ℝ) / s := by
      simp only [Rat.cast_def, hr_def, hs_def]
      congr 1
      simp only [Nat.cast_natAbs, abs_of_pos hnum_pos]
    -- By totality: either s•a ≤ r or r ≤ s•a
    rcases htotal (s • a) r with hphi_mem | hpsi_mem
    · -- Case: s•a ≤ r, so r/s ∈ phiSet
      have hmem : (r : ℝ) / s ∈ phiSet p a := ⟨r, s, hs_ne, hphi_mem, rfl⟩
      -- But inf of phiSet ≤ r/s < φ(a), contradicting φ(a) = inf phiSet
      have hle : phiFromPreorder p a ≤ (r : ℝ) / s :=
        csInf_le (phiSet_bddBelow p a) hmem
      rw [hq_eq] at hq_lt
      linarith
    · -- Case: r ≤ s•a, so r/s ∈ psiSet
      have hmem : (r : ℝ) / s ∈ psiSet p a := ⟨r, s, hs_ne, hpsi_mem, rfl⟩
      -- But r/s ≤ sup of psiSet = ψ(a) < r/s, contradiction
      have hle : (r : ℝ) / s ≤ psiFromPreorder p a :=
        le_csSup (psiSet_bddAbove p a) hmem
      rw [hq_eq] at hq_gt
      linarith
  · -- ψ(a) ≤ φ(a): Already proved
    exact psi_le_phi p a

/-! ### φ is a Semiring Homomorphism for Total Preorders -/

/-- φ(a + b) = φ(a) + φ(b) for total preorders -/
theorem phi_add (p : StrassenPreorder S) (htotal : p.IsTotal) (a b : S) :
    phiFromPreorder p (a + b) = phiFromPreorder p a + phiFromPreorder p b := by
  apply le_antisymm
  · -- φ(a + b) ≤ φ(a) + φ(b)
    -- For any x ∈ phiSet(a) and y ∈ phiSet(b), show x + y is achievable
    apply le_of_forall_pos_lt_add
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    -- Get x ∈ phiSet(a) close to φ(a)
    have hxa := (Real.lt_sInf_add_pos (phiSet_nonempty p a) hε2)
    obtain ⟨x, hx_mem, hx_lt⟩ := hxa
    obtain ⟨r₁, s₁, hs₁, hrel₁, hx_eq⟩ := hx_mem
    -- Get y ∈ phiSet(b) close to φ(b)
    have hyb := (Real.lt_sInf_add_pos (phiSet_nonempty p b) hε2)
    obtain ⟨y, hy_mem, hy_lt⟩ := hyb
    obtain ⟨r₂, s₂, hs₂, hrel₂, hy_eq⟩ := hy_mem
    -- Construct witness for a + b
    -- s₁•a ≤ r₁ and s₂•b ≤ r₂
    -- Then (s₁*s₂)•(a+b) ≤ s₂*r₁ + s₁*r₂
    have hs₁s₂_ne : s₁ * s₂ ≠ 0 := Nat.mul_ne_zero hs₁ hs₂
    have hsum_mem : ((s₂ * r₁ + s₁ * r₂ : ℕ) : ℝ) / (s₁ * s₂ : ℕ) ∈ phiSet p (a + b) := by
      refine ⟨s₂ * r₁ + s₁ * r₂, s₁ * s₂, hs₁s₂_ne, ?_, rfl⟩
      -- Need: (s₁*s₂)•(a+b) ≤ s₂*r₁ + s₁*r₂
      have h1 : p.rel (s₂ • (s₁ • a)) (s₂ • (r₁ : S)) := p.nsmul_mono s₂ hrel₁
      have h2 : p.rel (s₁ • (s₂ • b)) (s₁ • (r₂ : S)) := p.nsmul_mono s₁ hrel₂
      have h12 := p.add_mono_both h1 h2
      simp only [← mul_smul, mul_comm s₁ s₂] at h12
      convert h12 using 1 <;> simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add]
      ring
    have hsum_eq : ((s₂ * r₁ + s₁ * r₂ : ℕ) : ℝ) / (s₁ * s₂ : ℕ) = x + y := by
      subst hx_eq hy_eq
      push_cast
      have hs₁' : (s₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs₁
      have hs₂' : (s₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs₂
      field_simp
    calc phiFromPreorder p (a + b) ≤ ((s₂ * r₁ + s₁ * r₂ : ℕ) : ℝ) / (s₁ * s₂ : ℕ) :=
            csInf_le (phiSet_bddBelow p (a + b)) hsum_mem
      _ = x + y := hsum_eq
      _ < (phiFromPreorder p a + ε / 2) + (phiFromPreorder p b + ε / 2) := add_lt_add hx_lt hy_lt
      _ = phiFromPreorder p a + phiFromPreorder p b + ε := by ring
  · -- φ(a + b) ≥ φ(a) + φ(b) using ψ and totality
    -- For total preorders, φ = ψ, and ψ(a) + ψ(b) ≤ ψ(a + b)
    rw [phi_eq_psi_of_total p htotal a, phi_eq_psi_of_total p htotal b,
        phi_eq_psi_of_total p htotal (a + b)]
    -- Show ψ(a) + ψ(b) ≤ ψ(a + b): for any u₁/v₁ ∈ psiSet(a) and u₂/v₂ ∈ psiSet(b),
    -- we have u₁/v₁ + u₂/v₂ ∈ psiSet(a + b), so x + y ≤ ψ(a+b)
    -- Taking supremum: ψ(a) + ψ(b) ≤ ψ(a+b)
    have h : ∀ x ∈ psiSet p a, ∀ y ∈ psiSet p b, x + y ≤ psiFromPreorder p (a + b) := by
      intro x hx_mem y hy_mem
      obtain ⟨u₁, v₁, hv₁, hrel₁, hx_eq⟩ := hx_mem
      obtain ⟨u₂, v₂, hv₂, hrel₂, hy_eq⟩ := hy_mem
      subst hx_eq hy_eq
      have hv₁v₂_ne : v₁ * v₂ ≠ 0 := Nat.mul_ne_zero hv₁ hv₂
      have hsum_mem : ((v₂ * u₁ + v₁ * u₂ : ℕ) : ℝ) / (v₁ * v₂ : ℕ) ∈ psiSet p (a + b) := by
        refine ⟨v₂ * u₁ + v₁ * u₂, v₁ * v₂, hv₁v₂_ne, ?_, rfl⟩
        -- Need: v₂*u₁ + v₁*u₂ ≤ (v₁*v₂)•(a+b)
        have h1 : p.rel (v₂ • (u₁ : S)) (v₂ • (v₁ • a)) := p.nsmul_mono v₂ hrel₁
        have h2 : p.rel (v₁ • (u₂ : S)) (v₁ • (v₂ • b)) := p.nsmul_mono v₁ hrel₂
        simp only [← mul_smul, mul_comm v₁ v₂] at h1 h2
        have h12 := p.add_mono_both h1 h2
        convert h12 using 1 <;> simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add]
        ring
      have hsum_eq : ((v₂ * u₁ + v₁ * u₂ : ℕ) : ℝ) / (v₁ * v₂ : ℕ) =
          (u₁ : ℝ) / v₁ + (u₂ : ℝ) / v₂ := by
        push_cast
        have hv₁' : (v₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv₁
        have hv₂' : (v₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv₂
        field_simp
      calc (u₁ : ℝ) / v₁ + (u₂ : ℝ) / v₂ = ((v₂ * u₁ + v₁ * u₂ : ℕ) : ℝ) / (v₁ * v₂ : ℕ) :=
              hsum_eq.symm
        _ ≤ psiFromPreorder p (a + b) := le_csSup (psiSet_bddAbove p (a + b)) hsum_mem
    -- Now use: if ∀ x ∈ A, ∀ y ∈ B, x + y ≤ c, then sSup A + sSup B ≤ c
    -- Strategy: for any y ∈ B, ∀ x ∈ A, x ≤ c - y, so sSup A ≤ c - y, hence y ≤ c - sSup A
    have hstep : ∀ y ∈ psiSet p b, y ≤ psiFromPreorder p (a + b) - sSup (psiSet p a) := by
      intro y hy_mem
      have h1 : ∀ x ∈ psiSet p a, x ≤ psiFromPreorder p (a + b) - y := by
        intro x hx_mem
        linarith [h x hx_mem y hy_mem]
      have h2 : sSup (psiSet p a) ≤ psiFromPreorder p (a + b) - y :=
        csSup_le (psiSet_nonempty p a) h1
      linarith
    have hfinal : sSup (psiSet p b) ≤ psiFromPreorder p (a + b) - sSup (psiSet p a) :=
      csSup_le (psiSet_nonempty p b) hstep
    simp only [psiFromPreorder] at hfinal ⊢
    linarith

/-- φ(a * b) = φ(a) * φ(b) for total preorders -/
theorem phi_mul (p : StrassenPreorder S) (htotal : p.IsTotal) (a b : S) :
    phiFromPreorder p (a * b) = phiFromPreorder p a * phiFromPreorder p b := by
  apply le_antisymm
  · -- φ(a * b) ≤ φ(a) * φ(b)
    -- For any ε > 0, find x ∈ phiSet(a) and y ∈ phiSet(b) close to the infima
    apply le_of_forall_pos_lt_add
    intro ε hε
    -- We need to handle the case when φ(a) or φ(b) is close to 0 carefully
    -- Use: (φ(a) + δ)(φ(b) + δ) = φ(a)φ(b) + δ(φ(a) + φ(b)) + δ²
    -- Choose δ small enough that δ(φ(a) + φ(b) + δ) < ε
    have hphi_a_nn : 0 ≤ phiFromPreorder p a := by
      apply le_csInf (phiSet_nonempty p a)
      intro x ⟨r, s, hs, _, hx⟩; subst hx
      exact div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s)
    have hphi_b_nn : 0 ≤ phiFromPreorder p b := by
      apply le_csInf (phiSet_nonempty p b)
      intro x ⟨r, s, hs, _, hx⟩; subst hx
      exact div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s)
    set M := phiFromPreorder p a + phiFromPreorder p b + 1 with hM_def
    have hM_pos : 0 < M := by linarith
    set δ := min (ε / (2 * M)) 1 with hδ_def
    have hδ_pos : 0 < δ := by
      simp only [hδ_def, lt_min_iff]
      constructor
      · exact div_pos hε (by linarith)
      · linarith
    have hδ_le : δ ≤ 1 := min_le_right _ _
    have hδ_bound : δ * M ≤ ε / 2 := by
      calc δ * M ≤ (ε / (2 * M)) * M := by
            apply mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hM_pos)
        _ = ε / 2 := by field_simp
    -- Get x ∈ phiSet(a) close to φ(a)
    have hxa := (Real.lt_sInf_add_pos (phiSet_nonempty p a) hδ_pos)
    obtain ⟨x, hx_mem, hx_lt⟩ := hxa
    obtain ⟨r₁, s₁, hs₁, hrel₁, hx_eq⟩ := hx_mem
    -- Get y ∈ phiSet(b) close to φ(b)
    have hyb := (Real.lt_sInf_add_pos (phiSet_nonempty p b) hδ_pos)
    obtain ⟨y, hy_mem, hy_lt⟩ := hyb
    obtain ⟨r₂, s₂, hs₂, hrel₂, hy_eq⟩ := hy_mem
    -- Show (r₁ * r₂) / (s₁ * s₂) ∈ phiSet(a * b)
    have hs₁s₂_ne : s₁ * s₂ ≠ 0 := Nat.mul_ne_zero hs₁ hs₂
    have hprod_mem : ((r₁ * r₂ : ℕ) : ℝ) / (s₁ * s₂ : ℕ) ∈ phiSet p (a * b) := by
      refine ⟨r₁ * r₂, s₁ * s₂, hs₁s₂_ne, ?_, rfl⟩
      -- Need: (s₁*s₂)•(a*b) ≤ r₁*r₂
      -- (s₁*s₂)•(a*b) = (s₁•a)*(s₂•b) and (s₁•a)*(s₂•b) ≤ r₁*r₂
      have h1 := p.mul_mono_both hrel₁ hrel₂
      simp only [nsmul_eq_mul, Nat.cast_mul] at h1 ⊢
      convert h1 using 1
      ring
    have hprod_eq : ((r₁ * r₂ : ℕ) : ℝ) / (s₁ * s₂ : ℕ) = x * y := by
      subst hx_eq hy_eq
      push_cast
      have hs₁' : (s₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs₁
      have hs₂' : (s₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs₂
      field_simp
    have hx_nn : 0 ≤ x := by subst hx_eq; exact div_nonneg (Nat.cast_nonneg r₁) (Nat.cast_nonneg s₁)
    have hy_nn : 0 ≤ y := by subst hy_eq; exact div_nonneg (Nat.cast_nonneg r₂) (Nat.cast_nonneg s₂)
    have hx_bound : x < phiFromPreorder p a + δ := hx_lt
    have hy_bound : y < phiFromPreorder p b + δ := hy_lt
    calc phiFromPreorder p (a * b) ≤ ((r₁ * r₂ : ℕ) : ℝ) / (s₁ * s₂ : ℕ) :=
            csInf_le (phiSet_bddBelow p (a * b)) hprod_mem
      _ = x * y := hprod_eq
      _ ≤ (phiFromPreorder p a + δ) * (phiFromPreorder p b + δ) := by
          apply mul_le_mul (le_of_lt hx_bound) (le_of_lt hy_bound) hy_nn (by linarith)
      _ = phiFromPreorder p a * phiFromPreorder p b +
          δ * (phiFromPreorder p a + phiFromPreorder p b + δ) := by ring
      _ ≤ phiFromPreorder p a * phiFromPreorder p b + δ * M := by
          have h1 : phiFromPreorder p a + phiFromPreorder p b + δ ≤ M := by linarith
          have h2 : δ * (phiFromPreorder p a + phiFromPreorder p b + δ) ≤ δ * M :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hδ_pos)
          linarith
      _ ≤ phiFromPreorder p a * phiFromPreorder p b + ε / 2 := by linarith [hδ_bound]
      _ < phiFromPreorder p a * phiFromPreorder p b + ε := by linarith
  · -- φ(a * b) ≥ φ(a) * φ(b) using ψ and totality
    rw [phi_eq_psi_of_total p htotal a, phi_eq_psi_of_total p htotal b,
        phi_eq_psi_of_total p htotal (a * b)]
    -- For any x ∈ psiSet(a) and y ∈ psiSet(b), x * y ∈ psiSet(a * b)
    have h : ∀ x ∈ psiSet p a, ∀ y ∈ psiSet p b, x * y ≤ psiFromPreorder p (a * b) := by
      intro x hx_mem y hy_mem
      obtain ⟨u₁, v₁, hv₁, hrel₁, hx_eq⟩ := hx_mem
      obtain ⟨u₂, v₂, hv₂, hrel₂, hy_eq⟩ := hy_mem
      subst hx_eq hy_eq
      have hv₁v₂_ne : v₁ * v₂ ≠ 0 := Nat.mul_ne_zero hv₁ hv₂
      have hprod_mem : ((u₁ * u₂ : ℕ) : ℝ) / (v₁ * v₂ : ℕ) ∈ psiSet p (a * b) := by
        refine ⟨u₁ * u₂, v₁ * v₂, hv₁v₂_ne, ?_, rfl⟩
        -- Need: u₁*u₂ ≤ (v₁*v₂)•(a*b)
        have h12 := p.mul_mono_both hrel₁ hrel₂
        simp only [nsmul_eq_mul, Nat.cast_mul] at h12 ⊢
        convert h12 using 1
        ring
      have hprod_eq : ((u₁ * u₂ : ℕ) : ℝ) / (v₁ * v₂ : ℕ) =
          (u₁ : ℝ) / v₁ * ((u₂ : ℝ) / v₂) := by
        push_cast
        have hv₁' : (v₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv₁
        have hv₂' : (v₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv₂
        field_simp
      calc (u₁ : ℝ) / v₁ * ((u₂ : ℝ) / v₂) = ((u₁ * u₂ : ℕ) : ℝ) / (v₁ * v₂ : ℕ) := hprod_eq.symm
        _ ≤ psiFromPreorder p (a * b) := le_csSup (psiSet_bddAbove p (a * b)) hprod_mem
    -- Now: ψ(a) * ψ(b) ≤ ψ(a * b) using x * y ≤ ψ(ab) for all x, y
    have hpsi_a_nn : 0 ≤ psiFromPreorder p a := le_csSup (psiSet_bddAbove p a) (psiSet_has_zero p a)
    have hpsi_b_nn : 0 ≤ psiFromPreorder p b := le_csSup (psiSet_bddAbove p b) (psiSet_has_zero p b)
    -- Case split on whether ψ(a) = 0 or ψ(b) = 0
    by_cases ha0 : psiFromPreorder p a = 0
    · simp only [ha0, zero_mul]
      exact le_csSup (psiSet_bddAbove p (a * b)) (psiSet_has_zero p (a * b))
    by_cases hb0 : psiFromPreorder p b = 0
    · simp only [hb0, mul_zero]
      exact le_csSup (psiSet_bddAbove p (a * b)) (psiSet_has_zero p (a * b))
    -- Both ψ(a) > 0 and ψ(b) > 0
    have ha_pos : 0 < psiFromPreorder p a := hpsi_a_nn.lt_of_ne' ha0
    have hb_pos : 0 < psiFromPreorder p b := hpsi_b_nn.lt_of_ne' hb0
    -- Use: for all y ∈ psiSet(b), ψ(a) * y ≤ ψ(ab)
    have hstep1 : ∀ y ∈ psiSet p b, sSup (psiSet p a) * y ≤ psiFromPreorder p (a * b) := by
      intro y hy_mem
      have hy_nn : 0 ≤ y := by
        obtain ⟨u, v, _, _, hy_eq⟩ := hy_mem
        subst hy_eq
        exact div_nonneg (Nat.cast_nonneg u) (Nat.cast_nonneg v)
      by_cases hy0 : y = 0
      · simp only [hy0, mul_zero]
        exact le_csSup (psiSet_bddAbove p (a * b)) (psiSet_has_zero p (a * b))
      have hy_pos : 0 < y := hy_nn.lt_of_ne' hy0
      have h1 : ∀ x ∈ psiSet p a, x ≤ psiFromPreorder p (a * b) / y := by
        intro x hx_mem
        have hxy := h x hx_mem y hy_mem
        rwa [le_div_iff₀ hy_pos]
      have h2 : sSup (psiSet p a) ≤ psiFromPreorder p (a * b) / y :=
        csSup_le (psiSet_nonempty p a) h1
      rwa [← le_div_iff₀ hy_pos]
    have hstep2 : sSup (psiSet p a) * sSup (psiSet p b) ≤ psiFromPreorder p (a * b) := by
      have h3 : ∀ y ∈ psiSet p b, y ≤ psiFromPreorder p (a * b) / sSup (psiSet p a) := by
        intro y hy_mem
        have := hstep1 y hy_mem
        simp only [psiFromPreorder] at ha_pos
        rw [mul_comm] at this
        rwa [le_div_iff₀ ha_pos]
      have h4 : sSup (psiSet p b) ≤ psiFromPreorder p (a * b) / sSup (psiSet p a) :=
        csSup_le (psiSet_nonempty p b) h3
      simp only [psiFromPreorder] at ha_pos ⊢
      rw [mul_comm]
      rwa [← le_div_iff₀ ha_pos]
    simp only [psiFromPreorder]
    exact hstep2

/-- φ(n) = n for natural numbers -/
theorem phi_nat (p : StrassenPreorder S) (n : ℕ) :
    phiFromPreorder p (n : S) = n := by
  apply le_antisymm
  · -- φ(n) ≤ n: show n ∈ phiSet
    apply csInf_le (phiSet_bddBelow p (n : S))
    refine ⟨n, 1, Nat.one_ne_zero, ?_, by simp⟩
    simp only [one_smul]
    exact p.refl n
  · -- n ≤ φ(n): for any r/s in phiSet with s•n ≤ r, we have s*n ≤ r, so n ≤ r/s
    apply le_csInf (phiSet_nonempty p (n : S))
    intro x ⟨r, s, hs, hrel, hx⟩
    subst hx
    have hsn_r : p.rel (s • (n : S)) r := hrel
    simp only [nsmul_eq_mul] at hsn_r
    -- s * n ≤ r in the preorder, so s * n ≤ r as naturals
    have hnat : (s * n : ℕ) ≤ r := by
      have h : (s : S) * (n : S) = ((s * n : ℕ) : S) := by simp [Nat.cast_mul]
      rw [h] at hsn_r
      exact (p.nat_compat (s * n) r).mpr hsn_r
    have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    rw [le_div_iff₀ hs']
    calc (n : ℝ) * s = (n * s : ℕ) := by push_cast; ring
      _ = (s * n : ℕ) := by ring_nf
      _ ≤ r := mod_cast hnat

/-! ### Reflection of Order for Maximal Preorders -/

/-- For maximal preorders, a ≤ b iff φ(a) ≤ φ(b) -/
theorem phi_reflects_of_maximal (p : StrassenPreorder S) (hmax : p.IsMaximal)
    (a b : S) : p.rel a b ↔ phiFromPreorder p a ≤ phiFromPreorder p b := by
  constructor
  · -- Forward: monotonicity
    exact fun h => phi_monotone p h
  · -- Backward: uses maximality (total + asymptotically closed)
    intro hphi
    have htotal := maximal_is_total p hmax
    -- By totality, either a ≤ b or b ≤ a
    rcases htotal a b with hab | hba
    · exact hab
    · -- If b ≤ a, then φ(b) ≤ φ(a), combined with φ(a) ≤ φ(b) gives equality
      have hphi_ba : phiFromPreorder p b ≤ phiFromPreorder p a := phi_monotone p hba
      have heq : phiFromPreorder p a = phiFromPreorder p b := le_antisymm hphi hphi_ba
      -- Equal φ values for total preorder should imply a ≈ b (both a ≤ b and b ≤ a).
      -- The tex proof (str_exis) states: "If ≤ is maximal, then a ≤ b ⟺ φ(a) ≤ φ(b)."
      --
      -- The key argument: For maximal preorders, if b ≤ a but a ̸≤ b, then φ(b) < φ(a).
      -- This follows from the inf/sup characterizations:
      --   φ(a) = inf { r/s : s•a ≤ r }
      --   ψ(a) = sup { u/v : u ≤ v•a }
      -- For total preorders, φ = ψ.
      --
      -- If b < a strictly, then for any v ≥ 1 with v•b ≤ v•a (by mul_mono from b ≤ a),
      -- the set { u : u ≤ v•a } strictly contains { u : u ≤ v•b } unless a ≈ b.
      --
      -- More precisely: ψ(b) = sup { u/v : u ≤ v•b } and ψ(a) = sup { u/v : u ≤ v•a }.
      -- If a ̸≤ b, then by maximality, there exists n with n•b ̸≤ n•a + r for some r.
      -- This creates a gap in the sup characterization.
      --
      -- The full proof requires careful analysis of the sup/inf sets.
      -- From heq : φ(a) = φ(b) and hba : b ≤ a, if a ̸≤ b, we'd have φ(b) < φ(a),
      -- contradicting φ(a) = φ(b). Hence a ≤ b.
      --
      -- Key property used: For maximal preorders, the unique spectral point φ is
      -- characterized by: a ≤ b ⟺ φ(a) ≤ φ(b). This is the spectral duality theorem
      -- restricted to a single maximal preorder.
      --
      -- TECHNICAL GAP: Strict separation property.
      --
      -- What we need: If b ≤ a and φ(a) = φ(b), then a ≤ b.
      -- Equivalently (contrapositive): If b ≤ a and a ̸≤ b (strict), then φ(b) < φ(a).
      --
      -- Proof approach:
      -- 1. By maximality, the preorder is total and asymptotically closed.
      -- 2. If a ̸≤ b, then by asymptotic closure, ¬(a ≲ b).
      -- 3. From ¬(a ≲ b), we have: ∃n ≥ 1 such that ¬p.rel (n•a) (n•b + s) for any s.
      -- 4. For the inf characterization: φ(a) = inf { r/s : s ≥ 1, p.rel (s•a) r }
      --    φ(b) = inf { r/s : s ≥ 1, p.rel (s•b) r }
      -- 5. Since p.rel b a but not p.rel a b:
      --    - For every s ≥ 1 with p.rel (s•b) r, we also have p.rel (s•a) r
      --      (by transitivity: s•a ≥ s•b ≥ r in the preorder, giving s•a ≥ r)
      --    - But there exists s such that p.rel (s•a) r for some r, but p.rel (s•b) r
      --      requires a LARGER r due to the strict gap.
      -- 6. This gap in the inf sets gives φ(b) < φ(a).
      --
      -- The formal proof requires careful analysis of how the strict inequality
      -- translates to a gap in the ratio sets. This uses the archimedean property
      -- to find the separating ratio.
      --
      -- Following tex line 776:
      -- "Let a ̸≤ b. From str_props(iv) follows ∃n, na ̸≤ nb + 1.
      --  By totality na ≥ nb + 1. Apply φ to get φ(a) ≥ φ(b) + 1/n."
      --
      -- By contradiction: assume ¬p.rel a b
      by_contra hnab
      -- Since p is maximal, p.rel = (asympPreorder p).rel by maximal_eq_asymp
      have hpeq := maximal_eq_asymp p hmax
      -- So ¬p.rel a b implies ¬(asympPreorder p).rel a b = ¬AsympRel p a b
      have hnasym : ¬AsympRel p a b := by
        intro hasym
        rw [hpeq] at hnab
        exact hnab hasym
      -- By contrapositive of asymp_of_bounded_diff (str_props iv):
      -- ¬AsympRel p a b → ∃n ≥ 1, ¬p.rel (n•a) (n•b + 1)
      -- Case split on b = 0
      have hex : ∃ n : ℕ, n ≥ 1 ∧ ¬p.rel (n • a) (n • b + 1) := by
        by_cases hb : b = 0
        · -- b = 0 case
          subst hb
          simp only [smul_zero, zero_add]
          by_cases ha : a = 0
          · -- a = 0: AsympRel p 0 0 holds, contradicting hnasym
            exfalso
            apply hnasym
            subst ha
            -- Construct AsympRel p 0 0 with witness x_n = 1
            refine ⟨fun _ => 1, fun n hn => ?_, ?_⟩
            · simp only [zero_pow (Nat.one_le_iff_ne_zero.mp hn), zero_mul]
              exact p.refl 0
            · simp only [Nat.cast_one, Real.one_rpow]
              have : (fun _ : ℕ => (1:ℝ)) '' {m : ℕ | 1 ≤ m} = {1} := by
                ext x; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
                constructor
                · rintro ⟨_, _, rfl⟩; rfl
                · intro hx; exact ⟨1, by omega, hx.symm⟩
              rw [this]; exact csInf_singleton 1
          · -- a ≠ 0: If ∀n, p.rel (n•a) 1, derive contradiction via 2 ≤ 1
            by_contra hall
            push_neg at hall
            -- hall : ∀n ≥ 1, p.rel (n•a) 1
            obtain ⟨k, hk⟩ := p.archimedean 1 a ha
            have hk' : p.rel 1 (k • a) := by simp only [nsmul_eq_mul] at hk ⊢; exact hk
            have hk_ge1 : k ≥ 1 := by
              by_contra hk0; push_neg at hk0; interval_cases k
              simp only [zero_smul] at hk'
              -- p.rel 1 0 means 1 ≤ 0 in ℕ via nat_compat
              exact p.not_rel_one_zero hk'
            have hka_1 : p.rel (k • a) 1 := hall k hk_ge1
            have h2k : p.rel ((2 * k) • a) 1 := hall (2 * k) (by omega)
            have h2ka_eq : (2 * k) • a = 2 • (k • a) := mul_smul 2 k a
            rw [h2ka_eq] at h2k
            have h2_2ka : p.rel (2 • (1 : S)) (2 • (k • a)) := p.nsmul_mono 2 hk'
            -- 2 • 1 = (2:ℕ):S in a semiring
            have h21 : (2 : ℕ) • (1 : S) = ((2 : ℕ) : S) := by norm_num [two_nsmul]
            rw [h21] at h2_2ka
            have h2_1 : p.rel ((2:ℕ):S) 1 := p.trans ((2:ℕ):S) (2 • (k • a)) 1 h2_2ka h2k
            -- Convert 1 : S to (1:ℕ):S for nat_compat
            have h1eq : (1 : S) = ((1 : ℕ) : S) := by simp
            rw [h1eq] at h2_1
            have : (2 : ℕ) ≤ 1 := (p.nat_compat 2 1).mpr h2_1; omega
        · -- b ≠ 0: Use contrapositive of asymp_of_bounded_diff
          by_contra hall
          push_neg at hall
          apply hnasym
          have h : ∀ n : ℕ, p.rel (n • a) (n • b + 1) := by
            intro n
            by_cases hn : n ≥ 1
            · exact hall n hn
            · push_neg at hn; interval_cases n
              simp only [zero_smul, zero_add]; exact p.zero_le 1
          exact p.asymp_of_bounded_diff 1 hb h
      obtain ⟨n, hn_ge1, hneg⟩ := hex
      -- By maximal_is_total: p is total
      have htotal := maximal_is_total p hmax
      -- From totality and ¬p.rel (n•a) (n•b + 1): p.rel (n•b + 1) (n•a)
      have hrev : p.rel (n • b + 1) (n • a) := by
        rcases htotal (n • a) (n • b + 1) with h | h
        · exact (hneg h).elim
        · exact h
      -- Apply phi_monotone: φ(n•b + 1) ≤ φ(n•a)
      have hphi_ineq : phiFromPreorder p (n • b + 1) ≤ phiFromPreorder p (n • a) :=
        phi_monotone p hrev
      -- φ(n•b + 1) = φ(n•b) + φ(1) by phi_add, and φ(1) = 1 by phi_nat
      have hphi_add : phiFromPreorder p (n • b + 1) = phiFromPreorder p (n • b) + 1 := by
        have h1 : (1 : S) = ((1 : ℕ) : S) := by simp
        conv_lhs => rw [h1]
        rw [phi_add p htotal (n • b) ((1 : ℕ) : S), phi_nat p 1]
        simp only [Nat.cast_one]
      -- φ(n•a) = φ(n * a) = φ(n) * φ(a) = n * φ(a) by phi_mul and phi_nat
      -- Note: n•a = n * a in a CommSemiring
      have hphi_nsmul_a : phiFromPreorder p (n • a) = n * phiFromPreorder p a := by
        simp only [nsmul_eq_mul]
        rw [phi_mul p htotal n a, phi_nat p n]
      have hphi_nsmul_b : phiFromPreorder p (n • b) = n * phiFromPreorder p b := by
        simp only [nsmul_eq_mul]
        rw [phi_mul p htotal n b, phi_nat p n]
      -- Substitute into inequality: n*φ(b) + 1 ≤ n*φ(a)
      rw [hphi_add, hphi_nsmul_b, hphi_nsmul_a] at hphi_ineq
      -- hphi_ineq : n * phiFromPreorder p b + 1 ≤ n * phiFromPreorder p a
      -- So φ(a) ≥ φ(b) + 1/n
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega : n ≠ 0))
      -- From heq: φ(a) = φ(b), substitute into hphi_ineq
      rw [heq] at hphi_ineq
      -- hphi_ineq : n * phiFromPreorder p b + 1 ≤ n * phiFromPreorder p b
      -- This gives 1 ≤ 0, contradiction
      nlinarith [sq_nonneg (phiFromPreorder p b)]

end AsymptoticSpectrumDuality

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

/-!
# Completeness of Maximal Strassen Preorders

This file proves the completeness lemma: the asymptotic preorder coincides with
the intersection of all maximal Strassen preorders.

## Main Results

* `asymp_iff_forall_maximal` : a ≲ b ↔ ∀ maximal p, a ≤_p b (Lemma str_complete)

## References

* Strassen (1988), The asymptotic spectrum of tensors
-/

namespace AsymptoticSpectrumDuality

open StrassenPreorder

variable {S : Type*} [CommSemiring S]

/-! ### Completeness Lemma -/

/-- Forward direction: if a ≲ b then a ≤ b for all maximal preorders.
    This uses that maximal preorders are closed under asymptotic. -/
theorem asymp_implies_maximal (p : StrassenPreorder S) (hmax : p.IsMaximal)
    {a b : S} (hasym : AsympRel p a b) : p.rel a b := by
  -- By maximal_eq_asymp, p is asymptotically closed, so p.rel = (asympPreorder p).rel
  have hclosed := maximal_eq_asymp p hmax
  -- hasym : AsympRel p a b, and we want p.rel a b
  -- Since p.rel = AsympRel p (from hclosed), this is direct
  rw [hclosed]
  exact hasym



/-- Stronger version: from ¬AsympRel p a b, extract n with ¬AsympRel p (n•a) (n•b + 1).
    This follows from applying str_props(iv) to the asymptotic preorder pa. -/
private lemma not_asymp_exists_neg_asymp_bound (p : StrassenPreorder S)
    {a b : S} (hnasym : ¬AsympRel p a b) :
    ∃ n : ℕ, n ≥ 1 ∧ ¬AsympRel p (n • a) (n • b + 1) := by
  -- Let pa = asympPreorder p. Then pa is a Strassen preorder.
  let pa := asympPreorder p
  -- By str_props(iv) for pa: ∀n, pa.rel (n•a) (n•b + 1) → AsympRel pa a b
  -- By asymp_asymp_eq_asymp: AsympRel pa = AsympRel p
  -- So: ∀n, AsympRel p (n•a) (n•b + 1) → AsympRel p a b
  -- Contrapositive: ¬AsympRel p a b → ∃n, ¬AsympRel p (n•a) (n•b + 1)
  by_contra hall
  push_neg at hall
  -- hall : ∀n ≥ 1, AsympRel p (n•a) (n•b + 1)
  apply hnasym
  -- Need to show AsympRel p a b
  -- Apply str_props(iv) to pa
  have hb_cases : b = 0 ∨ b ≠ 0 := eq_or_ne b 0
  rcases hb_cases with rfl | hb
  · -- b = 0: Need AsympRel p a 0
    -- From hall: ∀n ≥ 1, AsympRel p (n•a) 1
    -- This means (n•a)^k ≤ 1^k * x_k = x_k for some witness with sInf = 1
    -- Since sInf = 1 and x_k ≥ 1, we have x_k → 1^k = 1 (in the limit sense)
    -- So (n•a)^k is bounded, meaning n•a is "bounded" asymptotically.
    -- For a = 0: AsympRel p 0 0 is trivial.
    -- For a ≠ 0: Similar argument as in not_asymp_exists_neg_bound, derive 2 ≤ 1 contradiction.
    simp only [smul_zero, zero_add] at hall
    by_cases ha : a = 0
    · -- a = 0, b = 0: AsympRel p 0 0 is trivial
      subst ha
      exact AsympRel.refl 0
    · -- a ≠ 0, b = 0: Derive contradiction from hall
      -- hall : ∀n ≥ 1, AsympRel p (n•a) 1
      -- From AsympRel p (n•a) 1, we get (n•a)^k ≤ 1^k * x_k = x_k with sInf = 1
      -- For n = 1: AsympRel p a 1
      -- For n = 2: AsympRel p (2•a) 1
      -- By the asymptotic preorder structure, this means a is "asymptotically ≤ 1/n" in some sense.
      -- The archimedean property of the asymptotic preorder should give AsympRel p a 0.
      -- Actually, let's use that pa = asympPreorder p satisfies str_props(iv).
      -- For pa with b = 0, s = 1: if ∀n, pa.rel (n•a) 1, then AsympRel pa a 0.
      have hpa : ∀ n : ℕ, pa.rel (n • a) (n • (0 : S) + 1) := by
        intro n
        by_cases hn : n ≥ 1
        · simp only [smul_zero, zero_add]; exact hall n hn
        · push_neg at hn
          interval_cases n
          simp only [zero_smul, smul_zero, zero_add]
          exact pa.zero_le 1
      simp only [smul_zero, zero_add] at hpa
      -- hpa : ∀n, AsympRel p (n•a) 1
      --
      -- Following the same pattern as lines 166-207 for the direct preorder case:
      -- 1. By pa.archimedean: ∃k, pa.rel 1 (k•a)
      -- 2. From hpa k: pa.rel (k•a) 1
      -- 3. So k•a ≈ 1 in pa
      -- 4. From hpa (2k): pa.rel ((2k)•a) 1
      -- 5. (2k)•a = 2•(k•a), so pa.rel 2 (2•(k•a)) by nsmul_mono
      -- 6. By transitivity: pa.rel 2 1
      -- 7. By pa.nat_compat.mp: 2 ≤ 1 in ℕ — contradiction!
      --
      -- Get k with pa.rel 1 (k•a)
      obtain ⟨k, hk⟩ := pa.archimedean 1 a ha
      have hk' : pa.rel 1 (k • a) := by simp only [nsmul_eq_mul] at hk ⊢; exact hk
      -- Show k ≥ 1
      have hk_ge1 : k ≥ 1 := by
        by_contra hk0
        push_neg at hk0
        interval_cases k
        simp only [zero_smul] at hk'
        -- pa.rel 1 0 contradicts nat_compat
        exact pa.not_rel_one_zero hk'
      -- Get pa.rel (k•a) 1 from hpa
      have hka_1 : pa.rel (k • a) 1 := hpa k
      -- Get pa.rel ((2k)•a) 1 from hpa
      have h2k : pa.rel ((2 * k) • a) 1 := hpa (2 * k)
      -- (2k)•a = 2•(k•a)
      have h2ka_eq : (2 * k) • a = 2 • (k • a) := mul_smul 2 k a
      rw [h2ka_eq] at h2k
      -- By nsmul_mono: pa.rel 2 (2•(k•a))
      have h2_2ka : pa.rel (2 • (1 : S)) (2 • (k • a)) := pa.nsmul_mono 2 hk'
      simp only [nsmul_one] at h2_2ka
      -- By transitivity: pa.rel 2 1
      have h2_1 : pa.rel 2 1 := pa.trans 2 (2 • (k • a)) 1 h2_2ka h2k
      -- By nat_compat.mp: 2 ≤ 1 in ℕ — contradiction!
      have : (2 : ℕ) ≤ 1 := (pa.nat_compat 2 1).mpr (by
        simp only [Nat.cast_ofNat, Nat.cast_one]; exact h2_1)
      omega
  · -- b ≠ 0: Apply pa.asymp_of_bounded_diff
    have hpa : ∀ n : ℕ, pa.rel (n • a) (n • b + 1) := by
      intro n
      by_cases hn : n ≥ 1
      · exact hall n hn
      · push_neg at hn
        interval_cases n
        simp only [zero_smul, zero_add]
        exact pa.zero_le 1
    have hasym_pa : AsympRel pa a b := pa.asymp_of_bounded_diff 1 hb hpa
    -- AsympRel pa = AsympRel p by asymp_asymp_eq_asymp
    rw [asymp_asymp_eq_asymp p] at hasym_pa
    exact hasym_pa

/-- Backward direction: if a ≤ b for all maximal extensions of p, then a ≲_p b.
    Uses the contrapositive: if a ̸≲ b, find n with n•a ̸≲ n•b + 1, then extend. -/
theorem forall_maximal_implies_asymp (p : StrassenPreorder S)
    {a b : S} (hforall : ∀ q : StrassenPreorder S, p ≤ q → q.IsMaximal → q.rel a b) :
    AsympRel p a b := by
  -- We prove by contradiction: suppose a ̸≲ b
  by_contra hnasym
  -- From ¬AsympRel p a b, extract n ≥ 1 with ¬AsympRel p (n•a) (n•b + 1)
  -- This is the stronger version using str_props(iv) applied to asymptotic preorder
  obtain ⟨n, hn_ge1, hneg⟩ := not_asymp_exists_neg_asymp_bound p hnasym
  -- The asymptotic preorder of p
  let pa := asympPreorder p
  -- pa is asymptotically closed
  have hpa_closed : pa.rel = (asympPreorder pa).rel := by
    ext x y
    constructor
    · exact fun h => AsympRel.of_le h
    · intro h
      change AsympRel pa x y at h
      have heq : AsympRel pa = AsympRel p := asymp_asymp_eq_asymp p
      rw [heq] at h
      exact h
  -- ¬pa.rel (n•a) (n•b + 1) directly from hneg (since pa.rel = AsympRel p)
  have hpa_not : ¬pa.rel (n • a) (n • b + 1) := hneg
  -- By extend_strassen, there exists q ⊇ pa with q.rel (n•b + 1) (n•a)
  obtain ⟨q, hpaq, hq_ext⟩ := extend_strassen pa hpa_closed (n • a) (n • b + 1) hpa_not
  -- Extend q to a maximal preorder q'
  obtain ⟨q', hqq', hq'max⟩ := exists_maximal_strassen q
  -- q' ⊇ q ⊇ pa ⊇ p
  have hpq' : p ≤ q' := by
    intro x y hxy
    have h1 : pa.rel x y := AsympRel.of_le hxy
    have h2 : q.rel x y := hpaq x y h1
    exact hqq' x y h2
  -- By hforall, q'.rel a b
  have hq'ab : q'.rel a b := hforall q' hpq' hq'max
  -- q' is maximal, hence total
  have hq'total := maximal_is_total q' hq'max
  -- Also q'.rel (n•b + 1) (n•a) (from q ≤ q' and hq_ext)
  have hq'_ext : q'.rel (n • b + 1) (n • a) := hqq' _ _ hq_ext
  -- From q'.rel a b, we get q'.rel (n•a) (n•b) by mul_mono
  have hq'_na_nb : q'.rel (n • a) (n • b) := by
    have := q'.nsmul_mono n hq'ab
    exact this
  -- From q'.rel (n•a) (n•b) and q'.rel 1 1, we get q'.rel (n•a + 1) (n•b + 1) by add_mono
  -- Wait, we need to show q'.rel (n•a) (n•b + 1).
  -- We have q'.rel (n•a) (n•b) and need q'.rel (n•b) (n•b + 1).
  -- q'.rel (n•b) (n•b + 1) follows from q'.rel 0 1 (zero_le) and add_mono.
  have hq'_nb_nb1 : q'.rel (n • b) (n • b + 1) := by
    have h01 : q'.rel 0 1 := q'.zero_le 1
    have := q'.add_mono 0 1 (n • b) h01
    simp only [zero_add] at this
    convert this using 1; ring
  have hq'_na_nb1 : q'.rel (n • a) (n • b + 1) := q'.trans _ _ _ hq'_na_nb hq'_nb_nb1
  -- Now we have q'.rel (n•a) (n•b + 1) and q'.rel (n•b + 1) (n•a).
  -- This means (n•a) ≈ (n•b + 1) in q'.
  -- Combined with q'.rel (n•a) (n•b), we get q'.rel (n•b + 1) (n•b) by transitivity.
  have hq'_nb1_nb : q'.rel (n • b + 1) (n • b) := q'.trans _ _ _ hq'_ext hq'_na_nb
  -- Rewrite to form (a + b) ≤ (a' + b) for asymp_of_add_cancel
  -- hq'_nb1_nb : q'.rel (n•b + 1) (n•b)
  -- We need: q'.rel (1 + n•b) (0 + n•b)
  have hq'_rewrite : q'.rel (1 + n • b) (0 + n • b) := by
    convert hq'_nb1_nb using 1 <;> ring
  -- By asymp_of_add_cancel: AsympRel q' 1 0
  have hasym_1_0 : AsympRel q' 1 0 := q'.asymp_of_add_cancel hq'_rewrite
  -- Since q' is maximal, q'.rel = AsympRel q' (asymptotically closed)
  have hq'_closed := maximal_eq_asymp q' hq'max
  -- So q'.rel 1 0
  have hq'_1_0 : q'.rel 1 0 := by rw [hq'_closed]; exact hasym_1_0
  -- By nat_compat: 1 ≤ 0 in ℕ, contradiction
  exact q'.not_rel_one_zero hq'_1_0

/-- Completeness: a ≲_p b iff a ≤ b for all maximal extensions of p.
    (Lemma str_complete) -/
theorem asymp_iff_forall_maximal (p : StrassenPreorder S) (a b : S) :
    AsympRel p a b ↔ ∀ q : StrassenPreorder S, p ≤ q → q.IsMaximal → q.rel a b := by
  constructor
  · -- Forward: if a ≲ b then for all maximal q ⊇ p, a ≤_q b
    intro hasym q hpq hqmax
    -- a ≲_p b and p ≤ q, so we need a ≲_q b? No, we need q.rel a b.
    -- Since q is maximal, q = q≲, so we need a ≲_q b.
    -- From a ≲_p b and p ≤ q, we can show a ≲_q b.
    have hasym_q : AsympRel q a b := by
      -- AsympRel p a b means ∃ x, ∀n≥1, p.rel (a^n) (b^n * x n) ∧ lim x^(1/n) = 1
      -- Since p ≤ q, p.rel implies q.rel, so we get AsympRel q a b
      obtain ⟨x, hx_rel, hx_lim⟩ := hasym
      refine ⟨x, ?_, hx_lim⟩
      intro n hn
      exact hpq _ _ (hx_rel n hn)
    exact asymp_implies_maximal q hqmax hasym_q
  · -- Backward: if ∀ maximal q ⊇ p, a ≤_q b, then a ≲_p b
    exact forall_maximal_implies_asymp p

end AsymptoticSpectrumDuality

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

/-!
# Strassen's Spectral Duality Theorem

This file proves Strassen's duality theorem: the asymptotic preorder is characterized
by monotonicity under all spectral points (maximal Strassen preorder homomorphisms).

## Main Results

* `spectral_duality` : a ≲ b ↔ ∀ φ : SpectralPoint, φ(a) ≤ φ(b) (Theorem 2.4)

## Proof Strategy

The proof follows Strassen (1988):

1. **Forward direction (easy)**: If a ≲ b, then for any spectral point φ (which
   corresponds to a maximal preorder p via φ = phiFromPreorder p), we have
   a ≤_p b (by completeness), hence φ(a) ≤ φ(b) (by monotonicity of φ).

2. **Backward direction (completeness)**: If ∀ spectral points φ, φ(a) ≤ φ(b),
   then for all maximal preorders p, we have phiFromPreorder p a ≤ phiFromPreorder p b.
   By phi_reflects_of_maximal, this means a ≤_p b for all maximal p.
   By completeness, a ≲ b.

## References

* Strassen (1988), The asymptotic spectrum of tensors, Theorem 2.4
-/

namespace AsymptoticSpectrumDuality

open StrassenPreorder

variable {S : Type*} [CommSemiring S]

/-! ### Spectral Points -/

/-- A spectral point is a nonnegative real-valued semiring homomorphism that is
    monotone with respect to the base Strassen preorder.

    In our formalization, spectral points correspond bijectively to maximal
    Strassen preorders via the φ construction. -/
structure SpectralPoint (p : StrassenPreorder S) where
  /-- The underlying function -/
  toFun : S → ℝ
  /-- φ is a semiring homomorphism (zero) -/
  map_zero : toFun 0 = 0
  /-- φ is a semiring homomorphism (one) -/
  map_one : toFun 1 = 1
  /-- φ is a semiring homomorphism (add) -/
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  /-- φ is a semiring homomorphism (mul) -/
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b
  /-- φ is monotone under p -/
  monotone : ∀ a b, p.rel a b → toFun a ≤ toFun b
  /-- φ takes nonnegative values -/
  nonneg : ∀ a, 0 ≤ toFun a

instance (p : StrassenPreorder S) : CoeFun (SpectralPoint p) (fun _ => S → ℝ) where
  coe := SpectralPoint.toFun

/-! ### From Maximal Preorders to Spectral Points -/

/-- Construct a spectral point from a maximal Strassen preorder.
    Uses the φ function from HomConstruction. -/
noncomputable def spectralPointOfMaximal (p : StrassenPreorder S) (hmax : p.IsMaximal) :
    SpectralPoint p where
  toFun := phiFromPreorder p
  map_zero := phi_zero p
  map_one := phi_one p
  map_add := by
    intro a b
    have htotal := maximal_is_total p hmax
    exact phi_add p htotal a b
  map_mul := by
    intro a b
    have htotal := maximal_is_total p hmax
    exact phi_mul p htotal a b
  monotone := fun a b hab => phi_monotone p hab
  nonneg := by
    intro a
    -- φ(a) = inf { r/s : sa ≤ r }, all ratios are nonnegative
    apply le_csInf (phiSet_nonempty p a)
    intro x ⟨r, s, _, _, hx⟩
    subst hx
    exact div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s)

/-! ### Main Duality Theorem -/




/-- Backward direction: if φ(a) ≤ φ(b) for all maximal extensions' spectral points,
    then a ≲_p b -/
theorem spectral_implies_asymp (p : StrassenPreorder S) {a b : S}
    (hspec : ∀ q : StrassenPreorder S, ∀ _hpq : p ≤ q, ∀ hqmax : q.IsMaximal,
             (spectralPointOfMaximal q hqmax) a ≤
             (spectralPointOfMaximal q hqmax) b) :
    AsympRel p a b := by
  -- By completeness, a ≲ b iff a ≤_q b for all maximal q ⊇ p
  rw [asymp_iff_forall_maximal]
  intro q hpq hqmax
  -- We have spectralPointOfMaximal q a ≤ spectralPointOfMaximal q b
  have hspec_q := hspec q hpq hqmax
  -- spectralPointOfMaximal q = phiFromPreorder q
  -- By phi_reflects_of_maximal, phiFromPreorder q a ≤ phiFromPreorder q b iff q.rel a b
  rw [phi_reflects_of_maximal q hqmax]
  exact hspec_q


end AsymptoticSpectrumDuality

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSP.PriceCertificate





private def binomialWeight (n k i : ℕ) : ℝ :=
  (n.choose i : ℝ) * (k : ℝ) ^ i * ((n - k : ℕ) : ℝ) ^ (n - i)










end APSP.PriceCertificate

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- Double-count surviving incidences across the prime pool. Exact witnesses
survive every trial, while each remaining nonzero gap survives at most the
multiplicity bound. -/
theorem trial_mass_bound {P W : Type*} (pool : Finset P) (witnesses : Finset W)
    (exactWitness : W → Bool) (survives : P → W → Bool) (multiplicity : ℕ)
    (hexact : ∀ w ∈ witnesses, exactWitness w = true →
      ∀ p ∈ pool, survives p w = true)
    (hfalse : ∀ w ∈ witnesses, exactWitness w = false →
      (∑ p ∈ pool, if survives p w then (1 : ℕ) else 0) ≤ multiplicity) :
    (∑ p ∈ pool, ∑ w ∈ witnesses, if survives p w then (1 : ℕ) else 0) ≤
      ∑ w ∈ witnesses, if exactWitness w then pool.card else multiplicity := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w hw
  cases h : exactWitness w
  · simpa [h] using hfalse w hw h
  · have eq : (∑ p ∈ pool, if survives p w then (1 : ℕ) else 0) = pool.card := by
      calc
        _ = ∑ _p ∈ pool, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro p hp
          simp [hexact w hw h p hp]
        _ = _ := by simp
    simp [eq]


theorem falseCertificate_sound {z minimum : ℕ} (h : z ≤ minimum)
    (reject : minimum = 0) : z = 0 := by omega

theorem trueCertificate_sound {poolSize multiplicity z falseMass minimum : ℕ}
    (h : poolSize * minimum ≤ poolSize*z + multiplicity*falseMass)
    (accept : multiplicity*(z+falseMass) < poolSize*minimum) : 0 < z := by
  by_contra! hz
  have : z = 0 := by omega
  subst z
  simp at h accept
  omega

/-- An undecided incidence consumes at least one unit of the available
false-witness budget, even when it contains exact witnesses. -/
theorem undecided_charge {poolSize multiplicity z falseMass minimum : ℕ}
    (hpool : multiplicity ≤ poolSize) (htrue : z ≤ minimum)
    (hzero : 0 < minimum)
    (hdec : poolSize*minimum ≤ multiplicity*(z+falseMass)) :
    poolSize-multiplicity ≤ multiplicity*falseMass := by
  have hm : poolSize ≤ poolSize*minimum := by
    simpa using Nat.mul_le_mul_left poolSize (show 1 ≤ minimum by omega)
  have hz : poolSize*z ≤ poolSize*minimum := Nat.mul_le_mul_left _ htrue
  by_cases h : z = 0
  · subst z
    simp at hdec
    omega
  · have h₁ : poolSize-multiplicity ≤ (poolSize-multiplicity)*z := by
      simpa using Nat.mul_le_mul_left (poolSize-multiplicity) (show 1 ≤ z by omega)
    rw [Nat.sub_mul] at h₁
    rw [Nat.mul_add] at hdec
    omega

/-- The per-incidence charge sums to a bound on the entire survivor list. -/
theorem survivor_charge {I : Type*} (survivors : Finset I) (falseMass : I → ℕ)
    (poolSize multiplicity : ℕ)
    (charge : ∀ i ∈ survivors, poolSize-multiplicity ≤ multiplicity*falseMass i) :
    survivors.card * (poolSize-multiplicity) ≤ multiplicity * ∑ i ∈ survivors, falseMass i := by
  simpa [Finset.mul_sum] using (Finset.sum_le_sum charge :
    (∑ _i ∈ survivors, (poolSize-multiplicity)) ≤ ∑ i ∈ survivors, multiplicity*falseMass i)


end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

/-- Each round may have a different number of remaining primes. A common
upper bound on the survival ratio still gives geometric decay. -/
theorem varyingPool_contract (mass pool : ℕ → ℕ) (cutoff rounds : ℕ) (rate : ℝ)
    (hrate : 0 ≤ rate) (hpool : ∀ j < rounds, 0 < pool j)
    (ratio : ∀ j < rounds, (cutoff : ℝ) ≤ rate * pool j)
    (step : ∀ j < rounds, pool j * mass (j+1) ≤ cutoff * mass j) :
    (mass rounds : ℝ) ≤ rate^rounds * mass 0 := by
  have aux : ∀ r ≤ rounds, (mass r : ℝ) ≤ rate^r * mass 0 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      have hj : r < rounds := by omega
      have poolR : (0 : ℝ) < pool r := by exact_mod_cast hpool r hj
      have stepR : (pool r : ℝ) * mass (r+1) ≤ cutoff * mass r := by
        exact_mod_cast step r hj
      have bound : (mass (r+1) : ℝ) ≤ rate * mass r := by
        apply le_of_mul_le_mul_left _ poolR
        calc
          _ ≤ (cutoff : ℝ) * mass r := stepR
          _ ≤ (rate * pool r) * mass r :=
            mul_le_mul_of_nonneg_right (ratio r hj) (by positivity)
          _ = _ := by ring
      calc
        _ ≤ rate * mass r := bound
        _ ≤ rate * (rate^r * mass 0) := mul_le_mul_of_nonneg_left (ih (by omega)) hrate
        _ = _ := by rw [pow_succ]; ring
  exact aux rounds le_rfl

/-- The final certification charge turns accumulated false-mass decay
into a halving bound on the undecided incidences. -/
theorem certificationDecay_halves
    (initialMass finalMass pool cutoff rounds active survivors blockSize : ℕ) (rate : ℝ)
    (hrate : 0 ≤ rate) (hhalf : rate ≤ 1/2) (hpool : 0 < pool) (ratio : (cutoff : ℝ) ≤ rate * pool)
    (decay : (finalMass : ℝ) ≤ rate^rounds * initialMass)
    (initial : initialMass ≤ blockSize * active)
    (charged : survivors * (pool-cutoff) ≤ cutoff * finalMass)
    (enough : 4 * (blockSize : ℝ) * rate^(rounds+1) ≤ 1) :
    2 * survivors ≤ active := by
  have pm : (0 : ℝ) < pool := by exact_mod_cast hpool
  have cut : (cutoff : ℝ) ≤ rate * pool := ratio
  have twice : 2 * (cutoff : ℝ) ≤ pool := by
    linarith only [cut, mul_le_mul_of_nonneg_right hhalf pm.le]
  have cutoffLe : cutoff ≤ pool := by
    exact_mod_cast (show (cutoff : ℝ) ≤ (pool : ℝ) by linarith)
  have chargedR : (survivors : ℝ) * (pool - cutoff) ≤ cutoff * finalMass := by
    exact_mod_cast (show (survivors : ℝ) * ((pool - cutoff : ℕ) : ℝ) ≤
        (cutoff : ℝ) * finalMass by exact_mod_cast charged)
  have initialR : (initialMass : ℝ) ≤ blockSize * active := by exact_mod_cast initial
  have count : (survivors : ℝ) ≤ 2 * rate * finalMass := by
    apply le_of_mul_le_mul_right _ pm
    calc
      _ ≤ 2 * ((survivors : ℝ) * (pool - cutoff)) := by
        nlinarith only [mul_le_mul_of_nonneg_left twice (show 0 ≤ (survivors : ℝ) by positivity)]
      _ ≤ 2 * ((cutoff : ℝ) * finalMass) := by linarith only [chargedR]
      _ ≤ 2 * ((rate * pool) * finalMass) := by
        gcongr
      _ = _ := by ring
  have finish : 2 * (survivors : ℝ) ≤ active := calc
    _ ≤ 4 * rate * finalMass := by linarith only [count]
    _ ≤ 4 * rate * (rate^rounds * initialMass) :=
      mul_le_mul_of_nonneg_left decay (by positivity)
    _ ≤ 4 * rate * (rate^rounds * (blockSize * active)) := by
      gcongr
    _ = (4 * blockSize * rate^(rounds+1)) * active := by rw [pow_succ]; ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right enough (show 0 ≤ (active : ℝ) by positivity)
  exact_mod_cast finish

/-- The full stage has one final certification trial after the greedy rounds.
The conclusion also covers a zero cutoff or an empty active list. -/
theorem certificationStage_halves (mass pool : ℕ → ℕ)
    (cutoff rounds active survivors blockSize : ℕ) (rate : ℝ)
    (hrate : 0 ≤ rate) (hhalf : rate ≤ 1/2)
    (hpool : ∀ j ≤ rounds, 0 < pool j)
    (ratio : ∀ j ≤ rounds, (cutoff : ℝ) ≤ rate * pool j)
    (step : ∀ j < rounds, pool j * mass (j+1) ≤ cutoff * mass j)
    (initial : mass 0 ≤ blockSize * active)
    (charged : survivors * (pool rounds - cutoff) ≤ cutoff * mass rounds)
    (enough : 4 * (blockSize : ℝ) * rate^(rounds+1) ≤ 1) :
    2 * survivors ≤ active := by
  have decay := varyingPool_contract mass pool cutoff rounds rate hrate
    (fun j h => hpool j h.le) (fun j h => ratio j h.le) step
  exact certificationDecay_halves (mass 0) (mass rounds) (pool rounds) cutoff rounds active
    survivors blockSize rate hrate hhalf (hpool rounds le_rfl) (ratio rounds le_rfl)
    decay initial charged enough




end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

inductive Certificate where
  | yes
  | no
  | undecided
  deriving DecidableEq

def classifyTrial (pool cutoff minimum count : ℕ) : Certificate :=
  if minimum = 0 then .no
  else if cutoff * count < pool * minimum then .yes
  else .undecided

theorem classifyTrial_yes {pool cutoff minimum z f : ℕ}
    (bound : pool*minimum ≤ pool*z + cutoff*f)
    (h : classifyTrial pool cutoff minimum (z+f) = .yes) : 0 < z := by
  unfold classifyTrial at h
  split at h
  · contradiction
  · split at h
    next accept => exact trueCertificate_sound bound accept
    next => contradiction

theorem classifyTrial_no {pool cutoff minimum z f : ℕ}
    (bound : z ≤ minimum)
    (h : classifyTrial pool cutoff minimum (z+f) = .no) : z = 0 := by
  unfold classifyTrial at h
  split at h
  next reject => exact falseCertificate_sound bound reject
  next => split at h <;> contradiction

theorem classifyTrial_charge {pool cutoff minimum z f : ℕ}
    (hcut : cutoff ≤ pool) (bound : z ≤ minimum)
    (h : classifyTrial pool cutoff minimum (z+f) = .undecided) :
    pool-cutoff ≤ cutoff*f := by
  unfold classifyTrial at h
  split at h
  · contradiction
  next nonzero =>
    split at h
    · contradiction
    next undecided =>
      exact undecided_charge hcut bound (Nat.pos_of_ne_zero nonzero) (Nat.le_of_not_gt undecided)

structure EqualityState (I P : Type*) where
  active : Finset I
  marked : Finset P

namespace EqualityState

variable {I P : Type*} [DecidableEq P]

def next (pair : I → P) (classify : I → Certificate) (s : EqualityState I P) :
    EqualityState I P :=
  let marked := s.marked ∪ (s.active.filter fun i => classify i = .yes).image pair
  ⟨s.active.filter fun i => classify i = .undecided ∧ pair i ∉ marked, marked⟩





def run (pair : I → P) (trial : ℕ → EqualityState I P → I → Certificate)
    (initial : Finset I) : ℕ → EqualityState I P
  | 0 => ⟨initial, ∅⟩
  | j+1 => let s := run pair trial initial j; next pair (trial j s) s




end EqualityState
end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators


/-- Distinct candidate primes that divide a nonzero signed gap have product
at most the magnitude of that gap. -/
theorem gapPrimePower_le (gap : ℤ) (hg : gap ≠ 0) (pool : Finset ℕ) (P : ℕ)
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (divides : ∀ p ∈ pool, (p : ℤ) ∣ gap) :
    P ^ pool.card ≤ gap.natAbs := by
  have hn : gap.natAbs ≠ 0 := by simpa using hg
  have subset : pool ⊆ gap.natAbs.primeFactors := by
    intro p hp
    exact (prime p hp).mem_primeFactors (Int.natCast_dvd.mp (divides p hp)) hn
  calc
    P ^ pool.card = ∏ _p ∈ pool, P := by simp
    _ ≤ ∏ p ∈ pool, p := Finset.prod_le_prod' large
    _ ≤ gap.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((Finset.prod_dvd_prod_of_subset _ _ _ subset).trans (Nat.prod_primeFactors_dvd _))

/-- The cutoff need only supply an upper bound on the gap and evidence that
the next power of the lower prime endpoint exceeds it. -/
theorem gapPrimeCard_le (gap : ℤ) (hg : gap ≠ 0) (pool : Finset ℕ) (P U cutoff : ℕ)
    (hP : 0 < P) (bound : gap.natAbs ≤ U) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (divides : ∀ p ∈ pool, (p : ℤ) ∣ gap) : pool.card ≤ cutoff := by
  by_contra! h
  have power := Nat.pow_le_pow_right hP (show cutoff+1 ≤ pool.card by omega)
  have product := gapPrimePower_le gap hg pool P prime large divides
  exact (not_lt_of_ge (power.trans (product.trans bound))) next

/-- Filter the prime pool by the actual trial modulus. Divisibility by a
trial product implies divisibility by its candidate prime. -/
theorem trialPrimeCard_le (gap : ℤ) (hg : gap ≠ 0) (pool : Finset ℕ)
    (m P U cutoff : ℕ) (hP : 0 < P) (bound : gap.natAbs ≤ U)
    (next : U < P^(cutoff+1)) (prime : ∀ p ∈ pool, p.Prime)
    (large : ∀ p ∈ pool, P ≤ p) :
    (pool.filter fun p => ((m*p : ℕ) : ℤ) ∣ gap).card ≤ cutoff := by
  apply gapPrimeCard_le gap hg _ P U cutoff hP bound next
  · intro p hp
    exact prime p (Finset.mem_filter.mp hp).1
  · intro p hp
    exact large p (Finset.mem_filter.mp hp).1
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    rw [Nat.cast_mul] at h
    exact dvd_trans (dvd_mul_left (p : ℤ) (m : ℤ)) h

/-- Instantiate the trial double count with actual signed-gap divisibility
and the certified prime multiplicity cutoff. -/
theorem modularTrialMass_bound {W : Type*} (pool : Finset ℕ) (witnesses : Finset W)
    (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    (∑ p ∈ pool, ∑ w ∈ witnesses, if ((m*p : ℕ) : ℤ) ∣ gap w then (1 : ℕ) else 0) ≤
      ∑ w ∈ witnesses, if gap w = 0 then pool.card else cutoff := by
  have hexact (w : W) (_ : w ∈ witnesses) (hw : decide (gap w = 0) = true)
      (p : ℕ) (_ : p ∈ pool) : decide (((m*p : ℕ) : ℤ) ∣ gap w) = true := by
    simp [of_decide_eq_true hw]
  have hfalse (w : W) (hw : w ∈ witnesses) (hn : decide (gap w = 0) = false) :
      (∑ p ∈ pool, if decide (((m*p : ℕ) : ℤ) ∣ gap w) then (1 : ℕ) else 0) ≤ cutoff := by
    simpa only [Finset.card_eq_sum_ones, Finset.sum_filter, decide_eq_true_eq] using
      trialPrimeCard_le (gap w) (of_decide_eq_false hn) pool m P U cutoff hP (bound w hw) next prime large
  simpa only [decide_eq_true_eq] using
    trial_mass_bound pool witnesses (fun w => decide (gap w = 0))
      (fun p w => decide (((m*p : ℕ) : ℤ) ∣ gap w)) cutoff hexact hfalse

end APSPResearch

end
end

section

/-!
# Logarithms and real powers

Small facts on `Real.log`, `Real.logb`, `Nat.clog`, `Real.sqrt` and real powers that the estimates
of the paper use silently.

* Values, in the namespace `Real` and named by Mathlib's convention: `1 / 2 < log 2 < 1`,
  `log 4 = 2 log 2`, `log 9 = 2 log 3`, `1 ≤ log 4`, `1 / 2 ≤ log x` for `x ≥ 2`, `1 ≤ log x` for
  `x ≥ 3`, `log₂ 7 < 2.81`, `4 ≤ √D` for `D ≥ 16`.
* The rounded logarithm: `⌈log_b n⌉ < log_b n + 1` (`Real.natCast_clog_lt_logb_add_one`),
  `c ^ ⌈log_b n⌉ ≤ c * n ^ (log_b c)` (`Real.pow_clog_le_mul_rpow_logb`).
* The definition `logU u = log (max u 2)`, the paper's `log U`.
-/

@[expose] public section

namespace Real

/-! ### Values -/

/-- `1 / 2 < log 2`. -/
theorem one_half_lt_log_two : 1 / 2 < log 2 :=
  lt_trans (by norm_num) log_two_gt_d9

/-- `log 2 < 1`. -/
theorem log_two_lt_one : log 2 < 1 :=
  log_two_lt_d9.trans (by norm_num)

/-- `log 4 = 2 log 2`. -/
theorem log_four : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]

/-- `log 9 = 2 log 3`. -/
theorem log_nine : log 9 = 2 * log 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]

/-- `1 ≤ log 4`. -/
theorem one_le_log_four : 1 ≤ log 4 := by
  linarith [log_four, one_half_lt_log_two]

/-- `1 ≤ log x` for `x ≥ 3`. -/
theorem one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ log x :=
  (le_log_iff_exp_le (by linarith)).2 (exp_one_lt_three.le.trans hx)

/-- `1 ≤ log n` for a natural number `n ≥ 3`. -/
theorem one_le_log_natCast_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ log n :=
  one_le_log_of_three_le (by exact_mod_cast hn)

/-- `1 / 2 ≤ log x` for `x ≥ 2`. -/
theorem one_half_le_log_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 / 2 ≤ log x :=
  one_half_lt_log_two.le.trans (log_le_log two_pos hx)

/-- The exponent of Strassen's algorithm: `log₂ 7 < 59 / 21 < 2.81`, because `7 ^ 21 < 2 ^ 59`. -/
theorem logb_two_seven_lt : logb 2 7 < 2.81 := by
  have hpow : ((2 : ℝ) ^ (59 / 21 : ℝ)) ^ 21 = 2 ^ 59 := by
    rw [← rpow_natCast, ← rpow_mul two_pos.le, ← rpow_natCast]
    norm_num
  have hlt : (7 : ℝ) < 2 ^ (59 / 21 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 21 (rpow_nonneg two_pos.le _) (by rw [hpow]; norm_num)
  exact ((logb_lt_iff_lt_rpow one_lt_two (by norm_num)).2 hlt).trans (by norm_num)

/-- `4 ≤ √D` for a natural number `D ≥ 16`. -/
theorem four_le_sqrt_natCast_of_sixteen_le {D : ℕ} (hD : 16 ≤ D) : 4 ≤ √(D : ℝ) :=
  le_sqrt_of_sq_le (by norm_num; exact_mod_cast hD)

/-! ### The rounded logarithm `Nat.clog` -/

/-- `⌈log_b n⌉ < log_b n + 1`, for all natural numbers `b` and `n` (for `b ≤ 1` or `n = 0` both
logarithms are `0`). -/
theorem natCast_clog_lt_logb_add_one (b n : ℕ) : (Nat.clog b n : ℝ) < logb b n + 1 := by
  rw [← natCeil_logb_natCast]
  exact Nat.ceil_lt_add_one (div_nonneg (log_natCast_nonneg n) (log_natCast_nonneg b))

/-- `c ^ ⌈log_b n⌉ ≤ c * n ^ (log_b c)`, for natural numbers `b` and `n ≥ 1` and a real number
`c ≥ 1`. -/
theorem pow_clog_le_mul_rpow_logb (b : ℕ) {n : ℕ} {c : ℝ} (hn : 1 ≤ n) (hc : 1 ≤ c) :
    c ^ Nat.clog b n ≤ c * (n : ℝ) ^ logb b c := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hswap : c ^ logb b n = (n : ℝ) ^ logb b c := by
    rw [rpow_def_of_pos hc0, rpow_def_of_pos (Nat.cast_pos.2 hn), logb, logb]
    ring_nf
  calc c ^ Nat.clog b n = c ^ (Nat.clog b n : ℝ) := (rpow_natCast c _).symm
    _ ≤ c ^ (logb b n + 1) :=
        rpow_le_rpow_of_exponent_le hc (natCast_clog_lt_logb_add_one b n).le
    _ = c * (n : ℝ) ^ logb b c := by rw [rpow_add_one hc0.ne', hswap, mul_comm]

end Real

namespace ThreeSumApsp

/-- `log U`, read as `log 2` for `U < 2`, so that a bound with `log U` is positive at `U = 1` as
well. It occurs in the bounds of Theorem 21(b) and in the overhead for copying in
`ConditionalTimes.Claim.RectMinPlusFromSquare`. -/
noncomputable def logU (u : ℝ) : ℝ := Real.log (max u 2)

end ThreeSumApsp

end
end

section

/-!
# Counting the primes in a window of ratio two

The proof of Theorem 17 says: "By the prime number theorem there are Ω(√D / log D) primes
in the range", the range being `[√D/2, √D)`, and it uses this for every `16 ≤ D ≤ n`, not only for
large `D`.  This file proves the bound for every `D ≥ 16`, with some positive constant.

## Main results

* `Nat.exists_forall_mul_div_log_le_card_primes`: there is a `c > 0` such that for every real
  `x ≥ 4` there are at least `c · x / log x` primes `p` with `x/2 ≤ p < x`;
  `Nat.exists_prime_half_le_and_lt`: there is one.
* `Nat.exists_forall_mul_sqrt_div_log_le_card_primes`: there is a `c > 0` such that for every
  natural number `D ≥ 16` there are at least `c · √D / log D` primes `p` with `√D/2 ≤ p < √D`. This
  is the sentence of the proof of Theorem 17.

## The proof

The prime number theorem is not needed: Erdős's proof of Bertrand's postulate, read as a count
instead of as an existence statement, is enough.  Write `k` for the number of primes in `(n, 2n]`.

1. Split the prime factorization of the central binomial coefficient `C(2n, n)`.  Every prime power
   in it is at most `2n` (`prod_pow_factorization_le`), so the primes up to `√(2n)` contribute at
   most `(2n)^√(2n)` and the primes in `(n, 2n]` at most `(2n)^k`.  A prime above `√(2n)` occurs at
   most once, and the primes in `(2n/3, n]` do not occur at all, so the primes in `(√(2n), n]`
   contribute at most `4^(2n/3)` (`prod_middle_le`).  Together: `centralBinom_le`.
2. An elementary estimate: `n^6 · (2n)^(6√(2n)) ≤ 2^n` for `n ≥ 16562`
   (`pow_mul_pow_sqrt_le_two_pow`).
3. With `4^n < n · C(2n, n)` the two give `2^n ≤ (2n)^(2k)`, that is, `k ≥ n / (2 log₂ (2n))`, for
   `n ≥ 16562` (`two_pow_le_of_large`).
4. A window `[x/2, x)` with real endpoints contains `(n, 2n]` for an `n ≥ x/4`
   (`exists_nat_window`).  If `n ≥ 16562`, step 3 applies.  If not, `x` is bounded, and the one
   prime of Bertrand's postulate is enough.
5. The case `x = √D`.

## Credit

Mathlib proves Bertrand's postulate by the same argument.  The proofs of `centralBinom_le` (with
`prod_middle_le`), `concaveOn_log_add_sqrt_mul_log_sub` and `log_add_sqrt_mul_log_le` are adapted
from Mathlib, Mathlib/NumberTheory/Bertrand.lean (Copyright (c) 2020 Patrick Stevens, released under
the Apache 2.0 license; authors: Patrick Stevens, Bolton Bailey).
-/

public section

open Finset

namespace Nat

/-- The primes `p` with `n < p ≤ 2n`: the primes that Bertrand's postulate is about. -/
private def bertrandPrimes (n : ℕ) : Finset ℕ := (Ioc n (2 * n)).filter Nat.Prime

/-- Membership in `bertrandPrimes`, spelled out. -/
private theorem mem_bertrandPrimes {n p : ℕ} :
    p ∈ bertrandPrimes n ↔ (n < p ∧ p ≤ 2 * n) ∧ p.Prime := by
  simp only [bertrandPrimes, mem_filter, mem_Ioc]

/-! ## 1. Erdős's upper bound for the central binomial coefficient -/

/-- Every prime power in `C(2n, n)` is at most `2n`, so `|s|` of them multiply to at most
`(2n)^|s|`. -/
private theorem prod_pow_factorization_le {n : ℕ} (hn : 0 < n) (s : Finset ℕ) :
    ∏ p ∈ s, p ^ n.centralBinom.factorization p ≤ (2 * n) ^ s.card :=
  prod_le_pow_card _ _ _ fun _ _ => Nat.pow_factorization_choose_le (by omega)

/-- The primes in `(√(2n), n]` contribute at most `4^(2n/3)` to `C(2n, n)`: their exponent is at
most 1, it is 0 above `2n/3`, and the product of the primes up to `2n/3` is at most `4^(2n/3)`.
Adapted from Mathlib, Mathlib/NumberTheory/Bertrand.lean, Apache 2.0. -/
private theorem prod_middle_le {n : ℕ} (hn : 2 < n) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Nat.sqrt (2 * n) < p ∧ p ≤ n) :
    ∏ p ∈ s, p ^ n.centralBinom.factorization p ≤ 4 ^ (2 * n / 3) :=
  calc ∏ p ∈ s, p ^ n.centralBinom.factorization p
      ≤ ∏ p ∈ s, (if p ≤ 2 * n / 3 then p else 1) := by
        refine prod_le_prod' fun p hp => ?_
        obtain ⟨hprime, hsqrt, hpn⟩ := hs p hp
        split_ifs with h3
        · exact (pow_right_mono₀ hprime.one_lt.le
            (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hsqrt))).trans (pow_one p).le
        · rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn (by omega),
            pow_zero]
    _ = ∏ p ∈ s.filter (· ≤ 2 * n / 3), p := (prod_filter _ _).symm
    _ ≤ primorial (2 * n / 3) := by
        refine prod_le_prod_of_subset_of_one_le' (fun p hp => ?_)
          fun p hp _ => (mem_filter.1 hp).2.one_lt.le
        obtain ⟨hps, hp3⟩ := mem_filter.1 hp
        exact mem_filter.2 ⟨mem_range.2 (by omega), (hs p hps).1⟩
    _ ≤ 4 ^ (2 * n / 3) := primorial_le_four_pow _

/-- Erdős's bound, keeping the primes of `(n, 2n]`:
`C(2n, n) ≤ (2n)^√(2n) · 4^(2n/3) · (2n)^k`, where `k` is the number of primes in `(n, 2n]`.
Mathlib proves the case `k = 0` on the way to Bertrand's postulate
(`centralBinom_le_of_no_bertrand_prime`).  Adapted from Mathlib, Mathlib/NumberTheory/Bertrand.lean,
Apache 2.0. -/
private theorem centralBinom_le (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ (bertrandPrimes n).card := by
  -- `C(2n, n)` is the product of its prime powers over the set `T` of the primes up to `2n`.
  set T := (range (2 * n + 1)).filter Nat.Prime with hT
  have hprod : ∏ p ∈ T, p ^ n.centralBinom.factorization p = n.centralBinom :=
    (prod_filter_of_ne fun p _ h => by
      contrapose h
      rw [Nat.factorization_eq_zero_of_not_prime _ h, pow_zero]).trans
      n.prod_pow_factorization_centralBinom
  -- Split the primes at `n`, and those up to `n` at `√(2n)`.
  rw [← hprod, ← prod_filter_mul_prod_filter_not T (· ≤ n),
    ← prod_filter_mul_prod_filter_not (T.filter (· ≤ n)) (· ≤ Nat.sqrt (2 * n))]
  refine mul_le_mul' (mul_le_mul' ?_ ?_) ?_
  · -- There are at most `√(2n)` primes up to `√(2n)`.
    have hsub : (T.filter (· ≤ n)).filter (· ≤ Nat.sqrt (2 * n)) ⊆ Icc 1 (Nat.sqrt (2 * n)) := by
      intro p hp
      simp only [hT, mem_filter, mem_range] at hp
      obtain ⟨⟨⟨-, hprime⟩, -⟩, hsqrt⟩ := hp
      exact mem_Icc.mpr ⟨hprime.one_lt.le, hsqrt⟩
    exact (prod_pow_factorization_le (by omega) _).trans (pow_right_mono₀ (by omega)
      ((card_le_card hsub).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])))
  · -- The primes in `(√(2n), n]`.
    refine prod_middle_le hn _ fun p hp => ?_
    simp only [hT, mem_filter, mem_range, not_le] at hp
    obtain ⟨⟨⟨-, hprime⟩, hpn⟩, hsqrt⟩ := hp
    exact ⟨hprime, hsqrt, hpn⟩
  · -- The primes above `n` are those of `(n, 2n]`.
    refine (prod_pow_factorization_le (by omega) _).trans
      (pow_right_mono₀ (by omega) (card_le_card fun p hp => ?_))
    simp only [hT, mem_filter, mem_range] at hp
    obtain ⟨⟨hp2n, hprime⟩, hnp⟩ := hp
    exact mem_bertrandPrimes.2 ⟨⟨by omega, by omega⟩, hprime⟩

/-! ## 2. The elementary estimate `n^6 · (2n)^(6√(2n)) ≤ 2^n` for `n ≥ 16562` -/

/-- For `a ≥ 0` the function `log x + √(2x) · log (2x) - a x` is concave for `x > 1/2`.
Adapted from Mathlib, Mathlib/NumberTheory/Bertrand.lean, Apache 2.0 (there inside
`Bertrand.real_main_inequality`, for `a = log 4 / 3`). -/
private theorem concaveOn_log_add_sqrt_mul_log_sub (a : ℝ) (ha : 0 ≤ a) :
    ConcaveOn ℝ (Set.Ioi (1 / 2 : ℝ))
    (fun x : ℝ => Real.log x + √(2 * x) * Real.log (2 * x) - a * x) := by
  apply ConcaveOn.sub
  · apply ConcaveOn.add
    · exact strictConcaveOn_log_Ioi.concaveOn.subset
        (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi _)
    · have h := strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap
        ((2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
      have hset : (⇑((2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))) ⁻¹' Set.Ioi 1 = Set.Ioi (1 / 2) := by
        ext x
        simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
          smul_eq_mul]
        constructor <;> intro h <;> linarith
      rw [hset] at h
      exact h
  · exact ConvexOn.smul ha (convexOn_id (convex_Ioi _))

/-- `log x + √(2x) · log (2x) ≤ (log 2 / 6) · x` for `x ≥ 16562`.  The difference of the two sides
is concave, it is nonnegative at `x = 2` and nonpositive at `x = 16562 = 2 · 91²` (where
`√(2x) = 182`; the only numerical input is `91^13 ≤ 2^85`), so it is nonpositive from there on.
Adapted from Mathlib, Mathlib/NumberTheory/Bertrand.lean, Apache 2.0 (the same argument proves
`Bertrand.real_main_inequality` there, with other numbers). -/
private theorem log_add_sqrt_mul_log_le {x : ℝ} (hx : 16562 ≤ x) :
    Real.log x + √(2 * x) * Real.log (2 * x) ≤ Real.log 2 / 6 * x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hat2 : (0 : ℝ) ≤
      Real.log 2 + √(2 * 2) * Real.log (2 * 2) - Real.log 2 / 6 * 2 := by
    rw [Real.sqrt_mul_self (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hat16562 : Real.log 16562 + √(2 * 16562) * Real.log (2 * 16562)
      - Real.log 2 / 6 * 16562 ≤ 0 := by
    have hlog91 : 13 * Real.log 91 ≤ 85 * Real.log 2 := by
      have h := Real.log_le_log (by positivity) (show (91 : ℝ) ^ 13 ≤ 2 ^ 85 by norm_num)
      rw [Real.log_pow, Real.log_pow] at h
      exact_mod_cast h
    have hlogx : Real.log 16562 = Real.log 2 + 2 * Real.log 91 := by
      rw [show (16562 : ℝ) = 2 * 91 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
      norm_num
    have hlog2x : Real.log (182 * 182) = 2 * Real.log 2 + 2 * Real.log 91 := by
      rw [show (182 * 182 : ℝ) = 2 ^ 2 * 91 ^ 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    rw [show (2 * 16562 : ℝ) = 182 * 182 by norm_num, Real.sqrt_mul_self (by norm_num), hlogx,
      hlog2x]
    -- `366 log 91 ≤ 366 · (85/13) log 2 < (16562/6 - 365) log 2`
    linarith only [hlog91, hlog2]
  have hconcave := concaveOn_log_add_sqrt_mul_log_sub (Real.log 2 / 6) (by positivity)
  have hatx := hconcave.right_le_of_le_left''
    (x := 2) (y := 16562) (z := x) (by norm_num [Set.mem_Ioi]) (by rw [Set.mem_Ioi]; linarith)
    (by norm_num) hx (hat16562.trans hat2)
  linarith only [hatx, hat16562]

/-- The same estimate for natural numbers, without logarithms. -/
private theorem pow_mul_pow_sqrt_le_two_pow {n : ℕ} (hn : 16562 ≤ n) :
    n ^ 6 * (2 * n) ^ (6 * Nat.sqrt (2 * n)) ≤ 2 ^ n := by
  have hx : (16562 : ℝ) ≤ n := by exact_mod_cast hn
  have hreal := log_add_sqrt_mul_log_le hx
  have hsqrt : (Nat.sqrt (2 * n) : ℝ) ≤ √(2 * n) := by
    exact_mod_cast Real.nat_sqrt_le_real_sqrt (a := 2 * n)
  have hlog : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  have hpos : (0 : ℝ) < n := by linarith
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  -- `6 log n + 6 ⌊√(2n)⌋ log(2n) ≤ 6 (log n + √(2n) log(2n)) ≤ n log 2`
  linarith [hreal, mul_le_mul_of_nonneg_right hsqrt hlog]

/-! ## 3. The count for `n ≥ 16562` -/

/-- `2^n ≤ (2n)^(2k)` for `n ≥ 16562`.  If it failed, the sixth power of
`4^n < n · (2n)^√(2n) · 4^(2n/3) · (2n)^k` would give
`2^(12n) < (n^6 (2n)^(6√(2n))) · 2^(8n) · 2^(3n) ≤ 2^(12n)`. -/
private theorem two_pow_le_of_large {n : ℕ} (hn : 16562 ≤ n) :
    2 ^ n ≤ (2 * n) ^ (2 * (bertrandPrimes n).card) := by
  by_contra hcon
  have hfew : (2 * n) ^ (2 * (bertrandPrimes n).card) ≤ 2 ^ n := (not_le.mp hcon).le
  have herdos : 4 ^ n < n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)
      * (2 * n) ^ (bertrandPrimes n).card) :=
    (Nat.four_pow_lt_mul_centralBinom n (by omega)).trans_le
      (Nat.mul_le_mul_left _ (centralBinom_le n (by omega)))
  have hsmall := pow_mul_pow_sqrt_le_two_pow hn
  have hmiddle : 4 ^ (6 * (2 * n / 3)) ≤ 4 ^ (4 * n) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  refine lt_irrefl ((4 ^ n) ^ 6) ?_
  calc (4 ^ n) ^ 6
      < (n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3)
          * (2 * n) ^ (bertrandPrimes n).card)) ^ 6 := Nat.pow_lt_pow_left herdos (by norm_num)
    _ = (n ^ 6 * (2 * n) ^ (6 * Nat.sqrt (2 * n))) * 4 ^ (6 * (2 * n / 3))
          * ((2 * n) ^ (2 * (bertrandPrimes n).card)) ^ 3 := by ring
    _ ≤ 2 ^ n * 4 ^ (4 * n) * (2 ^ n) ^ 3 := by gcongr
    _ = (4 ^ n) ^ 6 := by
        rw [mul_comm 4 n, pow_mul 4 n 4, show (4 : ℕ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; rfl]
        ring

/-- The count of step 3 with natural logarithms: `n log 2 ≤ 2 k log (2n)`. -/
private theorem mul_log_two_le_card_bertrandPrimes_mul_log {n : ℕ} (hn : 16562 ≤ n) :
    (n : ℝ) * Real.log 2 ≤ 2 * (bertrandPrimes n).card * Real.log (2 * n) := by
  have hpow : (2 : ℝ) ^ n ≤ (2 * (n : ℝ)) ^ (2 * (bertrandPrimes n).card) := by
    exact_mod_cast two_pow_le_of_large hn
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  exact_mod_cast hlog

/-! ## 4. Half-open windows `[x/2, x)` with real endpoints -/

/-- For a real `x ≥ 4` the natural number `n = ⌈x/2⌉ - 1`, written below as `(⌈x⌉ - 1) / 2`,
satisfies `n ≥ 1`, `n ≥ x/4` and `2n < x`, and every natural number in `(n, 2n]` lies in `[x/2, x)`.
-/
private theorem exists_nat_window {x : ℝ} (hx : 4 ≤ x) :
    ∃ n : ℕ, 1 ≤ n ∧ x / 4 ≤ (n : ℝ) ∧ 2 * (n : ℝ) < x ∧
      ∀ p : ℕ, n < p → p ≤ 2 * n → x / 2 ≤ (p : ℝ) ∧ (p : ℝ) < x := by
  have hle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hlt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hceil : 4 ≤ ⌈x⌉₊ := by exact_mod_cast hx.trans hle
  obtain ⟨n, hn⟩ : ∃ n, n = (⌈x⌉₊ - 1) / 2 := ⟨_, rfl⟩
  have hlow : (⌈x⌉₊ : ℝ) ≤ 2 * n + 2 := by exact_mod_cast (by omega : ⌈x⌉₊ ≤ 2 * n + 2)
  have hhigh : (2 * n + 1 : ℝ) ≤ (⌈x⌉₊ : ℝ) := by exact_mod_cast (by omega : 2 * n + 1 ≤ ⌈x⌉₊)
  refine ⟨n, by omega, by linarith, by linarith, fun p hnp hp2n => ?_⟩
  have hnp' : (n : ℝ) + 1 ≤ p := by exact_mod_cast hnp
  have hp2n' : (p : ℝ) ≤ 2 * n := by exact_mod_cast hp2n
  exact ⟨by linarith, by linarith⟩

/-- For every real `x ≥ 4` there is a prime `p` with `x/2 ≤ p < x`, by Bertrand's postulate. -/
theorem exists_prime_half_le_and_lt (x : ℝ) (hx : 4 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x / 2 ≤ (p : ℝ) ∧ (p : ℝ) < x := by
  obtain ⟨n, hn1, -, -, hwindow⟩ := exists_nat_window hx
  obtain ⟨p, hprime, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  exact ⟨p, hprime, hwindow p hnp hp2n⟩

/-- If `(n, 2n]` lies in the window and `n ≥ x/4` is large, the window has at least `x / (12 log x)`
primes: `(x/4) log 2 ≤ n log 2 ≤ 2 k log (2n) ≤ 2 k log x`, and `log 2 ≥ 2/3`. -/
private theorem div_log_le_card_of_large {x : ℝ} {n : ℕ} {S : Finset ℕ} (hx : 4 ≤ x)
    (hn : 16562 ≤ n) (hn4 : x / 4 ≤ (n : ℝ)) (h2n : 2 * (n : ℝ) < x) (hsub : bertrandPrimes n ⊆ S) :
    x / (12 * Real.log x) ≤ (S.card : ℝ) := by
  have hcard : ((bertrandPrimes n).card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hsub
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : Real.log (2 * n) ≤ Real.log x := Real.log_le_log (by linarith) h2n.le
  have hlog0 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  have hlog2 : 2 / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [div_le_iff₀ (mul_pos (by norm_num) (Real.log_pos (by linarith)))]
  calc x = 6 * (x / 4 * (2 / 3)) := by ring
    _ ≤ 6 * (n * Real.log 2) := by gcongr
    _ ≤ 6 * (2 * (bertrandPrimes n).card * Real.log (2 * n)) :=
        mul_le_mul_of_nonneg_left (mul_log_two_le_card_bertrandPrimes_mul_log hn) (by norm_num)
    _ ≤ 6 * (2 * S.card * Real.log x) := by gcongr
    _ = S.card * (12 * Real.log x) := by ring

/-- There is a `c > 0` such that, for every real `x ≥ 4`, every finite set of natural numbers that
contains all primes `p` with `x/2 ≤ p < x` has at least `c · x / log x` elements.  (This form
applies to the set of those primes however it is written down.) -/
theorem exists_forall_mul_div_log_le_card_primes :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 4 ≤ x → ∀ S : Finset ℕ,
      (∀ p : ℕ, p.Prime → x / 2 ≤ (p : ℝ) → (p : ℝ) < x → p ∈ S) →
      c * (x / Real.log x) ≤ (S.card : ℝ) := by
  -- `66248 = 4 · 16562`: for `x` below it one prime is enough
  refine ⟨1 / 66248, by norm_num, fun x hx S hS => ?_⟩
  obtain ⟨n, hn1, hn4, h2n, hwindow⟩ := exists_nat_window hx
  have hlogx : 1 ≤ Real.log x := Real.one_le_log_of_three_le (by linarith)
  rcases le_or_gt 16562 n with hlarge | hsmall
  · -- The primes of `(n, 2n]` lie in the window.
    have hsub : bertrandPrimes n ⊆ S := fun p hp => by
      obtain ⟨⟨hnp, hp2n⟩, hprime⟩ := mem_bertrandPrimes.1 hp
      exact hS p hprime (hwindow p hnp hp2n).1 (hwindow p hnp hp2n).2
    calc 1 / 66248 * (x / Real.log x) ≤ 1 / 12 * (x / Real.log x) := by gcongr; norm_num
      _ = x / (12 * Real.log x) := by field_simp
      _ ≤ (S.card : ℝ) := div_log_le_card_of_large hx hlarge hn4 h2n hsub
  · -- Here `x ≤ 4n < 66248`, and one prime is enough.
    obtain ⟨p, hprime, hlow, hhigh⟩ := exists_prime_half_le_and_lt x hx
    have hone : (1 : ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨p, hS p hprime hlow hhigh⟩
    have hn : (n : ℝ) ≤ 16562 := by exact_mod_cast hsmall.le
    calc 1 / 66248 * (x / Real.log x) ≤ 1 / 66248 * (x / 1) := by gcongr
      _ ≤ 1 := by linarith
      _ ≤ (S.card : ℝ) := hone

/-! ## 5. The window `[√D/2, √D)` of the proof of Theorem 17 -/

/-- Proof of Theorem 17: "there are Ω(√D / log D) primes in the range".  There is a `c > 0` such
that, for every natural number `D ≥ 16`, every finite set of natural numbers that contains all
primes `p` with `√D/2 ≤ p < √D` has at least `c · √D / log D` elements. -/
theorem exists_forall_mul_sqrt_div_log_le_card_primes :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, 16 ≤ D → ∀ S : Finset ℕ,
      (∀ p : ℕ, p.Prime → √D / 2 ≤ (p : ℝ) → (p : ℝ) < √D → p ∈ S) →
      c * (√D / Real.log D) ≤ (S.card : ℝ) := by
  obtain ⟨c, hc, hcount⟩ := exists_forall_mul_div_log_le_card_primes
  refine ⟨c, hc, fun D hD S hS => ?_⟩
  have hlog : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  calc c * (√D / Real.log D) ≤ c * (√D / (Real.log D / 2)) := by
        gcongr
        linarith
    _ = c * (√D / Real.log (√D)) := by rw [Real.log_sqrt (Nat.cast_nonneg D)]
    _ ≤ (S.card : ℝ) := hcount _ (Real.four_le_sqrt_natCast_of_sixteen_le hD) S hS

end Nat

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators List

/-- Choose the least candidate among those attaining the minimum total count. -/
def choosePrime (pool : Finset ℕ) (score : ℕ → ℕ) (h : pool.Nonempty) : ℕ :=
  let best := (pool.image score).min' (h.image score)
  let tied := pool.filter fun p => score p = best
  tied.min' (by
    have mem := Finset.min'_mem (pool.image score) (h.image score)
    obtain ⟨p, hp, equality⟩ := Finset.mem_image.mp mem
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, equality⟩⟩)

theorem choosePrime_spec (pool : Finset ℕ) (score : ℕ → ℕ) (h : pool.Nonempty) :
    choosePrime pool score h ∈ pool ∧
    ∀ p ∈ pool, score (choosePrime pool score h) ≤ score p := by
  have chosen := Finset.min'_mem _ (by
    have mem := Finset.min'_mem (pool.image score) (h.image score)
    obtain ⟨p, hp, equality⟩ := Finset.mem_image.mp mem
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, equality⟩⟩ :
    (pool.filter fun p => score p = (pool.image score).min' (h.image score)).Nonempty)
  have parsed := Finset.mem_filter.mp chosen
  refine ⟨parsed.1, ?_⟩
  intro p hp
  have eq : score (choosePrime pool score h) = _ := parsed.2
  rw [eq]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem score hp)


/-- Each trial produces its payload and score together. Keep the payload
of the first minimum, so the modulus update can reuse the winning counts. -/
def bestPrimeTrial {A : Type*} (trial : ℕ → A × ℕ) :
    List ℕ → Option (ℕ × (A × ℕ))
  | [] => none
  | p :: rest =>
    let previous := bestPrimeTrial trial rest
    let current := trial p
    match previous with
    | none => some (p, current)
    | some best => if current.2 ≤ best.2.2 then some (p, current) else some best

theorem bestPrimeTrial_spec {A : Type*} (trial : ℕ → A × ℕ) (pool : List ℕ) :
    match bestPrimeTrial trial pool with
    | none => pool = []
    | some best => best.1 ∈ pool ∧ best.2 = trial best.1 ∧
        ∀ p ∈ pool, best.2.2 ≤ (trial p).2 := by
  induction pool with
  | nil => rfl
  | cons p rest ih =>
    cases ht : bestPrimeTrial trial rest with
    | none =>
      have he : rest = [] := by simpa only [ht] using ih
      subst rest
      simp [bestPrimeTrial]
    | some best =>
      rw [ht] at ih
      obtain ⟨hmem, hdata, hmin⟩ := ih
      simp only [bestPrimeTrial, ht]
      by_cases h : (trial p).2 ≤ best.2.2
      · simp only [if_pos h]
        refine ⟨List.mem_cons_self, trivial, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact le_rfl
        · exact h.trans (hmin _ hq)
      · simp only [if_neg h]
        refine ⟨List.mem_cons_of_mem _ hmem, hdata, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact le_of_not_ge h
        · exact hmin _ hq

/-- Score a stored modular-count payload on the active block-major cells. -/
def scoreTrialPayload (active : List ℕ) (payload : Array ℕ) : ℕ :=
  active.foldl (fun total index => total + payload[index]?.getD 0) 0


/-- Every trial surviving a new modulus already survived the old modulus. -/
theorem trial_dvd_old {m p : ℕ} {gap : ℤ} (h : ((m*p : ℕ) : ℤ) ∣ gap) :
    (m : ℤ) ∣ gap := by
  rw [Nat.cast_mul] at h
  exact dvd_trans (dvd_mul_right (m : ℤ) (p : ℤ)) h

def falseWitnesses {W : Type*} (witnesses : Finset W) (gap : W → ℤ) (m : ℕ) :=
  witnesses.filter fun w => gap w ≠ 0 ∧ (m : ℤ) ∣ gap w

def totalWitnessCount {W : Type*} (witnesses : Finset W) (gap : W → ℤ) (m : ℕ) :=
  ∑ w ∈ witnesses, if (m : ℤ) ∣ gap w then (1 : ℕ) else 0

def exactWitnessCount {W : Type*} (witnesses : Finset W) (gap : W → ℤ) :=
  (witnesses.filter fun w => gap w = 0).card



theorem totalWitnessCount_split {W : Type*} (witnesses : Finset W)
    (gap : W → ℤ) (m : ℕ) :
    totalWitnessCount witnesses gap m =
      exactWitnessCount witnesses gap + (falseWitnesses witnesses gap m).card := by
  simp only [totalWitnessCount, exactWitnessCount, falseWitnesses,
    Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : gap w = 0 <;> simp [h]

/-- At a trial product, the false count can be restricted to the old
nonzero survivors. -/
theorem trial_false_count {W : Type*} (witnesses : Finset W) (gap : W → ℤ) (m p : ℕ) :
    (falseWitnesses witnesses gap (m*p)).card =
      totalWitnessCount (falseWitnesses witnesses gap m) gap (m*p) := by
  let old := falseWitnesses witnesses gap m
  have eq : falseWitnesses witnesses gap (m*p) =
      old.filter (fun w => ((m*p : ℕ) : ℤ) ∣ gap w) := by
    ext w
    simp only [falseWitnesses, old, Finset.mem_filter]
    constructor
    · rintro ⟨hw, hn, hd⟩
      exact ⟨⟨hw, hn, trial_dvd_old hd⟩, hd⟩
    · rintro ⟨⟨hw, hn, _⟩, hd⟩
      exact ⟨hw, hn, hd⟩
  simp only [eq, totalWitnessCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

/-- A globally minimizing trial contracts the actual nonzero-gap mass.
The score uses total counts and can be evaluated without knowing the exact witnesses. -/
theorem minimizingPrime_contract {W : Type*} (pool : Finset ℕ)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U)
    (chosen : ℕ)
    (minimum : ∀ p ∈ pool,
      totalWitnessCount witnesses gap (m*chosen) ≤ totalWitnessCount witnesses gap (m*p)) :
    pool.card * (falseWitnesses witnesses gap (m*chosen)).card ≤
      cutoff * (falseWitnesses witnesses gap m).card := by
  let old := falseWitnesses witnesses gap m
  have sub : old ⊆ witnesses := fun _ hw => (Finset.mem_filter.mp hw).1
  have hz (w : W) (hw : w ∈ old) : gap w ≠ 0 := (Finset.mem_filter.mp hw).2.1
  have minimal (p : ℕ) (hp : p ∈ pool) :
      (falseWitnesses witnesses gap (m*chosen)).card ≤
        (falseWitnesses witnesses gap (m*p)).card := by
    have h := minimum p hp
    simp only [totalWitnessCount_split] at h
    omega
  have upper := modularTrialMass_bound pool old gap m P U cutoff hP next prime large
    (fun w hw => bound w (sub hw))
  change pool.card * (falseWitnesses witnesses gap (m*chosen)).card ≤ cutoff * old.card
  calc
    _ = ∑ _p ∈ pool, (falseWitnesses witnesses gap (m*chosen)).card := by simp
    _ ≤ ∑ p ∈ pool, (falseWitnesses witnesses gap (m*p)).card := Finset.sum_le_sum minimal
    _ = ∑ p ∈ pool, totalWitnessCount old gap (m*p) :=
      Finset.sum_congr rfl (fun p _ => trial_false_count witnesses gap m p)
    _ ≤ ∑ w ∈ old, if gap w = 0 then pool.card else cutoff := upper
    _ = ∑ _w ∈ old, cutoff := Finset.sum_congr rfl (fun w hw => by simp [hz w hw])
    _ = _ := by simp [Nat.mul_comm]

theorem greedyPrime_contract {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    let chosen := choosePrime pool (fun p => totalWitnessCount witnesses gap (m*p)) hne
    pool.card * (falseWitnesses witnesses gap (m*chosen)).card ≤
      cutoff * (falseWitnesses witnesses gap m).card := by
  exact minimizingPrime_contract pool witnesses gap m P U cutoff hP next prime large bound _
    (choosePrime_spec pool (fun p => totalWitnessCount witnesses gap (m*p)) hne).2


/-- State shared by greedy rounds for one fixed active incidence list. -/
structure GreedyPayloadState where
  modulus : ℕ
  remaining : List ℕ
  payload : Array ℕ

/-- Advance the modulus and keep the payload from the winning trial. -/
def greedyPayloadStep (active : List ℕ) (read : ℕ → Array ℕ)
    (state : GreedyPayloadState) : Option (ℕ × GreedyPayloadState) :=
  (bestPrimeTrial (fun p =>
    let payload := read (state.modulus*p)
    (payload, scoreTrialPayload active payload)) state.remaining).map fun best =>
      (best.1, ⟨state.modulus*best.1, state.remaining.erase best.1, best.2.1⟩)

theorem greedyPayloadStep_spec (active : List ℕ) (read : ℕ → Array ℕ)
    (state : GreedyPayloadState) :
    match greedyPayloadStep active read state with
    | none => state.remaining = []
    | some (chosen, next) =>
      chosen ∈ state.remaining ∧ next.modulus = state.modulus*chosen ∧
      next.remaining = state.remaining.erase chosen ∧
      next.remaining.length + 1 = state.remaining.length ∧
      next.payload = read next.modulus ∧
      ∀ p ∈ state.remaining,
        scoreTrialPayload active next.payload ≤ scoreTrialPayload active (read (state.modulus*p)) := by
  let trial := fun p =>
    let payload := read (state.modulus*p)
    (payload, scoreTrialPayload active payload)
  have hs := bestPrimeTrial_spec trial state.remaining
  cases ht : bestPrimeTrial trial state.remaining with
  | none =>
    rw [ht] at hs
    dsimp only [trial] at ht
    simpa only [greedyPayloadStep, ht, Option.map_none] using hs
  | some best =>
    rw [ht] at hs
    dsimp only [trial] at ht
    obtain ⟨hmem, hdata, hmin⟩ := hs
    simp only [greedyPayloadStep, ht, Option.map_some]
    refine ⟨hmem, trivial, trivial, List.length_erase_add_one hmem, ?_, ?_⟩
    · exact congrArg Prod.fst hdata
    · intro p hp
      simpa only [hdata] using hmin p hp

/-- Run the scheduled greedy selections before the final certification scan. -/
def runGreedyPayloadRounds (active : List ℕ) (read : ℕ → Array ℕ) :
    ℕ → GreedyPayloadState → Option GreedyPayloadState
  | 0, state => some state
  | rounds+1, state =>
    (greedyPayloadStep active read state).bind fun (_, next) =>
      runGreedyPayloadRounds active read rounds next

theorem runGreedyPayloadRounds_spec (active : List ℕ) (read : ℕ → Array ℕ)
    (rounds : ℕ) (state : GreedyPayloadState) (limit : ℕ)
    (hroom : rounds < state.remaining.length)
    (hlimit : ∀ p ∈ state.remaining, p ≤ limit)
    (hdata : state.payload = read state.modulus) :
    ∃ final, runGreedyPayloadRounds active read rounds state = some final ∧
      final.remaining.length + rounds = state.remaining.length ∧
      final.remaining <+ state.remaining ∧
      final.payload = read final.modulus ∧
      state.modulus ∣ final.modulus ∧
      final.modulus ≤ state.modulus * limit^rounds := by
  induction rounds generalizing state with
  | zero => exact ⟨state, rfl, by simp, List.Sublist.refl _, hdata, dvd_rfl, by simp⟩
  | succ rounds ih =>
    have hs := greedyPayloadStep_spec active read state
    cases hstep : greedyPayloadStep active read state with
    | none =>
      rw [hstep] at hs
      simp [hs] at hroom
    | some output =>
      obtain ⟨p,next⟩ := output
      rw [hstep] at hs
      obtain ⟨hp, hmod, hremove, hlen, hnext, _⟩ := hs
      have hsub : next.remaining <+ state.remaining := hremove ▸ List.erase_sublist
      obtain ⟨final, hrun, hlength, hfinalSub, hfinalData, hdvd, hbound⟩ :=
        ih next (by omega) (fun q hq => hlimit q (hsub.subset hq)) hnext
      refine ⟨final, by simpa [runGreedyPayloadRounds, hstep] using hrun,
        by omega, hfinalSub.trans hsub, hfinalData, ?_, ?_⟩
      · exact (show state.modulus ∣ next.modulus by rw [hmod]; exact dvd_mul_right _ _).trans hdvd
      · calc
          final.modulus ≤ next.modulus * limit^rounds := hbound
          _ ≤ (state.modulus * limit) * limit^rounds := by
            rw [hmod]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hlimit p hp))
          _ = state.modulus * limit^(rounds+1) := by rw [pow_succ]; ac_rfl

/-- A successful executable update satisfies the same false-mass
inequality as the mathematical greedy selection. -/
theorem greedyPayloadStep_contract {W : Type*} (active : List ℕ) (read : ℕ → Array ℕ)
    (state final : GreedyPayloadState) (chosen : ℕ)
    (step : greedyPayloadStep active read state = some (chosen,final))
    (witnesses : Finset W) (gap : W → ℤ) (P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ state.remaining, p.Prime)
    (large : ∀ p ∈ state.remaining, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U)
    (score : ∀ m, scoreTrialPayload active (read m) = totalWitnessCount witnesses gap m) :
    state.remaining.toFinset.card * (falseWitnesses witnesses gap final.modulus).card ≤
      cutoff * (falseWitnesses witnesses gap state.modulus).card := by
  have hs := greedyPayloadStep_spec active read state
  rw [step] at hs
  obtain ⟨_, hmod, _, _, hdata, hmin⟩ := hs
  rw [hmod]
  apply minimizingPrime_contract state.remaining.toFinset witnesses gap state.modulus P U cutoff
    hP next (fun p hp => prime p (List.mem_toFinset.mp hp))
    (fun p hp => large p (List.mem_toFinset.mp hp)) bound chosen
  intro p hp
  have h := hmin p (List.mem_toFinset.mp hp)
  rwa [hdata, score, score, hmod] at h

/-- Iterate the contraction along the actual executable round states.
The ratio hypothesis is needed only for sublists reachable within the
round budget. -/
theorem runGreedyPayloadRounds_contract {W : Type*} (active : List ℕ) (read : ℕ → Array ℕ)
    (rounds : ℕ) (start final : GreedyPayloadState)
    (run : runGreedyPayloadRounds active read rounds start = some final)
    (witnesses : Finset W) (gap : W → ℤ) (P U cutoff : ℕ) (rate : ℝ)
    (hrate : 0 ≤ rate) (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ start.remaining, p.Prime) (large : ∀ p ∈ start.remaining, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U)
    (score : ∀ m, scoreTrialPayload active (read m) = totalWitnessCount witnesses gap m)
    (ratio : ∀ pool : List ℕ, pool <+ start.remaining →
      start.remaining.length ≤ pool.length + rounds →
      (cutoff : ℝ) ≤ rate * pool.toFinset.card) :
    ((falseWitnesses witnesses gap final.modulus).card : ℝ) ≤
      rate^rounds * (falseWitnesses witnesses gap start.modulus).card := by
  induction rounds generalizing start with
  | zero =>
    have he : start = final := Option.some.inj run
    subst final
    simp
  | succ rounds ih =>
    cases hs : greedyPayloadStep active read start with
    | none => simp [runGreedyPayloadRounds, hs] at run
    | some result =>
      obtain ⟨p,state⟩ := result
      have tailRun : runGreedyPayloadRounds active read rounds state = some final := by
        simpa [runGreedyPayloadRounds, hs] using run
      have hspec := greedyPayloadStep_spec active read start
      rw [hs] at hspec
      obtain ⟨hp, _, hremove, hlen, _, _⟩ := hspec
      have hsub : state.remaining <+ start.remaining := hremove ▸ List.erase_sublist
      have htail := ih state tailRun
        (fun q hq => prime q (hsub.subset hq)) (fun q hq => large q (hsub.subset hq))
        (fun pool hp hlength => ratio pool (hp.trans hsub) (by omega))
      have step := greedyPayloadStep_contract active read start state p hs witnesses gap
        P U cutoff hP next prime large bound score
      have hpool : (0 : ℝ) < start.remaining.toFinset.card := by
        exact_mod_cast Finset.card_pos.mpr ⟨p, List.mem_toFinset.mpr hp⟩
      have hstep : ((falseWitnesses witnesses gap state.modulus).card : ℝ) ≤
          rate * (falseWitnesses witnesses gap start.modulus).card := by
        apply le_of_mul_le_mul_left _ hpool
        calc
          _ ≤ (cutoff : ℝ) * (falseWitnesses witnesses gap start.modulus).card := by exact_mod_cast step
          _ ≤ (rate * start.remaining.toFinset.card) *
              (falseWitnesses witnesses gap start.modulus).card :=
            mul_le_mul_of_nonneg_right (ratio _ (List.Sublist.refl _) (by omega)) (by positivity)
          _ = _ := by ring
      calc
        _ ≤ rate^rounds * (falseWitnesses witnesses gap state.modulus).card := htail
        _ ≤ rate^rounds * (rate * (falseWitnesses witnesses gap start.modulus).card) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg hrate _)
        _ = _ := by rw [pow_succ]; ring

end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- The final certificate uses the smallest modular count over the unused primes. -/
def trialMinimum {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (m : ℕ) : ℕ :=
  let score := fun p => totalWitnessCount witnesses gap (m*p)
  score (choosePrime pool score hne)

/-- Scan one whole oracle payload per unused prime, keeping a vector
of pointwise minima. The initial vector can use the block-size cap. -/
def scanTrialMinima {cells : ℕ} (trials : List ℕ)
    (read : ℕ → Vector ℕ cells) (initial : Vector ℕ cells) : Vector ℕ cells :=
  trials.foldl (fun minima p =>
    let counts := read p
    Vector.ofFn fun i => min (minima.get i) (counts.get i)) initial

private theorem scanTrialMinima_get {cells : ℕ} (trials : List ℕ)
    (read : ℕ → Vector ℕ cells) (initial : Vector ℕ cells) (i : Fin cells) :
    (scanTrialMinima trials read initial).get i =
      trials.foldl (fun m p => min m ((read p).get i)) (initial.get i) := by
  induction trials generalizing initial with
  | nil => rfl
  | cons p rest ih =>
    unfold scanTrialMinima
    simp only [List.foldl_cons]
    rw [← scanTrialMinima, ih]
    have h : (Vector.ofFn fun j => min (initial.get j) ((read p).get j)).get i =
        min (initial.get i) ((read p).get i) := by
      change (Vector.ofFn fun j => min (initial.get j) ((read p).get j))[i.val] = _
      simp
    rw [h]

theorem scanTrialMinima_correct {W : Type*} {cells : ℕ} (trials : List ℕ)
    (hne : trials.toFinset.Nonempty) (read : ℕ → Vector ℕ cells)
    (initial : Vector ℕ cells) (i : Fin cells)
    (witnesses : Finset W) (gap : W → ℤ) (m : ℕ)
    (correct : ∀ p ∈ trials, (read p).get i = totalWitnessCount witnesses gap (m*p))
    (cap : trialMinimum trials.toFinset hne witnesses gap m ≤ initial.get i) :
    (scanTrialMinima trials read initial).get i =
      trialMinimum trials.toFinset hne witnesses gap m := by
  rw [scanTrialMinima_get]
  let score := fun p => totalWitnessCount witnesses gap (m*p)
  let best := choosePrime trials.toFinset score hne
  have hb := choosePrime_spec trials.toFinset score hne
  have inList : best ∈ trials := List.mem_toFinset.mp hb.1
  have foldSpec (l : List ℕ) (a : ℕ) :
      let result := l.foldl (fun v p => min v ((read p).get i)) a
      result ≤ a ∧ (∀ p ∈ l, result ≤ (read p).get i) ∧
        (score best ≤ a → (∀ p ∈ l, score best ≤ (read p).get i) → score best ≤ result) := by
    induction l generalizing a with
    | nil => simp
    | cons p rest ih =>
      dsimp only
      rw [List.foldl_cons]
      obtain ⟨h₁,h₂,h₃⟩ := ih (min a ((read p).get i))
      refine ⟨h₁.trans (min_le_left _ _), ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h₁.trans (min_le_right _ _)
        · exact h₂ _ hq
      · intro ha hall
        exact h₃ (le_min ha (hall _ List.mem_cons_self))
          (fun q hq => hall q (List.mem_cons_of_mem _ hq))
  obtain ⟨_, upper, lower⟩ := foldSpec trials (initial.get i)
  change _ = score best
  apply le_antisymm
  · exact (upper best inList).trans_eq (correct best inList)
  · apply lower cap
    intro p hp
    rw [correct p hp]
    exact hb.2 p (List.mem_toFinset.mpr hp)

/-- The prime cutoff and actual modular counts discharge both count
hypotheses needed by the equality state transition. -/
theorem trialMinimum_bounds {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    let mu := trialMinimum pool hne witnesses gap m
    exactWitnessCount witnesses gap ≤ mu ∧
      pool.card * mu ≤ pool.card * exactWitnessCount witnesses gap +
        cutoff * (falseWitnesses witnesses gap m).card := by
  let score := fun p => totalWitnessCount witnesses gap (m*p)
  let p := choosePrime pool score hne
  change exactWitnessCount witnesses gap ≤ score p ∧
    pool.card * score p ≤ pool.card * exactWitnessCount witnesses gap +
      cutoff * (falseWitnesses witnesses gap m).card
  have eq : score p = exactWitnessCount witnesses gap +
      (falseWitnesses witnesses gap (m*p)).card :=
    totalWitnessCount_split witnesses gap _
  have contraction := greedyPrime_contract pool hne witnesses gap m P U cutoff
    hP next prime large bound
  change pool.card * (falseWitnesses witnesses gap (m*p)).card ≤ _ at contraction
  rw [eq, Nat.mul_add]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left contraction _⟩

/-- A computable classifier stated entirely in terms of modular counts. -/
def certifyIncidence {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (m cutoff : ℕ) : Certificate :=
  classifyTrial pool.card cutoff (trialMinimum pool hne witnesses gap m)
    (totalWitnessCount witnesses gap m)

theorem certifyIncidence_sound {W : Type*} (pool : Finset ℕ) (hne : pool.Nonempty)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    let c := certifyIncidence pool hne witnesses gap m cutoff
    (c = .yes → 0 < exactWitnessCount witnesses gap) ∧
      (c = .no → exactWitnessCount witnesses gap = 0) := by
  obtain ⟨lower, upper⟩ := trialMinimum_bounds pool hne witnesses gap m P U cutoff
    hP next prime large bound
  dsimp [certifyIncidence]
  rw [totalWitnessCount_split]
  exact ⟨classifyTrial_yes upper, classifyTrial_no lower⟩

/-- Use the streamed minima and the stored winning payload to classify
one cell. The caller can reuse the same two vectors for all active cells. -/
theorem scannedTrialClassification {W : Type*} {cells : ℕ} (trials : List ℕ)
    (hne : trials.toFinset.Nonempty) (read : ℕ → Vector ℕ cells)
    (initial previous : Vector ℕ cells) (i : Fin cells)
    (witnesses : Finset W) (gap : W → ℤ) (m P U cutoff : ℕ)
    (correct : ∀ p ∈ trials, (read p).get i = totalWitnessCount witnesses gap (m*p))
    (cap : trialMinimum trials.toFinset hne witnesses gap m ≤ initial.get i)
    (old : previous.get i = totalWitnessCount witnesses gap m)
    (hP : 0 < P) (next : U < P^(cutoff+1)) (hcut : cutoff ≤ trials.toFinset.card)
    (prime : ∀ p ∈ trials.toFinset, p.Prime) (large : ∀ p ∈ trials.toFinset, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    let certificate := classifyTrial trials.toFinset.card cutoff
      ((scanTrialMinima trials read initial).get i) (previous.get i)
    (certificate = .yes → 0 < exactWitnessCount witnesses gap) ∧
      (certificate = .no → exactWitnessCount witnesses gap = 0) ∧
      (certificate = .undecided →
        trials.toFinset.card-cutoff ≤ cutoff*(falseWitnesses witnesses gap m).card) := by
  dsimp only
  rw [scanTrialMinima_correct trials hne read initial i witnesses gap m correct cap,
    old, totalWitnessCount_split]
  obtain ⟨hlower, hupper⟩ := trialMinimum_bounds trials.toFinset hne witnesses gap m P U cutoff
    hP next prime large bound
  exact ⟨classifyTrial_yes hupper, classifyTrial_no hlower, classifyTrial_charge hcut hlower⟩

/-- Run the certification scan against the winning modulus and its saved
payload. The remaining prime list is duplicate-free when drawn from the sieve. -/
def certifyGreedyPayload (cells cap cutoff : ℕ) (read : ℕ → Array ℕ)
    (state : GreedyPayloadState) : Vector Certificate cells :=
  let minima := scanTrialMinima state.remaining
    (fun p => Vector.ofFn fun i => (read (state.modulus*p))[i.val]?.getD 0)
    (Vector.replicate cells cap)
  Vector.ofFn fun i => classifyTrial state.remaining.length cutoff
    (minima.get i) (state.payload[i.val]?.getD 0)

theorem certifyGreedyPayload_sound {W : Type*} (cells cap cutoff : ℕ)
    (read : ℕ → Array ℕ) (state : GreedyPayloadState) (i : Fin cells)
    (witnesses : Finset W) (gap : W → ℤ) (P U : ℕ)
    (hne : state.remaining.toFinset.Nonempty) (distinct : state.remaining.Nodup)
    (stored : state.payload = read state.modulus)
    (correct : ∀ m, (read m)[i.val]?.getD 0 = totalWitnessCount witnesses gap m)
    (hcap : witnesses.card ≤ cap)
    (hP : 0 < P) (next : U < P^(cutoff+1)) (hcut : cutoff ≤ state.remaining.length)
    (prime : ∀ p ∈ state.remaining, p.Prime) (large : ∀ p ∈ state.remaining, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    let c := (certifyGreedyPayload cells cap cutoff read state).get i
    (c = .yes → 0 < exactWitnessCount witnesses gap) ∧
      (c = .no → exactWitnessCount witnesses gap = 0) ∧
      (c = .undecided →
        state.remaining.length-cutoff ≤ cutoff*(falseWitnesses witnesses gap state.modulus).card) := by
  let asVector := fun a : Array ℕ => Vector.ofFn fun j : Fin cells => a[j.val]?.getD 0
  have get (a : Array ℕ) : (asVector a).get i = a[i.val]?.getD 0 := by
    change (Vector.ofFn fun j : Fin cells => a[j.val]?.getD 0)[i.val] = _
    simp
  have hlength : state.remaining.toFinset.card = state.remaining.length :=
    List.toFinset_card_of_nodup distinct
  have hlimit (m : ℕ) : totalWitnessCount witnesses gap m ≤ witnesses.card := by
    unfold totalWitnessCount
    rw [← Finset.card_filter]
    exact Finset.card_filter_le _ _
  have hi : (Vector.replicate cells cap).get i = cap := by
    change (Vector.replicate cells cap)[i.val] = _
    simp
  have h := scannedTrialClassification state.remaining hne
    (fun p => asVector (read (state.modulus*p))) (Vector.replicate cells cap)
    (asVector state.payload) i witnesses gap state.modulus P U cutoff
    (fun p _ => (get _).trans (correct _))
    (by rw [hi]; exact (hlimit _).trans hcap)
    (by rw [get, stored, correct]) hP next (by rwa [hlength])
    (fun p hp => prime p (List.mem_toFinset.mp hp))
    (fun p hp => large p (List.mem_toFinset.mp hp)) bound
  have hget :
      (certifyGreedyPayload cells cap cutoff read state).get i =
        classifyTrial state.remaining.length cutoff
          ((scanTrialMinima state.remaining (fun p => asVector (read (state.modulus*p)))
            (Vector.replicate cells cap)).get i) (state.payload[i.val]?.getD 0) := by
    change (certifyGreedyPayload cells cap cutoff read state)[i.val] = _
    simp [certifyGreedyPayload, asVector]
  simpa only [hget, hlength, get] using h



/-- The tagged false mass used by the greedy loop is the sum of the
individual incidence masses charged by final certification. -/
theorem taggedFalseWitnesses_card {I W : Type*} [DecidableEq W]
    (active : Finset I) (witnesses : I → Finset W) (gap : I → W → ℤ) (m : ℕ) :
    (falseWitnesses (active.sigma witnesses) (fun p => gap p.1 p.2) m).card =
      ∑ i ∈ active, (falseWitnesses (witnesses i) (gap i) m).card := by
  simp only [falseWitnesses, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_sigma]

/-- When its greedy rounds reduce the tagged false mass, the executable
certification scan leaves at most half the active incidences undecided. -/
theorem certifyGreedyPayload_halves {W : Type*} [DecidableEq W]
    (cells cap cutoff rounds : ℕ) (read : ℕ → Array ℕ)
    (start final : GreedyPayloadState) (active : Finset (Fin cells))
    (activeList : List ℕ) (run : runGreedyPayloadRounds activeList read rounds start = some final)
    (witnesses : Fin cells → Finset W) (gap : Fin cells → W → ℤ)
    (P U : ℕ) (rate : ℝ) (hP : 0 < P) (next : U < P^(cutoff+1))
    (hrate : 0 ≤ rate) (hhalf : rate ≤ 1/2)
    (prime : ∀ p ∈ start.remaining, p.Prime) (large : ∀ p ∈ start.remaining, P ≤ p)
    (bound : ∀ i ∈ active, ∀ w ∈ witnesses i, (gap i w).natAbs ≤ U)
    (score : ∀ m, scoreTrialPayload activeList (read m) =
      totalWitnessCount (active.sigma witnesses) (fun p => gap p.1 p.2) m)
    (correct : ∀ i ∈ active, ∀ m,
      (read m)[i.val]?.getD 0 = totalWitnessCount (witnesses i) (gap i) m)
    (hcap : ∀ i ∈ active, (witnesses i).card ≤ cap)
    (hroom : rounds < start.remaining.length)
    (distinct : start.remaining.Nodup) (stored : start.payload = read start.modulus)
    (ratio : ∀ pool : List ℕ, List.Sublist pool start.remaining →
      start.remaining.length ≤ pool.length + rounds →
      (cutoff : ℝ) ≤ rate * pool.toFinset.card)
    (enough : 4*(cap : ℝ)*rate^(rounds+1) ≤ 1) :
    let certificates := certifyGreedyPayload cells cap cutoff read final
    2 * (active.filter fun i => certificates.get i = .undecided).card ≤ active.card := by
  obtain ⟨result, hrun, hlen, hsub, hdata, _, _⟩ :=
    runGreedyPayloadRounds_spec activeList read rounds start start.remaining.sum hroom
      (fun p hp => List.le_sum_of_mem hp) stored
  have he : result = final := Option.some.inj (hrun.symm.trans run)
  subst result
  dsimp only
  let mass := fun m => (falseWitnesses (active.sigma witnesses) (fun p => gap p.1 p.2) m).card
  let survivors := active.filter fun i => (certifyGreedyPayload cells cap cutoff read final).get i =
    .undecided
  have hdecay : (mass final.modulus : ℝ) ≤ rate^rounds * mass start.modulus :=
    runGreedyPayloadRounds_contract activeList read rounds start final run (active.sigma witnesses)
      (fun p => gap p.1 p.2) P U cutoff rate hrate hP next prime large
      (fun w hw => bound w.1 (Finset.mem_sigma.mp hw).1 w.2 (Finset.mem_sigma.mp hw).2) score ratio
  have hlen' : final.remaining.toFinset.card = final.remaining.length :=
    List.toFinset_card_of_nodup (distinct.sublist hsub)
  have hpos : 0 < final.remaining.toFinset.card := by omega
  have hr := ratio _ hsub (by omega)
  have hcut : cutoff ≤ final.remaining.length := by
    rw [hlen'] at hr
    have h := mul_le_mul_of_nonneg_right hhalf (show (0 : ℝ) ≤ final.remaining.length by positivity)
    exact_mod_cast (show (cutoff : ℝ) ≤ final.remaining.length by linarith)
  have hcharge : survivors.card * (final.remaining.length-cutoff) ≤ cutoff * mass final.modulus := by
    rw [show mass final.modulus = ∑ i ∈ active,
      (falseWitnesses (witnesses i) (gap i) final.modulus).card from taggedFalseWitnesses_card ..]
    have hc := survivor_charge survivors
      (fun i => (falseWitnesses (witnesses i) (gap i) final.modulus).card)
      final.remaining.length cutoff (fun i hi => by
        have ha := (Finset.mem_filter.mp hi).1
        exact (certifyGreedyPayload_sound cells cap cutoff read final i (witnesses i) (gap i) P U
          (Finset.card_pos.mp hpos) (distinct.sublist hsub) hdata (correct i ha) (hcap i ha)
          hP next hcut (fun p hp => prime p (hsub.subset hp))
          (fun p hp => large p (hsub.subset hp)) (bound i ha)).2.2 (Finset.mem_filter.mp hi).2)
    exact hc.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)))
  have hinit : mass start.modulus ≤ cap*active.card := by
    rw [show mass start.modulus = ∑ i ∈ active,
      (falseWitnesses (witnesses i) (gap i) start.modulus).card from taggedFalseWitnesses_card ..]
    calc
      _ ≤ ∑ _i ∈ active, cap := Finset.sum_le_sum (fun i hi =>
        (Finset.card_filter_le _ _).trans (hcap i hi))
      _ = _ := by simp [Nat.mul_comm]
  exact certificationDecay_halves (mass start.modulus) (mass final.modulus)
    final.remaining.length cutoff rounds active.card survivors.card cap rate hrate hhalf
    (by omega) (by simpa only [hlen'] using hr) hdecay hinit hcharge enough





end APSPResearch

end
end

section

-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators Matrix

























/-- The normal forms, indexed by the private label or two ordinary bits.
The raw coordinates are ordered as (x_1,x_2,p_1,p_2). -/
def alignedNormalForm {R : Type*} [Ring R] (label : Option (Bool × Bool)) (x : Fin 4 → R) : R :=
  match label with
  | none => -x 0 - x 1 + x 2
  | some (false, false) => x 0 + x 3
  | some (false, true) => x 0
  | some (true, false) => x 1 - x 3
  | some (true, true) => x 1

/-- The opposite forms, on raw coordinates (s_o,v_o,w_o). -/
def alignedOppositeForm {R : Type*} [Ring R] (label : Option (Bool × Bool)) (y : Fin 3 → R) : R :=
  match label with
  | none => 2*y 0
  | some (false, false) => y 0 + y 1
  | some (false, true) => y 0 - y 1
  | some (true, false) => y 0 + y 1 - y 2
  | some (true, true) => y 0 - y 1 + y 2

def alignedInnerKernel {R : Type*} [Ring R] (x : Fin 4 → R) (y : Fin 3 → R) : R :=
  2*x 2*y 0 + x 3*y 2




/-- Coefficient of a raw normal/opposite letter pair in the inner kernel. -/
def alignedInnerCoefficient (a : Fin 4) (b : Fin 3) : ℤ :=
  alignedInnerKernel (fun i => if i = a then 1 else 0) (fun j => if j = b then 1 else 0)

theorem alignedInnerCoefficient_ne_zero (a : Fin 4) (b : Fin 3) :
    alignedInnerCoefficient a b ≠ 0 ↔ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 2) := by
  fin_cases a <;> fin_cases b <;> decide

def alignedNormalPrivate {I : Type*} [Fintype I] (normal : I → Fin 4) : Finset I :=
  Finset.univ.filter fun i => normal i = 2 ∨ normal i = 3

def alignedNormalRare {I : Type*} [Fintype I] (normal : I → Fin 4) : Finset I :=
  Finset.univ.filter fun i => normal i = 3

def alignedOppositeRare {I : Type*} [Fintype I] (opposite : I → Fin 3) : Finset I :=
  Finset.univ.filter fun i => opposite i = 2



/-- Reconstruct the two half-words from the free inner rare bits, the
free outer frequency bits, and the fixed outer normal bits. -/
def alignedHalfWords {M k : ℕ} (normalBits : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    (Fin M ⊕ Fin k → Fin 4) × (Fin M ⊕ Fin k → Fin 3) :=
  (Sum.elim (fun i => if bits.1 i then 3 else 2) (fun j => if normalBits j then 1 else 0),
   Sum.elim (fun i => if bits.1 i then 2 else 0) (fun j => if bits.2 j then 1 else 0))

def alignedHalfWordSupported {M k : ℕ} (normalBits : Fin k → Bool)
    (words : (Fin M ⊕ Fin k → Fin 4) × (Fin M ⊕ Fin k → Fin 3)) : Prop :=
  (∀ i, alignedInnerCoefficient (words.1 (.inl i)) (words.2 (.inl i)) ≠ 0) ∧
  (∀ j, words.1 (.inr j) = if normalBits j then 1 else 0) ∧
  (∀ j, words.2 (.inr j) = 0 ∨ words.2 (.inr j) = 1)

/-- The surviving raw half-words have exactly the two independent bit indices
used by the contraction after the run constraint. -/
def alignedHalfWordEquiv {M k : ℕ} (normalBits : Fin k → Bool) :
    ((Fin M → Bool) × (Fin k → Bool)) ≃
      {words // alignedHalfWordSupported (M := M) normalBits words} where
  toFun bits := ⟨alignedHalfWords normalBits bits, by
    refine ⟨?_ , fun _ => rfl, ?_⟩
    · intro i
      rw [alignedInnerCoefficient_ne_zero]
      cases bits.1 i <;> simp [alignedHalfWords, *]
    · intro j
      cases bits.2 j <;> simp [alignedHalfWords, *]⟩
  invFun words := (fun i => decide (words.val.1 (.inl i) = 3),
    fun j => decide (words.val.2 (.inr j) = 1))
  left_inv bits := by
    apply Prod.ext <;> funext i
    · cases hb : bits.1 i <;> simp [alignedHalfWords, hb]
    · cases hb : bits.2 i <;> simp [alignedHalfWords, hb]
  right_inv words := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> cases i with
    | inl i =>
      rcases (alignedInnerCoefficient_ne_zero _ _).mp (words.property.1 i) with h | h <;>
        simp [alignedHalfWords, h.1, h.2]
    | inr j => first
      | exact (words.property.2.1 j).symm
      | rcases words.property.2.2 j with h | h <;> simp [alignedHalfWords, h]









instance alignedHalfWordFintype {M k : ℕ} (normalBits : Fin k → Bool) :
    Fintype {w // alignedHalfWordSupported (M := M) normalBits w} :=
  Fintype.ofEquiv _ (alignedHalfWordEquiv normalBits)


abbrev AlignedRawHalf (M k : ℕ) :=
  (Fin M ⊕ Fin k → Fin 4) × (Fin M ⊕ Fin k → Fin 3)

/-- The two raw halves are written in kernel order: the opposite word
paired with the left normal word comes from the right operand. -/
def alignedRawPairAllowed {M k : ℕ} (l r : AlignedRawHalf M k) : Prop :=
  (alignedNormalPrivate l.1).card = M ∧ (alignedNormalPrivate r.1).card = M ∧
    ((alignedOppositeRare r.2).card : ℤ) - (alignedNormalRare l.1).card =
      ((alignedNormalRare r.1).card : ℤ) - (alignedOppositeRare l.2).card

instance alignedRawPairAllowedDecidable {M k : ℕ} (l r : AlignedRawHalf M k) :
    Decidable (alignedRawPairAllowed l r) := by
  unfold alignedRawPairAllowed
  infer_instance








def alignedRareBits {M k : ℕ} (w : AlignedRawHalf M k) : Fin M → Bool :=
  fun i => decide (w.1 (.inl i) = 3)

def alignedFrequencyBits {M k : ℕ} (w : AlignedRawHalf M k) : Fin k → Bool :=
  fun j => decide (w.2 (.inr j) = 1)

@[simp] theorem alignedRareBits_halfWords {M k : ℕ} (normal : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    alignedRareBits (alignedHalfWords normal bits) = bits.1 := by
  funext i
  cases hb : bits.1 i <;> simp [alignedRareBits, alignedHalfWords, hb]

@[simp] theorem alignedFrequencyBits_halfWords {M k : ℕ} (normal : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    alignedFrequencyBits (alignedHalfWords normal bits) = bits.2 := by
  funext i
  cases hb : bits.2 i <;> simp [alignedFrequencyBits, alignedHalfWords, hb]
































/-- A high box fixes its anchor sites and the ordinary label at each anchor. -/
abbrev AlignedHighBoxKey (I : Type*) (t : ℕ) :=
  Σ anchors : {s : Finset I // s.card = t}, ((anchors.val : Type _) : Type _) → Bool × Bool







/-- The outer option represents a star; the inner option distinguishes
private and ordinary labels. -/
abbrev AlignedStarWord (I : Type*) := I → Option (Option (Bool × Bool))












def alignedBasePrivateSites {I : Type*} [Fintype I] (base : I → Option (Bool × Bool)) :
    Finset I :=
  Finset.univ.filter fun i => base i = none






































/-- Scan the block sizes once and store the offsets for indexed access. -/
def alignedBlockOffsets {m : ℕ} (size : Fin m → ℕ) : Vector ℕ (m + 1) :=
  ⟨((List.ofFn size).scanl (· + ·) 0).toArray, by simp⟩

@[simp] theorem alignedBlockOffsets_zero {m : ℕ} (size : Fin m → ℕ) :
    (alignedBlockOffsets size).get 0 = 0 := by
  change ((List.ofFn size).scanl (· + ·) 0)[0]'(by simp) = 0
  exact List.getElem_scanl_zero




























































































/-- Candidate owner masks resolve `l` base-private sites and hide `d`
base-ordinary sites. With zero ordinary-to-private query edits, the
owner's private mask must be contained in the query's private mask. -/
def AlignedOwnerMaskEligible {I : Type*} [DecidableEq I]
    (queryPrivate basePrivate ownerPrivate : Finset I) (l d : ℕ) : Prop :=
  ownerPrivate ⊆ queryPrivate ∧
    (basePrivate \ ownerPrivate).card = l ∧ (ownerPrivate \ basePrivate).card = d

/-- Relabeling is measured only on ordinary sites retained by both words,
split according to whether the query had resolved the site. -/
def alignedOwnerRelabelSites {I : Type*} [Fintype I] [DecidableEq I]
    (query owner base : I → Option (Bool × Bool)) (queryPrivate : Bool) : Finset I :=
  Finset.univ.filter fun i =>
    owner i ≠ none ∧ base i ≠ none ∧ base i ≠ owner i ∧
      decide (query i = none) = queryPrivate
















/-- Extend the labels on a chosen edit set by the reference labels
elsewhere. This map is injective on the chosen labels. -/
def alignedExtendChangedLabels {I A : Type*} [DecidableEq I]
    (reference : I → A) (changed : Finset I) : (changed → A) ↪ (I → A) where
  toFun labels i := if h : i ∈ changed then labels ⟨i,h⟩ else reference i
  inj' := by
    intro a b h
    funext i
    simpa [i.property] using congrFun h i.val

@[simp] theorem alignedExtendChangedLabels_apply {I A : Type*} [DecidableEq I]
    (reference : I → A) (changed : Finset I) (labels : changed → A) (i : I) :
    alignedExtendChangedLabels reference changed labels i =
      if h : i ∈ changed then labels ⟨i,h⟩ else reference i := rfl



















































































end APSPResearch

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


open Classical


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 "Some Combinatorial Lemmas in Topology"
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

def G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

instance Gfin (SC : SpernerCube): Fintype SC.G := by {
  exact Pi.instFintype
}

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


noncomputable def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

noncomputable def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]  -- drift fix: Fin.last no longer syntactically Fin.mk
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_setOf_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}

end
end

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true



/-
some helper lemmas involving homeomorphisms.
-/

@[expose] public section



lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}


theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}


lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩

lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  haveI := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}

end
end

section

/-!
# The light language

A small imperative language with procedures and recursion, in which the paper's procedures can be
written almost as printed.  It is a proof device: a program of this language is compiled
(`compileProgram`) to the word RAM of the end statement, and the compiler is proved to keep results
and, up to a constant factor that depends on the program text only, step counts.

* A program is a finite piece of data: a list of procedure bodies.  It contains no Lean functions.
* The memory is an array of integers addressed by natural numbers.  Each running procedure has local
  variables 0, 1, 2, ….
* Arithmetic: +, −, ×.  There is no division.  Comparisons (<, =) occur as the tests of if and
  while.
* Every executed operation costs one step: each constant, variable, operation and load of an
  expression, each comparison, assignment, store, branch, call and return.
* A run is subject to limits: it forms no value of absolute value above `word`, touches no cell at
  an address ≥ `space`, and nests calls at most `depth` deep.  A run that would break a limit does
  not exist.
-/

@[expose] public section

namespace Light

/-- The operations on two words. -/
inductive Op : Type
  | add | sub | mul
  deriving DecidableEq, Repr

/-- The result of an operation. -/
def Op.eval : Op → ℤ → ℤ → ℤ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

/-- Expressions: constants, local variables, operations, and the content of the memory cell at an
address. -/
inductive Expr : Type
  | const (n : ℕ)
  | var (x : ℕ)
  | op (o : Op) (a b : Expr)
  | load (a : Expr)
  deriving Repr

/-- Tests. -/
inductive Cond : Type
  | lt (a b : Expr)
  | eq (a b : Expr)
  deriving Repr

/-- Statements.  `call p args x` runs procedure number p on the values of args and puts its result
into x. -/
inductive Stmt : Type
  | skip
  | set (x : ℕ) (e : Expr)
  | store (a e : Expr)
  | seq (s₁ s₂ : Stmt)
  | ite (c : Cond) (s₁ s₂ : Stmt)
  | while (c : Cond) (s : Stmt)
  | call (p : ℕ) (args : List Expr) (x : ℕ)
  deriving Repr

/-- A program: the bodies of its procedures, numbered from 0. -/
abbrev Program : Type := List Stmt

/-- What a running procedure sees: its local variables and the memory. -/
structure State : Type where
  loc : ℕ → ℤ
  mem : ℕ → ℤ

/-- The limits on a run: largest absolute value of a word, number of memory cells, nesting depth of
calls. -/
structure Limits : Type where
  word : ℤ
  space : ℕ
  depth : ℕ

/-- The value of an expression. -/
def Expr.val (s : State) : Expr → ℤ
  | .const n => n
  | .var x => s.loc x
  | .op o a b => o.eval (a.val s) (b.val s)
  | .load a => s.mem (a.val s).toNat

/-- The number of steps that evaluating an expression takes: one for each of its constants,
variables, operations, loads. -/
def Expr.cost : Expr → ℕ
  | .const _ => 1
  | .var _ => 1
  | .op _ a b => a.cost + b.cost + 1
  | .load a => a.cost + 1

/-- An address within the limits. -/
def Limits.Addr (lim : Limits) (a : ℤ) : Prop := 0 ≤ a ∧ a < lim.space

/-- The evaluation of an expression stays within the limits: every value that is formed fits in a
word, and every address that is read is within the memory. -/
def Expr.Safe (lim : Limits) (s : State) : Expr → Prop
  | .const n => (n : ℤ) ≤ lim.word
  | .var _ => True
  | .op o a b => a.Safe lim s ∧ b.Safe lim s ∧ |o.eval (a.val s) (b.val s)| ≤ lim.word
  | .load a => a.Safe lim s ∧ lim.Addr (a.val s)

/-- Whether a test holds. -/
def Cond.Holds (s : State) : Cond → Prop
  | .lt a b => a.val s < b.val s
  | .eq a b => a.val s = b.val s

/-- The number of steps of a test: its two sides and the comparison. -/
def Cond.cost : Cond → ℕ
  | .lt a b => a.cost + b.cost + 1
  | .eq a b => a.cost + b.cost + 1

/-- The evaluation of a test stays within the limits. -/
def Cond.Safe (lim : Limits) (s : State) : Cond → Prop
  | .lt a b => a.Safe lim s ∧ b.Safe lim s
  | .eq a b => a.Safe lim s ∧ b.Safe lim s

/-- The local variables of a procedure that has just been called: the arguments in 0, 1, …, and 0 in
all others. -/
def frame (args : List ℤ) : ℕ → ℤ := fun i => args.getD i 0

/-- The memory that holds the list ws in the cells 0, 1, 2, … and 0 elsewhere. -/
def memOf (ws : List ℤ) : ℕ → ℤ := fun a => ws.getD a 0

/-- `Exec lim P d s σ σ' c`: within the limits lim, and at nesting depth d of calls, the statement
s of the program P, started in the state σ, ends in the state σ' after exactly c steps. -/
inductive Exec (lim : Limits) (P : Program) : ℕ → Stmt → State → State → ℕ → Prop
  | skip {d σ} : Exec lim P d .skip σ σ 0
  | set {d σ x e} : e.Safe lim σ →
      Exec lim P d (.set x e) σ { σ with loc := Function.update σ.loc x (e.val σ) } (e.cost + 1)
  | store {d σ a e} : a.Safe lim σ → e.Safe lim σ → lim.Addr (a.val σ) →
      Exec lim P d (.store a e) σ { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
        (a.cost + e.cost + 1)
  | seq {d σ σ' σ'' s₁ s₂ c₁ c₂} : Exec lim P d s₁ σ σ' c₁ → Exec lim P d s₂ σ' σ'' c₂ →
      Exec lim P d (.seq s₁ s₂) σ σ'' (c₁ + c₂)
  | iteTrue {d σ σ' c s₁ s₂ k} : c.Safe lim σ → c.Holds σ → Exec lim P d s₁ σ σ' k →
      Exec lim P d (.ite c s₁ s₂) σ σ' (c.cost + 1 + k)
  | iteFalse {d σ σ' c s₁ s₂ k} : c.Safe lim σ → ¬ c.Holds σ → Exec lim P d s₂ σ σ' k →
      Exec lim P d (.ite c s₁ s₂) σ σ' (c.cost + 1 + k)
  | whileFalse {d σ c s} : c.Safe lim σ → ¬ c.Holds σ → Exec lim P d (.while c s) σ σ (c.cost + 1)
  | whileTrue {d σ σ' σ'' c s k₁ k₂} : c.Safe lim σ → c.Holds σ → Exec lim P d s σ σ' k₁ →
      Exec lim P d (.while c s) σ' σ'' k₂ → Exec lim P d (.while c s) σ σ'' (c.cost + 1 + k₁ + k₂)
  | call {d σ σ' p args x body k} : (∀ e ∈ args, e.Safe lim σ) → P[p]? = some body → d < lim.depth →
      Exec lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ σ' k →
      Exec lim P d (.call p args x) σ ⟨Function.update σ.loc x (σ'.loc 0), σ'.mem⟩
        ((args.map Expr.cost).sum + 2 + k)

/-- Everything held in a variable or in a cell fits in a word. -/
def State.Bounded (lim : Limits) (σ : State) : Prop :=
  (∀ x, |σ.loc x| ≤ lim.word) ∧ ∀ a, |σ.mem a| ≤ lim.word

end Light

end
end

section

/-!
# What most files use of Mathlib

The order and the absolute value on `ℕ`, `ℤ` and ordered fields, casts between them, and the common
tactics.
-/

end

section

/-!
# Regions of the memory, and the cells that a step leaves alone

A region is given by its first address `a` and its number `n` of cells.  `Inside a n b` says that
the cell `b` lies in it, `Outside a n b` that it does not, and `Apart a n a' n'` that two regions do
not meet.  `InOrder top [(a, n), (a', n'), …]` says that the listed regions lie one behind the other
and end at or below `top`.  All of these abbreviate linear inequalities.

`SameOn K μ μ'` says that the memory `μ'` agrees with `μ` on every cell that satisfies `K`.  It is
the one notion of "these cells are unchanged": a routine promises `SameOn K μ μ'` for the cells
`K` that it leaves alone.  (It is `Set.EqOn μ' μ {b | K b}`, stated with a predicate: the conditions
`K b` that occur are linear inequalities between addresses and are used as such.)  The usual choices
of `K` have names.

* `SameOutside μ μ' a n`: all cells outside one region; `SameOutside2` and `SameOutside3`: all cells
  outside two or three regions.
* `Kept μ μ' fr`: all cells below the free pointer `fr`.
* `KeptBut μ μ' fr out len`: all cells below `fr` outside the region of an output.

## How a fact is carried from one memory to a later one

A predicate `X` about a memory has one lemma of the name `X.keep` and of the form

  `theorem X.keep (h : X μ …) (hs : SameOn K μ μ' := by light_keep) : X μ' …`

where `K` describes the cells that `X` reads; `Seg.keep` is the model.  The argument `hs` has a
default proof.  So `h.keep`, with no argument, stands for "`h` still holds in the memory that is
asked for here".  The default proof `light_keep` uses every hypothesis of the form `SameOn _ ν ν'`
in the context, that is, the promises of the steps that were taken since `h` was obtained, and the
inequalities in the context that say where the regions lie.  In the proofs a promise is named when
the step is taken, as `same₂` in `rintro _ μ₂ ⟨sY, same₂⟩`.

`wrote μ dst f j` is the memory `μ` after a loop has written `f 0`, …, `f (j - 1)` to the cells from
`dst`.
-/

@[expose] public section

namespace Light

/-! ## Regions -/

/-- The cell `b` is among the `n` cells from address `a`. -/
abbrev Inside (a n b : ℕ) : Prop := a ≤ b ∧ b < a + n

/-- The cell `b` is not among the `n` cells from address `a`. -/
abbrev Outside (a n b : ℕ) : Prop := b < a ∨ a + n ≤ b

/-- Two regions of the memory, of `n` cells from `a` and of `n'` cells from `a'`, do not meet. -/
abbrev Apart (a n a' n' : ℕ) : Prop := a + n ≤ a' ∨ a' + n' ≤ a

/-- A map of a part of the memory: the regions of the list lie one behind the other, in the order of
the list, and the last one ends at or below `top`.  A region of the list is the pair of its first
address and its number of cells. -/
abbrev InOrder (top : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | [r] => r.1 + r.2 ≤ top
  | r :: r' :: rs => r.1 + r.2 ≤ r'.1 ∧ InOrder top (r' :: rs)

/-! ## Memories that agree on some cells -/

/-- The memory `μ'` agrees with `μ` on every cell that satisfies `K`. -/
def SameOn (K : ℕ → Prop) (μ μ' : ℕ → ℤ) : Prop := ∀ b, K b → μ' b = μ b

/-- The memory `μ'` agrees with `μ` outside the `n` cells from address `a`. -/
abbrev SameOutside (μ μ' : ℕ → ℤ) (a n : ℕ) : Prop := SameOn (Outside a n) μ μ'

/-- The memory `μ'` agrees with `μ` outside the `n` cells from `a` and the `m` cells from `b`. -/
abbrev SameOutside2 (μ μ' : ℕ → ℤ) (a n b m : ℕ) : Prop :=
  SameOn (fun x => Outside a n x ∧ Outside b m x) μ μ'

/-- The memory `μ'` agrees with `μ` outside three regions: `n` cells from `a`, `m` cells from `b`,
and `k` cells from `c`. -/
abbrev SameOutside3 (μ μ' : ℕ → ℤ) (a n b m c k : ℕ) : Prop :=
  SameOn (fun x => Outside a n x ∧ Outside b m x ∧ Outside c k x) μ μ'

/-- No cell below the free pointer has changed. -/
abbrev Kept (μ μ' : ℕ → ℤ) (fr : ℕ) : Prop := SameOn (· < fr) μ μ'

/-- No cell below the free pointer has changed, except the `len` cells from `out`. -/
abbrev KeptBut (μ μ' : ℕ → ℤ) (fr out len : ℕ) : Prop :=
  SameOn (fun x => x < fr ∧ Outside out len x) μ μ'

variable {K K' K₁ K₂ : ℕ → Prop} {μ μ' μ'' : ℕ → ℤ} {b : ℕ}

/-- The case of a single cell. -/
theorem SameOn.cell (h : SameOn (· = b) μ μ') : μ' b = μ b := h b rfl

theorem SameOn.refl : SameOn K μ μ := fun _ _ => rfl

theorem SameOn.trans (h₁ : SameOn K μ μ') (h₂ : SameOn K μ' μ'') : SameOn K μ μ'' :=
  fun b hb => (h₂ b hb).trans (h₁ b hb)

/-- Fewer cells are kept. -/
theorem SameOn.mono (h : SameOn K μ μ') (hK : ∀ b, K' b → K b) : SameOn K' μ μ' :=
  fun b hb => h b (hK b hb)

/-- Two steps that keep different cells. -/
theorem SameOn.then (h₁ : SameOn K₁ μ μ') (h₂ : SameOn K₂ μ' μ'') (hK : ∀ b, K b → K₁ b ∧ K₂ b) :
    SameOn K μ μ'' :=
  fun b hb => (h₂ b (hK b hb).2).trans (h₁ b (hK b hb).1)

/-- Writing a cell that need not be kept. -/
theorem SameOn.write (h : SameOn K μ μ') (hb : ¬ K b) (x : ℤ) :
    SameOn K μ (Function.update μ' b x) := fun c hc => by
  rw [Function.update_of_ne (by rintro rfl; exact hb hc)]; exact h c hc

/-! ## Writing a region cell by cell -/

variable {dst j : ℕ} {f : ℕ → ℤ}

/-- The memory `μ` after `f 0`, …, `f (j - 1)` have been written to the cells from `dst`. -/
def wrote (μ : ℕ → ℤ) (dst : ℕ) (f : ℕ → ℤ) (j : ℕ) : ℕ → ℤ :=
  fun a => if dst ≤ a ∧ a < dst + j then f (a - dst) else μ a

/-- Nothing has been written yet. -/
theorem wrote_zero : wrote μ dst f 0 = μ := by
  funext a
  unfold wrote
  rw [if_neg (by omega)]

/-- A cell that has been written. -/
theorem wrote_done {i : ℕ} (h : i < j) : wrote μ dst f j (dst + i) = f i := by
  unfold wrote
  rw [if_pos (by omega), Nat.add_sub_cancel_left]

/-- A cell that has not been written (yet). -/
theorem wrote_rest {a : ℕ} (h : Outside dst j a) : wrote μ dst f j a = μ a := by
  unfold wrote
  rw [if_neg (by omega)]

/-- One more cell is written. -/
theorem wrote_succ : Function.update (wrote μ dst f j) (dst + j) (f j) = wrote μ dst f (j + 1) := by
  funext a
  by_cases h : a = dst + j
  · subst h
    rw [Function.update_self, wrote_done (Nat.lt_succ_self j)]
  · rw [Function.update_of_ne h]
    unfold wrote
    by_cases h' : dst ≤ a ∧ a < dst + j
    · rw [if_pos h', if_pos (by omega)]
    · rw [if_neg h', if_neg (by omega)]

/-- A write outside the cells that have been written can be done first. -/
theorem update_wrote {y : ℕ} (hy : Outside dst j y) (w : ℤ) :
    Function.update (wrote μ dst f j) y w = wrote (Function.update μ y w) dst f j := by
  funext a
  by_cases ha : a = y
  · subst ha
    rw [Function.update_self, wrote_rest hy, Function.update_self]
  · simp only [wrote, Function.update_of_ne ha]

/-- Writing `j ≤ n` cells from `dst` changes no cell outside the `n` cells from `dst`. -/
theorem sameOutside_wrote {n : ℕ} (h : j ≤ n) : SameOutside μ (wrote μ dst f j) dst n :=
  fun _ hb => wrote_rest (by omega)

/-! ## The tactics -/

/-- A part of `light_keep`.  For each hypothesis `SameOn K' ν ν'` in the context whose condition
`K' x` follows by linear arithmetic, it adds the equation `ν' x = ν x`.  Then it replaces the writes
`Function.update ν b z` and `wrote ν dst f j` by their definitions. -/
macro "light_keep_steps" x:ident : tactic => `(tactic|
  (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h $x (by omega)); revert h)
   intros
   try simp only [Function.update_apply, wrote] at *))

/-- The work of `light_keep`; the lemmas in brackets are used when `K x` is simplified. -/
macro "light_keep_core" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (try refine SameOn.cell ?_
   intro x hx
   first
     | (light_keep_steps x; omega)
     | (simp [$ts,*] at hx; light_keep_steps x; omega)
     | (light_keep_steps x
        fail "The cell x may have changed. Each equation ν' x = ν x above comes from a promise \
          SameOn K ν ν' whose condition holds at x. Look for the promise without an equation: \
          its condition K x does not follow from the hypotheses.")))

/-- `light_keep` proves `SameOn K μ μ'` (also written `SameOutside`, `Kept`, …) or `μ' b = μ b`.

It takes a cell `x` with `K x`.  Each hypothesis `SameOn K' ν ν'` in the context whose condition
`K' x` follows by linear arithmetic from the hypotheses yields the equation `ν' x = ν x`; the writes
`Function.update ν b z` and `wrote ν dst f j` are replaced by their definitions.  Then `μ' x = μ x`
has to follow from these equations.  If it does not, the tactic tries once more after simplifying
`K x`, which computes the lengths of lists.  The order of the hypotheses plays no role, and further
hypotheses do no harm. -/
macro "light_keep" : tactic => `(tactic| light_keep_core [])

/-- `light_keep [h₁, h₂, …]` is `light_keep` with the terms `h₁`, `h₂`, … added to the context; the
simplification of `K x` may rewrite with them as well.  So they can be promises, inequalities, or
lemmas on the length of a list. -/
macro "light_keep" "[" hs:term,* "]" : tactic =>
  `(tactic| ($[try have := $hs];* ; light_keep_core [$[$hs:term],*]))

/-- `light_order` proves `InOrder top [(a, n), …]` by linear arithmetic from the hypotheses in the
context, which may be of this form themselves. -/
macro "light_order" : tactic => `(tactic| (simp only [InOrder]; omega))

end Light

end
end

section

/-!
# Index arithmetic: a pair of numbers as one number

General facts about natural numbers. A matrix with rows of length `n` is kept as one list, row
after row: the entry in row `a` and column `b < n` has the index `a * n + b`. This file has

* the bounds on such an index (`Nat.mul_add_lt_mul`, `Nat.mul_add_le_mul`);
* the way back from the index to the pair (`Nat.mul_add_div_of_lt`, `Nat.mul_add_inj_of_lt`,
  `Nat.div_lt_of_lt_mul'`, `Nat.mod_lt_of_lt_mul`, `Nat.exists_eq_mul_add_of_lt_mul`,
  `Nat.eq_mul_succ_iff`);
* the pair of the next index (`Nat.succ_div_mod_of_lt`, `Nat.succ_div_mod_of_ne`,
  `Nat.succ_div_mod_of_eq`);
* residues seen as natural numbers (`Int.toNat_emod_lt`, `Int.natCast_toNat_emod`).
-/

public section

namespace Nat

/-! ## Bounds on an index -/

/-- The index of an entry of a matrix with `m` rows and `n` columns is below `m * n`. -/
theorem mul_add_lt_mul {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n :=
  Nat.mul_comm a n ▸ Nat.mul_add_lt_mul_of_lt_of_lt ha hb

/-- Row `a < m` ends within the matrix: `a * n + b ≤ m * n` for `b ≤ n`, so also for `b = n`. -/
theorem mul_add_le_mul {a b m n : ℕ} (ha : a < m) (hb : b ≤ n) : a * n + b ≤ m * n :=
  calc a * n + b ≤ a * n + n := Nat.add_le_add_left hb _
    _ = (a + 1) * n := (Nat.succ_mul a n).symm
    _ ≤ m * n := Nat.mul_le_mul_right n ha

/-! ## From the index back to the pair

The column is `Nat.mul_add_mod_of_lt : c < b → (a * b + c) % b = c`. -/

/-- The row of the index `a * n + b`. -/
theorem mul_add_div_of_lt {a b n : ℕ} (hb : b < n) : (a * n + b) / n = a := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, Nat.add_zero]

/-- The index determines the pair. -/
theorem mul_add_inj_of_lt {a b a' b' n : ℕ} (hb : b < n) (hb' : b' < n)
    (h : a * n + b = a' * n + b') :
    a = a' ∧ b = b' :=
  ⟨by rw [← mul_add_div_of_lt (a := a) hb, h, mul_add_div_of_lt hb'],
    by rw [← Nat.mul_add_mod_of_lt (a := a) hb, h, Nat.mul_add_mod_of_lt hb']⟩

/-- The row of an index below `m * n` is below `m`. -/
theorem div_lt_of_lt_mul' {t m n : ℕ} (h : t < m * n) : t / n < m :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm m n ▸ h)

/-- The column of an index below `m * n` is below `n`. -/
theorem mod_lt_of_lt_mul {t m n : ℕ} (h : t < m * n) : t % n < n :=
  Nat.mod_lt t (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h))

/-- Every index below `m * n` is the index of a pair. -/
theorem exists_eq_mul_add_of_lt_mul {t m n : ℕ} (h : t < m * n) : ∃ a < m, ∃ b < n, t = a * n + b :=
  ⟨t / n, div_lt_of_lt_mul' h, t % n, mod_lt_of_lt_mul h, (Nat.div_add_mod' t n).symm⟩

/-- The indices of the diagonal are the multiples of `n + 1`. -/
theorem eq_mul_succ_iff {n i t : ℕ} (hi : i < n) : t = i * (n + 1) ↔ t / n = i ∧ t % n = i := by
  constructor
  · rintro rfl
    rw [Nat.mul_succ]
    exact ⟨mul_add_div_of_lt hi, Nat.mul_add_mod_of_lt hi⟩
  · rintro ⟨hdiv, hmod⟩
    rw [Nat.mul_succ, ← Nat.div_add_mod' t n, hdiv, hmod]

/-! ## The next index -/

/-- The next index, if it is in the same row. -/
theorem succ_div_mod_of_lt {n i : ℕ} (h : i % n + 1 < n) :
    (i + 1) / n = i / n ∧ (i + 1) % n = i % n + 1 := by
  have hsucc : i + 1 = i / n * n + (i % n + 1) := by rw [← Nat.add_assoc, Nat.div_add_mod']
  exact ⟨by rw [hsucc, mul_add_div_of_lt h], by rw [hsucc, Nat.mul_add_mod_of_lt h]⟩

/-- The next index, if the test "is this the end of the row?" fails. -/
theorem succ_div_mod_of_ne {n i : ℕ} (hn : 0 < n) (h : i % n + 1 ≠ n) :
    (i + 1) / n = i / n ∧ (i + 1) % n = i % n + 1 :=
  succ_div_mod_of_lt (lt_of_le_of_ne (Nat.mod_lt i hn) h)

/-- After the last index of a row comes the first index of the next row. -/
theorem succ_div_mod_of_eq {n i : ℕ} (h : i % n + 1 = n) :
    (i + 1) / n = i / n + 1 ∧ (i + 1) % n = 0 := by
  have hn : 0 < n := h ▸ Nat.succ_pos _
  have hsucc : i + 1 = (i / n + 1) * n + 0 := by
    have hdivmod := Nat.div_add_mod' i n
    rw [Nat.succ_mul]
    -- `i = i / n * n + i % n` and `i % n + 1 = n`
    omega
  exact ⟨by rw [hsucc, mul_add_div_of_lt hn], by rw [hsucc, Nat.mul_add_mod_of_lt hn]⟩

end Nat

namespace Int

/-! ## Residues as natural numbers -/

/-- The residue of an integer modulo `M ≥ 1`, as a natural number, is below `M`. -/
theorem toNat_emod_lt {M : ℕ} (hM : 0 < M) (x : ℤ) : (x % (M : ℤ)).toNat < M := by
  have := Int.emod_lt_of_pos x (Int.natCast_pos.2 hM)
  omega

/-- The residue of an integer modulo `M ≥ 1` is a natural number. -/
theorem natCast_toNat_emod {M : ℕ} (hM : 0 < M) (x : ℤ) : ((x % (M : ℤ)).toNat : ℤ) = x % (M : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (Int.natCast_ne_zero_iff_pos.2 hM))

end Int

end
end

section

@[expose] public section


/-!
# Packing omitted words into packets of whole local orbits

The key `r` identifies the cells of a finite partition. For the omitted section
the cells are orbits of the last shift argument. Each orbit has at most `S`
words even when stabilizers are present. Its packet is the index of the
length-`S` interval containing the orbit's first position in key order.

This gives at most `⌈|W|/S⌉` packets, each containing fewer than `2*S` words.
Only the later, global counting step needs freeness.
-/

namespace APSPResearch.Modular

open Finset

variable {α : Type*} (W : Finset α) (r : α → ℕ) (S : ℕ)

/-- Total weight of the cells strictly preceding the cell of `x`. -/
def a1PacketStart (x : α) : ℕ := (W.filter fun w => r w < r x).card

/-- Assign a whole cell to the packet containing its first word. -/
def a1Packet (x : α) : ℕ := a1PacketStart W r x / S



end APSPResearch.Modular

end
end

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Subadditive
public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Count
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Real.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public meta import Submission.M4
public import Submission.M5
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


/- Vendored from https://github.com/harfe/fixed-point-theorems-lean4 (FixedPointTheorems/cubical_sperner.lean)
   commit 770940ddf9878cf61952ed53d910b92bca841838. License: MIT, Copyright (c) 2026 harfe (see HarfeFP/LICENSE). -/

/- Vendored from https://github.com/harfe/fixed-point-theorems-lean4 (FixedPointTheorems/apply_cubical_sperner.lean)
   commit 770940ddf9878cf61952ed53d910b92bca841838. License: MIT, Copyright (c) 2026 harfe (see HarfeFP/LICENSE). -/

/- Vendored from https://github.com/harfe/fixed-point-theorems-lean4 (FixedPointTheorems/brouwer.lean)
   commit 770940ddf9878cf61952ed53d910b92bca841838. License: MIT, Copyright (c) 2026 harfe (see HarfeFP/LICENSE). -/

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/DepthLimit.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

-- proof-shrink (ShrinkTac: omega.gen + omegadecide + ringshrink + linreal)
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


-- proof-shrink (lincert + CSE)

@[expose] public section

set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators




































/-- The label limits count total changes for a copied base and only
query-ordinary changes for a routed query. -/
def alignedProfileLabelLimit {I : Type*} [Fintype I] [DecidableEq I]
    (mask : Finset I) (j₀ j₁ : ℕ)
    (event : (I → Option (Bool × Bool)) ⊕ (I → Option (Bool × Bool))) :
    Finset (I → Option (Bool × Bool)) :=
  match event with
  | .inl base => Finset.univ.filter fun word => alignedBasePrivateSites word = mask ∧
      (alignedOwnerRelabelSites (fun _ => none) word base true).card = j₀ + j₁
  | .inr query => Finset.univ.filter fun word => alignedBasePrivateSites word = mask ∧
      (alignedOwnerRelabelSites query word query false).card = j₁

def alignedProfileLabelLimitHit {I : Type*} [Fintype I] [DecidableEq I]
    (mask : Finset I) (j₀ j₁ : ℕ)
    (event : (I → Option (Bool × Bool)) ⊕ (I → Option (Bool × Bool)))
    (word : I → Option (Bool × Bool)) : Prop :=
  match event with
  | .inl base => alignedBasePrivateSites word = mask ∧
      (alignedOwnerRelabelSites (fun _ => none) word base true).card = j₀ + j₁
  | .inr query => alignedBasePrivateSites word = mask ∧
      (alignedOwnerRelabelSites query word query false).card = j₁

instance {I : Type*} [Fintype I] [DecidableEq I]
    (mask : Finset I) (j₀ j₁ : ℕ) : DecidableRel (alignedProfileLabelLimitHit mask j₀ j₁) :=
  fun event word => by
    cases event <;> unfold alignedProfileLabelLimitHit <;> infer_instance


abbrev alignedSamplingEventOrder {A W : Type*} {a w : ℕ}
    (incidence : A ≃ Fin a) (word : W ≃ Fin w) : LinearOrder (A ⊕ (W ⊕ W)) :=
  let code := (incidence.sumCongr ((word.sumCongr word).trans finSumFinEquiv)).trans finSumFinEquiv
  LinearOrder.lift' code code.injective

def alignedProfileMaskHit {I : Type*} [Fintype I] [DecidableEq I]
    (b l d : ℕ) (event : (Finset I × Finset I) ⊕
      ((I → Option (Bool × Bool)) ⊕ (I → Option (Bool × Bool)))) (mask : Finset I) : Prop :=
  match event with
  | .inl pair => AlignedOwnerMaskEligible pair.1 pair.2 mask l d
  | .inr (.inl base) =>
      let original := alignedBasePrivateSites base
      (original \ mask).card = l ∧ (mask \ original).card = d
  | .inr (.inr query) =>
      let original := alignedBasePrivateSites query
      mask ⊆ original ∧ mask.card = original.card - (original.card - b + l - d)

instance {I : Type*} [Fintype I] [DecidableEq I] (b l d : ℕ) :
    DecidableRel (alignedProfileMaskHit (I := I) b l d) :=
  fun event mask => by
    rcases event with pair | (base | query) <;>
      unfold alignedProfileMaskHit AlignedOwnerMaskEligible <;> infer_instance







































/-- Coefficient arrays of a fixed bilinear multiplication formula. -/
structure RectangularBilinearFormula (R I K J T : Type*) where
  leftWeight : T → I × K → R
  rightWeight : T → K × J → R
  outputWeight : I × J → T → R








/-- Reference semantics for applying a fixed coefficient map along each
axis of an input. -/
def alignedTensorLinearPower {R A B : Type*} [Semiring R] [Fintype B]
    (weight : A → B → R) :
    (n : ℕ) → ((Fin n → B) → R) → (Fin n → A) → R
  | 0, input, _ => input Fin.elim0
  | n+1, input, out =>
    let middle := fun b => alignedTensorLinearPower weight n (fun tail => input (Fin.cons b tail))
    ∑ b, weight (out 0) b * middle b (Fin.tail out)














/-- Scalar arithmetic for the materialized transform. At each level there
are `b` recursive arrays and `a^(n+1)` length-`b` dot products. This
allows one addition and one multiplication for every dot-product term. -/
def alignedTensorLinearScalarWork (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b * alignedTensorLinearScalarWork a b n + 2*b*a^(n+1)










/-- Multiply a rational coefficient by a common denominator using integer
arithmetic. The division in the scale factor is exact. -/
def alignedClearRationalCoeff (D : ℕ) (q : ℚ) : ℤ :=
  q.num * (D / q.den : ℕ)

theorem alignedClearRationalCoeff_cast (D : ℕ) (q : ℚ) (hD : q.den ∣ D) :
    (alignedClearRationalCoeff D q : ℚ) = (D : ℚ) * q := by
  have h := Nat.div_mul_cancel hD
  have hc : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = D := by exact_mod_cast h
  have hn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hdiv : ((D / q.den : ℕ) : ℚ) = (D : ℚ) / (q.den : ℚ) :=
    (eq_div_iff hn).mpr hc
  unfold alignedClearRationalCoeff
  rw [Int.cast_mul, Int.cast_natCast, hdiv]
  conv_rhs => rw [← q.num_div_den]
  ring

def RectangularBilinearFormula.clearDenominators {I K J T : Type*}
    (f : RectangularBilinearFormula ℚ I K J T) (DL DR DO : ℕ) :
    RectangularBilinearFormula ℤ I K J T where
  leftWeight t p := alignedClearRationalCoeff DL (f.leftWeight t p)
  rightWeight t q := alignedClearRationalCoeff DR (f.rightWeight t q)
  outputWeight p t := alignedClearRationalCoeff DO (f.outputWeight p t)

theorem RectangularBilinearFormula.clearDenominators_coeff {I K J T : Type*}
    [Fintype T] [DecidableEq I] [DecidableEq K] [DecidableEq J]
    (f : RectangularBilinearFormula ℚ I K J T) (DL DR DO : ℕ)
    (hL : ∀ t p, (f.leftWeight t p).den ∣ DL)
    (hR : ∀ t q, (f.rightWeight t q).den ∣ DR)
    (hO : ∀ p t, (f.outputWeight p t).den ∣ DO)
    (hf : ∀ i j (p : I × K) (q : K × J),
      (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
        if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0)
    (i : I) (j : J) (p : I × K) (q : K × J) :
    (∑ t, (f.clearDenominators DL DR DO).outputWeight (i,j) t *
      (f.clearDenominators DL DR DO).leftWeight t p * (f.clearDenominators DL DR DO).rightWeight t q) =
      if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then (DL : ℤ) * DR * DO else 0 := by
  apply Int.cast_injective (α := ℚ)
  simp only [RectangularBilinearFormula.clearDenominators, Int.cast_sum, Int.cast_mul,
    alignedClearRationalCoeff_cast _ _ (hL _ _), alignedClearRationalCoeff_cast _ _ (hR _ _),
    alignedClearRationalCoeff_cast _ _ (hO _ _)]
  calc
    _ = ((DL : ℚ)*DR*DO) * (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [hf]; split <;> simp_all


/-- The product of a finite list of denominators gives an executable common
denominator, with no search for a rational representation. -/
def alignedCommonDenominator {A : Type*} [Fintype A] (coeff : A → ℚ) : ℕ :=
  ∏ a, (coeff a).den

theorem alignedCommonDenominator_pos {A : Type*} [Fintype A] (coeff : A → ℚ) :
    0 < alignedCommonDenominator coeff :=
  Finset.prod_pos (fun _ _ => Rat.den_pos _)

theorem alignedCommonDenominator_dvd {A : Type*} [Fintype A] (coeff : A → ℚ) (a : A) :
    (coeff a).den ∣ alignedCommonDenominator coeff :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
























/-- Coordinate labels for the full tensor. The right summand contains
the zero label and the boundary label, in that order. -/
abbrev CWCoordinate (q : ℕ) := Fin q ⊕ Bool



/-- The full tensor has three diagonal middle blocks and three scalar
boundary blocks. -/
def fullCWTensor {q : ℕ} : CWCoordinate q → CWCoordinate q → CWCoordinate q → ℚ
  | .inr false, .inl i, .inl j
  | .inl i, .inr false, .inl j
  | .inl i, .inl j, .inr false => if i = j then 1 else 0
  | .inr true, .inr false, .inr false
  | .inr false, .inr true, .inr false
  | .inr false, .inr false, .inr true => 1
  | _, _, _ => 0







/-- At a middle coordinate, label 0 makes the left variable scalar,
label 1 makes the right variable scalar, and label 2 makes the output scalar. -/
def cwMiddleLeft {q n : ℕ} (o : Fin n → Fin 3)
    (i : {s // o s = 1} → Fin q) (k : {s // o s = 2} → Fin q)
    (s : Fin n) : CWCoordinate q :=
  if h : o s = 1 then .inl (i ⟨s,h⟩)
  else if h : o s = 2 then .inl (k ⟨s,h⟩) else .inr false




















/-- A mode sees only its own scalar-position set in the middle
component of a pattern. -/
def cwScalarMask {n : ℕ} (r : Fin 3) (p : Fin n → Fin 3) : Fin n → Bool :=
  fun s => decide (p s = r)



def cwMaskWeight {n : ℕ} {R : Type*} [AddCommMonoid R]
    (weight : Fin n → R) (mask : Fin n → Bool) : R :=
  ∑ s, if mask s then weight s else 0









def cwAffineHash {n : ℕ} {R : Type*} [Field R]
    (weight : Fin n → R) (offset : R × R) (r : Fin 3) (mask : Fin n → Bool) : R :=
  if r = 0 then offset.1 + cwMaskWeight weight mask
  else if r = 1 then offset.2 + cwMaskWeight weight mask
  else (offset.1 + offset.2 + (∑ s, weight s) - cwMaskWeight weight mask)/2









abbrev CWHashSeed (n : ℕ) (R : Type*) := (Fin n → R) × (R × R)

abbrev cwHashEligible {n : ℕ} {R : Type*} [Field R] (colors : Finset R)
    (seed : CWHashSeed n R) (p : Fin n → Fin 3) : Prop :=
  ∀ r, cwAffineHash seed.1 seed.2 r (cwScalarMask r p) ∈ colors






















/-- The interpolation nodes and polynomial rank term indices shared by
all restrictions of the same Coppersmith–Winograd tensor power. -/
abbrev CWPowerTerm (q n : ℕ) := Fin (n*9+1) × (Fin n → CWCoordinate q)



























/-- Evaluation and interpolation give a decomposition of
ordinary convolution with exactly the output length as its term count. -/
theorem convolutionTensor_rank_upper_field (K : Type) [Field K] [CharZero K] (r s : ℕ) :
    ∃ (X : Fin (r+s-1) → Fin r → K) (Y : Fin (r+s-1) → Fin s → K)
      (Z : Fin (r+s-1) → Fin (r+s-1) → K),
      ∀ i j k, (∑ t, Z t k * X t i * Y t j) =
        if i.val + j.val = k.val then 1 else 0 := by
  let node (t : Fin (r+s-1)) : K := t.val
  have hn : Function.Injective node := by
    intro a b h
    apply Fin.ext
    change (a.val : K) = (b.val : K) at h
    exact_mod_cast h
  refine ⟨fun t i => node t ^ i.val, fun t j => node t ^ j.val,
    fun t k => (Lagrange.basis Finset.univ node t).coeff k.val, ?_⟩
  intro i j k
  let P : Polynomial K := Polynomial.X ^ (i.val + j.val)
  have hdeg : P.degree < Fintype.card (Fin (r+s-1)) := by
    rw [Fintype.card_fin]
    apply Polynomial.degree_le_natDegree.trans_lt
    apply WithBot.coe_lt_coe.mpr
    rw [show P.natDegree = i.val+j.val by simp [P]]
    have hi := i.isLt
    have hj := j.isLt
    change i.val + j.val < r+s-1
    omega
  have hP : P = Lagrange.interpolate Finset.univ node (fun t => P.eval (node t)) :=
    Lagrange.eq_interpolate hn.injOn (by simpa using hdeg)
  have hcoeff := congrArg (fun Q : Polynomial K => Q.coeff k.val) hP
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  calc
    _ = ∑ t, (Polynomial.C (P.eval (node t)) *
        Lagrange.basis Finset.univ node t).coeff k.val := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Polynomial.coeff_C_mul]
      simp [P, pow_add]
      ring
    _ = P.coeff k.val := hcoeff.symm
    _ = _ := by simp [P, Polynomial.coeff_X_pow, eq_comm]

/-- Evaluation and interpolation give a rational decomposition of
ordinary convolution with exactly the output length as its term count. -/
theorem convolutionTensor_rank_upper (r s : ℕ) :
    ∃ (X : Fin (r+s-1) → Fin r → ℚ) (Y : Fin (r+s-1) → Fin s → ℚ)
      (Z : Fin (r+s-1) → Fin (r+s-1) → ℚ),
      ∀ i j k, (∑ t, Z t k * X t i * Y t j) =
        if i.val + j.val = k.val then 1 else 0 :=
  convolutionTensor_rank_upper_field ℚ r s

/-- Wolstenholme's inequality in the form used to convert the angular
constraint on tensor characters into a weighted exponent bound. -/
theorem rectangular_wolstenholme (A B C u v w : ℝ)
    (hangles : A+B+C = Real.pi) :
    2*(v*w*Real.cos A + w*u*Real.cos B + u*v*Real.cos C) ≤ u^2 + v^2 + w^2 := by
  have hA : Real.cos A = -(Real.cos C * Real.cos B - Real.sin C * Real.sin B) := by
    have he : A = Real.pi - (C+B) := by linarith
    rw [he, Real.cos_pi_sub, Real.cos_add]
  have hB := Real.sin_sq_add_cos_sq B
  have hC := Real.sin_sq_add_cos_sq C
  have hid :
      (u-v*Real.cos C-w*Real.cos B)^2 + (v*Real.sin C-w*Real.sin B)^2 =
        u^2+v^2+w^2 - 2*(v*w*Real.cos A+w*u*Real.cos B+u*v*Real.cos C) := by
    rw [hA]
    linear_combination w^2*hB + v^2*hC
  have hnonneg := add_nonneg
    (sq_nonneg (u-v*Real.cos C-w*Real.cos B))
    (sq_nonneg (v*Real.sin C-w*Real.sin B))
  rw [hid] at hnonneg
  linarith

/-- The angular constraint implies the input/output-size exponent on
the branch where the smallest coefficient is at most the harmonic threshold. -/
theorem rectangular_angle_size_bound (a b c A B C : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) (hc : c ≤ a*b/(a+b))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA' : A ≤ Real.pi/2) (hB' : B ≤ Real.pi/2) (hC' : C ≤ Real.pi/2)
    (hsum : Real.pi/2 ≤ A+B+C) :
    a*Real.cos A^2 + b*Real.cos B^2 + c*Real.cos C^2 ≤ a+b := by
  let t := (Real.pi/2)/(A+B+C)
  have hsum' : 0 < A+B+C := (half_pos Real.pi_pos).trans_le hsum
  have ht : 0 ≤ t := div_nonneg (half_pos Real.pi_pos).le hsum'.le
  have ht' : t ≤ 1 := (div_le_one hsum').2 hsum
  have he : 2*(t*A)+2*(t*B)+2*(t*C) = Real.pi := by
    calc
      _ = 2*(t*(A+B+C)) := by ring
      _ = _ := by dsimp [t]; rw [div_mul_cancel₀ _ hsum'.ne']; ring
  have hmono (D : ℝ) (hD : 0 ≤ D) (hD' : D ≤ Real.pi/2) :
      Real.cos D^2 ≤ Real.cos (t*D)^2 := by
    have hle : t*D ≤ D := mul_le_of_le_one_left hD ht'
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ht hD)
      (by linarith [Real.pi_pos]) hle
    have hnon := Real.cos_nonneg_of_mem_Icc (show D ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos], hD'⟩)
    exact pow_le_pow_left₀ hnon hcos _
  have hangle := rectangular_wolstenholme _ _ _ b a (a+b) he
  have hdouble (D : ℝ) : Real.cos (2*D) = 2*Real.cos D^2-1 := by
    rw [Real.cos_two_mul]
  simp only [hdouble] at hangle
  have hbound : (a+b)*(a*Real.cos (t*A)^2 + b*Real.cos (t*B)^2) +
      a*b*Real.cos (t*C)^2 ≤ (a+b)*(a+b) := by
    nlinarith only [hangle]
  calc
    _ ≤ a*Real.cos A^2 + b*Real.cos B^2 + (a*b/(a+b))*Real.cos C^2 := by
      gcongr
    _ ≤ a*Real.cos (t*A)^2 + b*Real.cos (t*B)^2 + (a*b/(a+b))*Real.cos (t*C)^2 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hmono A hA hA') ha)
        (mul_le_mul_of_nonneg_left (hmono B hB hB') hb))
        (mul_le_mul_of_nonneg_left (hmono C hC hC') (div_nonneg (mul_nonneg ha hb) hab.le))
    _ ≤ a+b := by
      apply le_of_mul_le_mul_left _ hab
      calc
        _ = (a+b)*(a*Real.cos (t*A)^2 + b*Real.cos (t*B)^2) +
            a*b*Real.cos (t*C)^2 := by
          field_simp [hab.ne']
        _ ≤ _ := hbound


/-- A quadratic nonnegative on all positive ratios constrains its
linear coefficient, including when either endpoint coefficient vanishes. -/
theorem quadratic_positive_ratio_bound (A B C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ t > 0, 0 ≤ A*t^2+B*t+C) : -2*Real.sqrt (A*C) ≤ B := by
  by_cases hb : 0 ≤ B
  · linarith [Real.sqrt_nonneg (A*C)]
  · have hd : discrim A B C ≤ 0 := by
      apply discrim_le_zero
      intro t
      by_cases ht : 0 < t
      · simpa only [pow_two] using h t ht
      · exact add_nonneg (add_nonneg (mul_nonneg hA (mul_self_nonneg t))
          (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hb) (le_of_not_gt ht))) hC
    have hs := Real.sq_sqrt (mul_nonneg hA hC)
    unfold discrim at hd
    by_contra! he
    have hmul := mul_pos (show 0 < -B - 2*Real.sqrt (A*C) by linarith)
      (show 0 < -B + 2*Real.sqrt (A*C) by linarith [Real.sqrt_nonneg (A*C)])
    nlinarith only [hd, hs, hmul]

/-- The pairwise rational bound forces a lower bound on the product
of the two directed offsets. -/
theorem rectangular_pair_offset_bound (p q c d : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ 1) (hq' : q ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ t > 0, p/(1+c*t) + q*t/(t+d) ≤ 1) :
    Real.sqrt (p*q) - Real.sqrt ((1-p)*(1-q)) ≤ Real.sqrt (c*d) := by
  have hquad (t : ℝ) (ht : 0 < t) :
      0 ≤ ((1-q)*c)*t^2+(1-p-q+c*d)*t+(1-p)*d := by
    have h₁ : 0 < 1+c*t := by positivity
    have h₂ : 0 < t+d := by positivity
    have hh := mul_nonneg (sub_nonneg.mpr (h t ht)) (mul_nonneg h₁.le h₂.le)
    calc
      0 ≤ (1-(p/(1+c*t)+q*t/(t+d)))*((1+c*t)*(t+d)) := hh
      _ = _ := by
        field_simp [h₁.ne', h₂.ne']
        ring
  have hlin := quadratic_positive_ratio_bound _ _ _
    (mul_nonneg (sub_nonneg.mpr hq') hc) (mul_nonneg (sub_nonneg.mpr hp') hd) hquad
  have he : Real.sqrt (((1-q)*c)*((1-p)*d)) =
      Real.sqrt ((1-p)*(1-q)) * Real.sqrt (c*d) := by
    rw [show ((1-q)*c)*((1-p)*d) = ((1-p)*(1-q))*(c*d) by ring,
      Real.sqrt_mul (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq'))]
  rw [he] at hlin
  have hs₁ := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq'))
  have hs₂ := Real.sq_sqrt (mul_nonneg hc hd)
  have hs₃ := Real.sq_sqrt (mul_nonneg hp hq)
  by_contra! hbad
  have hmul := mul_pos
    (show 0 < Real.sqrt (p*q) - (Real.sqrt ((1-p)*(1-q)) + Real.sqrt (c*d)) by linarith)
    (show 0 < Real.sqrt (p*q) + (Real.sqrt ((1-p)*(1-q)) + Real.sqrt (c*d)) by
      linarith [Real.sqrt_nonneg ((1-p)*(1-q)), Real.sqrt_nonneg (c*d)])
  nlinarith only [hlin, hs₁, hs₂, hs₃, hmul]

/-- In the first quadrant the offset inequality bounds the cosine
of the sum of the two dot-product angles. -/
theorem rectangular_pair_angle_bound (A B c d : ℝ)
    (hA : 0 ≤ A) (hA' : A ≤ Real.pi/2) (hB : 0 ≤ B) (hB' : B ≤ Real.pi/2)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ t > 0, Real.cos A^2/(1+c*t) + Real.cos B^2*t/(t+d) ≤ 1) :
    Real.cos (A+B) ≤ Real.sqrt (c*d) := by
  have hs (x : ℝ) : 1 - Real.cos x^2 = Real.sin x^2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hp (x : ℝ) : Real.cos x^2 ≤ 1 := by
    linarith [hs x, sq_nonneg (Real.sin x)]
  have hcpos (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ Real.pi/2) : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx'⟩
  have hspos (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ Real.pi/2) : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
  have hab := rectangular_pair_offset_bound _ _ c d
    (sq_nonneg (Real.cos A)) (sq_nonneg (Real.cos B)) (hp A) (hp B) hc hd h
  rw [hs A, hs B, Real.sqrt_mul (sq_nonneg (Real.cos A)),
    Real.sqrt_mul (sq_nonneg (Real.sin A)),
    Real.sqrt_sq (hcpos A hA hA'), Real.sqrt_sq (hcpos B hB hB'),
    Real.sqrt_sq (hspos A hA hA'), Real.sqrt_sq (hspos B hB hB')] at hab
  simpa only [Real.cos_add] using hab

/-- Three pairwise cosine bounds and the three directed offset
budgets imply the angular constraint. -/
theorem rectangular_angles_of_offsets (A B C ab ac ba bc ca cb : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hab : 0 ≤ ab) (hac : 0 ≤ ac) (hba : 0 ≤ ba)
    (hbc : 0 ≤ bc) (hca : 0 ≤ ca) (hcb : 0 ≤ cb)
    (hbudgetA : ab+ac ≤ 1) (hbudgetB : ba+bc ≤ 1) (hbudgetC : ca+cb ≤ 1)
    (hAB : Real.cos (A+B) ≤ Real.sqrt (ab*ba))
    (hAC : Real.cos (A+C) ≤ Real.sqrt (ac*ca))
    (hBC : Real.cos (B+C) ≤ Real.sqrt (bc*cb)) :
    Real.pi/2 ≤ A+B+C := by
  by_contra! hsmall
  have hcos (D : ℝ) (hlo : -(Real.pi/2) < D) (hhi : D < Real.pi/2) :
      0 < Real.cos D := Real.cos_pos_of_mem_Ioo ⟨hlo,hhi⟩
  have ha := hcos A (by linarith [Real.pi_pos]) (by linarith)
  have hb := hcos B (by linarith [Real.pi_pos]) (by linarith)
  have hc := hcos C (by linarith [Real.pi_pos]) (by linarith)
  have row (X Y Z : ℝ) (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hx : 0 ≤ X)
      (hs : X+Y+Z < Real.pi/2) :
      Real.cos X < Real.cos (X+Y)*Real.cos Y + Real.cos (X+Z)*Real.cos Z := by
    have h₁ := Real.two_mul_cos_mul_cos (X+Y) Y
    have h₂ := Real.two_mul_cos_mul_cos (X+Z) Z
    rw [show X+Y-Y = X by ring] at h₁
    rw [show X+Z-Z = X by ring] at h₂
    have h₃ := Real.cos_add_cos (X+Y+Y) (X+Z+Z)
    rw [show (X+Y+Y+(X+Z+Z))/2 = X+Y+Z by ring,
      show (X+Y+Y-(X+Z+Z))/2 = Y-Z by ring] at h₃
    have hpos := mul_pos (hcos (X+Y+Z) (by linarith [Real.pi_pos]) hs)
      (hcos (Y-Z) (by linarith) (by linarith))
    linarith only [h₁,h₂,h₃,hpos]
  have hrowA := mul_lt_mul_of_pos_right (row A B C hB hC hA hsmall) ha
  have hrowB := mul_lt_mul_of_pos_right (row B A C hA hC hB (by linarith)) hb
  have hrowC := mul_lt_mul_of_pos_right (row C A B hA hB hC (by linarith)) hc
  rw [add_comm B A] at hrowB
  rw [add_comm C A, add_comm C B] at hrowC
  have pair (X Y c d : ℝ) (hx : 0 ≤ Real.cos X) (hy : 0 ≤ Real.cos Y)
      (hc : 0 ≤ c) (hd : 0 ≤ d) (h : Real.cos (X+Y) ≤ Real.sqrt (c*d)) :
      2*Real.cos (X+Y)*Real.cos X*Real.cos Y ≤ c*Real.cos X^2+d*Real.cos Y^2 := by
    have hmul := mul_le_mul_of_nonneg_right h (mul_nonneg hx hy)
    rw [Real.sqrt_mul hc] at hmul
    have hsq := sq_nonneg (Real.sqrt c*Real.cos X - Real.sqrt d*Real.cos Y)
    nlinarith only [hmul, hsq, congrArg (fun z : ℝ => z*Real.cos X^2) (Real.sq_sqrt hc),
      congrArg (fun z : ℝ => z*Real.cos Y^2) (Real.sq_sqrt hd)]
  have hpAB := pair A B ab ba ha.le hb.le hab hba hAB
  have hpAC := pair A C ac ca ha.le hc.le hac hca hAC
  have hpBC := pair B C bc cb hb.le hc.le hbc hcb hBC
  have hboundA := mul_le_mul_of_nonneg_right hbudgetA (sq_nonneg (Real.cos A))
  have hboundB := mul_le_mul_of_nonneg_right hbudgetB (sq_nonneg (Real.cos B))
  have hboundC := mul_le_mul_of_nonneg_right hbudgetC (sq_nonneg (Real.cos C))
  nlinarith only [hrowA,hrowB,hrowC,hpAB,hpAC,hpBC,hboundA,hboundB,hboundC]


/-- Comparison at positive increments bounds the right derivative at
zero when the functions agree there. -/
theorem deriv_zero_le_of_pos_comparison (f g : ℝ → ℝ) (df dg : ℝ)
    (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0)
    (hzero : f 0 = g 0) (h : ∀ x > 0, f x ≤ g x) : df ≤ dg := by
  have hd := (hg.sub hf).hasDerivWithinAt (s := Set.Ioi 0)
  have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have he : Set.Ioi (0 : ℝ) \ {0} = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_singleton_iff]
    exact ⟨And.left, fun hx => ⟨hx,hx.ne'⟩⟩
  rw [he] at hlim
  apply sub_nonneg.mp
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [slope_fun_def_field]
  simp only [Pi.sub_apply, hzero, sub_self, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (h x hx')) hx'.le

/-- Taking the first-order coefficient of the finite increment comparison
gives the two-variable ratio inequality. -/
theorem rectangular_ratio_of_finite_increment (p q c d r s : ℝ)
    (hc : 0 ≤ c) (hr : 0 < r) (hs : 0 < s)
    (h : ∀ e > 0,
      (1+e*r/(r+d*s))^q * (1+e*s/(s+c*(1+e)*r))^p ≤ 1+e) :
    p*s/(s+c*r) + q*r/(r+d*s) ≤ 1 := by
  let F : ℝ → ℝ := fun e => 1+e*r/(r+d*s)
  let G : ℝ → ℝ := fun e => 1+e*s/(s+c*(1+e)*r)
  have hF : HasDerivAt F (r/(r+d*s)) 0 := by
    simpa [F] using (((hasDerivAt_id (0 : ℝ)).mul_const r).div_const (r+d*s)).const_add 1
  have hden : 0 < s+c*r := by positivity
  have hdG : HasDerivAt (fun e : ℝ => s+c*(1+e)*r) (c*r) 0 := by
    simpa [mul_comm] using (((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul c |>.mul_const r).const_add s
  have hG : HasDerivAt G (s/(s+c*r)) 0 := by
    have he : s*(s+c*r)*((s+c*r)⁻¹*(s+c*r)⁻¹) = s*(s+c*r)⁻¹ := by
      field_simp [hden.ne']
    simpa [G, div_eq_mul_inv, pow_two, he] using
      (((hasDerivAt_id (0 : ℝ)).mul_const s).div hdG (by simpa using hden.ne')).const_add 1
  have hF0 : F 0 = 1 := by simp [F]
  have hG0 : G 0 = 1 := by simp [G]
  have hprod : HasDerivAt (fun e => F e ^ q * G e ^ p)
      (p*s/(s+c*r) + q*r/(r+d*s)) 0 := by
    have hF' : HasDerivAt (fun e => F e ^ q) (r/(r+d*s)*q) 0 := by
      simpa only [hF0, Real.one_rpow, mul_one] using
        hF.rpow_const (p := q) (Or.inl (by rw [hF0]; norm_num))
    have hG' : HasDerivAt (fun e => G e ^ p) (s/(s+c*r)*p) 0 := by
      simpa only [hG0, Real.one_rpow, mul_one] using
        hG.rpow_const (p := p) (Or.inl (by rw [hG0]; norm_num))
    have hpq := hF'.mul hG'
    simp only [hF0, hG0, Real.one_rpow, mul_one, one_mul] at hpq
    rw [show r/(r+d*s)*q+s/(s+c*r)*p = p*s/(s+c*r)+q*r/(r+d*s) by ring] at hpq
    exact hpq
  exact deriv_zero_le_of_pos_comparison _ _ _ _ hprod
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1)
    (by simp [hF0,hG0]) h

/-- Homogeneity combines the two directed coordinate growth estimates
into the pairwise ratio inequality. -/
theorem rectangular_ratio_of_coordinate_growth (g : ℝ → ℝ → ℝ) (p q c d : ℝ)
    (hc : 0 ≤ c)
    (hpos : ∀ r s, 0 < r → 0 < s → 0 < g r s)
    (hhom : ∀ k r s, 0 < k → 0 < r → 0 < s → g (k*r) (k*s) = k*g r s)
    (hfirst : ∀ r s h, 0 < r → 0 < s → 0 < h →
      g r s * (1+h*r/(r+d*s))^q ≤ g ((1+h)*r) s)
    (hsecond : ∀ r s h, 0 < r → 0 < s → 0 < h →
      g r s * (1+h*s/(s+c*r))^p ≤ g r ((1+h)*s)) :
    ∀ t > 0, p/(1+c*t) + q*t/(t+d) ≤ 1 := by
  intro t ht
  suffices h : ∀ e > 0, (1+e*t/(t+d*1))^q * (1+e*1/(1+c*(1+e)*t))^p ≤ 1+e by
    simpa using rectangular_ratio_of_finite_increment p q c d t 1 hc ht one_pos h
  intro e he
  have hscale : 0 < 1+e := by positivity
  have ht' : 0 < (1+e)*t := mul_pos hscale ht
  have hx := hfirst t 1 e ht one_pos he
  have hy := hsecond ((1+e)*t) 1 e ht' one_pos he
  have hbase : 0 ≤ (1+e*1/(1+c*(1+e)*t))^p := by
    apply Real.rpow_nonneg
    positivity
  have hz := mul_le_mul_of_nonneg_right hx hbase
  have hfinal := hz.trans (by simpa only [mul_assoc] using hy)
  rw [hhom (1+e) t 1 hscale ht one_pos] at hfinal
  apply le_of_mul_le_mul_left _ (hpos t 1 ht one_pos)
  simpa only [mul_assoc, mul_comm (1+e) (g t 1)] using hfinal

/-- An affine upper envelope and a lower increment slope yield the
multiplicative increase for a powered convolution profile. -/
theorem rectangular_power_growth_of_affine (F : ℝ → ℝ) (L c p x y : ℝ)
    (hF : 0 ≤ F x) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hx : 0 < x) (hy : 0 ≤ y)
    (hupper : F x ≤ L*(x+c)) (hincr : F x+L*y ≤ F (x+y)) :
    (F x)^p * (1+y/(x+c))^p ≤ (F (x+y))^p := by
  have hden : 0 < x+c := by positivity
  have hb : 0 ≤ 1+y/(x+c) := by positivity
  rw [← Real.mul_rpow hF hb]
  apply Real.rpow_le_rpow (mul_nonneg hF hb) _ hp
  calc
    _ = F x + (F x/(x+c))*y := by ring
    _ ≤ F x + L*y := by
      gcongr
      exact (div_le_iff₀ hden).2 hupper
    _ ≤ _ := hincr

/-- After shifting the profile argument by one half, the coupled
tripling inequalities compare values at (x) and (3x). They force
the limiting slopes to agree and bound the sum of the two profiles. -/
theorem rectangular_common_slope_tripling (F G : ℝ → ℝ) (LF LG : ℝ)
    (hf : Filter.Tendsto (fun x => F x / x) Filter.atTop (nhds LF))
    (hg : Filter.Tendsto (fun x => G x / x) Filter.atTop (nhds LG))
    (hF : ∀ x > (1/2 : ℝ), 2*F x+G x ≤ F (3*x))
    (hG : ∀ x > (1/2 : ℝ), F x+2*G x ≤ G (3*x)) :
    LF = LG ∧ ∀ x > (1/2 : ℝ), F x+G x ≤ 2*LF*x := by
  have hscale : Filter.Tendsto (fun x : ℝ => 3*x) Filter.atTop Filter.atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3)).2 Filter.tendsto_id
  have hcompare (f g : ℝ → ℝ) (l m : ℝ)
      (hf : Filter.Tendsto (fun x => f x / x) Filter.atTop (nhds l))
      (hg : Filter.Tendsto (fun x => g x / x) Filter.atTop (nhds m))
      (h : ∀ x > (1/2 : ℝ), 2*f x+g x ≤ f (3*x)) : m ≤ l := by
    have hlim : (2*l+m)/3 ≤ l := by
      apply le_of_tendsto_of_tendsto (((hf.const_mul 2).add hg).div_const 3) (hf.comp hscale)
      filter_upwards [Filter.eventually_gt_atTop (1/2 : ℝ)] with x hx
      have hx' : 0 < x := by linarith
      change (2*(f x/x)+g x/x)/3 ≤ f (3*x)/(3*x)
      calc
        _ = (2*f x+g x)/(3*x) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (h x hx) (by positivity)
    linarith
  have he : LF = LG := le_antisymm
    (hcompare G F LG LF hg hf (fun x hx => by simpa only [add_comm] using hG x hx))
    (hcompare F G LF LG hf hg hF)
  refine ⟨he, fun x hx => ?_⟩
  have hx' : 0 < x := by linarith
  let X (n : ℕ) : ℝ := 3^n*x
  have hX : Filter.Tendsto X Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).atTop_mul_const hx'
  have hXlarge (n : ℕ) : (1/2 : ℝ) < X n := by
    have hpow : (1 : ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
    exact hx.trans_le (by simpa [X] using mul_le_mul_of_nonneg_right hpow hx'.le)
  have hXstep (n : ℕ) : X (n+1) = 3*X n := by simp [X,pow_succ]; ring
  have hstep (n : ℕ) : F (X n)/X n+G (X n)/X n ≤ F (X (n+1))/X (n+1)+G (X (n+1))/X (n+1) := by
    have h := add_le_add (hF (X n) (hXlarge n)) (hG (X n) (hXlarge n))
    have hn : 0 < X n := by linarith [hXlarge n]
    rw [hXstep]
    calc
      _ = (3*(F (X n)+G (X n)))/(3*X n) := by ring
      _ ≤ (F (3*X n)+G (3*X n))/(3*X n) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      _ = _ := by ring
  have hmono : Monotone (fun n => F (X n)/X n+G (X n)/X n) := monotone_nat_of_le_succ hstep
  have hlim : F x/x+G x/x ≤ LF+LG := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds ((hf.comp hX).add (hg.comp hX))
    intro n
    simpa [X] using hmono (Nat.zero_le n)
  have hsum : (F x+G x)/x ≤ LF+LG := by rwa [add_div]
  have hb := (div_le_iff₀ hx').mp hsum
  rw [← he] at hb
  linarith

/-- A common positive slope and the combined envelope produce two
individual affine envelopes whose offsets sum to at most one. -/
theorem rectangular_offsets_of_common_slope (F G : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hF : ∀ x > 0, L*x ≤ F x) (hG : ∀ x > 0, L*x ≤ G x)
    (hFi : ∀ x y, 0 < x → x ≤ y → F x+L*(y-x) ≤ F y)
    (hGi : ∀ x y, 0 < x → x ≤ y → G x+L*(y-x) ≤ G y)
    (hsum : ∀ x > 0, F x+G x ≤ L*(2*x+1)) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ c+d ≤ 1 ∧
      (∀ x > 0, F x ≤ L*(x+c)) ∧ (∀ x > 0, G x ≤ L*(x+d)) := by
  let U (x : ℝ) := F x/L-x
  let V (x : ℝ) := G x/L-x
  have hU (x : ℝ) (hx : 0 < x) : 0 ≤ U x := by
    exact sub_nonneg.mpr ((le_div_iff₀ hL).2 (by simpa [mul_comm] using hF x hx))
  have hV (x : ℝ) (hx : 0 < x) : 0 ≤ V x := by
    exact sub_nonneg.mpr ((le_div_iff₀ hL).2 (by simpa [mul_comm] using hG x hx))
  have hUV (x : ℝ) (hx : 0 < x) : U x+V x ≤ 1 := by
    have h := (div_le_iff₀ hL).2 (show F x+G x ≤ (2*x+1)*L by
      simpa [mul_comm] using hsum x hx)
    dsimp [U,V]
    rw [add_div] at h
    linarith
  have hUi (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : U x ≤ U y := by
    have h := div_le_div_of_nonneg_right (hFi x y hx hxy) hL.le
    rw [add_div, mul_comm L, mul_div_cancel_right₀ _ hL.ne'] at h
    dsimp [U]
    linarith
  have hVi (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : V x ≤ V y := by
    have h := div_le_div_of_nonneg_right (hGi x y hx hxy) hL.le
    rw [add_div, mul_comm L, mul_div_cancel_right₀ _ hL.ne'] at h
    dsimp [V]
    linarith
  let S := U '' Set.Ioi 0
  let T := V '' Set.Ioi 0
  have hSne : S.Nonempty := ⟨U 1, ⟨1,by simp,rfl⟩⟩
  have hTne : T.Nonempty := ⟨V 1, ⟨1,by simp,rfl⟩⟩
  have hST (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : U x+V y ≤ 1 :=
    (add_le_add (hUi x (max x y) hx (le_max_left _ _))
      (hVi y (max x y) hy (le_max_right _ _))).trans (hUV _ (hx.trans_le (le_max_left _ _)))
  have hSb : BddAbove S := ⟨1, by
    rintro _ ⟨x,hx,rfl⟩
    linarith [hUV x hx,hV x hx]⟩
  have hTb : BddAbove T := ⟨1, by
    rintro _ ⟨x,hx,rfl⟩
    linarith [hUV x hx,hU x hx]⟩
  have hsup : sSup S + sSup T ≤ 1 := by
    have h := csSup_le hSne (show ∀ z ∈ S, z ≤ 1-sSup T by
      rintro _ ⟨x,hx,rfl⟩
      have hh := csSup_le hTne (show ∀ z ∈ T, z ≤ 1-U x by
        rintro _ ⟨y,hy,rfl⟩
        linarith [hST x y hx hy])
      linarith)
    linarith
  refine ⟨sSup S,sSup T,(hU 1 zero_lt_one).trans (le_csSup hSb ⟨1,by simp,rfl⟩),
    (hV 1 zero_lt_one).trans (le_csSup hTb ⟨1,by simp,rfl⟩),hsup,?_,?_⟩
  · intro x hx
    have h := le_csSup hSb (show U x ∈ S from ⟨x,hx,rfl⟩)
    rw [mul_comm L]
    apply (div_le_iff₀ hL).1
    dsimp [U] at h
    linarith
  · intro x hx
    have h := le_csSup hTb (show V x ∈ T from ⟨x,hx,rfl⟩)
    rw [mul_comm L]
    apply (div_le_iff₀ hL).1
    dsimp [V] at h
    linarith

/-- A nonnegative, increasing, concave convolution profile
has a limiting slope, which is a lower bound on every forward secant. -/
theorem rectangular_concave_profile_slope (F : ℝ → ℝ)
    (hconc : ConcaveOn ℝ (Set.Ioi 0) F) (hmono : MonotoneOn F (Set.Ioi 0))
    (hpos : ∀ x > 0, 0 ≤ F x) :
    ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (fun x => F x/x) Filter.atTop (nhds L) ∧
      (∀ x y, 0 < x → x ≤ y → F x+L*(y-x) ≤ F y) ∧
      ∀ x > 0, L*x ≤ F x := by
  let D (x : ℝ) := slope F 1 (max 2 x)
  have hD : Antitone D := by
    intro x y hxy
    apply hconc.antitoneOn_slope_gt (by simp : (1 : ℝ) ∈ Set.Ioi 0)
    · have hx := le_max_left (2 : ℝ) x
      exact ⟨show 0 < max 2 x by linarith, show 1 < max 2 x by linarith⟩
    · have hy := le_max_left (2 : ℝ) y
      exact ⟨show 0 < max 2 y by linarith, show 1 < max 2 y by linarith⟩
    · exact max_le_max_left _ hxy
  have hDb : BddBelow (Set.range D) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x,rfl⟩
    have hh := le_max_left (2 : ℝ) x
    dsimp [D]
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono (by simp) (by change 0 < max 2 x; linarith)
      (by linarith))) (by linarith)
  let L := ⨅ x, D x
  have hlimD : Filter.Tendsto D Filter.atTop (nhds L) := tendsto_atTop_ciInf hD hDb
  have hinv (c : ℝ) : Filter.Tendsto (fun x : ℝ => c/x) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds 0)).const_mul c
  have hopen (c : ℝ) : Filter.Tendsto (fun x : ℝ => 1-c/x) Filter.atTop (nhds 1) := by
    simpa using (hinv c).const_sub 1
  have hlim : Filter.Tendsto (fun x => F x/x) Filter.atTop (nhds L) := by
    have hh := (hlimD.mul (hopen 1)).add (hinv (F 1))
    simp only [mul_one, add_zero] at hh
    apply hh.congr'
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with x hx
    have hx₀ : x ≠ 0 := by linarith
    have hx₁ : x-1 ≠ 0 := by linarith
    dsimp [D]
    rw [max_eq_right hx.le, slope_def_field]
    field_simp [hx₀, hx₁]
    ring
  have hL : 0 ≤ L := by
    apply ge_of_tendsto hlim
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (hpos x hx) hx.le
  have hsec (y : ℝ) : Filter.Tendsto (fun z => (F z-F y)/(z-y)) Filter.atTop (nhds L) := by
    have hh := (hlim.sub (hinv (F y))).div (hopen y) (by norm_num : (1 : ℝ) ≠ 0)
    simp only [sub_zero, div_one] at hh
    apply hh.congr'
    filter_upwards [Filter.eventually_gt_atTop (max 0 y)] with z hz
    have hz₀ : z ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hz).ne'
    have hzy : z-y ≠ 0 := by linarith [lt_of_le_of_lt (le_max_right 0 y) hz]
    change (F z/z-F y/z)/(1-y/z) = (F z-F y)/(z-y)
    field_simp [hz₀,hzy]
  have hinc (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : F x+L*(y-x) ≤ F y := by
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    have h : L ≤ (F y-F x)/(y-x) := by
      apply le_of_tendsto (hsec y)
      filter_upwards [Filter.eventually_gt_atTop y] with z hz
      exact hconc.slope_anti_adjacent hx (hx.trans (hlt.trans hz)) hlt hz
    have hh := (le_div_iff₀ (sub_pos.mpr hlt)).mp h
    linarith
  refine ⟨L,hL,hlim,hinc,?_⟩
  intro x hx
  by_contra! hbad
  have hL' : 0 < L := by
    by_contra! hn
    have he : L = 0 := le_antisymm hn hL
    simp [he,not_lt_of_ge (hpos x hx)] at hbad
  let z := (L*x-F x)/(2*L)
  have hz : 0 < z := div_pos (sub_pos.mpr hbad) (by positivity)
  have hF : 0 ≤ F x := hpos x hx
  have hzx : z ≤ x := (div_le_iff₀ (by positivity : 0 < 2*L)).2 (by nlinarith)
  have he : 2*L*z = L*x-F x := by
    dsimp [z]
    rw [mul_div_cancel₀ _ (by positivity : 2*L ≠ 0)]
  have hi := hinc z x hz hzx
  nlinarith only [hi,hpos z hz,he,hbad]

/-- Concavity and coupled tripling give the common increment slope
and both affine offset bounds for the unshifted profiles. -/
theorem rectangular_concave_profiles_affine (F G : ℝ → ℝ)
    (hFc : ConcaveOn ℝ (Set.Ioi 0) F) (hGc : ConcaveOn ℝ (Set.Ioi 0) G)
    (hFm : MonotoneOn F (Set.Ioi 0)) (hGm : MonotoneOn G (Set.Ioi 0))
    (hFl : ∀ x > 0, 0 < F x) (hGl : ∀ x > 0, 0 < G x)
    (hF : ∀ x > 0, 2*F x+G x ≤ F (3*x+1))
    (hG : ∀ x > 0, F x+2*G x ≤ G (3*x+1)) :
    ∃ L c d : ℝ, 0 < L ∧ 0 ≤ c ∧ 0 ≤ d ∧ c+d ≤ 1 ∧
      (∀ x > 0, F x ≤ L*(x+c)) ∧ (∀ x > 0, G x ≤ L*(x+d)) ∧
      (∀ x y, 0 < x → x ≤ y → F x+L*(y-x) ≤ F y) ∧
      (∀ x y, 0 < x → x ≤ y → G x+L*(y-x) ≤ G y) := by
  obtain ⟨LF,_,hlimF,hincF,hlowerF⟩ := rectangular_concave_profile_slope F hFc hFm (fun x hx => (hFl x hx).le)
  obtain ⟨LG,_,hlimG,hincG,hlowerG⟩ := rectangular_concave_profile_slope G hGc hGm (fun x hx => (hGl x hx).le)
  have hshift : Filter.Tendsto (fun x : ℝ => x-1/2) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro y
    filter_upwards [Filter.eventually_ge_atTop (y+1/2)] with x hx
    linarith
  have hfactor : Filter.Tendsto (fun x : ℝ => 1-(1/2)/x) Filter.atTop (nhds 1) := by
    simpa only [div_eq_mul_inv, one_mul, mul_zero, sub_zero] using
      ((tendsto_inv_atTop_zero : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop
        (nhds 0)).const_mul (2⁻¹)).const_sub 1
  have htranslate (H : ℝ → ℝ) (L : ℝ)
      (h : Filter.Tendsto (fun x => H x/x) Filter.atTop (nhds L)) :
      Filter.Tendsto (fun x => H (x-1/2)/x) Filter.atTop (nhds L) := by
    have hh := (h.comp hshift).mul hfactor
    rw [mul_one] at hh
    apply hh.congr'
    filter_upwards [Filter.eventually_gt_atTop (1/2 : ℝ)] with x hx
    change H (x-1/2)/(x-1/2)*(1-(1/2)/x) = H (x-1/2)/x
    rw [show 1-(1/2)/x = (x-1/2)/x by rw [sub_div, div_self (by linarith)]]
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by linarith : x-1/2 ≠ 0)]
  have harg (x : ℝ) : 3*(x-1/2)+1 = 3*x-1/2 := by ring
  obtain ⟨he,hbound⟩ := rectangular_common_slope_tripling
    (fun x => F (x-1/2)) (fun x => G (x-1/2)) LF LG (htranslate F LF hlimF)
    (htranslate G LG hlimG)
    (fun x hx => by simpa only [harg] using hF (x-1/2) (sub_pos.mpr hx))
    (fun x hx => by simpa only [harg] using hG (x-1/2) (sub_pos.mpr hx))
  subst LG
  have hsum (x : ℝ) (hx : 0 < x) : F x+G x ≤ LF*(2*x+1) := by
    have h := hbound (x+1/2) (by linarith)
    rw [add_sub_cancel_right] at h
    linarith
  have hLF' : 0 < LF := by
    linarith [hsum 1 one_pos,hFl 1 one_pos,hGl 1 one_pos]
  obtain ⟨c,d,hc,hd,hcd,hupF,hupG⟩ := rectangular_offsets_of_common_slope F G LF
    hLF' hlowerF hlowerG hincF hincG hsum
  exact ⟨LF,c,d,hLF',hc,hd,hcd,hupF,hupG,hincF,hincG⟩

/-- Powered one-variable profiles for opposite orientations provide
the two coordinate growth bounds of a homogeneous convolution. -/
theorem rectangular_ratio_of_affine_profiles
    (g : ℝ → ℝ → ℝ) (F G : ℝ → ℝ) (p q c d LF LG : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hposF : ∀ x > 0, 0 < F x) (hposG : ∀ x > 0, 0 < G x)
    (hupF : ∀ x > 0, F x ≤ LF*(x+c)) (hupG : ∀ x > 0, G x ≤ LG*(x+d))
    (hincF : ∀ x y, 0 < x → x ≤ y → F x+LF*(y-x) ≤ F y)
    (hincG : ∀ x y, 0 < x → x ≤ y → G x+LG*(y-x) ≤ G y)
    (hrepF : ∀ r s, 0 < r → 0 < s → g r s = r*(F (s/r))^p)
    (hrepG : ∀ r s, 0 < r → 0 < s → g r s = s*(G (r/s))^q) :
    ∀ t > 0, p/(1+c*t) + q*t/(t+d) ≤ 1 := by
  have growth (H : ℝ → ℝ) (e c L a b h : ℝ)
      (he : 0 ≤ e) (hc : 0 ≤ c) (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
      (hpos : ∀ x > 0, 0 < H x) (hup : ∀ x > 0, H x ≤ L*(x+c))
      (hinc : ∀ x y, 0 < x → x ≤ y → H x+L*(y-x) ≤ H y) :
      (a*(H (b/a))^e) * (1+h*b/(b+c*a))^e ≤ a*(H ((1+h)*b/a))^e := by
    have hx : 0 < b/a := div_pos hb ha
    have hy : 0 ≤ h*b/a := by positivity
    have hi := hinc (b/a) (b/a+h*b/a) hx (by linarith)
    rw [add_sub_cancel_left] at hi
    have hin := rectangular_power_growth_of_affine H L c e (b/a) (h*b/a)
      (hpos _ hx).le hc he hx hy (hup _ hx) hi
    have he₁ : b/a+h*b/a = (1+h)*b/a := by ring
    have hden : 0 < b+c*a := by positivity
    have hxden : 0 < b/a+c := by positivity
    have he₂ : (h*b/a)/(b/a+c) = h*b/(b+c*a) := by
      field_simp [ha.ne',hden.ne',hxden.ne']
    rw [he₁,he₂] at hin
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hin ha.le
  apply rectangular_ratio_of_coordinate_growth g p q c d hc
  · intro r s hr hs
    rw [hrepF r s hr hs]
    exact mul_pos hr (Real.rpow_pos_of_pos (hposF _ (div_pos hs hr)) _)
  · intro k r s hk hr hs
    rw [hrepF _ _ (mul_pos hk hr) (mul_pos hk hs), hrepF r s hr hs,
      mul_div_mul_left _ _ hk.ne', mul_assoc]
  · intro r s h hr hs hh
    rw [hrepG r s hr hs, hrepG _ _ (by positivity) hs]
    exact growth G q d LG s r h hq hd hs hr hh hposG hupG hincG
  · intro r s h hr hs hh
    rw [hrepF r s hr hs, hrepF _ _ hr (by positivity)]
    exact growth F p c LF r s h hp hc hr hs hh hposF hupF hincF


/-- Monotonicity and midpoint concavity on positive lengths imply
concavity for arbitrary real mixture weights. -/
theorem rectangular_concave_of_midpoint (F : ℝ → ℝ)
    (hmono : MonotoneOn F (Set.Ioi 0))
    (hmid : ∀ x y, 0 < x → 0 < y → (F x+F y)/2 ≤ F ((x+y)/2)) :
    ConcaveOn ℝ (Set.Ioi 0) F := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 < x at hx
  change 0 < y at hy
  change a*F x+b*F y ≤ F (a*x+b*y)
  let X (t : ℝ) := (1-t)*x+t*y
  let D (t : ℝ) := (1-t)*F x+t*F y-F (X t)
  have hXlo (t : ℝ) (ht : t ∈ Set.Icc 0 1) : min x y ≤ X t := by
    dsimp [X]
    calc
      min x y = (1-t)*min x y+t*min x y := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.1)
  have hX (t : ℝ) (ht : t ∈ Set.Icc 0 1) : 0 < X t :=
    (lt_min hx hy).trans_le (hXlo t ht)
  have hDmid (u v : ℝ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
      D ((u+v)/2) ≤ (D u+D v)/2 := by
    have h := hmid (X u) (X v) (hX u hu) (hX v hv)
    have he : X ((u+v)/2) = (X u+X v)/2 := by dsimp [X]; ring
    dsimp only [D]
    rw [he]
    linarith only [h]
  have hzero : D 0 = 0 := by simp [D,X]
  have hone : D 1 = 0 := by simp [D,X]
  let S := D '' Set.Icc 0 1
  have hne : S.Nonempty := ⟨D 0,⟨0,by simp,rfl⟩⟩
  have hbd : BddAbove S := by
    refine ⟨max (F x) (F y)-F (min x y), ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have hF := hmono (lt_min hx hy) (hX t ht) (hXlo t ht)
    have hchord : (1-t)*F x+t*F y ≤ max (F x) (F y) := by
      calc
        _ ≤ (1-t)*max (F x) (F y)+t*max (F x) (F y) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
        _ = _ := by ring
    exact sub_le_sub hchord hF
  have hsup : sSup S ≤ sSup S/2 := by
    apply csSup_le hne
    rintro _ ⟨t,ht,rfl⟩
    rcases le_or_gt t (1/2 : ℝ) with h | h
    · have hv : 2*t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [ht.1],by linarith⟩
      have hhalf := hDmid 0 (2*t) (by simp) hv
      rw [show (0+2*t)/2 = t by ring,hzero,zero_add] at hhalf
      exact hhalf.trans (div_le_div_of_nonneg_right (le_csSup hbd ⟨_,hv,rfl⟩) (by norm_num))
    · have hv : 2*t-1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith,by linarith [ht.2]⟩
      have hhalf := hDmid 1 (2*t-1) (by simp) hv
      rw [show (1+(2*t-1))/2 = t by ring,hone,zero_add] at hhalf
      exact hhalf.trans (div_le_div_of_nonneg_right (le_csSup hbd ⟨_,hv,rfl⟩) (by norm_num))
  have hDb : D b ≤ sSup S := le_csSup hbd ⟨b,⟨hb,by linarith⟩,rfl⟩
  have hDb' : D b ≤ 0 := by linarith
  have hea : 1-b = a := by linarith
  simpa only [D,X,hea,sub_nonpos] using hDb'


/-- The change of coordinates in the two-sector convolution splitting
combines the two inputs and removes the highest coefficient of the second. -/
noncomputable def convolutionSplitPlus {R : Type*} [CommRing R] (a b : Polynomial R) : Polynomial R :=
  a+b*Polynomial.X

noncomputable def convolutionSplitMinus {R : Type*} [CommRing R] (e : ℕ) (b : Polynomial R) : Polynomial R :=
  b-Polynomial.C (b.coeff e)*Polynomial.X^e

theorem convolutionSplit_top {R : Type*} [CommRing R] (e : ℕ)
    (a b : Polynomial R) (ha : a.natDegree ≤ e) :
    (convolutionSplitPlus a b).coeff (e+1) = b.coeff e := by
  rw [convolutionSplitPlus, Polynomial.coeff_add, Polynomial.coeff_mul_X,
    Polynomial.coeff_eq_zero_of_natDegree_lt (ha.trans_lt (Nat.lt_succ_self e)), zero_add]


/-- The original polynomial pair is recovered from the split coordinates. -/
theorem convolutionSplit_reconstruct {R : Type*} [CommRing R] (e : ℕ)
    (a b : Polynomial R) (ha : a.natDegree ≤ e) :
    let p := convolutionSplitPlus a b
    let h := convolutionSplitMinus e b
    let b' := h+Polynomial.C (p.coeff (e+1))*Polynomial.X^e
    b' = b ∧ p-b'*Polynomial.X = a := by
  dsimp only
  rw [convolutionSplit_top e a b ha]
  constructor <;> simp only [convolutionSplitPlus, convolutionSplitMinus] <;> ring

/-- In the split coordinates, multiplication by the shared input is
diagonal except for an upper-to-lower correction. This is the coefficient
identity underlying the two-sector degeneration. -/
theorem convolutionSplit_mul {R : Type*} [CommRing R] (d e : ℕ)
    (f a b : Polynomial R) (hf : f.natDegree ≤ d) (hb : b.natDegree ≤ e) :
    convolutionSplitPlus (f*a) (f*b) = f*convolutionSplitPlus a b ∧
      convolutionSplitMinus (d+e) (f*b) = f*convolutionSplitMinus e b +
        Polynomial.C (b.coeff e)*Polynomial.X^e * convolutionSplitMinus d f := by
  constructor
  · unfold convolutionSplitPlus
    ring
  · unfold convolutionSplitMinus
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hf hb, Polynomial.C_mul, pow_add]
    ring

/-- Every pair with the split degree limits comes from a pair of the
original degree. The zero polynomials are included in both coordinates. -/
theorem convolutionSplit_surjective {R : Type*} [CommRing R] (e : ℕ) (he : 0 < e)
    (p h : Polynomial R) (hp : p.natDegree ≤ e+1) (hh : h.natDegree ≤ e-1) :
    ∃ a b : Polynomial R, a.natDegree ≤ e ∧ b.natDegree ≤ e ∧
      convolutionSplitPlus a b = p ∧ convolutionSplitMinus e b = h := by
  let b := h+Polynomial.C (p.coeff (e+1))*Polynomial.X^e
  let a := p-b*Polynomial.X
  have hb : b.natDegree ≤ e := Polynomial.natDegree_add_le_of_degree_le
    (hh.trans (Nat.sub_le _ _)) (Polynomial.natDegree_C_mul_X_pow_le _ _)
  have hc : b.coeff e = p.coeff (e+1) := by
    have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt
      (hh.trans_lt (by omega : e-1 < e))
    simp [b,hzero]
  refine ⟨a,b,?_,hb,?_,?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hbX : (b*Polynomial.X).natDegree ≤ e+1 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add hb Polynomial.natDegree_X_le)
    by_cases hen : n = e+1
    · rw [hen]
      simp [a, Polynomial.coeff_mul_X, hc]
    · have hlt : e+1 < n := by omega
      simp [a, Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hbX.trans_lt hlt)]
  · simp [convolutionSplitPlus,a]
  · simp [convolutionSplitMinus,hc,b]

/-- Rescaling the lower input and output leaves the off-diagonal term
with a factor of the degeneration parameter. The formula at parameter
zero is the pair of independent products with the shared first input. -/
theorem convolutionSplit_scaled {R : Type*} [Field R] (d e : ℕ) (he : 0 < e)
    (f p h : Polynomial R) (hf : f.natDegree ≤ d)
    (hp : p.natDegree ≤ e+1) (hh : h.natDegree ≤ e-1)
    (u : R) (hu : u ≠ 0) :
    let b := Polynomial.C u⁻¹*h + Polynomial.C (p.coeff (e+1))*Polynomial.X^e
    let a := p-b*Polynomial.X
    a.natDegree ≤ e ∧ b.natDegree ≤ e ∧
      convolutionSplitPlus (f*a) (f*b) = f*p ∧
      Polynomial.C u*convolutionSplitMinus (d+e) (f*b) = f*h +
        Polynomial.C u*Polynomial.C (p.coeff (e+1))*Polynomial.X^e*convolutionSplitMinus d f := by
  let h' := Polynomial.C u⁻¹*h
  have hh' : h'.natDegree ≤ e-1 := (Polynomial.natDegree_C_mul_le _ _).trans hh
  obtain ⟨a,b,ha,hb,hp',hs'⟩ := convolutionSplit_surjective e he p h' hp hh'
  obtain ⟨heB,heA⟩ := convolutionSplit_reconstruct e a b ha
  rw [hp',hs'] at heB heA
  dsimp only at heB heA ⊢
  rw [heB] at heA
  rw [show Polynomial.C u⁻¹*h + Polynomial.C (p.coeff (e+1))*Polynomial.X^e = b from heB, heA]
  refine ⟨ha,hb,?_,?_⟩
  · rw [(convolutionSplit_mul d e f a b hf hb).1,hp']
  · rw [(convolutionSplit_mul d e f a b hf hb).2,hs',
      ← convolutionSplit_top e a b ha,hp']
    have hc : Polynomial.C u * Polynomial.C u⁻¹ = (1 : Polynomial R) := by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hu, Polynomial.C_1]
    calc
      _ = f*(Polynomial.C u * Polynomial.C u⁻¹)*h +
          Polynomial.C u*Polynomial.C (p.coeff (e+1))*Polynomial.X^e*convolutionSplitMinus d f := by
        dsimp [h']
        ring
      _ = _ := by rw [hc,mul_one]

/-- Sector labels for the second input and the output of the three-sector
splitting. Here (r,s) are the largest local indices, so the short
convolutions have input lengths (r+1,s+1). -/
def convolutionInputSector (r s y : ℕ) : Fin 3 :=
  if y < s+1 then 0 else if y < 2*s+r+2 then 1 else 2

def convolutionOutputSector (r s z : ℕ) : Fin 3 :=
  if z < s+r+1 then 0 else if z < 2*s+r+2 then 1 else 2

theorem convolution_outer_sector_stays (r s x y : ℕ) (hx : x ≤ r)
    (h : convolutionInputSector r s y ≠ 1) :
    convolutionOutputSector r s (x+y) = convolutionInputSector r s y := by
  unfold convolutionInputSector convolutionOutputSector at *
  split_ifs at * <;> simp_all <;> omega

/-- Polynomial coefficient obtained by rescaling the middle second input
and middle output by reciprocal factors. A nonzero off-sector
coefficient always carries one positive power of the parameter. -/
noncomputable def convolutionThreeSectorCoeff {R : Type*} [CommRing R]
    (r s x y z : ℕ) : Polynomial R :=
  if x+y = z then
    if convolutionInputSector r s y = convolutionOutputSector r s z then 1 else Polynomial.X
  else 0

theorem convolutionThreeSector_eval {R : Type*} [Field R]
    (r s x y z : ℕ) (hx : x ≤ r) (u : R) (hu : u ≠ 0) :
    (convolutionThreeSectorCoeff (R := R) r s x y z).eval u =
      (if x+y = z then 1 else 0) *
      (if convolutionInputSector r s y = 1 then u else 1) *
      (if convolutionOutputSector r s z = 1 then u⁻¹ else 1) := by
  by_cases hz : x+y = z
  · subst z
    by_cases hy : convolutionInputSector r s y = 1
    · by_cases ho : convolutionOutputSector r s (x+y) = 1
      · simp [convolutionThreeSectorCoeff,hy,ho,hu]
      · simp [convolutionThreeSectorCoeff,hy,ho,Ne.symm ho]
    · have hm := convolution_outer_sector_stays r s x y hx hy
      simp [convolutionThreeSectorCoeff,hm,hy]
  · simp [convolutionThreeSectorCoeff,hz]

theorem convolutionThreeSector_degree {R : Type*} [CommRing R] (r s x y z : ℕ) :
    (convolutionThreeSectorCoeff (R := R) r s x y z).natDegree ≤ 1 := by
  unfold convolutionThreeSectorCoeff
  split_ifs <;> simp [Polynomial.natDegree_X_le]

theorem convolutionThreeSector_constant {R : Type*} [CommRing R] (r s x y z : ℕ) :
    (convolutionThreeSectorCoeff (R := R) r s x y z).coeff 0 =
      if x+y = z ∧ convolutionInputSector r s y = convolutionOutputSector r s z
      then 1 else 0 := by
  by_cases hz : x+y = z
  · by_cases h : convolutionInputSector r s y = convolutionOutputSector r s z
    · simp [convolutionThreeSectorCoeff,hz,h]
    · simp [convolutionThreeSectorCoeff,hz,h]
  · simp [convolutionThreeSectorCoeff,hz]




/-- A finite Fourier average detects equality of sums of two sector
labels. The modulus is twice the number of sectors, so congruence
of the two sums implies equality. -/
theorem sharedLeg_fourier_filter {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (g h u v : Fin M) :
    (∑ l ∈ Finset.range (2*M),
      ζ ^ ((l : ℤ)*(g.val : ℤ)) * ζ ^ ((l : ℤ)*((u.val : ℤ)-h.val)) *
        (((2*M : ℕ) : K)⁻¹ * ζ ^ (-(l : ℤ)*(v.val : ℤ)))) =
      if g.val+u.val = h.val+v.val then 1 else 0 := by
  have hN : ((2*M : ℕ) : K) ≠ 0 := by exact_mod_cast (show 2*M ≠ 0 by omega)
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  let D : ℤ := (g.val : ℤ)+u.val-h.val-v.val
  have he : D = 0 ↔ g.val+u.val = h.val+v.val := by
    dsimp [D]
    omega
  calc
    _ = ((2*M : ℕ) : K)⁻¹ * ∑ l ∈ Finset.range (2*M), (ζ^D)^l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [mul_left_comm _ _ (ζ ^ (-(l : ℤ)*(v.val : ℤ))), ← mul_assoc]
      rw [← zpow_add₀ hz, mul_assoc, ← zpow_add₀ hz, ← zpow_natCast, ← zpow_mul]
      congr 2
      dsimp [D]
      ring
    _ = _ := by
      by_cases hd : D = 0
      · rw [if_pos (he.mp hd)]
        simp only [hd,zpow_zero,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
          inv_mul_cancel₀ hN]
      · rw [if_neg (fun e => hd (he.mpr e))]
        have hn : ζ^D ≠ 1 := by
          intro heq
          have hdvd := (hζ.zpow_eq_one_iff_dvd D).mp heq
          have hlo : -(2*(M : ℤ)) < D := by
            dsimp [D]
            have hh := h.isLt
            have hv := v.isLt
            omega
          have hhi : D < 2*(M : ℤ) := by
            dsimp [D]
            have hg := g.isLt
            have hu := u.isLt
            omega
          have hlt : D.natAbs < ((2*M : ℕ) : ℤ).natAbs := by omega
          exact hd (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt)
        have hpow : (ζ^D)^(2*M) = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm D, zpow_mul, hζ.zpow_eq_one, one_zpow]
        have hsum : ∑ l ∈ Finset.range (2*M), (ζ^D)^l = 0 := by
          apply eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr (Ne.symm hn))
          rw [mul_neg_geom_sum,hpow,sub_self]
        rw [hsum,mul_zero]

/-- Once the Fourier filter imposes equality of sums, the total
degeneration weight is a nonnegative square. -/
theorem sharedLeg_weight_eq_square {M : ℕ} (g h u v : Fin M)
    (he : g.val+u.val = h.val+v.val) :
    (g.val : ℤ)^2 + (2*(h.val : ℤ)*u.val-(h.val : ℤ)^2) -
      2*(h.val : ℤ)*v.val = ((g.val : ℤ)-h.val)^2 := by
  have hbal : (g.val : ℤ)+u.val = h.val+v.val := by exact_mod_cast he
  linear_combination (2*(h.val : ℤ))*hbal

noncomputable def sharedLeg_separationCoeff {K : Type*} [CommRing K]
    {M : ℕ} (μ : K) (g h u v : Fin M) : Polynomial K :=
  if g.val+u.val = h.val+v.val then
    Polynomial.C μ * Polynomial.X ^ (((g.val : ℤ)-h.val)^2).toNat
  else 0

/-- The constant coefficient keeps only the intended sector and equal
indices on the two dot-product legs. -/
theorem sharedLeg_separation_constant {K : Type*} [CommRing K]
    {M : ℕ} (μ : K) (g h u v : Fin M) :
    (sharedLeg_separationCoeff μ g h u v).coeff 0 =
      if g = h ∧ u = v then μ else 0 := by
  by_cases he : g.val+u.val = h.val+v.val
  · rw [sharedLeg_separationCoeff, if_pos he, Polynomial.coeff_C_mul_X_pow]
    have hz : (((g.val : ℤ)-h.val)^2).toNat = 0 ↔ g = h ∧ u = v := by
      constructor
      · intro hzero
        have hs : ((g.val : ℤ)-h.val)^2 = 0 := by
          have hcast := Int.toNat_of_nonneg (sq_nonneg ((g.val : ℤ)-h.val))
          rw [hzero, Int.natCast_zero] at hcast
          exact hcast.symm
        have hgh : (g.val : ℤ) = h.val := by nlinarith
        have huv : u.val = v.val := by omega
        exact ⟨Fin.ext (by exact_mod_cast hgh),Fin.ext huv⟩
      · rintro ⟨rfl,rfl⟩
        simp
    simp only [show (0 = (((g.val : ℤ)-h.val)^2).toNat) ↔ (g = h ∧ u = v) from eq_comm.trans hz]
  · have hn : ¬ (g = h ∧ u = v) := by rintro ⟨rfl,rfl⟩; exact he rfl
    simp [sharedLeg_separationCoeff,he,hn]

/-- At a nonzero parameter the polynomial coefficient is obtained
by summing the independently rescaled Fourier copies. -/
theorem sharedLeg_separation_eval {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (μ t : K) (ht : t ≠ 0) (g h u v : Fin M) :
    (sharedLeg_separationCoeff μ g h u v).eval t =
      ∑ l ∈ Finset.range (2*M),
        (ζ^((l : ℤ)*g.val) * t^((g.val : ℤ)^2)) *
        (ζ^((l : ℤ)*((u.val : ℤ)-h.val)) * t^(2*(h.val : ℤ)*u.val-(h.val : ℤ)^2)) *
        (((2*M : ℕ) : K)⁻¹ * ζ^(-(l : ℤ)*v.val) * t^(-(2*(h.val : ℤ)*v.val))) * μ := by
  let scale := t^((g.val : ℤ)^2) * t^(2*(h.val : ℤ)*u.val-(h.val : ℤ)^2) * t^(-(2*(h.val : ℤ)*v.val))
  calc
    _ = (if g.val+u.val = h.val+v.val then 1 else 0) * (scale*μ) := by
      by_cases he : g.val+u.val = h.val+v.val
      · have hweight := sharedLeg_weight_eq_square g h u v he
        simp only [sharedLeg_separationCoeff, he, ite_true, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_mul]
        dsimp only [scale]
        rw [← zpow_add₀ ht, ← zpow_add₀ ht, ← sub_eq_add_neg, hweight,
          ← zpow_natCast, Int.toNat_of_nonneg (sq_nonneg _), mul_comm]
      · simp [sharedLeg_separationCoeff, he]
    _ = _ := by
      rw [← sharedLeg_fourier_filter M hM ζ hζ g h u v, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      dsimp only [scale]
      ring

/-- Polynomial overhead disappears when comparing all positive powers. -/
theorem le_of_pow_le_polynomial_mul_pow (A B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (k : ℕ)
    (h : ∀ n : ℕ, A^n ≤ C*((n : ℝ)+1)^k*B^n) : A ≤ B := by
  by_contra! hbad
  rcases hB.eq_or_lt with hzero | hpos
  · exact (not_le_of_gt (by simpa [← hzero] using hbad : 0 < A)) (by simpa [← hzero] using h 1)
  let r := A/B
  have hr : 1 < r := (one_lt_div hpos).2 hbad
  have hr' : 0 < r := zero_lt_one.trans hr
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt k hr).const_mul (C*(2 : ℝ)^k)
  rw [mul_zero] at hlim
  have hh : (1 : ℝ) ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hbase : r^n ≤ C*((n : ℝ)+1)^k := by
      dsimp [r]
      rw [div_pow]
      exact (div_le_iff₀ (pow_pos hpos _)).2 (h n)
    have hbin : ((n : ℝ)+1)^k ≤ (2 : ℝ)^k*(n : ℝ)^k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hh := hbase.trans (mul_le_mul_of_nonneg_left hbin hC)
    change 1 ≤ C*2^k*((n : ℝ)^k/r^n)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hr' _)).2
    simpa only [one_mul, mul_assoc] using hh
  norm_num at hh

/-- The multiplicity of each letter in a word, viewed as a bounded
integer for the finite count-vector space. -/
def sectorWordCounts {L : Type*} [DecidableEq L] {n : ℕ}
    (w : Fin n → L) (a : L) : Fin (n+1) :=
  ⟨(Finset.univ.filter fun i => w i = a).card,
    Nat.lt_succ_of_le (by
      simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => w i = a)))⟩

/-- Grouping a word product by letters gives the product of powers
specified by its count vector. -/
theorem sectorWord_prod_of_counts {L R : Type*} [Fintype L] [DecidableEq L]
    [CommMonoid R] {n : ℕ} (w : Fin n → L) (a : L → R) :
    (∏ i, a (w i)) = ∏ l, a l ^ (sectorWordCounts w l).val := by
  rw [← Finset.prod_fiberwise' Finset.univ w a]
  simp [sectorWordCounts]

/-- If each multiplicity class has bounded total weight, summing the
classes and removing the polynomial overhead bounds the sum of weights. -/
theorem sectorWord_sum_le_of_fiber_bound {L : Type*} [Fintype L] [DecidableEq L]
    (a : L → ℝ) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (m : L → Fin (n+1)),
      ((Finset.univ.filter fun w : Fin n → L => sectorWordCounts w = m).card : ℝ) *
        (∏ l, a l ^ (m l).val) ≤ C*B^n) :
    (∑ l, a l) ≤ B := by
  classical
  apply le_of_pow_le_polynomial_mul_pow _ B C hB hC (Fintype.card L)
  intro n
  calc
    _ = ∑ w : Fin n → L, ∏ i, a (w i) := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) l => a l)]
      simp
    _ = ∑ m : L → Fin (n+1), ∑ w ∈ Finset.univ.filter (fun w => sectorWordCounts w = m),
        ∏ i, a (w i) := (Finset.sum_fiberwise Finset.univ sectorWordCounts (fun w : Fin n → L => ∏ i, a (w i))).symm
    _ ≤ ∑ _m : L → Fin (n+1), C*B^n := by
      apply Finset.sum_le_sum
      intro m _
      calc
        _ = ∑ _w ∈ Finset.univ.filter (fun w => sectorWordCounts w = m),
            ∏ l, a l ^ (m l).val := by
          apply Finset.sum_congr rfl
          intro w hw
          rw [sectorWord_prod_of_counts,(Finset.mem_filter.mp hw).2]
        _ ≤ C*B^n := by simpa only [Finset.sum_const,nsmul_eq_mul] using h n m
    _ = _ := by simp [Nat.cast_pow, mul_assoc, mul_left_comm, mul_comm]

/-- The class inequality from a shared-leg separation implies the
power-sum inequality for its sector values. Empty classes contribute zero. -/
theorem sectorWord_power_sum_of_separation {L : Type*} [Fintype L] [DecidableEq L]
    (value : L → ℝ) (parent p : ℝ) (hv : ∀ l, 0 ≤ value l)
    (hparent : 0 ≤ parent) (hp : 0 < p)
    (h : ∀ (n : ℕ) (m : L → Fin (n+1)),
      let M : ℝ := (Finset.univ.filter fun w : Fin n → L => sectorWordCounts w = m).card
      M^(1+p) * (∏ l, value l ^ (m l).val) ≤ 2*M*parent^n) :
    (∑ l, (value l)^(1/p)) ≤ parent^(1/p) := by
  apply sectorWord_sum_le_of_fiber_bound _ _ ((2 : ℝ)^(1/p))
    (Real.rpow_nonneg hparent _) (by positivity)
  intro n m
  let M : ℝ := (Finset.univ.filter fun w : Fin n → L => sectorWordCounts w = m).card
  have hM : 0 ≤ M := by positivity
  change M*(∏ l, ((value l)^(1/p)) ^ (m l).val) ≤ (2 : ℝ)^(1/p)*(parent^(1/p))^n
  rcases hM.eq_or_lt with he | hM'
  · rw [← he,zero_mul]
    positivity
  have hh := h n m
  change M^(1+p)*(∏ l, value l ^ (m l).val) ≤ 2*M*parent^n at hh
  rw [Real.rpow_add hM',Real.rpow_one,mul_assoc,mul_comm (2 : ℝ) M,mul_assoc] at hh
  have hcancel := le_of_mul_le_mul_left hh hM'
  have hprod : 0 ≤ ∏ l, value l ^ (m l).val := Finset.prod_nonneg (fun l _ => pow_nonneg (hv l) _)
  have hmPow : 0 ≤ M^p := Real.rpow_nonneg hM _
  have hpow := Real.rpow_le_rpow (mul_nonneg hmPow hprod) hcancel (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow hmPow hprod,
    Real.mul_rpow (by positivity) (pow_nonneg hparent _), ← Real.rpow_mul hM] at hpow
  have hep : p*(1/p) = 1 := by field_simp [hp.ne']
  rw [hep,Real.rpow_one, ← Real.rpow_natCast_mul hparent,
    mul_comm (n : ℝ), Real.rpow_mul_natCast hparent] at hpow
  rw [← Real.finsetProd_rpow _ _ (fun l _ => pow_nonneg (hv l) _) _] at hpow
  simp_rw [← Real.rpow_natCast_mul (hv _), mul_comm (_ : ℝ) (1/p), Real.rpow_mul_natCast (hv _)] at hpow
  exact hpow

/-- Words in a specified multiplicity class can index both unshared
legs of a tensor power. A nonzero coefficient uses the same word on
both legs, and within that word factors coordinate by coordinate. -/
theorem sectorWord_matched_power {K L X Y Z : Type*} [CommRing K]
    [Fintype L] [DecidableEq L] {n : ℕ} (m : L → Fin (n+1))
    (T : L → X → Y → Z → K) (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z)
    (a b : {w : Fin n → L // sectorWordCounts w = m}) :
    (∏ i, if a.val i = b.val i then T (a.val i) (x i) (y i) (z i) else 0) =
      if a = b then ∏ i, T (a.val i) (x i) (y i) (z i) else 0 := by
  by_cases h : a = b
  · subst b
    simp
  · have hd : ∃ i, a.val i ≠ b.val i := by
      by_contra hn
      push Not at hn
      exact h (Subtype.ext (funext hn))
    obtain ⟨i,hi⟩ := hd
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The separation coefficient has degree at most the squared distance
between the extreme sector labels. -/
theorem sharedLeg_separation_degree {K : Type*} [CommRing K] {M : ℕ}
    (μ : K) (g h u v : Fin M) :
    (sharedLeg_separationCoeff μ g h u v).natDegree ≤ (M-1)^2 := by
  unfold sharedLeg_separationCoeff
  split
  · refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have hg := g.isLt
    have hh := h.isLt
    have hdiff : |(g.val : ℤ)-h.val| ≤ ((M-1 : ℕ) : ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs, ← Nat.cast_pow] at hs
    exact_mod_cast (show ((((g.val : ℤ)-h.val)^2).toNat : ℤ) ≤ (((M-1)^2 : ℕ) : ℤ) by
      rw [Int.toNat_of_nonneg (sq_nonneg _)]
      exact hs)
  · simp


/-- A finite trilinear restriction is specified by one coefficient map
on each leg. -/
def FiniteTensorRestriction {K X Y Z U V W : Type*} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (S : U → V → W → K) : Prop :=
  ∃ (A : X → U → K) (B : Y → V → K) (C : Z → W → K),
    ∀ u v w, S u v w = ∑ x, ∑ y, ∑ z, T x y z * A x u * B y v * C z w

/-- The direct sum of copies is supported on matching copy labels. -/
def finiteTensorCopies {K X Y Z L : Type*} [Zero K] [DecidableEq L]
    (T : X → Y → Z → K) : (L × X) → (L × Y) → (L × Z) → K :=
  fun x y z => if x.1 = y.1 ∧ x.1 = z.1 then T x.2 y.2 z.2 else 0

/-- A weighted sum of restrictions is a restriction of the direct sum.
The weight on each summand is absorbed into its first leg. -/
theorem finiteTensorCopies_restrict_sum {K X Y Z U V W L : Type*} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [DecidableEq L]
    (T : X → Y → Z → K) (S : L → U → V → W → K) (c : L → K)
    (hS : ∀ l, FiniteTensorRestriction T (S l)) :
    FiniteTensorRestriction (finiteTensorCopies (L := L) T) (fun u v w => ∑ l, c l*S l u v w) := by
  choose A B C h using hS
  refine ⟨fun x u => c x.1*A x.1 x.2 u, fun y v => B y.1 y.2 v,
    fun z w => C z.1 z.2 w, ?_⟩
  intro u v w
  simp only [Fintype.sum_prod_type, finiteTensorCopies]
  apply Finset.sum_congr rfl
  intro l _
  rw [h l]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_eq_single l]
  · apply Finset.sum_congr rfl
    intro y _
    rw [Fintype.sum_eq_single l]
    · apply Finset.sum_congr rfl
      intro z _
      simp only [and_self, ite_true]
      ac_rfl
    · intro z hz
      simp [Ne.symm hz]
  · intro y hy
    simp [Ne.symm hy]

/-- Interpolation turns a coefficient of a polynomial family into an
exact restriction of finitely many copies. The restriction hypothesis
is required only at the chosen interpolation nodes. -/
theorem finiteTensor_restrict_interpolated {K X Y Z U V W L : Type*} [Field K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [DecidableEq L]
    (T : X → Y → Z → K) (P : U → V → W → Polynomial K)
    (node : L → K) (hn : Function.Injective node)
    (hdeg : ∀ u v w, (P u v w).degree < Fintype.card L)
    (hP : ∀ l, FiniteTensorRestriction T (fun u v w => (P u v w).eval (node l)))
    (d : ℕ) :
    FiniteTensorRestriction (finiteTensorCopies (L := L) T) (fun u v w => (P u v w).coeff d) := by
  have hh := finiteTensorCopies_restrict_sum T
    (fun l u v w => (P u v w).eval (node l))
    (fun l => (Lagrange.basis Finset.univ node l).coeff d) hP
  have he : (fun u v w => (P u v w).coeff d) =
      fun u v w => ∑ l, (Lagrange.basis Finset.univ node l).coeff d*(P u v w).eval (node l) := by
    funext u v w
    have hi : P u v w = Lagrange.interpolate Finset.univ node (fun l => (P u v w).eval (node l)) :=
      Lagrange.eq_interpolate hn.injOn (by simpa using hdeg u v w)
    have hc := congrArg (fun p : Polynomial K => p.coeff d) hi
    rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hc
    simp only [Polynomial.coeff_C_mul] at hc
    exact hc.trans (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))
  rwa [he]

/-- Restrictions can be tensor-powered coordinatewise. -/
theorem finiteTensor_restrict_power {K X Y Z U V W : Type*} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) (S : U → V → W → K) (h : FiniteTensorRestriction T S) (n : ℕ) :
    FiniteTensorRestriction (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) =>
      ∏ i, T (x i) (y i) (z i))
      (fun (u : Fin n → U) (v : Fin n → V) (w : Fin n → W) => ∏ i, S (u i) (v i) (w i)) := by
  obtain ⟨A,B,C,hS⟩ := h
  refine ⟨fun x u => ∏ i, A (x i) (u i), fun y v => ∏ i, B (y i) (v i),
    fun z w => ∏ i, C (z i) (w i), ?_⟩
  intro u v w
  simp_rw [hS, Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

/-- A degree-D degeneration costs at most nD+1 copies when converted
to an exact restriction of the nth tensor power. -/
theorem finiteTensor_restrict_degeneration_power {K X Y Z U V W : Type*}
    [Field K] [CharZero K] [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) (P : U → V → W → Polynomial K) (D n : ℕ)
    (hdeg : ∀ u v w, (P u v w).natDegree ≤ D)
    (hP : ∀ t : K, t ≠ 0 → FiniteTensorRestriction T (fun u v w => (P u v w).eval t)) :
    FiniteTensorRestriction (finiteTensorCopies (L := Fin (n*D+1))
      (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) => ∏ i, T (x i) (y i) (z i)))
      (fun (u : Fin n → U) (v : Fin n → V) (w : Fin n → W) => ∏ i, (P (u i) (v i) (w i)).eval 0) := by
  let Q (u : Fin n → U) (v : Fin n → V) (w : Fin n → W) := ∏ i, P (u i) (v i) (w i)
  let node (l : Fin (n*D+1)) : K := (l.val : K)+1
  have hn : Function.Injective node := by
    intro a b h
    apply Fin.ext
    have he : (a.val : K) = b.val := add_right_cancel h
    exact_mod_cast he
  have hnz (l : Fin (n*D+1)) : node l ≠ 0 := by
    change (l.val : K)+1 ≠ 0
    exact_mod_cast Nat.succ_ne_zero l.val
  have hd u v w : (Q u v w).degree < Fintype.card (Fin (n*D+1)) := by
    have hd' : (Q u v w).natDegree ≤ n*D :=
      (Polynomial.natDegree_prod_le _ _).trans (by
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdeg (u i) (v i) (w i)))
    rw [Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hd'))
  have hQ (l : Fin (n*D+1)) : FiniteTensorRestriction
      (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) => ∏ i, T (x i) (y i) (z i))
      (fun u v w => (Q u v w).eval (node l)) := by
    simpa only [Q, Polynomial.eval_prod] using finiteTensor_restrict_power T
      (fun u v w => (P u v w).eval (node l)) (hP _ (hnz l)) n
  simpa only [Q, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod] using
    finiteTensor_restrict_interpolated _ Q node hn hd hQ 0

/-- Character laws used by interpolation, stated on finite tensor
coefficients. The power and copy laws are the finite forms of
multiplicativity and additivity. -/
structure FiniteTensorCharacter (K : Type) [CommSemiring K] where
  value : {X Y Z : Type} → [Fintype X] → [Fintype Y] → [Fintype Z] →
    (X → Y → Z → K) → ℝ
  nonneg : ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K), 0 ≤ value T
  monotone : ∀ {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W] {T : X → Y → Z → K} {S : U → V → W → K},
    FiniteTensorRestriction T S → value S ≤ value T
  copies : ∀ {X Y Z L : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype L] [DecidableEq L] (T : X → Y → Z → K),
    value (finiteTensorCopies (L := L) T) = Fintype.card L * value T
  directSum : ∀ {X Y Z L : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype L] [DecidableEq L] (T : L → X → Y → Z → K),
    value (fun (x : X × L) (y : L × Y) (z : L × Z) =>
      if x.2 = y.1 ∧ y.1 = z.1 then T y.1 x.1 y.2 z.2 else 0) = ∑ l, value (T l)
  tensor : ∀ {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W] (T : X → Y → Z → K) (S : U → V → W → K),
    value (fun (x : X × U) (y : Y × V) (z : Z × W) =>
      T x.1 y.1 z.1 * S x.2 y.2 z.2) = value T * value S
  wordProduct : ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (n : ℕ) (T : Fin n → X → Y → Z → K),
    value (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) =>
      ∏ i, T i (x i) (y i) (z i)) = ∏ i, value (T i)
  power : ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) (n : ℕ),
    value (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) =>
      ∏ i, T (x i) (y i) (z i)) = (value T)^n

/-- Every character satisfying the finite restriction, copy, and power
laws is monotone under a polynomial degeneration. -/
theorem FiniteTensorCharacter.degeneration_le {K X Y Z U V W : Type}
    [Field K] [CharZero K] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W] (χ : FiniteTensorCharacter K)
    (T : X → Y → Z → K) (P : U → V → W → Polynomial K) (D : ℕ)
    (hdeg : ∀ u v w, (P u v w).natDegree ≤ D)
    (hP : ∀ t : K, t ≠ 0 → FiniteTensorRestriction T (fun u v w => (P u v w).eval t)) :
    χ.value (fun u v w => (P u v w).eval 0) ≤ χ.value T := by
  apply le_of_pow_le_polynomial_mul_pow _ _ ((D : ℝ)+1) (χ.nonneg T) (by positivity) 1
  intro n
  have h := χ.monotone (finiteTensor_restrict_degeneration_power T P D n hdeg hP)
  rw [χ.copies, χ.power T n, χ.power (fun u v w => (P u v w).eval 0) n, Fintype.card_fin] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (χ.nonneg T) n)
  push_cast
  rw [pow_one]
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hD : 0 ≤ (D : ℝ) := by positivity
  nlinarith only [hn,hD]

/-- Reindexing the three legs and scaling them pointwise gives a finite
restriction. This includes deleting coordinates by restricting the index sets. -/
theorem finiteTensor_restrict_reindex_scale {K X Y Z U V W : Type*} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (T : X → Y → Z → K) (f : U → X) (g : V → Y) (h : W → Z)
    (a : U → K) (b : V → K) (c : W → K) :
    FiniteTensorRestriction T (fun u v w => T (f u) (g v) (h w)*a u*b v*c w) := by
  refine ⟨fun x u => if x = f u then a u else 0,
    fun y v => if y = g v then b v else 0, fun z w => if z = h w then c w else 0, ?_⟩
  intro u v w
  rw [Fintype.sum_eq_single (f u)]
  · rw [Fintype.sum_eq_single (g v)]
    · rw [Fintype.sum_eq_single (h w)]
      · simp
      · intro z hz
        simp [hz]
    · intro y hy
      simp [hy]
  · intro x hx
    simp [hx]

/-- For each nonzero parameter the separating polynomial is an actual
restriction of twice as many copies as there are matched sectors. -/
theorem sharedLeg_restrict_at_nonzero {K X Y Z : Type*} [Field K] [CharZero K]
    [Fintype X] [Fintype Y] [Fintype Z]
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (T : Fin M → X → Y → Z → K) (t : K) (ht : t ≠ 0) :
    FiniteTensorRestriction (finiteTensorCopies (L := Fin (2*M))
      (fun (x : X) (y : Fin M × Y) (z : Fin M × Z) =>
        if y.1 = z.1 then T y.1 x y.2 z.2 else 0))
      (fun (x : X × Fin M) (y : Fin M × Y × Fin M) (z : Fin M × Z × Fin M) =>
        (sharedLeg_separationCoeff (if y.1 = z.1 then T y.1 x.1 y.2.1 z.2.1 else 0)
          x.2 y.1 y.2.2 z.2.2).eval t) := by
  classical
  let base (x : X) (y : Fin M × Y) (z : Fin M × Z) :=
    if y.1 = z.1 then T y.1 x y.2 z.2 else 0
  let A (l : ℕ) (x : X × Fin M) := ζ^((l : ℤ)*x.2.val)*t^((x.2.val : ℤ)^2)
  let B (l : ℕ) (y : Fin M × Y × Fin M) :=
    ζ^((l : ℤ)*((y.2.2.val : ℤ)-y.1.val))*t^(2*(y.1.val : ℤ)*y.2.2.val-(y.1.val : ℤ)^2)
  let C (l : ℕ) (z : Fin M × Z × Fin M) :=
    ((2*M : ℕ) : K)⁻¹*ζ^(-(l : ℤ)*z.2.2.val)*t^(-(2*(z.1.val : ℤ)*z.2.2.val))
  let S (l : Fin (2*M)) (x : X × Fin M) (y : Fin M × Y × Fin M) (z : Fin M × Z × Fin M) :=
    base x.1 (y.1,y.2.1) (z.1,z.2.1)*A l.val x*B l.val y*C l.val z
  have hs (l : Fin (2*M)) : FiniteTensorRestriction base (S l) :=
    finiteTensor_restrict_reindex_scale base Prod.fst (fun y => (y.1,y.2.1))
      (fun z => (z.1,z.2.1)) (A l.val) (B l.val) (C l.val)
  have hr := finiteTensorCopies_restrict_sum base S (fun _ => 1) hs
  convert hr using 1
  funext x y z
  simp only [one_mul,S]
  rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => base x.1 (y.1,y.2.1) (z.1,z.2.1)*A l x*B l y*C l z)]
  rw [sharedLeg_separation_eval M hM ζ hζ _ _ ht]
  apply Finset.sum_congr rfl
  intro l _
  by_cases he : y.1 = z.1
  · simp only [A,B,C,base,he,ite_true]
    ring
  · simp [base,he]

/-- Shared-leg separation bounds the sum of the sector values after
adjoining a dot-product leg of size M to each sector. -/
theorem sharedLeg_character_separation {K X Y Z : Type} [Field K] [CharZero K]
    [Fintype X] [Fintype Y] [Fintype Z] (χ : FiniteTensorCharacter K)
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (T : Fin M → X → Y → Z → K) :
    (∑ l, χ.value (fun (x : X) (y : Y × Fin M) (z : Z × Fin M) =>
      if y.2 = z.2 then T l x y.1 z.1 else 0)) ≤
      (2*(M : ℝ))*χ.value (fun (x : X) (y : Fin M × Y) (z : Fin M × Z) =>
        if y.1 = z.1 then T y.1 x y.2 z.2 else 0) := by
  let base (x : X) (y : Fin M × Y) (z : Fin M × Z) :=
    if y.1 = z.1 then T y.1 x y.2 z.2 else 0
  let P (x : X × Fin M) (y : Fin M × Y × Fin M) (z : Fin M × Z × Fin M) :=
    sharedLeg_separationCoeff (base x.1 (y.1,y.2.1) (z.1,z.2.1)) x.2 y.1 y.2.2 z.2.2
  let B (l : Fin M) (x : X) (y : Y × Fin M) (z : Z × Fin M) :=
    if y.2 = z.2 then T l x y.1 z.1 else 0
  have h := χ.degeneration_le (finiteTensorCopies (L := Fin (2*M)) base) P ((M-1)^2)
    (fun _ _ _ => sharedLeg_separation_degree _ _ _ _ _)
    (fun t ht => sharedLeg_restrict_at_nonzero M hM ζ hζ T t ht)
  have he : (fun x y z => (P x y z).eval 0) =
      fun x y z => if x.2 = y.1 ∧ y.1 = z.1 then B y.1 x.1 y.2 z.2 else 0 := by
    funext x y z
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [P]
    rw [sharedLeg_separation_constant]
    by_cases h : y.1 = z.1 <;> simp [base,B,h,ite_and]
  rw [he,χ.directSum B,χ.copies,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

/-- If adjoining the shared-leg dot product multiplies a sector value
by M to the character's dot exponent, the raw class bound has the
factor (M^{1+p}) on the separated side. -/
theorem sharedLeg_character_class_bound {K X Y Z : Type} [Field K] [CharZero K]
    [Fintype X] [Fintype Y] [Fintype Z] (χ : FiniteTensorCharacter K)
    (M : ℕ) (hM : 0 < M) (ζ : K) (hζ : IsPrimitiveRoot ζ (2*M))
    (T : Fin M → X → Y → Z → K) (p V parent : ℝ)
    (hsector : ∀ l, χ.value (fun (x : X) (y : Y × Fin M) (z : Z × Fin M) =>
      if y.2 = z.2 then T l x y.1 z.1 else 0) = (M : ℝ)^p*V)
    (hparent : χ.value (fun (x : X) (y : Fin M × Y) (z : Fin M × Z) =>
      if y.1 = z.1 then T y.1 x y.2 z.2 else 0) ≤ parent) :
    (M : ℝ)^(1+p)*V ≤ 2*(M : ℝ)*parent := by
  have h := sharedLeg_character_separation χ M hM ζ hζ T
  simp only [hsector,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [Real.rpow_add (by exact_mod_cast hM), Real.rpow_one, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left hparent (by positivity))

/-- A monotone value on positive integer dimensions that respects
powers is determined by its value at dimension two. -/
theorem dimension_value_eq_rpow (f : ℕ → ℝ) (hone : f 1 = 1)
    (hm : ∀ a b, 0 < a → a ≤ b → f a ≤ f b)
    (hpow : ∀ a n, 0 < a → f (a^n) = (f a)^n)
    (q : ℕ) (hq : 0 < q) :
    f q = (q : ℝ)^(Real.log (f 2)/Real.log 2) := by
  have hf (a : ℕ) (ha : 0 < a) : 1 ≤ f a := by rw [← hone]; exact hm 1 a one_pos ha
  have hf₂ : 0 < f 2 := zero_lt_one.trans_le (hf 2 (by decide))
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  let d := Real.log q / Real.log 2
  let y := Real.log (f q)
  let z := Real.log (f 2)
  have hz : 0 ≤ z := Real.log_nonneg (hf 2 (by decide))
  have hd : 0 ≤ d := div_nonneg (Real.log_nonneg hq') hlog₂.le
  have happrox (n : ℕ) : |(n : ℝ)*(y-d*z)| ≤ z := by
    let m := ⌊(n : ℝ)*d⌋₊
    have hn₀ : 0 ≤ (n : ℝ)*d := by positivity
    have hm₀ : (m : ℝ) ≤ (n : ℝ)*d := Nat.floor_le hn₀
    have hm₁ : (n : ℝ)*d < (m : ℝ)+1 := Nat.lt_floor_add_one _
    have he : ((n : ℝ)*d)*Real.log 2 = (n : ℝ)*Real.log q := by
      dsimp [d]
      rw [mul_assoc, div_mul_cancel₀ _ hlog₂.ne']
    have ord (a b : ℕ) : (2 : ℝ)^a ≤ (q : ℝ)^b ↔ (a : ℝ)*Real.log 2 ≤ (b : ℝ)*Real.log q := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact (Real.log_le_log_iff (by positivity) (pow_pos (by linarith) _)).symm
    have hlo : 2^m ≤ q^n := by
      exact_mod_cast (ord m n).2 (he ▸ mul_le_mul_of_nonneg_right hm₀ hlog₂.le)
    have hhi : q^n ≤ 2^(m+1) := by
      have hh : (q : ℝ)^n ≤ (2 : ℝ)^(m+1) := by
        apply (Real.log_le_log_iff (pow_pos (by linarith) _) (by positivity)).1
        rw [Real.log_pow,Real.log_pow,Nat.cast_succ,← he]
        exact mul_le_mul_of_nonneg_right hm₁.le hlog₂.le
      exact_mod_cast hh
    have h₁ := hm _ _ (by positivity : 0 < (2 : ℕ)^m) hlo
    have h₂ := hm _ _ (pow_pos hq _) hhi
    rw [hpow 2 m (by decide),hpow q n hq] at h₁
    rw [hpow q n hq,hpow 2 (m+1) (by decide)] at h₂
    have hqpos : 0 < f q := zero_lt_one.trans_le (hf q hq)
    have hl₁ := Real.log_le_log (pow_pos hf₂ _) h₁
    have hl₂ := Real.log_le_log (pow_pos hqpos _) h₂
    rw [Real.log_pow,Real.log_pow] at hl₁ hl₂
    rw [Nat.cast_succ] at hl₂
    have hml := mul_le_mul_of_nonneg_right hm₀ hz
    have hmu := mul_le_mul_of_nonneg_right hm₁.le hz
    exact abs_le.mpr ⟨by nlinarith only [hl₁,hl₂,hml,hmu],
      by nlinarith only [hl₁,hl₂,hml,hmu]⟩
  have hyz : y = d*z := by
    by_contra hne
    have hpos : 0 < |y-d*z| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n,hn⟩ := exists_nat_gt (z/|y-d*z|)
    have hc := happrox n
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))] at hc
    exact (not_lt_of_ge hc) ((div_lt_iff₀ hpos).1 hn)
  have hfq : 0 < f q := zero_lt_one.trans_le (hf q hq)
  rw [Real.rpow_def_of_pos (by linarith)]
  apply (Real.log_injOn_pos hfq (Real.exp_pos _))
  rw [Real.log_exp]
  change y = _
  rw [hyz]
  dsimp [d,z]
  ring

/-- A change of finite labels preserves the character value. -/
theorem FiniteTensorCharacter.reindex {K X Y Z U V W : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (χ : FiniteTensorCharacter K) (T : X → Y → Z → K)
    (f : U ≃ X) (g : V ≃ Y) (h : W ≃ Z) :
    χ.value (fun u v w => T (f u) (g v) (h w)) = χ.value T := by
  classical
  apply le_antisymm
  · apply χ.monotone
    simpa only [mul_one] using finiteTensor_restrict_reindex_scale T f g h
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
  · apply χ.monotone
    simpa only [mul_one,Equiv.apply_symm_apply] using
      finiteTensor_restrict_reindex_scale (fun u v w => T (f u) (g v) (h w))
        f.symm g.symm h.symm (fun _ => 1) (fun _ => 1) (fun _ => 1)

/-- A dot product has one scalar leg and two matching vector legs. -/
def finiteDotTensor (K : Type) [Zero K] [One K] (q : ℕ) : Unit → Fin q → Fin q → K :=
  fun _ y z => if y = z then 1 else 0

theorem FiniteTensorCharacter.dot_power {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K) (q n : ℕ) :
    χ.value (finiteDotTensor K (q^n)) = (χ.value (finiteDotTensor K q))^n := by
  let f : Unit ≃ (Fin n → Unit) := Equiv.ofUnique _ _
  let g : Fin (q^n) ≃ (Fin n → Fin q) := (Fintype.equivFinOfCardEq (by simp)).symm
  have h := χ.reindex (fun (x : Fin n → Unit) (y z : Fin n → Fin q) =>
    ∏ i, finiteDotTensor K q (x i) (y i) (z i)) f g g
  rw [χ.power (finiteDotTensor K q) n] at h
  have he : (fun x y z => ∏ i, finiteDotTensor K q (f x i) (g y i) (g z i)) =
      finiteDotTensor K (q^n) := by
    funext x y z
    by_cases hy : y = z
    · subst z
      simp [finiteDotTensor]
    · have hh : ∃ i, g y i ≠ g z i := by
        by_contra he
        push Not at he
        exact hy (g.injective (funext he))
      obtain ⟨i,hi⟩ := hh
      rw [show finiteDotTensor K (q^n) x y z = 0 by simp [finiteDotTensor,hy]]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rwa [he] at h

/-- The exponent of a dot-product character is fixed by its value at
dimension two. -/
theorem FiniteTensorCharacter.dot_eq_rpow {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K) (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (q : ℕ) (hq : 0 < q) :
    χ.value (finiteDotTensor K q) =
      (q : ℝ)^(Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) := by
  apply dimension_value_eq_rpow (fun a => χ.value (finiteDotTensor K a)) _ _ _ q hq
  · have h := χ.reindex (fun (_ _ _ : Unit) => (1 : K))
      (Equiv.refl Unit) (Equiv.ofUnique (Fin 1) Unit) (Equiv.ofUnique (Fin 1) Unit)
    have he : finiteDotTensor K 1 = fun _ _ _ => 1 := by
      funext x y z
      simp [finiteDotTensor, Subsingleton.elim y z]
    rw [he]
    simpa only [hnormal] using h
  · intro a b _ hab
    apply χ.monotone
    change FiniteTensorRestriction (finiteDotTensor K b)
      (fun (_ : Unit) (v w : Fin a) => if v = w then 1 else 0)
    simpa only [finiteDotTensor,mul_one,Fin.castLE_inj] using
      finiteTensor_restrict_reindex_scale (finiteDotTensor K b) (id : Unit → Unit)
        (Fin.castLE hab) (Fin.castLE hab) (fun _ => 1) (fun _ => 1) (fun _ => 1)
  · intro a n _
    exact χ.dot_power a n

/-- Adjoining a dot product on the two unshared legs multiplies the
character value by the appropriate power of the dimension. -/
theorem FiniteTensorCharacter.tensor_dot_eq {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (T : X → Y → Z → K) (M : ℕ) (hM : 0 < M) :
    χ.value (fun (x : X) (y : Y × Fin M) (z : Z × Fin M) =>
      if y.2 = z.2 then T x y.1 z.1 else 0) =
      (M : ℝ)^(Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) * χ.value T := by
  let f : X ≃ X × Unit := ⟨fun x => (x,()), Prod.fst, fun _ => rfl,
    fun ⟨_,_⟩ => rfl⟩
  have h := χ.reindex (fun (x : X × Unit) (y : Y × Fin M) (z : Z × Fin M) =>
    T x.1 y.1 z.1 * finiteDotTensor K M x.2 y.2 z.2) f (Equiv.refl _) (Equiv.refl _)
  rw [χ.tensor T (finiteDotTensor K M), χ.dot_eq_rpow hnormal M hM, mul_comm] at h
  have he : (fun x (y : Y × Fin M) (z : Z × Fin M) =>
      T (f x).1 y.1 z.1 * finiteDotTensor K M (f x).2 y.2 z.2) =
      (fun x y z => if y.2 = z.2 then T x y.1 z.1 else 0) := by
    funext x y z
    by_cases h : y.2 = z.2 <;> simp [f,finiteDotTensor,h]
  simpa only [Equiv.refl_apply,he] using h

/-- Restricting both unshared legs to words from a single count class
preserves the product tensor inside each matching word. -/
theorem sectorWord_class_restriction {K L X Y Z : Type} [CommRing K]
    [Fintype L] [DecidableEq L] [Fintype X] [Fintype Y] [Fintype Z]
    (T : L → X → Y → Z → K) {n M : ℕ} (m : L → Fin (n+1))
    (E : Fin M ≃ {w : Fin n → L // sectorWordCounts w = m}) :
    FiniteTensorRestriction
      (fun (x : Fin n → X) (y : Fin n → L × Y) (z : Fin n → L × Z) =>
        ∏ i, if (y i).1 = (z i).1 then T (y i).1 (x i) (y i).2 (z i).2 else 0)
      (fun (x : Fin n → X) (y : Fin M × (Fin n → Y)) (z : Fin M × (Fin n → Z)) =>
        if y.1 = z.1 then ∏ i, T ((E y.1).val i) (x i) (y.2 i) (z.2 i) else 0) := by
  classical
  let base (x : Fin n → X) (y : Fin n → L × Y) (z : Fin n → L × Z) :=
    ∏ i, if (y i).1 = (z i).1 then T (y i).1 (x i) (y i).2 (z i).2 else 0
  let fy (y : Fin M × (Fin n → Y)) (i : Fin n) := ((E y.1).val i,y.2 i)
  let fz (z : Fin M × (Fin n → Z)) (i : Fin n) := ((E z.1).val i,z.2 i)
  have h := finiteTensor_restrict_reindex_scale base id fy fz
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
  convert h using 1
  funext x y z
  dsimp only [base,id,fy,fz]
  rw [mul_one,mul_one,mul_one,sectorWord_matched_power m T x y.2 z.2 (E y.1) (E z.1)]
  simp only [Equiv.apply_eq_iff_eq]

/-- The shared-leg tensor-character power-sum inequality. The root
hypothesis holds, for example, in the complex numbers. -/
theorem sharedLeg_character_power_sum {K L X Y Z : Type} [Field K] [CharZero K]
    [Fintype L] [DecidableEq L] [Fintype X] [Fintype Y] [Fintype Z]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (hroot : ∀ M : ℕ, 0 < M → ∃ ζ : K, IsPrimitiveRoot ζ (2*M))
    (T : L → X → Y → Z → K)
    (p : ℝ) (hp : 0 < p) (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    (∑ l, (χ.value (T l))^(1/p)) ≤
      (χ.value (fun (x : X) (y : L × Y) (z : L × Z) =>
        if y.1 = z.1 then T y.1 x y.2 z.2 else 0))^(1/p) := by
  classical
  let base (x : X) (y : L × Y) (z : L × Z) :=
    if y.1 = z.1 then T y.1 x y.2 z.2 else 0
  change _ ≤ (χ.value base)^(1/p)
  apply sectorWord_power_sum_of_separation (fun l => χ.value (T l))
    (χ.value base) p (fun l => χ.nonneg _) (χ.nonneg _) hp
  intro n m
  let W := {w : Fin n → L // sectorWordCounts w = m}
  let M := Fintype.card W
  have hcard : ((Finset.univ.filter fun w : Fin n → L => sectorWordCounts w = m).card) = M := by
    simp [W,M,Fintype.card_subtype]
  dsimp only
  rw [hcard]
  by_cases hM : M = 0
  · simp [hM, Real.zero_rpow (by linarith : 1+p ≠ 0)]
  have hM' : 0 < M := Nat.pos_of_ne_zero hM
  obtain ⟨ζ,hζ⟩ := hroot M hM'
  let E : Fin M ≃ W := (Fintype.equivFin W).symm
  let S (l : Fin M) (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) :=
    ∏ i, T ((E l).val i) (x i) (y i) (z i)
  apply sharedLeg_character_class_bound χ M hM' ζ hζ S
  · intro l
    rw [χ.tensor_dot_eq hnormal (S l) M hM', ← hparam]
    congr 1
    dsimp only [S]
    rw [χ.wordProduct n (fun i => T ((E l).val i)),
      sectorWord_prod_of_counts (E l).val (fun k => χ.value (T k)), (E l).property]
  · have h := χ.monotone (sectorWord_class_restriction T m E)
    rw [χ.power base n] at h
    exact h

/-- The ordinary convolution tensor, with each argument giving the
largest index of its input. -/
def finiteConvolutionTensor (K : Type*) [Zero K] [One K] (r s : ℕ) :
    Fin (r+1) → Fin (s+1) → Fin (r+s+1) → K :=
  fun x y z => if x.val+y.val = z.val then 1 else 0

/-- The three-sector polynomial, on the original finite tensor legs,
is a restriction at each nonzero parameter. -/
theorem convolutionThreeSector_restrict {K : Type} [Field K] (r s : ℕ)
    (t : K) (ht : t ≠ 0) :
    FiniteTensorRestriction (finiteConvolutionTensor K r (3*s+r+2))
      (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
        (convolutionThreeSectorCoeff r s x.val y.val z.val).eval t) := by
  let A (_ : Fin (r+1)) : K := 1
  let B (y : Fin (3*s+r+2+1)) : K := if convolutionInputSector r s y.val = 1 then t else 1
  let C (z : Fin (r+(3*s+r+2)+1)) : K := if convolutionOutputSector r s z.val = 1 then t⁻¹ else 1
  have h := finiteTensor_restrict_reindex_scale (finiteConvolutionTensor K r (3*s+r+2))
    id id id A B C
  have he : (fun x y z => (convolutionThreeSectorCoeff (R := K) r s x.val y.val z.val).eval t) =
      fun x y z => finiteConvolutionTensor K r (3*s+r+2) x y z * A x * B y * C z := by
    funext x y z
    rw [convolutionThreeSector_eval r s _ _ _ (Nat.le_of_lt_succ x.isLt) t ht]
    simp only [finiteConvolutionTensor,A,B,C,mul_one]
  rwa [he]

/-- Dropping the cross-sector coefficients cannot increase any tensor
character. The comparison uses the full finite convolution at the
length required by the three-sector splitting. -/
theorem convolutionThreeSector_character_le {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K) (r s : ℕ) :
    χ.value (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
      if x.val+y.val = z.val ∧
        convolutionInputSector r s y.val = convolutionOutputSector r s z.val then (1 : K) else 0)
      ≤ χ.value (finiteConvolutionTensor K r (3*s+r+2)) := by
  have h := χ.degeneration_le (finiteConvolutionTensor K r (3*s+r+2))
    (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
      convolutionThreeSectorCoeff r s x.val y.val z.val) 1
    (fun x y z => convolutionThreeSector_degree r s x.val y.val z.val)
    (convolutionThreeSector_restrict r s)
  have he : (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
      (convolutionThreeSectorCoeff (R := K) r s x.val y.val z.val).eval 0) =
      fun x y z => if x.val+y.val = z.val ∧
        convolutionInputSector r s y.val = convolutionOutputSector r s z.val then 1 else 0 := by
    funext x y z
    rw [← Polynomial.coeff_zero_eq_eval_zero, convolutionThreeSector_constant]
  rwa [he] at h

/-- A tensor supported on equal sector labels restricts to a version
where the labels are explicit on both unshared legs. -/
theorem finiteTensor_restrict_matching_labels {K X Y Z L : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq L]
    (T : X → Y → Z → K) (f : Y → L) (g : Z → L) :
    FiniteTensorRestriction
      (fun x y z => if f y = g z then T x y z else 0)
      (fun x (y : L × Y) (z : L × Z) =>
        if y.1 = z.1 then (if f y.2 = y.1 ∧ g z.2 = y.1 then T x y.2 z.2 else 0) else 0) := by
  classical
  have h := finiteTensor_restrict_reindex_scale (fun x y z => if f y = g z then T x y z else 0)
    id Prod.snd Prod.snd (fun _ => 1)
    (fun (y : L × Y) => if f y.2 = y.1 then 1 else 0)
    (fun (z : L × Z) => if g z.2 = z.1 then 1 else 0)
  convert h using 1
  funext x y z
  by_cases hy : f y.2 = y.1 <;> by_cases hz : g z.2 = z.1 <;>
    by_cases he : y.1 = z.1 <;> simp_all

/-- The three-sector degeneration gives a power-sum bound for the
three convolution sectors in their original coordinate labels. -/
theorem convolutionThreeSector_character_power_sum {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (hroot : ∀ M : ℕ, 0 < M → ∃ ζ : K, IsPrimitiveRoot ζ (2*M))
    (r s : ℕ) (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    (∑ l : Fin 3, (χ.value (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1))
        (z : Fin (r+(3*s+r+2)+1)) =>
      if convolutionInputSector r s y.val = l ∧ convolutionOutputSector r s z.val = l
      then finiteConvolutionTensor K r (3*s+r+2) x y z else 0))^(1/p)) ≤
      (χ.value (finiteConvolutionTensor K r (3*s+r+2)))^(1/p) := by
  let T := finiteConvolutionTensor K r (3*s+r+2)
  let f (y : Fin (3*s+r+2+1)) := convolutionInputSector r s y.val
  let g (z : Fin (r+(3*s+r+2)+1)) := convolutionOutputSector r s z.val
  let masked := fun (l : Fin 3) x y z => if f y = l ∧ g z = l then T x y z else 0
  have hsum := sharedLeg_character_power_sum χ hnormal hroot masked p hp hparam
  have hp' := one_div_nonneg.mpr hp.le
  refine hsum.trans (Real.rpow_le_rpow (χ.nonneg _) ?_ hp')
  have hrestrict := χ.monotone (finiteTensor_restrict_matching_labels T f g)
  refine hrestrict.trans ?_
  have he : (fun x y z => if f y = g z then T x y z else 0) =
      (fun (x : Fin (r+1)) (y : Fin (3*s+r+2+1)) (z : Fin (r+(3*s+r+2)+1)) =>
        if x.val+y.val = z.val ∧ f y = g z then (1 : K) else 0) := by
    funext x y z
    by_cases h : f y = g z <;> simp [T,finiteConvolutionTensor,h]
  rw [he]
  exact convolutionThreeSector_character_le χ r s

/-- The middle sector has the convolution output on its second leg. -/
def finiteConvolutionTensorTranspose (K : Type) [Zero K] [One K] (r s : ℕ) :
    Fin (r+1) → Fin (r+s+1) → Fin (s+1) → K :=
  fun x y z => finiteConvolutionTensor K r s x z y

/-- The three sector masks contain two ordinary small convolutions
and one small convolution with its last two legs exchanged. -/
theorem convolutionThreeSector_tripling {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (hroot : ∀ M : ℕ, 0 < M → ∃ ζ : K, IsPrimitiveRoot ζ (2*M))
    (r s : ℕ) (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    2*(χ.value (finiteConvolutionTensor K r s))^(1/p) +
      (χ.value (finiteConvolutionTensorTranspose K r s))^(1/p) ≤
      (χ.value (finiteConvolutionTensor K r (3*s+r+2)))^(1/p) := by
  let mask (l : Fin 3) (x : Fin (r+1)) (y : Fin (3*s+r+2+1))
      (z : Fin (r+(3*s+r+2)+1)) :=
    if convolutionInputSector r s y.val = l ∧ convolutionOutputSector r s z.val = l
    then finiteConvolutionTensor K r (3*s+r+2) x y z else 0
  have h₀ : FiniteTensorRestriction (mask 0) (finiteConvolutionTensor K r s) := by
    let f (y : Fin (s+1)) : Fin (3*s+r+2+1) := ⟨y.val,by have := y.isLt; omega⟩
    let g (z : Fin (r+s+1)) : Fin (r+(3*s+r+2)+1) := ⟨z.val,by have := z.isLt; omega⟩
    have h := finiteTensor_restrict_reindex_scale (mask 0) id f g
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
    convert h using 1
    funext x y z
    have hy := y.isLt
    have hz := z.isLt
    simp only [id_eq,mul_one,and_self,ite_true,mask,f,g,finiteConvolutionTensor,convolutionInputSector,convolutionOutputSector,
      hy, show z.val < s+r+1 by omega]
  have h₂ : FiniteTensorRestriction (mask 2) (finiteConvolutionTensor K r s) := by
    let f (y : Fin (s+1)) : Fin (3*s+r+2+1) := ⟨2*s+r+2+y.val,by have := y.isLt; omega⟩
    let g (z : Fin (r+s+1)) : Fin (r+(3*s+r+2)+1) := ⟨2*s+r+2+z.val,by have := z.isLt; omega⟩
    have h := finiteTensor_restrict_reindex_scale (mask 2) id f g
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
    convert h using 1
    funext x y z
    simp only [id_eq,mul_one,and_self,ite_true,ite_false,mask,f,g,finiteConvolutionTensor,convolutionInputSector,convolutionOutputSector,
      show ¬ (2*s+r+2+y.val < s+1) by omega,
      show ¬ (2*s+r+2+y.val < 2*s+r+2) by omega,
      show ¬ (2*s+r+2+z.val < s+r+1) by omega,
      show ¬ (2*s+r+2+z.val < 2*s+r+2) by omega,
      show x.val+(2*s+r+2+y.val) = 2*s+r+2+z.val ↔ x.val+y.val = z.val by omega]
  have h₁ : FiniteTensorRestriction (mask 1) (finiteConvolutionTensorTranspose K r s) := by
    let f (x : Fin (r+1)) : Fin (r+1) := ⟨r-x.val,by omega⟩
    let g (y : Fin (r+s+1)) : Fin (3*s+r+2+1) := ⟨s+1+y.val,by have := y.isLt; omega⟩
    let h (z : Fin (s+1)) : Fin (r+(3*s+r+2)+1) := ⟨s+r+1+z.val,by have := z.isLt; omega⟩
    have hR := finiteTensor_restrict_reindex_scale (mask 1) f g h
      (fun _ => 1) (fun _ => 1) (fun _ => 1)
    convert hR using 1
    funext x y z
    have hx := x.isLt
    have hy := y.isLt
    have hz := z.isLt
    simp only [mul_one,and_self,ite_true,ite_false,mask,f,g,h,finiteConvolutionTensorTranspose,finiteConvolutionTensor,
      convolutionInputSector,convolutionOutputSector,
      show ¬ (s+1+y.val < s+1) by omega, show s+1+y.val < 2*s+r+2 by omega,
      show ¬ (s+r+1+z.val < s+r+1) by omega, show s+r+1+z.val < 2*s+r+2 by omega,
      show r-x.val+(s+1+y.val) = s+r+1+z.val ↔ x.val+z.val = y.val by omega]
  have hsum := convolutionThreeSector_character_power_sum χ hnormal hroot r s p hp hparam
  change (∑ l : Fin 3, (χ.value (mask l))^(1/p)) ≤ _ at hsum
  rw [Fin.sum_univ_three] at hsum
  have h₀' := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₀) (one_div_nonneg.mpr hp.le)
  have h₁' := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₁) (one_div_nonneg.mpr hp.le)
  have h₂' := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₂) (one_div_nonneg.mpr hp.le)
  linarith only [hsum,h₀',h₁',h₂']

/-- A shifted polynomial coefficient is the contraction against
one slice of the convolution tensor. -/
theorem convolution_coeff_sum {K : Type*} [CommRing K] (e x k : ℕ)
    (f : Polynomial K) (hf : f.natDegree ≤ e) :
    (Polynomial.X^x*f).coeff k =
      ∑ j : Fin (e+1), (if x+j.val = k then 1 else 0)*f.coeff j.val := by
  rw [Polynomial.coeff_X_pow_mul']
  by_cases h : x ≤ k
  · rw [if_pos h]
    by_cases hk : k-x ≤ e
    · let j : Fin (e+1) := ⟨k-x,Nat.lt_succ_of_le hk⟩
      rw [Fintype.sum_eq_single j]
      · have hj : x+j.val = k := by dsimp [j]; omega
        simp [j,hj]
      · intro a ha
        have hh : x+a.val ≠ k := by
          intro he
          apply ha
          apply Fin.ext
          dsimp [j]
          omega
        simp [hh]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt (Nat.lt_of_not_ge hk))]
      apply Eq.symm
      apply Finset.sum_eq_zero
      intro j _
      have hj := j.isLt
      have hh : x+j.val ≠ k := by omega
      simp [hh]
  · rw [if_neg h]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro j _
    have hh : x+j.val ≠ k := by omega
    simp [hh]

/-- Polynomial encoders on the unshared input leg and linear
decoders on the output leg give a restriction of matched convolutions. -/
theorem finiteConvolution_restrict_encoded {K U V L : Type*}
    [CommRing K] [Fintype L] [DecidableEq L]
    (d e : ℕ) (input : L → U → Polynomial K) (output : L → Fin (d+e+1) → V → K)
    (hinput : ∀ l u, (input l u).natDegree ≤ e) :
    FiniteTensorRestriction
      (fun (x : Fin (d+1)) (y : L × Fin (e+1)) (z : L × Fin (d+e+1)) =>
        if y.1 = z.1 then finiteConvolutionTensor K d e x y.2 z.2 else 0)
      (fun (x : Fin (d+1)) (u : U) (v : V) =>
        ∑ l, ∑ k, (Polynomial.X^x.val * input l u).coeff k.val * output l k v) := by
  refine ⟨fun x x' => if x=x' then 1 else 0,
    fun y u => (input y.1 u).coeff y.2.val,
    fun z v => output z.1 z.2 v, ?_⟩
  intro x u v
  rw [Fintype.sum_eq_single x]
  · simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro l _
    simp_rw [convolution_coeff_sum e x.val _ _ (hinput l u),Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_eq_single l]
    · simp [finiteConvolutionTensor]
    · intro a ha
      simp [Ne.symm ha]
  · intro a ha
    simp [ha]

/-- Decoder for the two original output polynomials. The first split
coordinate adds a shift of the second product; the lower coordinate
reads only coefficients below its discarded top degree. -/
def convolutionSplitDecoder {K : Type*} [CommRing K] (N : ℕ) (t : K)
    (l : Fin 2) (j : Fin (N+1)) : Sum (Fin (N+2)) (Fin N) → K
  | .inl k => if j.val+l.val = k.val then 1 else 0
  | .inr k => if l = 1 ∧ j.val = k.val then t else 0

theorem convolutionSplitDecoder_correct {K : Type*} [CommRing K]
    (N : ℕ) (t : K) (f : Fin 2 → Polynomial K)
    (hf : ∀ l, (f l).natDegree ≤ N) (k : Sum (Fin (N+2)) (Fin N)) :
    (∑ l, ∑ j, (f l).coeff j.val * convolutionSplitDecoder N t l j k) =
      match k with
      | .inl j => (convolutionSplitPlus (f 0) (f 1)).coeff j.val
      | .inr j => (Polynomial.C t*convolutionSplitMinus N (f 1)).coeff j.val := by
  cases k with
  | inl j =>
    dsimp only
    rw [Fin.sum_univ_two, convolutionSplitPlus, Polynomial.coeff_add]
    have h₀ := convolution_coeff_sum N 0 j.val (f 0) (hf 0)
    have h₁ := convolution_coeff_sum N 1 j.val (f 1) (hf 1)
    simp only [pow_zero,pow_one,one_mul,zero_add] at h₀ h₁
    rw [mul_comm (f 1) Polynomial.X,h₀,h₁]
    simp only [convolutionSplitDecoder,Fin.val_zero,Fin.val_one,add_zero]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;>
      rw [mul_comm] <;> simp only [add_comm]
  | inr j =>
    dsimp only
    rw [Fin.sum_univ_two, Polynomial.coeff_C_mul, convolutionSplitMinus,
      Polynomial.coeff_sub,Polynomial.coeff_C_mul_X_pow]
    have hj := j.isLt
    simp only [convolutionSplitDecoder, show (0 : Fin 2) ≠ 1 by decide, false_and,
      ite_false,mul_zero,Finset.sum_const_zero,zero_add,true_and,
      show j.val ≠ N by omega,sub_zero]
    let j' : Fin (N+1) := ⟨j.val, by omega⟩
    rw [Fintype.sum_eq_single j']
    · simp only [j',ite_true]
      exact mul_comm _ _
    · intro k hk
      have hne : k.val ≠ j.val := fun he => hk (Fin.ext he)
      simp [hne]

/-- Basis polynomials of the two split input coordinates. -/
noncomputable def convolutionSplitUpperBasis {K : Type*} [CommRing K] {e : ℕ} :
    Sum (Fin (e+2)) (Fin e) → Polynomial K
  | .inl j => Polynomial.X^j.val
  | .inr _ => 0

noncomputable def convolutionSplitLowerBasis {K : Type*} [CommRing K] {e : ℕ} :
    Sum (Fin (e+2)) (Fin e) → Polynomial K
  | .inl _ => 0
  | .inr j => Polynomial.X^j.val

/-- The rescaled two-sector coefficient as a polynomial in the
degeneration parameter, separate from the convolution variable. -/
noncomputable def convolutionTwoSectorCoeff {K : Type*} [CommRing K] (d e : ℕ)
    (x : Fin (d+1)) (u : Sum (Fin (e+2)) (Fin e)) :
    Sum (Fin (d+e+2)) (Fin (d+e)) → Polynomial K
  | .inl k => Polynomial.C ((Polynomial.X^x.val * convolutionSplitUpperBasis u).coeff k.val)
  | .inr k =>
    let f : Polynomial K := Polynomial.X^x.val
    let p : Polynomial K := convolutionSplitUpperBasis u
    let h : Polynomial K := convolutionSplitLowerBasis u
    Polynomial.C ((f*h).coeff k.val) + Polynomial.X *
      Polynomial.C ((Polynomial.C (p.coeff (e+1))*Polynomial.X^e *
        convolutionSplitMinus d f).coeff k.val)

theorem convolutionTwoSector_restrict {K : Type*} [Field K] (d e : ℕ)
    (he : 0 < e) (t : K) (ht : t ≠ 0) :
    FiniteTensorRestriction
      (fun (x : Fin (d+1)) (y : Fin 2 × Fin (e+1)) (z : Fin 2 × Fin (d+e+1)) =>
        if y.1 = z.1 then finiteConvolutionTensor K d e x y.2 z.2 else 0)
      (fun x u v => (convolutionTwoSectorCoeff d e x u v).eval t) := by
  let p (u : Sum (Fin (e+2)) (Fin e)) : Polynomial K := convolutionSplitUpperBasis u
  let h (u : Sum (Fin (e+2)) (Fin e)) : Polynomial K := convolutionSplitLowerBasis u
  let b u := Polynomial.C t⁻¹*h u + Polynomial.C ((p u).coeff (e+1))*Polynomial.X^e
  let a u := p u-b u*Polynomial.X
  let input (l : Fin 2) u := if l = 0 then a u else b u
  have hp (u) : (p u).natDegree ≤ e+1 := by
    cases u with
    | inl j => exact (Polynomial.natDegree_X_pow_le _).trans (Nat.le_of_lt_succ j.isLt)
    | inr _ => simp [p,convolutionSplitUpperBasis]
  have hh (u) : (h u).natDegree ≤ e-1 := by
    cases u with
    | inl _ => simp [h,convolutionSplitLowerBasis]
    | inr j => exact (Polynomial.natDegree_X_pow_le _).trans (by have := j.isLt; omega)
  have H (x : Fin (d+1)) u := convolutionSplit_scaled d e he (Polynomial.X^x.val) (p u) (h u)
    ((Polynomial.natDegree_X_pow_le _).trans (Nat.le_of_lt_succ x.isLt)) (hp u) (hh u) t ht
  have hinput (l : Fin 2) u : (input l u).natDegree ≤ e := by
    have hu := H 0 u
    by_cases hl : l = 0
    · simpa only [input,hl,ite_true] using hu.1
    · simpa only [input,hl,ite_false] using hu.2.1
  have hR := finiteConvolution_restrict_encoded d e input (convolutionSplitDecoder (d+e) t) hinput
  have heval : (fun (x : Fin (d+1)) (u : Sum (Fin (e+2)) (Fin e))
      (v : Sum (Fin (d+e+2)) (Fin (d+e))) => (convolutionTwoSectorCoeff d e x u v).eval t) =
      (fun x u v => ∑ l, ∑ k, (Polynomial.X^x.val*input l u).coeff k.val *
        convolutionSplitDecoder (d+e) t l k v) := by
    funext x u v
    have hf (l : Fin 2) : (Polynomial.X^x.val * input l u).natDegree ≤ d+e :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        ((Polynomial.natDegree_X_pow_le _).trans (Nat.le_of_lt_succ x.isLt)) (hinput l u))
    rw [convolutionSplitDecoder_correct (d+e) t _ hf v]
    have hup := (H x u).2.2.1
    have hlo := (H x u).2.2.2
    change convolutionSplitPlus (Polynomial.X^x.val*a u) (Polynomial.X^x.val*b u) = _ at hup
    change Polynomial.C t*convolutionSplitMinus (d+e) (Polynomial.X^x.val*b u) = _ at hlo
    cases v with
    | inl j =>
      simp only [convolutionTwoSectorCoeff,Polynomial.eval_C,input,ite_true,
        show (1 : Fin 2) ≠ 0 by decide,ite_false,hup]
      rfl
    | inr j =>
      simp only [convolutionTwoSectorCoeff,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_C,input,show (1 : Fin 2) ≠ 0 by decide,ite_false,hlo,
        Polynomial.coeff_add,Polynomial.coeff_C_mul,mul_assoc]
      rfl
  rwa [heval]

theorem convolutionTwoSector_degree {K : Type*} [CommRing K] (d e : ℕ)
    (x : Fin (d+1)) (u : Sum (Fin (e+2)) (Fin e)) (v : Sum (Fin (d+e+2)) (Fin (d+e))) :
    (convolutionTwoSectorCoeff (K := K) d e x u v).natDegree ≤ 1 := by
  cases v with
  | inl _ => simp [convolutionTwoSectorCoeff]
  | inr _ =>
    dsimp only [convolutionTwoSectorCoeff]
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact (Polynomial.natDegree_mul_le).trans (by
        rw [Polynomial.natDegree_C, add_zero]
        exact Polynomial.natDegree_X_le)

/-- The finite two-sector degeneration supplies the corresponding
character comparison on the split coordinates. -/
theorem convolutionTwoSector_character_le {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K) (d e : ℕ) (he : 0 < e) :
    χ.value (fun (x : Fin (d+1)) u v => (convolutionTwoSectorCoeff d e x u v).eval 0) ≤
      χ.value (fun (x : Fin (d+1)) (y : Fin 2 × Fin (e+1)) (z : Fin 2 × Fin (d+e+1)) =>
        if y.1 = z.1 then finiteConvolutionTensor K d e x y.2 z.2 else 0) :=
  χ.degeneration_le _ (convolutionTwoSectorCoeff d e) 1
    (convolutionTwoSector_degree d e) (convolutionTwoSector_restrict d e he)

/-- At parameter zero only the two matched convolution sectors survive. -/
theorem convolutionTwoSector_eval_zero {K : Type*} [CommRing K] (d e : ℕ)
    (x : Fin (d+1)) (u : Sum (Fin (e+2)) (Fin e)) (v : Sum (Fin (d+e+2)) (Fin (d+e))) :
    (convolutionTwoSectorCoeff (K := K) d e x u v).eval 0 =
      match u,v with
      | .inl y,.inl z => if x.val+y.val = z.val then 1 else 0
      | .inr y,.inr z => if x.val+y.val = z.val then 1 else 0
      | _,_ => 0 := by
  cases u <;> cases v <;> simp [convolutionTwoSectorCoeff,convolutionSplitUpperBasis,
    convolutionSplitLowerBasis,← pow_add,Polynomial.coeff_X_pow,eq_comm] <;> split <;> simp

/-- The character value of two matched copies is the character value
of the original tensor times the value of a size-two dot product. -/
theorem convolutionMatchedTwo_value {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1) (d e : ℕ) (p : ℝ)
    (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    χ.value (fun (x : Fin (d+1)) (y : Fin 2 × Fin (e+1)) (z : Fin 2 × Fin (d+e+1)) =>
      if y.1 = z.1 then finiteConvolutionTensor K d e x y.2 z.2 else 0) =
        (2 : ℝ)^p * χ.value (finiteConvolutionTensor K d e) := by
  have h := χ.reindex (fun (x : Fin (d+1)) (y : Fin (e+1) × Fin 2) (z : Fin (d+e+1) × Fin 2) =>
    if y.2 = z.2 then finiteConvolutionTensor K d e x y.1 z.1 else 0)
    (Equiv.refl _) (Equiv.prodComm _ _) (Equiv.prodComm _ _)
  rw [χ.tensor_dot_eq hnormal _ 2 (by decide), ← hparam] at h
  exact h

/-- Adjacent convolution lengths satisfy the finite midpoint
inequality after taking the inverse dot-exponent power. -/
theorem convolutionTwoSector_midpoint {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (hnormal : χ.value (fun (_ _ _ : Unit) => (1 : K)) = 1)
    (hroot : ∀ M : ℕ, 0 < M → ∃ ζ : K, IsPrimitiveRoot ζ (2*M))
    (d e : ℕ) (he : 0 < e) (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) :
    (χ.value (finiteConvolutionTensor K d (e+1)))^(1/p) +
      (χ.value (finiteConvolutionTensor K d (e-1)))^(1/p) ≤
      2*(χ.value (finiteConvolutionTensor K d e))^(1/p) := by
  let U := Sum (Fin (e+2)) (Fin e)
  let V := Sum (Fin (d+e+2)) (Fin (d+e))
  let B (x : Fin (d+1)) (u : U) (v : V) := (convolutionTwoSectorCoeff (K := K) d e x u v).eval 0
  let f : U → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  let g : V → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  let S (l : Fin 2) x u v := if f u = l ∧ g v = l then B x u v else 0
  have hmasked : (fun x u v => if f u = g v then B x u v else 0) = B := by
    funext x u v
    cases u <;> cases v <;> simp [f,g,B,convolutionTwoSector_eval_zero]
  have hrestrict := χ.monotone (finiteTensor_restrict_matching_labels B f g)
  rw [hmasked] at hrestrict
  have hsum := sharedLeg_character_power_sum χ hnormal hroot S p hp hparam
  have h₀ : FiniteTensorRestriction (S 0) (finiteConvolutionTensor K d (e+1)) := by
    have h := finiteTensor_restrict_reindex_scale (S 0) id (Sum.inl : Fin (e+2) → U)
      (Sum.inl : Fin (d+e+2) → V) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    change FiniteTensorRestriction (S 0)
      (fun (x : Fin (d+1)) (y : Fin (e+2)) (z : Fin (d+e+2)) =>
        if x.val+y.val = z.val then 1 else 0)
    simpa [S,f,g,B,convolutionTwoSector_eval_zero,finiteConvolutionTensor,Nat.add_assoc] using h
  have h₁ : FiniteTensorRestriction (S 1) (finiteConvolutionTensor K d (e-1)) := by
    let fy (y : Fin (e-1+1)) : U := .inr (Fin.cast (by omega) y)
    let fz (z : Fin (d+(e-1)+1)) : V := .inr (Fin.cast (by omega) z)
    have h := finiteTensor_restrict_reindex_scale (S 1) id fy fz (fun _ => 1) (fun _ => 1) (fun _ => 1)
    change FiniteTensorRestriction (S 1)
      (fun (x : Fin (d+1)) (y : Fin (e-1+1)) (z : Fin (d+(e-1)+1)) =>
        if x.val+y.val = z.val then 1 else 0)
    simpa [S,f,g,B,fy,fz,convolutionTwoSector_eval_zero,finiteConvolutionTensor] using h
  have hB := convolutionTwoSector_character_le χ d e he
  rw [convolutionMatchedTwo_value χ hnormal d e p hparam] at hB
  have hpow := Real.rpow_le_rpow (χ.nonneg _) (hrestrict.trans hB) (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (by positivity) (χ.nonneg _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show p*(1/p) = 1 by field_simp [hp.ne'], Real.rpow_one] at hpow
  rw [Fin.sum_univ_two] at hsum
  have hhi := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₀) (one_div_nonneg.mpr hp.le)
  have hlo := Real.rpow_le_rpow (χ.nonneg _) (χ.monotone h₁) (one_div_nonneg.mpr hp.le)
  exact (add_le_add hhi hlo).trans (hsum.trans hpow)

/-- A product of two blocks of length m has one remainder block and
at most one carry block in the basis of powers of X^m-1. -/
theorem convolutionReplication_block {K : Type*} [Field K] (m : ℕ) (hm : 0 < m)
    (a b : Polynomial K) (ha : a.natDegree < m) (hb : b.natDegree < m) :
    let P := (Polynomial.X : Polynomial K)^m-Polynomial.C 1
    let q := (a*b) %ₘ P
    let c := (a*b) /ₘ P
    q.natDegree < m ∧ c.natDegree < m ∧ q+P*c = a*b := by
  let P := (Polynomial.X : Polynomial K)^m-Polynomial.C 1
  have hmonic : P.Monic := Polynomial.monic_X_pow_sub_C 1 hm.ne'
  have hd : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hne : P ≠ 1 := by
    intro he
    rw [he,Polynomial.natDegree_one] at hd
    omega
  refine ⟨?_,?_,Polynomial.modByMonic_add_div _ _⟩
  · change ((a*b) %ₘ P).natDegree < m
    rw [← hd]
    exact Polynomial.natDegree_modByMonic_lt (a*b) hmonic hne
  · change ((a*b) /ₘ P).natDegree < m
    rw [Polynomial.natDegree_divByMonic _ hmonic,hd]
    have hdeg : (a*b).natDegree ≤ a.natDegree+b.natDegree := Polynomial.natDegree_mul_le
    omega

/-- Remainder evaluation at a root of the block modulus equals
pointwise multiplication of the two evaluated blocks. -/
theorem convolutionReplication_eval {K : Type*} [Field K] (m : ℕ)
    (a b : Polynomial K) (α : K) (hα : α^m = 1) :
    ((a*b) %ₘ ((Polynomial.X : Polynomial K)^m-Polynomial.C 1)).eval α =
      a.eval α*b.eval α := by
  have h := congrArg (fun p : Polynomial K => p.eval α)
    (Polynomial.modByMonic_add_div (a*b) ((Polynomial.X : Polynomial K)^m-Polynomial.C 1))
  simpa only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_X,hα,sub_self,zero_mul,add_zero] using h

/-- Products in the block basis split into the no-carry block at
index a+b and the carry block at index a+b+1. -/
theorem convolutionReplication_basis_mul {K : Type*} [CommRing K]
    (P f g : Polynomial K) (a b : ℕ) :
    (f*P^a)*(g*P^b) = ((f*g) %ₘ P)*P^(a+b) + ((f*g) /ₘ P)*P^(a+b+1) := by
  calc
    _ = (f*g)*P^(a+b) := by rw [pow_add]; ring
    _ = (((f*g) %ₘ P)+P*((f*g) /ₘ P))*P^(a+b) :=
      congrArg (fun x => x*P^(a+b)) (Polynomial.modByMonic_add_div (f*g) P).symm
    _ = _ := by rw [pow_succ]; ring

/-- After input rescaling, the output block at a+b retains its weight,
and the carry block at a+b+1 acquires exactly one parameter factor. -/
theorem convolutionReplication_weights {K : Type*} [Field K]
    (t : K) (ht : t ≠ 0) (a b : ℕ) :
    t^(-(a : ℤ))*t^(-(b : ℤ))*t^((a+b : ℕ) : ℤ) = 1 ∧
      t^(-(a : ℤ))*t^(-(b : ℤ))*t^((a+b+1 : ℕ) : ℤ) = t := by
  constructor
  · rw [← zpow_add₀ ht,← zpow_add₀ ht]
    push_cast
    rw [show -(a : ℤ)+(-(b : ℤ))+((a : ℤ)+b) = 0 by ring,zpow_zero]
  · rw [← zpow_add₀ ht,← zpow_add₀ ht]
    push_cast
    rw [show -(a : ℤ)+(-(b : ℤ))+((a : ℤ)+b+1) = 1 by ring,zpow_one]


/-- Uniqueness of monic division makes both the quotient and
remainder linear in the dividend. -/
theorem convolutionMonicDiv_smul {K : Type*} [Field K] (P : Polynomial K)
    (hp : P.Monic) (t : K) (f : Polynomial K) :
    (t • f) /ₘ P = t • (f /ₘ P) ∧ (t • f) %ₘ P = t • (f %ₘ P) := by
  apply Polynomial.div_modByMonic_unique _ _ hp
  simp only [Polynomial.smul_eq_C_mul]
  constructor
  · calc
      _ = Polynomial.C t*((f %ₘ P)+P*(f /ₘ P)) := by ring
      _ = _ := by rw [Polynomial.modByMonic_add_div]
  · by_cases ht : t = 0
    · simpa [ht] using (Ne.bot_lt (show P.degree ≠ ⊥ from
        fun h => hp.ne_zero (Polynomial.degree_eq_bot.1 h)))
    · rw [Polynomial.degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr ht)]
      exact Polynomial.degree_modByMonic_lt _ hp

noncomputable def convolutionMonicQuotient {K : Type*} [Field K]
    (P : Polynomial K) (hp : P.Monic) : Polynomial K →ₗ[K] Polynomial K where
  toFun f := f /ₘ P
  map_add' f g := by
    apply (Polynomial.div_modByMonic_unique (f /ₘ P+g /ₘ P) (f %ₘ P+g %ₘ P) hp ?_).1
    refine ⟨?_,(Polynomial.degree_add_le _ _).trans_lt
      (max_lt (Polynomial.degree_modByMonic_lt _ hp) (Polynomial.degree_modByMonic_lt _ hp))⟩
    calc
      _ = (f %ₘ P+P*(f /ₘ P)) + (g %ₘ P+P*(g /ₘ P)) := by ring
      _ = _ := by rw [Polynomial.modByMonic_add_div, Polynomial.modByMonic_add_div]
  map_smul' t f := (convolutionMonicDiv_smul P hp t f).1

noncomputable def convolutionMonicRemainder {K : Type*} [Field K]
    (P : Polynomial K) (hp : P.Monic) : Polynomial K →ₗ[K] Polynomial K where
  toFun f := f %ₘ P
  map_add' f g := Polynomial.add_modByMonic f g
  map_smul' t f := (convolutionMonicDiv_smul P hp t f).2

/-- Decode the nth block by removing n powers of the block modulus
and taking the remainder of the resulting polynomial. -/
noncomputable def convolutionBlockDecoder {K : Type*} [Field K]
    (P : Polynomial K) (hp : P.Monic) : ℕ → Polynomial K →ₗ[K] Polynomial K
  | 0 => convolutionMonicRemainder P hp
  | n+1 => (convolutionBlockDecoder P hp n).comp (convolutionMonicQuotient P hp)

theorem convolutionBlockDecoder_basis {K : Type*} [Field K]
    (P f : Polynomial K) (hp : P.Monic) (hf : f.degree < P.degree) (n a : ℕ) :
    convolutionBlockDecoder P hp n (f*P^a) = if n = a then f else 0 := by
  induction n generalizing a with
  | zero =>
    cases a with
    | zero =>
      simpa [convolutionBlockDecoder,convolutionMonicRemainder] using
        (Polynomial.modByMonic_eq_self_iff hp).2 hf
    | succ a =>
      simp only [convolutionBlockDecoder,convolutionMonicRemainder,LinearMap.coe_mk,
        AddHom.coe_mk, Nat.zero_ne_add_one, ite_false,pow_succ,← mul_assoc]
      exact Polynomial.mul_self_modByMonic hp
  | succ n ih =>
    cases a with
    | zero =>
      simp only [pow_zero,mul_one,convolutionBlockDecoder,LinearMap.comp_apply,
        convolutionMonicQuotient,LinearMap.coe_mk,AddHom.coe_mk,
        (Polynomial.divByMonic_eq_zero_iff hp).2 hf,map_zero,Nat.succ_ne_zero,ite_false]
    | succ a =>
      simp only [convolutionBlockDecoder,LinearMap.comp_apply,convolutionMonicQuotient,
        LinearMap.coe_mk,AddHom.coe_mk,Nat.succ_inj]
      rw [pow_succ,← mul_assoc,mul_comm (f*P^a) P,Polynomial.mul_divByMonic_cancel_left _ hp,ih]

/-- Decoding the rescaled product preserves the remainder at its
product index and leaves exactly one parameter factor on the carry. -/
theorem convolutionReplication_decoded {K : Type*} [Field K] (m : ℕ) (hm : 0 < m)
    (f g : Polynomial K) (hf : f.natDegree < m) (hg : g.natDegree < m)
    (t : K) (ht : t ≠ 0) (a b n : ℕ) :
    let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
    let hp : P.Monic := Polynomial.monic_X_pow_sub_C _ hm.ne'
    t^(n : ℤ) • convolutionBlockDecoder P hp n
      ((t^(-(a : ℤ)) • (f*P^a))*(t^(-(b : ℤ)) • (g*P^b))) =
      (if n = a+b then (f*g) %ₘ P else 0) +
      (if n = a+b+1 then t • ((f*g) /ₘ P) else 0) := by
  let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
  let hp : P.Monic := Polynomial.monic_X_pow_sub_C _ hm.ne'
  obtain ⟨hq,hc,_⟩ := convolutionReplication_block m hm f g hf hg
  have hP : P.degree = (m : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero]
    exact congrArg (fun j : ℕ => (j : WithBot ℕ)) Polynomial.natDegree_X_pow_sub_C
  have small (q : Polynomial K) (hq : q.natDegree < m) : q.degree < P.degree := by
    rw [hP]
    exact q.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hq)
  change t^(n : ℤ) • convolutionBlockDecoder P hp n
    ((t^(-(a : ℤ)) • (f*P^a))*(t^(-(b : ℤ)) • (g*P^b))) = _
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_smul,
    mul_comm (t^(n : ℤ)),convolutionReplication_basis_mul,map_add,
    convolutionBlockDecoder_basis P _ hp (small _ hq),
    convolutionBlockDecoder_basis P _ hp (small _ hc),smul_add]
  have hw := convolutionReplication_weights t ht a b
  by_cases h₁ : n = a+b
  · subst n
    simp only [ite_true, if_neg (Nat.ne_of_lt (Nat.lt_succ_self (a+b))),
      hw.1,one_smul,smul_zero,add_zero]
  · by_cases h₂ : n = a+b+1
    · subst n
      simp only [ite_true, if_neg (Nat.ne_of_gt (Nat.lt_succ_self (a+b))),
        hw.2,smul_zero,zero_add]
    · simp [h₁,h₂]

/-- Polynomials of bounded degree expand in the finite monomial basis. -/
theorem finiteConvolution_monomial_expansion {K : Type*} [CommRing K]
    (d : ℕ) (f : Polynomial K) (hf : f.natDegree ≤ d) :
    f = ∑ i : Fin (d+1), Polynomial.C (f.coeff i.val)*Polynomial.X^i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Polynomial.C (f.coeff i)*Polynomial.X^i)]
  exact Polynomial.as_sum_range_C_mul_X_pow' f (Nat.lt_succ_of_le hf)

/-- Encoding both finite inputs as polynomials and linearly decoding
their product is a restriction of ordinary convolution. -/
theorem finiteConvolution_restrict_polynomial {K U V W : Type*} [CommRing K]
    (d e : ℕ) (A : U → Polynomial K) (B : V → Polynomial K)
    (C : W → Polynomial K →ₗ[K] K)
    (hA : ∀ u, (A u).natDegree ≤ d) (hB : ∀ v, (B v).natDegree ≤ e) :
    FiniteTensorRestriction (finiteConvolutionTensor K d e)
      (fun u v w => C w (A u*B v)) := by
  refine ⟨fun x u => (A u).coeff x.val, fun y v => (B v).coeff y.val,
    fun z w => C w (Polynomial.X^z.val), ?_⟩
  intro u v w
  dsimp only
  calc
    _ = ∑ x : Fin (d+1), ∑ y : Fin (e+1),
        (A u).coeff x.val * (B v).coeff y.val * C w (Polynomial.X^(x.val+y.val)) := by
      conv_lhs =>
        rw [finiteConvolution_monomial_expansion d (A u) (hA u),
          finiteConvolution_monomial_expansion e (B v) (hB v)]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      have hp : Polynomial.C ((A u).coeff x.val)*Polynomial.X^x.val *
          (Polynomial.C ((B v).coeff y.val)*Polynomial.X^y.val) =
          ((A u).coeff x.val * (B v).coeff y.val) • (Polynomial.X^(x.val+y.val)) := by
        rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul, pow_add]
        ring
      rw [hp,map_smul,smul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      let z : Fin (d+e+1) := ⟨x.val+y.val, by
        have hx := x.isLt
        have hy := y.isLt
        omega⟩
      rw [Fintype.sum_eq_single z]
      · simp [finiteConvolutionTensor,z]
      · intro w' hw'
        have hne : x.val+y.val ≠ w'.val := fun h => hw' (Fin.ext h.symm)
        simp [finiteConvolutionTensor,hne]

/-- The evaluation basis block for a root label and block index fits
inside the corresponding enlarged convolution input. -/
theorem convolutionReplication_encoded_degree {K : Type*} [Field K]
    (m r : ℕ) (hm : 0 < m) (α : Fin m → K) (hα : Function.Injective α)
    (i : Fin m) (a : Fin (r+1)) (t : K) :
    let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
    (t • (Lagrange.basis Finset.univ α i * P^a.val)).natDegree ≤ m*(r+1)-1 := by
  let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
  have hP : P.natDegree = m := Polynomial.natDegree_X_pow_sub_C
  have hbas : (Lagrange.basis Finset.univ α i).natDegree = m-1 := by
    simpa using Lagrange.natDegree_basis hα.injOn (Finset.mem_univ i)
  have ha : a.val ≤ r := Nat.le_of_lt_succ a.isLt
  have hm' := Nat.mul_le_mul_left m ha
  calc
    _ ≤ (Lagrange.basis Finset.univ α i * P^a.val).natDegree := by
      rw [Polynomial.smul_eq_C_mul]
      exact Polynomial.natDegree_C_mul_le _ _
    _ ≤ (Lagrange.basis Finset.univ α i).natDegree + (P^a.val).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ m*(r+1)-1 := by
      rw [hbas,Polynomial.natDegree_pow,hP,Nat.mul_succ,mul_comm a.val m]
      omega

/-- Evaluating two interpolation basis elements at a common root
selects exactly the matching copy label. -/
theorem convolutionReplication_basis_remainder_eval {K : Type*} [Field K]
    (m : ℕ) (α : Fin m → K) (hα : Function.Injective α)
    (hroot : ∀ i, α i^m = 1) (i j k : Fin m) :
    (((Lagrange.basis Finset.univ α i)*(Lagrange.basis Finset.univ α j)) %ₘ
      ((Polynomial.X : Polynomial K)^m-Polynomial.C 1)).eval (α k) =
      if i = k ∧ j = k then 1 else 0 := by
  rw [convolutionReplication_eval _ _ _ _ (hroot k)]
  have hb (l : Fin m) : (Lagrange.basis Finset.univ α l).eval (α k) =
      if l = k then 1 else 0 := by
    by_cases h : l = k
    · subst l
      simpa using Lagrange.eval_basis_self hα.injOn (Finset.mem_univ k)
    · rw [if_neg h]
      exact Lagrange.eval_basis_of_ne h (Finset.mem_univ _)
  rw [hb i,hb j]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi,hj]

/-- The polynomial coefficient for replication separates the
no-carry and carry evaluations. -/
noncomputable def convolutionReplicationCoeff {K : Type*} [Field K] (m : ℕ)
    (α : Fin m → K) (i j k : Fin m) (a b n : ℕ) : Polynomial K :=
  let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
  let F := Lagrange.basis Finset.univ α i * Lagrange.basis Finset.univ α j
  if n = a+b then Polynomial.C ((F %ₘ P).eval (α k))
  else if n = a+b+1 then Polynomial.X*Polynomial.C ((F /ₘ P).eval (α k)) else 0

/-- At nonzero parameters the replication polynomial is a finite
restriction of the enlarged convolution. -/
theorem convolutionReplication_restrict {K : Type*} [Field K]
    (m r s : ℕ) (hm : 0 < m) (α : Fin m → K) (hα : Function.Injective α)
    (t : K) (ht : t ≠ 0) :
    FiniteTensorRestriction (finiteConvolutionTensor K (m*(r+1)-1) (m*(s+1)-1))
      (fun (x : Fin m × Fin (r+1)) (y : Fin m × Fin (s+1)) (z : Fin m × Fin (r+s+1)) =>
        (convolutionReplicationCoeff m α x.1 y.1 z.1 x.2.val y.2.val z.2.val).eval t) := by
  let P : Polynomial K := Polynomial.X^m-Polynomial.C 1
  let hp : P.Monic := Polynomial.monic_X_pow_sub_C _ hm.ne'
  let B (i : Fin m) := Lagrange.basis Finset.univ α i
  let encode (n : ℕ) (x : Fin m × Fin (n+1)) := t^(-(x.2.val : ℤ)) • (B x.1 * P^x.2.val)
  let evalMap (k : Fin m) : Polynomial K →ₗ[K] K :=
    { toFun := fun f => f.eval (α k)
      map_add' := fun f g => Polynomial.eval_add
      map_smul' := fun a f => by simp [Polynomial.smul_eq_C_mul] }
  let decode (z : Fin m × Fin (r+s+1)) : Polynomial K →ₗ[K] K :=
    t^(z.2.val : ℤ) • ((evalMap z.1).comp (convolutionBlockDecoder P hp z.2.val))
  have hr := finiteConvolution_restrict_polynomial _ _ (encode r) (encode s) decode
    (fun x => convolutionReplication_encoded_degree m r hm α hα x.1 x.2 _)
    (fun x => convolutionReplication_encoded_degree m s hm α hα x.1 x.2 _)
  have he : (fun (x : Fin m × Fin (r+1)) (y : Fin m × Fin (s+1)) (z : Fin m × Fin (r+s+1)) =>
      (convolutionReplicationCoeff m α x.1 y.1 z.1 x.2.val y.2.val z.2.val).eval t) =
      (fun x y z => decode z (encode r x * encode s y)) := by
    funext x y z
    have hb (i : Fin m) : (B i).natDegree < m := by
      dsimp only [B]
      rw [Lagrange.natDegree_basis hα.injOn (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      omega
    have h := congrArg (evalMap z.1)
      (convolutionReplication_decoded m hm (B x.1) (B y.1) (hb x.1) (hb y.1)
        t ht x.2.val y.2.val z.2.val)
    rw [map_smul,map_add] at h
    change _ = t^(z.2.val : ℤ) * evalMap z.1 (convolutionBlockDecoder P hp z.2.val
      (encode r x * encode s y))
    rw [← smul_eq_mul,h]
    by_cases h₀ : z.2.val = x.2.val+y.2.val
    · simp [convolutionReplicationCoeff,h₀,B,evalMap]
    · by_cases h₁ : z.2.val = x.2.val+y.2.val+1
      · simp [convolutionReplicationCoeff,h₁,B,evalMap,Polynomial.smul_eq_C_mul]
        exact mul_comm _ _
      · simp [convolutionReplicationCoeff,h₀,h₁,evalMap]
  rwa [he]

/-- Replication forces linear growth of the convolution character
when both input lengths are enlarged by the same positive factor. -/
theorem convolutionReplication_character {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K) (m r s : ℕ) (hm : 0 < m)
    (α : Fin m → K) (hα : Function.Injective α) (hroot : ∀ i, α i^m = 1) :
    (m : ℝ)*χ.value (finiteConvolutionTensor K r s) ≤
      χ.value (finiteConvolutionTensor K (m*(r+1)-1) (m*(s+1)-1)) := by
  let P (x : Fin m × Fin (r+1)) (y : Fin m × Fin (s+1)) (z : Fin m × Fin (r+s+1)) :=
    convolutionReplicationCoeff m α x.1 y.1 z.1 x.2.val y.2.val z.2.val
  have hd (x : Fin m × Fin (r+1)) (y : Fin m × Fin (s+1)) (z : Fin m × Fin (r+s+1)) :
      (P x y z).natDegree ≤ 1 := by
    dsimp only [P,convolutionReplicationCoeff]
    split_ifs
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C,add_zero]
        exact Polynomial.natDegree_X_le)
    · simp
  have h := χ.degeneration_le _ P 1 hd (convolutionReplication_restrict m r s hm α hα)
  have he : (fun x y z => (P x y z).eval 0) =
      finiteTensorCopies (L := Fin m) (finiteConvolutionTensor K r s) := by
    funext x y z
    have hbase := convolutionReplication_basis_remainder_eval m α hα hroot x.1 y.1 z.1
    by_cases h₀ : z.2.val = x.2.val+y.2.val
    · simp only [P,convolutionReplicationCoeff,if_pos h₀,Polynomial.eval_C,hbase,
        finiteTensorCopies,finiteConvolutionTensor,if_pos h₀.symm]
      by_cases hx : x.1 = z.1 <;> by_cases hy : y.1 = z.1 <;> simp [hx,hy] <;> exact Ne.symm hy
    · have h₀' : x.2.val+y.2.val ≠ z.2.val := Ne.symm h₀
      by_cases h₁ : z.2.val = x.2.val+y.2.val+1 <;>
        simp [P,convolutionReplicationCoeff,finiteTensorCopies,finiteConvolutionTensor,h₀,h₀',h₁]
  rwa [he,χ.copies,Fintype.card_fin] at h

/-- Rounding a scaled nonnegative length down changes the normalized
length by at most the reciprocal of the scale. -/
theorem scaled_floor_tendsto (x : ℝ) (hx : 0 ≤ x) :
    Filter.Tendsto (fun n : ℕ => (⌊(n : ℝ)*x⌋₊ : ℝ)/(n : ℝ))
      Filter.atTop (nhds x) := by
  have hinv : Filter.Tendsto (fun n : ℕ => 1/(n : ℝ)) Filter.atTop (nhds 0) := by
    rw [show (fun n : ℕ => 1/(n : ℝ)) = (fun t : ℝ => t⁻¹) ∘ (fun n : ℕ => (n : ℝ)) from
      funext fun _ => one_div _]
    exact (tendsto_inv_atTop_zero : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0)).comp
      tendsto_natCast_atTop_atTop
  have hlo : Filter.Tendsto (fun n : ℕ => x-1/(n : ℝ)) Filter.atTop (nhds x) := by
    simpa only [sub_zero] using hinv.const_sub x
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (le_div_iff₀ hn').2
    rw [sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith only [Nat.lt_floor_add_one ((n : ℝ)*x)]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_iff₀ hn').2 (by
      rw [mul_comm x]
      exact Nat.floor_le (mul_nonneg hn'.le hx))

/-- Normalized convolution values on the integer grid. -/
noncomputable def scaledConvolutionSample (F : ℕ → ℕ → ℝ) (x y : ℝ) (n : ℕ) : ℝ :=
  F ⌊(n : ℝ)*x⌋₊ ⌊(n : ℝ)*y⌋₊ / (n : ℝ)

noncomputable def scaledConvolutionProfile (F : ℕ → ℕ → ℝ) (x y : ℝ) : ℝ :=
  sSup (Set.range (scaledConvolutionSample F x y))

/-- Monotonicity and integer replication propagate each finite-scale
lower bound to all sufficiently large scales. -/
theorem scaledConvolution_tendsto (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Filter.Tendsto (scaledConvolutionSample F x y) Filter.atTop
      (nhds (scaledConvolutionProfile F x y)) := by
  let A := scaledConvolutionSample F x y
  have hbd : BddAbove (Set.range A) := by
    refine ⟨x+y,?_⟩
    rintro _ ⟨n,rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [A,scaledConvolutionSample] using add_nonneg hx hy
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    change F _ _ / (n : ℝ) ≤ x+y
    apply (div_le_iff₀ hn').2
    apply (hupper _ _).trans
    linarith only [Nat.floor_le (mul_nonneg hn'.le hx), Nat.floor_le (mul_nonneg hn'.le hy)]
  apply tendsto_order.2
  constructor
  · intro z hz
    obtain ⟨_,⟨m,rfl⟩,hm⟩ := exists_lt_of_lt_csSup (Set.range_nonempty A) hz
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · have hz' : z < 0 := by simpa [A,scaledConvolutionSample] using hm
      exact Filter.Eventually.of_forall fun n => hz'.trans_le (div_nonneg (hnn _ _) (by positivity))
    let f := F ⌊(m : ℝ)*x⌋₊ ⌊(m : ℝ)*y⌋₊
    have hquot : Filter.Tendsto (fun n : ℕ => ((n/m : ℕ) : ℝ)/(n : ℝ)) Filter.atTop
        (nhds (1/(m : ℝ))) := by
      simpa only [mul_one_div,Nat.floor_div_natCast,Nat.floor_natCast] using
        scaled_floor_tendsto (1/(m : ℝ)) (by positivity)
    have hlim : Filter.Tendsto (fun n : ℕ => ((n/m : ℕ) : ℝ)*f/(n : ℝ)) Filter.atTop (nhds (A m)) := by
      simpa [A,scaledConvolutionSample,f,div_eq_mul_inv,mul_left_comm,mul_assoc,mul_comm] using
        hquot.mul_const f
    filter_upwards [hlim.eventually (eventually_gt_nhds hm)] with n hn
    apply hn.trans_le
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hcompare (u : ℝ) (hu : 0 ≤ u) :
        (n/m)*⌊(m : ℝ)*u⌋₊ ≤ ⌊(n : ℝ)*u⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_mul]
      calc
        _ ≤ ((n/m : ℕ) : ℝ)*((m : ℝ)*u) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg (by positivity) hu)) (by positivity)
        _ = (((n/m)*m : ℕ) : ℝ)*u := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self n m) hu
    exact (hrep (n/m) _ _).trans (hmono _ _ _ _ (hcompare x hx) (hcompare y hy))
  · intro z hz
    exact Filter.Eventually.of_forall fun n => (le_csSup hbd ⟨n,rfl⟩).trans_lt hz

/-- The normalized profile is homogeneous under positive integer
scaling, by restricting its defining limit to a subsequence. -/
theorem scaledConvolutionProfile_nat_scale (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) (hk : 0 < k) :
    scaledConvolutionProfile F ((k : ℝ)*x) ((k : ℝ)*y) =
      (k : ℝ)*scaledConvolutionProfile F x y := by
  have hsub : Filter.Tendsto (fun n : ℕ => n*k) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (g := fun n : ℕ => n*k) _ Filter.tendsto_id
    intro n
    exact Nat.le_mul_of_pos_right n hk
  have h := (scaledConvolution_tendsto F hnn hupper hmono hrep x y hx hy).comp hsub
  apply tendsto_nhds_unique
    (scaledConvolution_tendsto F hnn hupper hmono hrep _ _ (by positivity) (by positivity))
  apply (h.const_mul (k : ℝ)).congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [Function.comp_apply,scaledConvolutionSample,Nat.cast_mul,mul_assoc]
  field_simp [hn',hk']

/-- Coordinatewise monotonicity passes to the limiting profile. -/
theorem scaledConvolutionProfile_mono (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxu : x ≤ u) (hyv : y ≤ v) :
    scaledConvolutionProfile F x y ≤ scaledConvolutionProfile F u v := by
  apply le_of_tendsto_of_tendsto'
    (scaledConvolution_tendsto F hnn hupper hmono hrep x y hx hy)
    (scaledConvolution_tendsto F hnn hupper hmono hrep u v (hx.trans hxu) (hy.trans hyv))
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply hmono
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left hxu (by positivity))
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left hyv (by positivity))

/-- Positive rational scaling follows by clearing the denominator
with integer homogeneity. -/
theorem scaledConvolutionProfile_rat_scale (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (q : ℚ) (hq : 0 < q) :
    scaledConvolutionProfile F ((q : ℝ)*x) ((q : ℝ)*y) =
      (q : ℝ)*scaledConvolutionProfile F x y := by
  let a := q.num.toNat
  let b := q.den
  have ha : 0 < a := by
    have hp := Rat.num_pos.mpr hq
    dsimp [a]
    omega
  have hb : 0 < b := q.den_pos
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have he : (b : ℝ)*(q : ℝ) = a := by
    rw [Rat.cast_def]
    have hcast : (a : ℝ) = (q.num : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_pos.mpr hq).le)
    rw [hcast, mul_comm, div_mul_cancel₀ _ (show (q.den : ℝ) ≠ 0 from hb'.ne')]
  have h₁ := scaledConvolutionProfile_nat_scale F hnn hupper hmono hrep
    ((q : ℝ)*x) ((q : ℝ)*y) (mul_nonneg hq'.le hx) (mul_nonneg hq'.le hy) b hb
  have h₂ := scaledConvolutionProfile_nat_scale F hnn hupper hmono hrep x y hx hy a ha
  rw [← mul_assoc, he, ← mul_assoc, he,h₂] at h₁
  apply mul_left_cancel₀ hb'.ne'
  rw [← mul_assoc, he]
  exact h₁.symm

/-- Monotonicity and density of the positive rationals extend
homogeneity to positive real scales. -/
theorem scaledConvolutionProfile_real_scale (F : ℕ → ℕ → ℝ)
    (hnn : ∀ a b, 0 ≤ F a b)
    (hupper : ∀ a b, F a b ≤ (a : ℝ)+b)
    (hmono : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d)
    (hrep : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b))
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℝ) (ht : 0 < t) :
    scaledConvolutionProfile F (t*x) (t*y) = t*scaledConvolutionProfile F x y := by
  let G := scaledConvolutionProfile F
  have compare (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) : G (u*x) (u*y) ≤ G (v*x) (v*y) :=
    scaledConvolutionProfile_mono F hnn hupper hmono hrep
      (mul_nonneg hu.le hx) (mul_nonneg hu.le hy)
      (mul_le_mul_of_nonneg_right huv hx) (mul_le_mul_of_nonneg_right huv hy)
  have hscale (q : ℚ) (hq : 0 < q) : G ((q : ℝ)*x) ((q : ℝ)*y) = (q : ℝ)*G x y :=
    scaledConvolutionProfile_rat_scale F hnn hupper hmono hrep x y hx hy q hq
  apply le_antisymm
  · obtain ⟨q,_,hqt,hq⟩ := Real.exists_seq_rat_strictAnti_tendsto t
    apply ge_of_tendsto (hq.mul_const (G x y))
    apply Filter.Eventually.of_forall
    intro n
    have hn := ht.trans (hqt n)
    rw [← hscale (q n) (by exact_mod_cast hn)]
    exact compare t (q n) ht (hqt n).le
  · obtain ⟨q,_,hqt,hq⟩ := Real.exists_seq_rat_strictMono_tendsto t
    apply le_of_tendsto (hq.mul_const (G x y))
    filter_upwards [hq.eventually (eventually_gt_nhds ht)] with n hn
    rw [← hscale (q n) (by exact_mod_cast hn)]
    exact compare (q n) t hn (hqt n).le


/-- The finite convolution estimates needed to pass to the
homogeneous profile. Lengths are actual dimensions, including zero. -/
structure ConvolutionGridLaws (F : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ a b, 0 ≤ F a b
  upper : ∀ a b, F a b ≤ (a : ℝ)+b
  monotone : ∀ a b c d, a ≤ c → b ≤ d → F a b ≤ F c d
  replicate : ∀ k a b : ℕ, (k : ℝ)*F a b ≤ F (k*a) (k*b)

theorem ConvolutionGridLaws.power_tendsto {F : ℕ → ℕ → ℝ} (hF : ConvolutionGridLaws F)
    (x y q : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q) :
    Filter.Tendsto (fun n : ℕ => (scaledConvolutionSample F x y n)^q) Filter.atTop
      (nhds ((scaledConvolutionProfile F x y)^q)) :=
  (scaledConvolution_tendsto F hF.nonneg hF.upper hF.monotone hF.replicate x y hx hy).rpow_const
    (Or.inr hq)

theorem scaledFloor_eventually_pos (x : ℝ) (hx : 0 < x) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < ⌊(n : ℝ)*x⌋₊ := by
  filter_upwards [(scaled_floor_tendsto x hx.le).eventually (eventually_gt_nhds hx)]
    with n hn
  have hh := (div_pos_iff.mp hn).resolve_right (fun h => not_lt_of_ge (Nat.cast_nonneg n) h.2)
  exact_mod_cast hh.1

/-- The finite tripling estimate passes to real lengths. Flooring
the enlarged target leaves room for the tripled rounded source. -/
theorem scaledConvolutionProfile_tripling {F G : ℕ → ℕ → ℝ}
    (hF : ConvolutionGridLaws F) (hG : ConvolutionGridLaws G)
    (q : ℝ) (hq : 0 ≤ q)
    (htrip : ∀ a b : ℕ, 0 < a → 0 < b →
      2*(F a b)^q+(G a b)^q ≤ (F a (3*b+a))^q)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    2*(scaledConvolutionProfile F x y)^q+(scaledConvolutionProfile G x y)^q ≤
      (scaledConvolutionProfile F x (3*y+x))^q := by
  apply le_of_tendsto_of_tendsto_of_frequently
    (((hF.power_tendsto x y q hx.le hy.le hq).const_mul 2).add
      (hG.power_tendsto x y q hx.le hy.le hq))
    (hF.power_tendsto x (3*y+x) q hx.le (by positivity) hq)
  apply Filter.Eventually.frequently
  filter_upwards [scaledFloor_eventually_pos x hx, scaledFloor_eventually_pos y hy]
    with n ha hb
  let a := ⌊(n : ℝ)*x⌋₊
  let b := ⌊(n : ℝ)*y⌋₊
  let c := ⌊(n : ℝ)*(3*y+x)⌋₊
  have hc : 3*b+a ≤ c := by
    apply Nat.le_floor
    push_cast
    have hn : 0 ≤ (n : ℝ) := by positivity
    have ha' : (a : ℝ) ≤ (n : ℝ)*x := Nat.floor_le (mul_nonneg hn hx.le)
    have hb' : (b : ℝ) ≤ (n : ℝ)*y := Nat.floor_le (mul_nonneg hn hy.le)
    linarith only [ha',hb']
  have h := (htrip a b ha hb).trans
    (Real.rpow_le_rpow (hF.nonneg _ _) (hF.monotone a _ a c le_rfl hc) hq)
  change 2*(F a b/(n : ℝ))^q+(G a b/(n : ℝ))^q ≤ (F a c/(n : ℝ))^q
  rw [Real.div_rpow (hF.nonneg _ _) (by positivity),
    Real.div_rpow (hG.nonneg _ _) (by positivity),Real.div_rpow (hF.nonneg _ _) (by positivity)]
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right h (Real.rpow_nonneg (by positivity) _)

/-- Adjacent midpoint inequalities give the midpoint inequality
for any pair of positive integer endpoints with an integer midpoint. -/
theorem discrete_midpoint_of_adjacent (H : ℕ → ℝ)
    (h : ∀ n : ℕ, 0 < n → H n+H (n+2) ≤ 2*H (n+1))
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hm : a+b = 2*c) :
    H a+H b ≤ 2*H c := by
  let Δ (j : ℕ) := H (j+2)-H (j+1)
  have hd : Antitone Δ := by
    apply antitone_nat_of_succ_le
    intro j
    have hh := h (j+1) (by omega)
    dsimp only [Δ]
    linarith only [hh]
  have step (u v k : ℕ) (hu : 0 < u) (huv : u ≤ v) :
      H (v+k)-H v ≤ H (u+k)-H u := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hd (show u+k-1 ≤ v+k-1 by omega)
      have eu : u+k-1+1 = u+k := by omega
      have ev : v+k-1+1 = v+k := by omega
      have eu' : u+k-1+2 = u+(k+1) := by omega
      have ev' : v+k-1+2 = v+(k+1) := by omega
      dsimp only [Δ] at hs
      rw [eu',ev',eu,ev] at hs
      linarith only [hs,ih]
  rcases le_total a b with hab | hba
  · have hu : a ≤ c := by omega
    have h₁ : a+(c-a) = c := by omega
    have h₂ : c+(c-a) = b := by omega
    have hh := step a c (c-a) ha hu
    rw [h₁,h₂] at hh
    linarith only [hh]
  · have hu : b ≤ c := by omega
    have h₁ : b+(c-b) = c := by omega
    have h₂ : c+(c-b) = a := by omega
    have hh := step b c (c-b) hb hu
    rw [h₁,h₂] at hh
    linarith only [hh]

/-- Doubling the scale aligns rounded endpoint lengths on an even
grid. Replication recovers their values, and the integer midpoint
stays below the rounded real midpoint. -/
theorem scaledConvolutionProfile_midpoint {F : ℕ → ℕ → ℝ}
    (hF : ConvolutionGridLaws F) (q : ℝ) (hq : 0 ≤ q)
    (hmid : ∀ a b : ℕ, 0 < a → 0 < b →
      (F a b)^q+(F a (b+2))^q ≤ 2*(F a (b+1))^q)
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (scaledConvolutionProfile F x y)^q+(scaledConvolutionProfile F x z)^q ≤
      2*(scaledConvolutionProfile F x ((y+z)/2))^q := by
  have hsub : Filter.Tendsto (fun n : ℕ => 2*n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) Filter.tendsto_id
  apply le_of_tendsto_of_tendsto_of_frequently
    ((hF.power_tendsto x y q hx.le hy.le hq).add (hF.power_tendsto x z q hx.le hz.le hq))
    (((hF.power_tendsto x ((y+z)/2) q hx.le (by positivity) hq).comp hsub).const_mul 2)
  apply Filter.Eventually.frequently
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ), scaledFloor_eventually_pos x hx,
    scaledFloor_eventually_pos y hy,scaledFloor_eventually_pos z hz] with n hn ha hb hc
  let a := ⌊(n : ℝ)*x⌋₊
  let b := ⌊(n : ℝ)*y⌋₊
  let c := ⌊(n : ℝ)*z⌋₊
  let A := ⌊((2*n : ℕ) : ℝ)*x⌋₊
  let B := ⌊((2*n : ℕ) : ℝ)*((y+z)/2)⌋₊
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have h2N : 0 < ((2*n : ℕ) : ℝ) := by positivity
  have hA : 2*a ≤ A := by
    apply Nat.le_floor
    push_cast
    linarith only [Nat.floor_le (mul_nonneg hN.le hx.le)]
  have hB : b+c ≤ B := by
    apply Nat.le_floor
    push_cast
    linarith only [Nat.floor_le (mul_nonneg hN.le hy.le),Nat.floor_le (mul_nonneg hN.le hz.le)]
  have hApos : 0 < A := (show 0 < 2*a by omega).trans_le hA
  have hlow (j : ℕ) : (F a j/(n : ℝ))^q ≤ (F A (2*j)/((2*n : ℕ) : ℝ))^q := by
    apply Real.rpow_le_rpow (div_nonneg (hF.nonneg _ _) hN.le) _ hq
    calc
      _ = (2*F a j)/((2*n : ℕ) : ℝ) := by push_cast; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        ((hF.replicate 2 a j).trans (hF.monotone _ _ _ _ hA le_rfl)) h2N.le
  have hi := discrete_midpoint_of_adjacent (fun j => (F A j)^q) (fun j hj => hmid A j hApos hj)
    (2*b) (2*c) (b+c) (by omega) (by omega) (by omega)
  have hi' := hi.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (hF.nonneg _ _) (hF.monotone A _ A _ le_rfl hB) hq) (by norm_num))
  change (F a b/(n : ℝ))^q+(F a c/(n : ℝ))^q ≤
    2*(F A B/((2*n : ℕ) : ℝ))^q
  refine (add_le_add (hlow b) (hlow c)).trans ?_
  simp only [Real.div_rpow (hF.nonneg _ _) h2N.le, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi' (Real.rpow_nonneg h2N.le _)

theorem finiteConvolutionTensor_restrict_lengths {K : Type} [CommSemiring K]
    {r s u v : ℕ} (hr : r ≤ u) (hs : s ≤ v) :
    FiniteTensorRestriction (finiteConvolutionTensor K u v)
      (finiteConvolutionTensor K r s) := by
  change FiniteTensorRestriction (finiteConvolutionTensor K u v) (fun (x : Fin (r+1)) (y : Fin (s+1)) (z : Fin (r+s+1)) => if x.val+y.val = z.val then 1 else 0)
  simpa [finiteConvolutionTensor] using
    (finiteTensor_restrict_reindex_scale (finiteConvolutionTensor K u v)
      (Fin.castLE (Nat.succ_le_succ hr)) (Fin.castLE (Nat.succ_le_succ hs))
      (Fin.castLE (Nat.succ_le_succ (Nat.add_le_add hr hs)))
      (fun _ => 1) (fun _ => 1) (fun _ => 1))

/-- Extend the character's convolution values to lengths with an empty input. -/
noncomputable def convolutionCharacterGrid {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) : ℕ → ℕ → ℝ
  | r+1, s+1 => χ.value (finiteConvolutionTensor K r s)
  | _, _ => 0

theorem convolutionCharacterGrid_nonneg {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) (a b : ℕ) :
    0 ≤ convolutionCharacterGrid χ a b := by
  cases a <;> cases b <;> simp [convolutionCharacterGrid, χ.nonneg]

theorem convolutionCharacterGrid_mono {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) :
    convolutionCharacterGrid χ a b ≤ convolutionCharacterGrid χ c d := by
  cases a with
  | zero => exact convolutionCharacterGrid_nonneg χ c d
  | succ a =>
    cases b with
    | zero => exact convolutionCharacterGrid_nonneg χ c d
    | succ b =>
      cases c with
      | zero => omega
      | succ c =>
        cases d with
        | zero => omega
        | succ d =>
          exact χ.monotone (finiteConvolutionTensor_restrict_lengths
            (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

theorem convolutionCharacterGrid_replicate {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (roots : ∀ m : ℕ, 0 < m → ∃ α : Fin m → K, Function.Injective α ∧ ∀ i, α i^m = 1)
    (m a b : ℕ) :
    (m : ℝ) * convolutionCharacterGrid χ a b ≤ convolutionCharacterGrid χ (m*a) (m*b) := by
  by_cases hm : m = 0
  · subst m
    simp [convolutionCharacterGrid]
  cases a with
  | zero => simp [convolutionCharacterGrid]
  | succ a =>
    cases b with
    | zero => simp [convolutionCharacterGrid]
    | succ b =>
      have hm' := Nat.pos_of_ne_zero hm
      obtain ⟨α,hα,hroot⟩ := roots m hm'
      have ha : (m*(a+1)-1)+1 = m*(a+1) :=
        Nat.sub_add_cancel (Nat.mul_pos hm' (Nat.succ_pos a))
      have hb : (m*(b+1)-1)+1 = m*(b+1) :=
        Nat.sub_add_cancel (Nat.mul_pos hm' (Nat.succ_pos b))
      rw [← ha, ← hb]
      exact convolutionReplication_character χ m a b hm' α hα hroot

theorem convolutionCharacter_upper {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K) (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1)
    (r s : ℕ) :
    χ.value (finiteConvolutionTensor K r s) ≤ (r : ℝ)+s+1 := by
  let T := fun _ _ _ : Unit => (1 : K)
  have hd : (r+1)+(s+1)-1 = r+s+1 := by omega
  obtain ⟨X,Y,Z,h⟩ := convolutionTensor_rank_upper_field K (r+1) (s+1)
  have hR : FiniteTensorRestriction (finiteTensorCopies (L := Fin ((r+1)+(s+1)-1)) T)
      (fun (i : Fin (r+1)) (j : Fin (s+1)) (k : Fin ((r+1)+(s+1)-1)) =>
        if i.val+j.val = k.val then (1 : K) else 0) := by
    refine ⟨fun t i => X t.1 i, fun t j => Y t.1 j, fun t k => Z t.1 k, ?_⟩
    intro i j k
    dsimp only
    rw [← h i j k]
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, finiteTensorCopies, T]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.sum_eq_single x]
    · rw [Fintype.sum_eq_single x]
      · simp [mul_comm, mul_left_comm]
      · intro z hz
        simp [Ne.symm hz]
    · intro y hy
      simp [Ne.symm hy]
  have hle := χ.monotone hR
  rw [χ.copies,Fintype.card_fin,show χ.value T = 1 from hunit,mul_one] at hle
  rw [hd] at hle
  push_cast at hle
  exact hle

theorem convolutionCharacterGrid_laws {K : Type} [Field K] [CharZero K]
    (χ : FiniteTensorCharacter K)
    (roots : ∀ m : ℕ, 0 < m → ∃ α : Fin m → K, Function.Injective α ∧ ∀ i, α i^m = 1)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1) :
    ConvolutionGridLaws (convolutionCharacterGrid χ) where
  nonneg := convolutionCharacterGrid_nonneg χ
  monotone := fun _ _ _ _ => convolutionCharacterGrid_mono χ
  replicate := convolutionCharacterGrid_replicate χ roots
  upper a b := by
    cases a with
    | zero => simp [convolutionCharacterGrid]
    | succ a =>
      cases b with
      | zero => simp [convolutionCharacterGrid, add_nonneg]
      | succ b =>
        simp only [convolutionCharacterGrid, Nat.cast_succ]
        linarith [convolutionCharacter_upper χ hunit a b]

theorem convolutionCharacterGrid_laws_complex (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1) :
    ConvolutionGridLaws (convolutionCharacterGrid χ) := by
  refine convolutionCharacterGrid_laws χ (fun m hm => ?_) hunit
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / m)
  have hp : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  refine ⟨fun i => ζ ^ i.val, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hp.pow_inj i.isLt j.isLt hij)
  · intro i
    change (ζ ^ i.val) ^ m = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, hp.pow_eq_one, one_pow]

theorem convolutionCharacterProfile_midpoint (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2)
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (scaledConvolutionProfile (convolutionCharacterGrid χ) x y)^(1/p) +
      (scaledConvolutionProfile (convolutionCharacterGrid χ) x z)^(1/p) ≤
      2*(scaledConvolutionProfile (convolutionCharacterGrid χ) x ((y+z)/2))^(1/p) := by
  refine scaledConvolutionProfile_midpoint (convolutionCharacterGrid_laws_complex χ hunit)
    (1/p) (by positivity) ?_ x y z hx hy hz
  intro a b ha hb
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have hr (m : ℕ) (hm : 0 < m) : ∃ ζ : ℂ, IsPrimitiveRoot ζ (2*m) :=
        ⟨_, Complex.isPrimitiveRoot_exp (2*m) (by omega)⟩
      have hsub : b+1-1 = b := by omega
      have hvalue := congrArg (fun n => χ.value (finiteConvolutionTensor ℂ a n)) hsub
      have hmid := convolutionTwoSector_midpoint χ hunit hr a (b+1)
        (Nat.succ_pos b) p hp hparam
      change χ.value (finiteConvolutionTensor ℂ a (b+1+1))^(1/p) +
        χ.value (finiteConvolutionTensor ℂ a (b+1-1))^(1/p) ≤ _ at hmid
      rw [hvalue] at hmid
      simpa only [convolutionCharacterGrid] using (add_comm _ _).le.trans hmid

theorem FiniteTensorRestriction.swapLast {K X Y Z U V W : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {S : U → V → W → K}
    (h : FiniteTensorRestriction T S) :
    FiniteTensorRestriction (fun x z y => T x y z) (fun u w v => S u v w) := by
  obtain ⟨A,B,C,h⟩ := h
  refine ⟨A,C,B,?_⟩
  intro u w v
  simp only
  rw [h]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  ac_rfl

/-- Precomposition by the exchange of the last two legs preserves the character laws. -/
def FiniteTensorCharacter.swapLast {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K) : FiniteTensorCharacter K where
  value T := χ.value (fun x z y => T x y z)
  nonneg T := χ.nonneg (fun x z y => T x y z)
  monotone h := χ.monotone h.swapLast
  copies := by
    intro X Y Z L _ _ _ _ _ T
    have h := χ.copies (L := L) (fun x z y => T x y z)
    convert h using 2
    funext x z y
    simp only [finiteTensorCopies, and_comm]
  directSum T := by
    have h := χ.directSum (fun l x z y => T l x y z)
    convert h using 2
    funext x z y
    by_cases hy : x.2 = y.1 <;> by_cases hz : y.1 = z.1 <;>
      simp_all [eq_comm]
  tensor T S := χ.tensor (fun x z y => T x y z) (fun u w v => S u v w)
  wordProduct n T := χ.wordProduct n (fun i x z y => T i x y z)
  power T n := χ.power (fun x z y => T x y z) n

theorem convolutionCharacterProfile_tripling (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    2*(scaledConvolutionProfile (convolutionCharacterGrid χ) x y)^(1/p) +
      (scaledConvolutionProfile (convolutionCharacterGrid χ.swapLast) x y)^(1/p) ≤
      (scaledConvolutionProfile (convolutionCharacterGrid χ) x (3*y+x))^(1/p) := by
  refine scaledConvolutionProfile_tripling (convolutionCharacterGrid_laws_complex χ hunit)
    (convolutionCharacterGrid_laws_complex χ.swapLast hunit) (1/p) (by positivity)
    ?_ x y hx hy
  intro a b ha hb
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      have hr (m : ℕ) (hm : 0 < m) : ∃ ζ : ℂ, IsPrimitiveRoot ζ (2*m) :=
        ⟨_, Complex.isPrimitiveRoot_exp (2*m) (by omega)⟩
      have htrip := convolutionThreeSector_tripling χ hunit hr a b p hp hparam
      have hmono : convolutionCharacterGrid χ (a+1) ((3*b+a+2)+1) ≤
          convolutionCharacterGrid χ (a+1) (3*(b+1)+(a+1)) :=
        convolutionCharacterGrid_mono χ le_rfl (by omega)
      exact htrip.trans (Real.rpow_le_rpow
        (convolutionCharacterGrid_nonneg χ (a+1) ((3*b+a+2)+1)) hmono (by positivity))

theorem scaledConvolutionProfile_pos {F : ℕ → ℕ → ℝ}
    (hF : ConvolutionGridLaws F) (h₁ : 0 < F 1 1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < scaledConvolutionProfile F x y := by
  have hb : BddAbove (Set.range (scaledConvolutionSample F x y)) := by
    refine ⟨x+y, ?_⟩
    rintro _ ⟨n,rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [scaledConvolutionSample] using add_nonneg hx.le hy.le
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (div_le_iff₀ hn').2
    apply (hF.upper _ _).trans
    linarith only [Nat.floor_le (mul_nonneg hn'.le hx.le),
      Nat.floor_le (mul_nonneg hn'.le hy.le)]
  have he : ∀ᶠ n : ℕ in Filter.atTop,
      0 < n ∧ 0 < ⌊(n : ℝ)*x⌋₊ ∧ 0 < ⌊(n : ℝ)*y⌋₊ :=
    (Filter.eventually_gt_atTop 0).and
      ((scaledFloor_eventually_pos x hx).and (scaledFloor_eventually_pos y hy))
  obtain ⟨n,hn,ha,hb'⟩ := he.exists
  exact (div_pos (h₁.trans_le (hF.monotone _ _ _ _ ha hb')) (by exact_mod_cast hn)).trans_le
    (le_csSup hb ⟨n,rfl⟩)

theorem convolutionCharacterGrid_one {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1) :
    convolutionCharacterGrid χ 1 1 = 1 := by
  let e := Equiv.ofUnique (Fin 1) Unit
  have h := χ.reindex (fun _ _ _ : Unit => (1 : K)) e e e
  have he : finiteConvolutionTensor K 0 0 = fun _ _ _ => 1 := by
    funext x y z
    change (if x.val+y.val = z.val then (1 : K) else 0) = 1
    have hx := x.isLt
    have hy := y.isLt
    have hz := z.isLt
    rw [if_pos (by omega)]
  change χ.value (finiteConvolutionTensor K 0 0) = 1
  rw [he]
  exact h.trans hunit

noncomputable def convolutionCharacterPoweredProfile (χ : FiniteTensorCharacter ℂ)
    (p x : ℝ) : ℝ :=
  (scaledConvolutionProfile (convolutionCharacterGrid χ) 1 x)^(1/p)

theorem convolutionCharacterProfile_affine (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p : ℝ) (hp : 0 < p)
    (hparam : p = Real.log (χ.value (finiteDotTensor ℂ 2))/Real.log 2) :
    let F := convolutionCharacterPoweredProfile χ p
    let G := convolutionCharacterPoweredProfile χ.swapLast p
    ∃ L c d : ℝ, 0 < L ∧ 0 ≤ c ∧ 0 ≤ d ∧ c+d ≤ 1 ∧
      (∀ x > 0, F x ≤ L*(x+c)) ∧ (∀ x > 0, G x ≤ L*(x+d)) ∧
      (∀ x y, 0 < x → x ≤ y → F x+L*(y-x) ≤ F y) ∧
      (∀ x y, 0 < x → x ≤ y → G x+L*(y-x) ≤ G y) := by
  have hdot : χ.swapLast.value (finiteDotTensor ℂ 2) = χ.value (finiteDotTensor ℂ 2) := by
    change χ.value (fun x z y => finiteDotTensor ℂ 2 x y z) = _
    congr 1
    funext x y z
    simp only [finiteDotTensor, eq_comm]
  have hparam' : p = Real.log (χ.swapLast.value (finiteDotTensor ℂ 2))/Real.log 2 :=
    by rw [hdot]; exact hparam
  have hpos (C : FiniteTensorCharacter ℂ)
      (hu : C.value (fun _ _ _ : Unit => (1 : ℂ)) = 1) (x : ℝ) (hx : 0 < x) :
      0 < scaledConvolutionProfile (convolutionCharacterGrid C) 1 x :=
    scaledConvolutionProfile_pos (convolutionCharacterGrid_laws_complex C hu)
      (by rw [convolutionCharacterGrid_one C hu]; exact one_pos) one_pos hx
  have hmono (C : FiniteTensorCharacter ℂ)
      (hu : C.value (fun _ _ _ : Unit => (1 : ℂ)) = 1) :
      MonotoneOn (convolutionCharacterPoweredProfile C p) (Set.Ioi 0) := by
    intro x hx y _ hxy
    have h := convolutionCharacterGrid_laws_complex C hu
    exact Real.rpow_le_rpow (hpos C hu x hx).le
      (scaledConvolutionProfile_mono _ h.nonneg h.upper h.monotone h.replicate
        zero_le_one hx.le le_rfl hxy) (by positivity)
  have hconc (C : FiniteTensorCharacter ℂ)
      (hu : C.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
      (he : p = Real.log (C.value (finiteDotTensor ℂ 2))/Real.log 2) :
      ConcaveOn ℝ (Set.Ioi 0) (convolutionCharacterPoweredProfile C p) := by
    apply rectangular_concave_of_midpoint _ (hmono C hu)
    intro x y hx hy
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [mul_comm]
    exact convolutionCharacterProfile_midpoint C hu p hp he 1 x y one_pos hx hy
  apply rectangular_concave_profiles_affine _ _
    (hconc χ hunit hparam) (hconc χ.swapLast hunit hparam')
    (hmono χ hunit) (hmono χ.swapLast hunit)
    (fun x hx => Real.rpow_pos_of_pos (hpos χ hunit x hx) _)
    (fun x hx => Real.rpow_pos_of_pos (hpos χ.swapLast hunit x hx) _)
  · intro x hx
    exact convolutionCharacterProfile_tripling χ hunit p hp hparam 1 x one_pos hx
  · intro x hx
    have hgrid : convolutionCharacterGrid χ.swapLast.swapLast = convolutionCharacterGrid χ := by
      funext a b
      cases a <;> cases b <;> rfl
    have h := convolutionCharacterProfile_tripling χ.swapLast hunit p hp hparam' 1 x one_pos hx
    rw [hgrid, add_comm] at h
    exact h

theorem FiniteTensorRestriction.swapFirst {K X Y Z U V W : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {S : U → V → W → K}
    (h : FiniteTensorRestriction T S) :
    FiniteTensorRestriction (fun y x z => T x y z) (fun v u w => S u v w) := by
  obtain ⟨A,B,C,h⟩ := h
  refine ⟨B,A,C,?_⟩
  intro v u w
  simp only
  rw [h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro z _
  ac_rfl

def FiniteTensorCharacter.swapFirst {K : Type} [CommSemiring K]
    (χ : FiniteTensorCharacter K) : FiniteTensorCharacter K where
  value T := χ.value (fun y x z => T x y z)
  nonneg T := χ.nonneg (fun y x z => T x y z)
  monotone h := χ.monotone h.swapFirst
  copies := by
    intro X Y Z L _ _ _ _ _ T
    have h := χ.copies (L := L) (fun y x z => T x y z)
    convert h using 2
    funext y x z
    simp only [finiteTensorCopies]
    by_cases hxy : x.1 = y.1 <;> simp_all [eq_comm]
  directSum := by
    intro X Y Z L _ _ _ _ _ T
    let D (y : Y × L) (x : L × X) (z : L × Z) :=
      if y.2 = x.1 ∧ x.1 = z.1 then T x.1 x.2 y.1 z.2 else 0
    have h := χ.directSum (L := L) (fun l y x z => T l x y z)
    have hre := χ.reindex D (Equiv.prodComm L Y) (Equiv.prodComm X L) (Equiv.refl (L × Z))
    convert hre.trans h using 2
    funext y x z
    change (if x.2 = y.1 ∧ y.1 = z.1 then T y.1 x.1 y.2 z.2 else 0) =
      (if y.1 = x.2 ∧ x.2 = z.1 then T x.2 x.1 y.2 z.2 else 0)
    by_cases hxy : x.2 = y.1
    · simp [hxy]
    · simp [hxy, Ne.symm hxy]
  tensor T S := χ.tensor (fun y x z => T x y z) (fun v u w => S u v w)
  wordProduct n T := χ.wordProduct n (fun i y x z => T i x y z)
  power T n := χ.power (fun y x z => T x y z) n

theorem convolutionCharacterGrid_swapFirst (χ : FiniteTensorCharacter ℂ) (a b : ℕ) :
    convolutionCharacterGrid χ.swapFirst a b = convolutionCharacterGrid χ b a := by
  cases a with
  | zero => cases b <;> rfl
  | succ a =>
    cases b with
    | zero => rfl
    | succ b =>
      change χ.value (fun y x z => finiteConvolutionTensor ℂ a b x y z) = _
      change _ = χ.value (finiteConvolutionTensor ℂ b a)
      have h := χ.reindex (finiteConvolutionTensor ℂ b a) (Equiv.refl (Fin (b+1)))
        (Equiv.refl (Fin (a+1))) (finCongr (by omega : a+b+1 = b+a+1))
      convert h using 2
      funext y x z
      simp [finiteConvolutionTensor, add_comm]

theorem convolutionCharacterProfile_swapFirst (χ : FiniteTensorCharacter ℂ) (x y : ℝ) :
    scaledConvolutionProfile (convolutionCharacterGrid χ.swapFirst) x y =
      scaledConvolutionProfile (convolutionCharacterGrid χ) y x := by
  unfold scaledConvolutionProfile
  congr 2
  funext n
  simp only [scaledConvolutionSample, convolutionCharacterGrid_swapFirst]

theorem convolutionCharacterProfile_ray (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p : ℝ) (hp : 0 < p) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    scaledConvolutionProfile (convolutionCharacterGrid χ) r s =
      r*(convolutionCharacterPoweredProfile χ p (s/r))^p := by
  have h := convolutionCharacterGrid_laws_complex χ hunit
  have hscale := scaledConvolutionProfile_real_scale _ h.nonneg h.upper h.monotone
    h.replicate 1 (s/r) zero_le_one (div_nonneg hs.le hr.le) r hr
  rw [mul_one, show r*(s/r) = s by field_simp] at hscale
  have hpos := scaledConvolutionProfile_pos h
    (by rw [convolutionCharacterGrid_one χ hunit]; exact one_pos) one_pos (div_pos hs hr)
  rw [convolutionCharacterPoweredProfile, ← Real.rpow_mul hpos.le, one_div_mul_cancel hp.ne',
    Real.rpow_one]
  exact hscale

theorem convolutionCharacterProfile_ratio_of_bounds (χ : FiniteTensorCharacter ℂ)
    (hunit : χ.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
    (p q c d L M : ℝ) (hp : 0 < p) (hq : 0 < q) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hup : ∀ x > 0, convolutionCharacterPoweredProfile χ p x ≤ L*(x+c))
    (hup' : ∀ x > 0, convolutionCharacterPoweredProfile χ.swapFirst q x ≤ M*(x+d))
    (hinc : ∀ x y, 0 < x → x ≤ y → convolutionCharacterPoweredProfile χ p x+L*(y-x) ≤
      convolutionCharacterPoweredProfile χ p y)
    (hinc' : ∀ x y, 0 < x → x ≤ y → convolutionCharacterPoweredProfile χ.swapFirst q x+M*(y-x) ≤
      convolutionCharacterPoweredProfile χ.swapFirst q y) :
    ∀ t > 0, p/(1+c*t) + q*t/(t+d) ≤ 1 := by
  have hpos (C : FiniteTensorCharacter ℂ)
      (hu : C.value (fun _ _ _ : Unit => (1 : ℂ)) = 1)
      (e x : ℝ) (hx : 0 < x) : 0 < convolutionCharacterPoweredProfile C e x :=
    Real.rpow_pos_of_pos (scaledConvolutionProfile_pos (convolutionCharacterGrid_laws_complex C hu)
      (by rw [convolutionCharacterGrid_one C hu]; exact one_pos) one_pos hx) _
  apply rectangular_ratio_of_affine_profiles (scaledConvolutionProfile (convolutionCharacterGrid χ))
    (convolutionCharacterPoweredProfile χ p) (convolutionCharacterPoweredProfile χ.swapFirst q)
    p q c d L M hp.le hq.le hc hd (hpos χ hunit p) (hpos χ.swapFirst hunit q)
    hup hup' hinc hinc' (convolutionCharacterProfile_ray χ hunit p hp)
  intro r s hr hs
  rw [← convolutionCharacterProfile_swapFirst χ s r]
  exact convolutionCharacterProfile_ray χ.swapFirst hunit q hq s r hs hr





theorem FiniteTensorCharacter.dotParameter_mem_Icc {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1) :
    Real.log (χ.value (finiteDotTensor K 2))/Real.log 2 ∈ Set.Icc (0 : ℝ) 1 := by
  let T := fun _ _ _ : Unit => (1 : K)
  have hlo : 1 ≤ χ.value (finiteDotTensor K 2) := by
    have h := χ.monotone (finiteTensor_restrict_reindex_scale (finiteDotTensor K 2)
      (id : Unit → Unit) (fun _ : Unit => (0 : Fin 2)) (fun _ : Unit => (0 : Fin 2))
      (fun _ => 1) (fun _ => 1) (fun _ => 1))
    simpa [finiteDotTensor, hunit] using h
  have hhi : χ.value (finiteDotTensor K 2) ≤ 2 := by
    have hR : FiniteTensorRestriction (finiteTensorCopies (L := Fin 2) T) (finiteDotTensor K 2) := by
      refine ⟨fun _ _ => 1, fun y v => if y.1 = v then 1 else 0,
        fun z w => if z.1 = w then 1 else 0, ?_⟩
      intro u v w
      simp only [Fintype.sum_prod_type, Fintype.sum_unique, finiteTensorCopies, T,
        mul_one]
      simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hvw : v = w
      · subst w
        simp [finiteDotTensor, eq_comm]
      · have hn (x : Fin 2) : ¬(x = v ∧ x = w) :=
          fun h => hvw (h.1.symm.trans h.2)
        simp [finiteDotTensor, hvw, hn]
    have h := χ.monotone hR
    rw [χ.copies, Fintype.card_fin, show χ.value T = 1 from hunit, mul_one] at h
    exact_mod_cast h
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  exact ⟨div_nonneg (Real.log_nonneg hlo) hlog.le,
    (div_le_iff₀ hlog).2 (by simpa using Real.log_le_log (zero_lt_one.trans_le hlo) hhi)⟩

/-- A matrix multiplication tensor with dimension parameters indexed by
the leg on which the corresponding index is absent. -/
def finiteSelectorTensor (K : Type) [Zero K] [One K] (a b c : ℕ) :
    (Fin b × Fin c) → (Fin a × Fin c) → (Fin a × Fin b) → K :=
  fun x y z => if y.1 = z.1 ∧ x.1 = z.2 ∧ x.2 = y.2 then 1 else 0

theorem FiniteTensorCharacter.selector_value {K : Type} [Field K]
    (χ : FiniteTensorCharacter K) (hunit : χ.value (fun _ _ _ : Unit => (1 : K)) = 1)
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    χ.value (finiteSelectorTensor K a b c) =
      (a : ℝ)^(Real.log (χ.value (finiteDotTensor K 2))/Real.log 2) *
      (b : ℝ)^(Real.log (χ.swapFirst.value (finiteDotTensor K 2))/Real.log 2) *
      (c : ℝ)^(Real.log (χ.swapLast.swapFirst.value (finiteDotTensor K 2))/Real.log 2) := by
  let A := finiteDotTensor K a
  let B (x : Fin b) (y : Unit) (z : Fin b) := finiteDotTensor K b y x z
  let C (x y : Fin c) (z : Unit) := finiteDotTensor K c z x y
  let AB (x : Unit × Fin b) (y : Fin a × Unit) (z : Fin a × Fin b) :=
    A x.1 y.1 z.1 * B x.2 y.2 z.2
  let ABC (x : (Unit × Fin b) × Fin c) (y : (Fin a × Unit) × Fin c)
      (z : (Fin a × Fin b) × Unit) := AB x.1 y.1 z.1 * C x.2 y.2 z.2
  let ex := Equiv.prodCongr (Equiv.punitProd (Fin b)).symm (Equiv.refl (Fin c))
  let ey := Equiv.prodCongr (Equiv.prodPUnit (Fin a)).symm (Equiv.refl (Fin c))
  let ez := (Equiv.prodPUnit (Fin a × Fin b)).symm
  have he := χ.reindex ABC ex ey ez
  have ht : (fun x y z => ABC (ex x) (ey y) (ez z)) = finiteSelectorTensor K a b c := by
    funext x y z
    simp only [ABC,AB,A,B,C,ex,ey,ez,Equiv.prodCongr_apply,
      finiteDotTensor,finiteSelectorTensor]
    split_ifs <;> simp_all
  rw [ht] at he
  calc
    _ = χ.value ABC := he
    _ = (χ.value A * χ.value B) * χ.value C := by
      rw [show χ.value ABC = χ.value AB * χ.value C from χ.tensor AB C,
        show χ.value AB = χ.value A * χ.value B from χ.tensor A B]
    _ = _ := by
      change (χ.value (finiteDotTensor K a) * χ.swapFirst.value (finiteDotTensor K b)) *
        χ.swapLast.swapFirst.value (finiteDotTensor K c) = _
      rw [χ.dot_eq_rpow hunit a ha, χ.swapFirst.dot_eq_rpow hunit b hb,
        χ.swapLast.swapFirst.dot_eq_rpow hunit c hc]


/-- Rank at most `r` is restriction from `r` copies of the scalar tensor. -/
def FiniteTensorRankLE {K X Y Z : Type} [CommSemiring K]
    (T : X → Y → Z → K) (r : ℕ) : Prop :=
  FiniteTensorRestriction (finiteTensorCopies (L := Fin r) (fun _ _ _ : Unit => (1 : K))) T

set_option maxHeartbeats 800000 in
theorem finiteTensorRankLE_iff {K X Y Z : Type} [CommSemiring K]
    (T : X → Y → Z → K) (r : ℕ) :
    FiniteTensorRankLE T r ↔
      ∃ (A : Fin r → X → K) (B : Fin r → Y → K) (C : Fin r → Z → K),
        ∀ x y z, T x y z = ∑ t, A t x * B t y * C t z := by
  have hsum (A : Fin r → X → K) (B : Fin r → Y → K) (C : Fin r → Z → K) (x y z) :
      (∑ t : Fin r × Unit, ∑ u : Fin r × Unit, ∑ v : Fin r × Unit,
        finiteTensorCopies (fun _ _ _ : Unit => (1 : K)) t u v *
          A t.1 x * B u.1 y * C v.1 z) = ∑ t, A t x * B t y * C t z := by
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, finiteTensorCopies]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.sum_eq_single t]
    · rw [Fintype.sum_eq_single t]
      · simp
      · intro v hv
        simp [Ne.symm hv]
    · intro u hu
      simp [Ne.symm hu]
  constructor
  · rintro ⟨A,B,C,h⟩
    refine ⟨fun t => A (t,()), fun t => B (t,()), fun t => C (t,()),
      ?_⟩
    intro x y z
    have h' := h x y z
    simp only [Fintype.sum_prod_type, Fintype.sum_unique] at h'
    rw [h']
    simpa only [Fintype.sum_prod_type, Fintype.sum_unique] using
      hsum (fun t => A (t,())) (fun t => B (t,())) (fun t => C (t,())) x y z
  · rintro ⟨A,B,C,h⟩
    exact ⟨fun t => A t.1, fun t => B t.1, fun t => C t.1,
      fun x y z => (h x y z).trans (hsum _ _ _ x y z).symm⟩

theorem finiteSelectorTensor_power_rank {K : Type} [CommSemiring K]
    (a b c k r : ℕ)
    (h : FiniteTensorRankLE (fun (x : Fin k → Fin b × Fin c)
      (y : Fin k → Fin a × Fin c) (z : Fin k → Fin a × Fin b) =>
        ∏ i, finiteSelectorTensor K a b c (x i) (y i) (z i)) r) :
    FiniteTensorRankLE (finiteSelectorTensor K (a^k) (b^k) (c^k)) r := by
  classical
  let e (d : ℕ) : Fin (d^k) ≃ (Fin k → Fin d) :=
    Fintype.equivOfCardEq (by simp)
  obtain ⟨A,B,C,hcoeff⟩ := (finiteTensorRankLE_iff _ _).1 h
  refine (finiteTensorRankLE_iff _ _).2
    ⟨fun t x => A t (fun i => (e b x.1 i, e c x.2 i)),
      fun t y => B t (fun i => (e a y.1 i, e c y.2 i)),
      fun t z => C t (fun i => (e a z.1 i, e b z.2 i)), ?_⟩
  intro x y z
  rw [← hcoeff]
  by_cases he : y.1 = z.1 ∧ x.1 = z.2 ∧ x.2 = y.2
  · simp [finiteSelectorTensor, he]
  · have hn : ¬ ∀ i, e a y.1 i = e a z.1 i ∧
        e b x.1 i = e b z.2 i ∧ e c x.2 i = e c y.2 i := by
      intro hall
      exact he ⟨(e a).injective (funext fun i => (hall i).1),
        (e b).injective (funext fun i => (hall i).2.1),
        (e c).injective (funext fun i => (hall i).2.2)⟩
    obtain ⟨i,hi⟩ := not_forall.mp hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp [finiteSelectorTensor,he]
    · simp [finiteSelectorTensor,hi]

theorem finiteSelectorTensor_formula {K : Type} [CommSemiring K] (a b c r : ℕ)
    (h : FiniteTensorRankLE (finiteSelectorTensor K a b c) r) :
    ∃ f : RectangularBilinearFormula K (Fin b) (Fin c) (Fin a) (Fin r),
      ∀ i j (p : Fin b × Fin c) (q : Fin c × Fin a),
        (∑ t, f.outputWeight (i,j) t * f.leftWeight t p * f.rightWeight t q) =
          if p.1 = i ∧ q.2 = j ∧ p.2 = q.1 then 1 else 0 := by
  obtain ⟨A,B,C,hcoeff⟩ := (finiteTensorRankLE_iff _ _).1 h
  refine ⟨⟨A, fun t (k,j) => B t (j,k), fun (i,j) t => C t (j,i)⟩, ?_⟩
  intro i j p q
  simpa [finiteSelectorTensor, and_comm, and_left_comm, mul_assoc, mul_left_comm, mul_comm]
    using (hcoeff p (q.2,q.1) (j,i)).symm

theorem finiteTensorRankLE_finite {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) :
    FiniteTensorRankLE T (Fintype.card (X × Y)) := by
  classical
  let e := (Fintype.equivFin (X × Y)).symm
  refine (finiteTensorRankLE_iff _ _).2 ⟨fun t x => if (e t).1 = x then 1 else 0,
    fun t y => if (e t).2 = y then 1 else 0, fun t z => T (e t).1 (e t).2 z, ?_⟩
  intro x y z
  let f (p : X × Y) := (if p.1 = x then 1 else 0) * (if p.2 = y then 1 else 0) * T p.1 p.2 z
  change T x y z = ∑ t, f (e t)
  rw [Equiv.sum_comp e f, Fintype.sum_eq_single (x,y)]
  · simp [f]
  · intro p hp
    rcases p with ⟨u,v⟩
    by_cases hu : u = x
    · have hv : v ≠ y := fun h => hp (Prod.ext hu h)
      simp [f, hv]
    · simp [f, hu]

/-- The minimum number of scalar summands in a finite tensor decomposition. -/
noncomputable def finiteTensorRank {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) : ℕ := by
  classical
  exact Nat.find ⟨_, finiteTensorRankLE_finite T⟩

theorem finiteTensorRank_spec {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) :
    FiniteTensorRankLE T (finiteTensorRank T) := by
  classical
  exact Nat.find_spec (H := ⟨_, finiteTensorRankLE_finite T⟩)

theorem finiteTensorRank_min {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] {T : X → Y → Z → K} {r : ℕ} (h : FiniteTensorRankLE T r) :
    finiteTensorRank T ≤ r := by
  classical
  exact Nat.find_min' (H := ⟨_, finiteTensorRankLE_finite T⟩) h

theorem FiniteTensorRankLE.tensor {K X Y Z U V W : Type} [CommSemiring K]
    {T : X → Y → Z → K} {S : U → V → W → K} {r s : ℕ}
    (hT : FiniteTensorRankLE T r) (hS : FiniteTensorRankLE S s) :
    FiniteTensorRankLE (fun (x : X × U) (y : Y × V) (z : Z × W) =>
      T x.1 y.1 z.1 * S x.2 y.2 z.2) (r*s) := by
  classical
  obtain ⟨A,B,C,h⟩ := (finiteTensorRankLE_iff _ _).1 hT
  obtain ⟨D,E,F,h'⟩ := (finiteTensorRankLE_iff _ _).1 hS
  let e : Fin (r*s) ≃ Fin r × Fin s := Fintype.equivOfCardEq (by simp)
  refine (finiteTensorRankLE_iff _ _).2
    ⟨fun t x => A (e t).1 x.1 * D (e t).2 x.2,
      fun t y => B (e t).1 y.1 * E (e t).2 y.2,
      fun t z => C (e t).1 z.1 * F (e t).2 z.2, ?_⟩
  intro x y z
  let f (t : Fin r × Fin s) :=
    (A t.1 x.1 * D t.2 x.2) * (B t.1 y.1 * E t.2 y.2) * (C t.1 z.1 * F t.2 z.2)
  change _ = ∑ t, f (e t)
  rw [h, h', Equiv.sum_comp e f, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  dsimp [f]
  ac_rfl


theorem FiniteTensorRankLE.of_restriction {K X Y Z U V W : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {S : U → V → W → K} {r : ℕ}
    (hr : FiniteTensorRankLE T r) (h : FiniteTensorRestriction T S) :
    FiniteTensorRankLE S r := by
  obtain ⟨A,B,C,h⟩ := h
  obtain ⟨D,E,F,hr⟩ := (finiteTensorRankLE_iff _ _).1 hr
  refine (finiteTensorRankLE_iff _ _).2
    ⟨fun t u => ∑ x, D t x * A x u, fun t v => ∑ y, E t y * B y v,
      fun t w => ∑ z, F t z * C z w, ?_⟩
  intro u v w
  simp_rw [h, hr, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Z)) (t := (Finset.univ : Finset (Fin r))),
    Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset (Fin r))),
    Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset (Fin r)))]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Z)) (t := (Finset.univ : Finset Y))]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ac_rfl


def finiteTensorPower {K X Y Z : Type} [CommMonoid K]
    (T : X → Y → Z → K) (n : ℕ) :
    (Fin n → X) → (Fin n → Y) → (Fin n → Z) → K :=
  fun x y z => ∏ i, T (x i) (y i) (z i)

/-- The infimum of the positive-power rank roots. -/
noncomputable def finiteTensorAsymptoticRank {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) : ℝ :=
  ⨅ n : ℕ, (finiteTensorRank (finiteTensorPower T (n+1)) : ℝ)^(1/(n+1 : ℝ))


theorem finiteTensorAsymptoticRank_nonneg {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) : 0 ≤ finiteTensorAsymptoticRank T := by
  unfold finiteTensorAsymptoticRank
  exact le_ciInf fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem finiteTensorAsymptoticRank_lt_iff {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] (T : X → Y → Z → K) (R : ℝ) (hR : 0 < R) :
    finiteTensorAsymptoticRank T < R ↔
      ∃ n r : ℕ, 0 < n ∧ FiniteTensorRankLE (finiteTensorPower T n) r ∧ (r : ℝ) < R^n := by
  have hcmp (n r : ℕ) (hn : 0 < n) :
      (r : ℝ)^(1/(n : ℝ)) < R ↔ (r : ℝ) < R^n := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [← Real.rpow_natCast R n,
      ← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (Nat.cast_nonneg r) _) hR.le hn',
      ← Real.rpow_mul (Nat.cast_nonneg r), one_div_mul_cancel hn'.ne', Real.rpow_one]
  constructor
  · intro h
    obtain ⟨_,⟨n,rfl⟩,hn⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) h
    exact ⟨n+1, _, Nat.succ_pos _, finiteTensorRank_spec _,
      (hcmp _ _ (Nat.succ_pos n)).1 (by simpa only [Nat.cast_succ] using hn)⟩
  · rintro ⟨n,r,hn,hr,hbound⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hbd : BddBelow (Set.range (fun m : ℕ =>
        (finiteTensorRank (finiteTensorPower T (m+1)) : ℝ)^(1/(m+1 : ℝ)))) :=
      ⟨0, by rintro _ ⟨m,rfl⟩; positivity⟩
    have hle : (finiteTensorRank (finiteTensorPower T (k+1)) : ℝ) ≤ r :=
      by exact_mod_cast finiteTensorRank_min hr
    calc
      finiteTensorAsymptoticRank T ≤
          (finiteTensorRank (finiteTensorPower T (k+1)) : ℝ)^(1/(k+1 : ℝ)) := ciInf_le hbd k
      _ ≤ (r : ℝ)^(1/(k+1 : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
      _ < R := by simpa only [Nat.cast_succ] using (hcmp _ _ hn).2 hbound


theorem finiteTensorRank_power_add_le {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (m n : ℕ) :
    finiteTensorRank (finiteTensorPower T (m+n)) ≤
      finiteTensorRank (finiteTensorPower T m) * finiteTensorRank (finiteTensorPower T n) := by
  let A := finiteTensorPower T m
  let B := finiteTensorPower T n
  let P (x : (Fin m → X) × (Fin n → X)) (y : (Fin m → Y) × (Fin n → Y))
      (z : (Fin m → Z) × (Fin n → Z)) := A x.1 y.1 z.1 * B x.2 y.2 z.2
  let split {V : Type} (f : Fin (m+n) → V) :=
    (fun i : Fin m => f (Fin.castAdd n i), fun j : Fin n => f (Fin.natAdd m j))
  classical
  have hR := finiteTensor_restrict_reindex_scale P split split split
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
  have h : FiniteTensorRestriction P (finiteTensorPower T (m+n)) := by
    convert hR using 1
    funext x y z
    simp only [mul_one, P, A, B, split, finiteTensorPower, Fin.prod_univ_add]
  exact finiteTensorRank_min
    (((finiteTensorRank_spec A).tensor (finiteTensorRank_spec B)).of_restriction h)

theorem finiteTensorRank_pos_of_entry {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] {T : X → Y → Z → K}
    {x : X} {y : Y} {z : Z} (h : T x y z ≠ 0) : 0 < finiteTensorRank T := by
  by_contra! hn
  have he : finiteTensorRank T = 0 := by omega
  have hR := finiteTensorRank_spec T
  rw [he] at hR
  obtain ⟨A,B,C,hcoeff⟩ := (finiteTensorRankLE_iff _ _).1 hR
  exact h (by simpa using hcoeff x y z)

theorem finiteTensorRank_power_pos {K X Y Z : Type} [CommSemiring K] [Nontrivial K]
    [NoZeroDivisors K] [Fintype X] [Fintype Y]
    {T : X → Y → Z → K} {x : X} {y : Y} {z : Z} (h : T x y z ≠ 0) (n : ℕ) :
    0 < finiteTensorRank (finiteTensorPower T n) := by
  apply finiteTensorRank_pos_of_entry (x := fun _ => x) (y := fun _ => y) (z := fun _ => z)
  simpa [finiteTensorPower] using pow_ne_zero n h

theorem finiteTensorRank_log_subadditive {K X Y Z : Type} [CommSemiring K] [Nontrivial K]
    [NoZeroDivisors K] [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {x : X} {y : Y} {z : Z} (h : T x y z ≠ 0) :
    Subadditive (fun n => Real.log (finiteTensorRank (finiteTensorPower T n) : ℝ)) := by
  intro m n
  have hpos (i : ℕ) : 0 < (finiteTensorRank (finiteTensorPower T i) : ℝ) :=
    by exact_mod_cast finiteTensorRank_power_pos h i
  rw [← Real.log_mul (hpos m).ne' (hpos n).ne']
  exact Real.log_le_log (hpos (m+n)) (by exact_mod_cast finiteTensorRank_power_add_le T m n)

theorem finiteTensorRank_root_tendsto {K X Y Z : Type} [CommSemiring K] [Nontrivial K]
    [NoZeroDivisors K] [Fintype X] [Fintype Y] [Fintype Z]
    {T : X → Y → Z → K} {x : X} {y : Y} {z : Z} (h : T x y z ≠ 0) :
    Filter.Tendsto (fun n : ℕ => (finiteTensorRank (finiteTensorPower T n) : ℝ)^(1/(n : ℝ)))
      Filter.atTop (nhds (finiteTensorAsymptoticRank T)) := by
  let u (n : ℕ) := Real.log (finiteTensorRank (finiteTensorPower T n) : ℝ)
  have hs : Subadditive u := finiteTensorRank_log_subadditive h
  have hb : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    apply div_nonneg (Real.log_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast finiteTensorRank_power_pos h n
  have he (n : ℕ) : Real.exp (u n / n) =
      (finiteTensorRank (finiteTensorPower T n) : ℝ)^(1/(n : ℝ)) := by
    have hp : 0 < (finiteTensorRank (finiteTensorPower T n) : ℝ) := by
      exact_mod_cast finiteTensorRank_power_pos h n
    rw [Real.rpow_def_of_pos hp, div_eq_mul_inv, one_div, mul_comm]
  have ht := ((Real.continuous_exp.tendsto _).comp (hs.tendsto_lim hb)).congr
    (fun n => he n)
  have heq : Real.exp hs.lim = finiteTensorAsymptoticRank T := by
    apply le_antisymm
    · apply le_ciInf
      intro n
      rw [← Nat.cast_succ, ← he]
      exact Real.exp_le_exp.mpr (hs.lim_le_div hb (Nat.succ_ne_zero n))
    · apply ge_of_tendsto ht
      filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hbd : BddBelow (Set.range (fun k : ℕ =>
          (finiteTensorRank (finiteTensorPower T (k+1)) : ℝ)^(1/(k+1 : ℝ)))) :=
        ⟨0, by rintro _ ⟨k,rfl⟩; positivity⟩
      simpa only [finiteTensorAsymptoticRank, Nat.cast_succ] using ciInf_le hbd m
  rwa [heq] at ht

theorem FiniteTensorRestriction.refl {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) :
    FiniteTensorRestriction T T := by
  classical
  simpa only [id_eq,mul_one] using
    finiteTensor_restrict_reindex_scale T id id id (fun _ => 1) (fun _ => 1) (fun _ => 1)

theorem FiniteTensorRestriction.trans {K X Y Z U V W I J L : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : X → Y → Z → K} {S : U → V → W → K} {P : I → J → L → K}
    (h₁ : FiniteTensorRestriction T S) (h₂ : FiniteTensorRestriction S P) :
    FiniteTensorRestriction T P := by
  obtain ⟨A,B,C,h₁⟩ := h₁
  obtain ⟨D,E,F,h₂⟩ := h₂
  refine ⟨fun x i => ∑ u, A x u * D u i, fun y j => ∑ v, B y v * E v j,
    fun z l => ∑ w, C z w * F w l, ?_⟩
  intro i j l
  simp only [h₂,h₁,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset X)),
    Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset X)),
    Finset.sum_comm (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset X)),
    Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset Y)),
    Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset Y)),
    Finset.sum_comm (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset Y)),
    Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset Z)),
    Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset Z)),
    Finset.sum_comm (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset Z))]
  iterate 3
    apply Finset.sum_congr rfl
    intro _ _
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset V)),
    Finset.sum_comm (s := (Finset.univ : Finset W)) (t := (Finset.univ : Finset U)),
    Finset.sum_comm (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset U))]
  iterate 3
    apply Finset.sum_congr rfl
    intro _ _
  ac_rfl

/-- Tensor product of coefficient arrays, with corresponding legs paired. -/
def finiteTensorProduct {K X Y Z U V W : Type} [Mul K]
    (T : X → Y → Z → K) (S : U → V → W → K) :
    (X × U) → (Y × V) → (Z × W) → K :=
  fun x y z => T x.1 y.1 z.1 * S x.2 y.2 z.2

theorem FiniteTensorRestriction.tensor {K X Y Z U V W I J L I' J' L' : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : X → Y → Z → K} {S : U → V → W → K} {P : I → J → L → K}
    {Q : I' → J' → L' → K}
    (hT : FiniteTensorRestriction T P) (hS : FiniteTensorRestriction S Q) :
    FiniteTensorRestriction (finiteTensorProduct T S) (finiteTensorProduct P Q) := by
  obtain ⟨A,B,C,hT⟩ := hT
  obtain ⟨D,E,F,hS⟩ := hS
  refine ⟨fun x i => A x.1 i.1 * D x.2 i.2, fun y j => B y.1 j.1 * E y.2 j.2,
    fun z l => C z.1 l.1 * F z.2 l.2, ?_⟩
  intro i j l
  simp only [finiteTensorProduct,hT,hS,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset U)),
    Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset V)),
    Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset V)),
    Finset.sum_comm (s := (Finset.univ : Finset Z)) (t := (Finset.univ : Finset W)),
    Finset.sum_comm (s := (Finset.univ : Finset Y)) (t := (Finset.univ : Finset W)),
    Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset W))]
  iterate 6
    apply Finset.sum_congr rfl
    intro _ _
  ac_rfl

/-- Finite tensors bundled with the index sets needed to compare tensors
whose dimensions differ. -/
structure FiniteTensor (K : Type) where
  X : Type
  Y : Type
  Z : Type
  [finiteX : Fintype X]
  [finiteY : Fintype Y]
  [finiteZ : Fintype Z]
  coeff : X → Y → Z → K

attribute [instance] FiniteTensor.finiteX FiniteTensor.finiteY FiniteTensor.finiteZ

instance {K : Type} [CommSemiring K] : Preorder (FiniteTensor K) where
  le S T := FiniteTensorRestriction T.coeff S.coeff
  le_refl T := FiniteTensorRestriction.refl T.coeff
  le_trans _ _ _ h₁ h₂ := FiniteTensorRestriction.trans h₂ h₁

def FiniteTensor.tensor {K : Type} [Mul K] (T S : FiniteTensor K) : FiniteTensor K where
  X := T.X × S.X
  Y := T.Y × S.Y
  Z := T.Z × S.Z
  coeff := finiteTensorProduct T.coeff S.coeff

theorem FiniteTensor.tensor_mono {K : Type} [CommSemiring K] {T S P Q : FiniteTensor K}
    (h₁ : T ≤ P) (h₂ : S ≤ Q) : T.tensor S ≤ P.tensor Q :=
  FiniteTensorRestriction.tensor h₁ h₂

/-- Coefficients of a direct sum vanish across distinct blocks. -/
def finiteTensorDirectSum {K X Y Z U V W : Type} [Zero K]
    (T : X → Y → Z → K) (S : U → V → W → K) :
    (X ⊕ U) → (Y ⊕ V) → (Z ⊕ W) → K
  | .inl x, .inl y, .inl z => T x y z
  | .inr u, .inr v, .inr w => S u v w
  | _, _, _ => 0

private def sumBlockMap {K X U I J : Type} [Zero K]
    (A : X → I → K) (D : U → J → K) : (X ⊕ U) → (I ⊕ J) → K
  | .inl x, .inl i => A x i
  | .inr u, .inr j => D u j
  | _, _ => 0

theorem FiniteTensorRestriction.directSum {K X Y Z U V W I J L I' J' L' : Type}
    [CommSemiring K] [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {T : X → Y → Z → K} {S : U → V → W → K} {P : I → J → L → K}
    {Q : I' → J' → L' → K}
    (hT : FiniteTensorRestriction T P) (hS : FiniteTensorRestriction S Q) :
    FiniteTensorRestriction (finiteTensorDirectSum T S) (finiteTensorDirectSum P Q) := by
  obtain ⟨A,B,C,hT⟩ := hT
  obtain ⟨D,E,F,hS⟩ := hS
  refine ⟨sumBlockMap A D, sumBlockMap B E, sumBlockMap C F, ?_⟩
  intro i j l
  cases i <;> cases j <;> cases l <;>
    simp [Fintype.sum_sum_type, finiteTensorDirectSum, sumBlockMap, hT, hS]

def FiniteTensor.directSum {K : Type} [Zero K] (T S : FiniteTensor K) : FiniteTensor K where
  X := T.X ⊕ S.X
  Y := T.Y ⊕ S.Y
  Z := T.Z ⊕ S.Z
  coeff := finiteTensorDirectSum T.coeff S.coeff

theorem FiniteTensor.directSum_mono {K : Type} [CommSemiring K] {T S P Q : FiniteTensor K}
    (h₁ : T ≤ P) (h₂ : S ≤ Q) : T.directSum S ≤ P.directSum Q :=
  FiniteTensorRestriction.directSum h₁ h₂



/-- The natural number `n` in the tensor semiring is the diagonal tensor
consisting of `n` scalar blocks. -/
def FiniteTensor.diagonal (K : Type) [Zero K] [One K] (n : ℕ) : FiniteTensor K where
  X := Fin n × Unit
  Y := Fin n × Unit
  Z := Fin n × Unit
  coeff := finiteTensorCopies (fun _ _ _ : Unit => (1 : K))

theorem FiniteTensor.le_diagonal_iff {K : Type} [CommSemiring K] (T : FiniteTensor K) (n : ℕ) :
    T ≤ diagonal K n ↔ FiniteTensorRankLE T.coeff n := Iff.rfl

theorem FiniteTensor.diagonal_mono {K : Type} [CommSemiring K] {m n : ℕ} (h : m ≤ n) :
    diagonal K m ≤ diagonal K n := by
  classical
  let f (x : Fin m × Unit) : Fin n × Unit := (Fin.castLE h x.1, x.2)
  change FiniteTensorRestriction (diagonal K n).coeff (diagonal K m).coeff
  have he : (fun x y z => (diagonal K n).coeff (f x) (f y) (f z)) = (diagonal K m).coeff := by
    funext x y z
    simp [diagonal, finiteTensorCopies, f, Fin.castLE_inj]
  rw [← he]
  change FiniteTensorRestriction (diagonal K n).coeff
    (fun (x y z : Fin m × Unit) => (diagonal K n).coeff (f x) (f y) (f z))
  simpa only [mul_one] using finiteTensor_restrict_reindex_scale (diagonal K n).coeff f f f
    (fun _ => 1) (fun _ => 1) (fun _ => 1)

theorem FiniteTensor.mutualRestriction_of_reindex {K : Type} [CommSemiring K]
    (T S : FiniteTensor K) (ex : T.X ≃ S.X) (ey : T.Y ≃ S.Y) (ez : T.Z ≃ S.Z)
    (h : ∀ x y z, T.coeff x y z = S.coeff (ex x) (ey y) (ez z)) :
    T ≤ S ∧ S ≤ T := by
  classical
  constructor
  · change FiniteTensorRestriction S.coeff T.coeff
    have he : T.coeff = fun x y z => S.coeff (ex x) (ey y) (ez z) := by
      funext x y z
      exact h x y z
    rw [he]
    simpa only [mul_one] using
      finiteTensor_restrict_reindex_scale S.coeff ex ey ez (fun _ => 1) (fun _ => 1) (fun _ => 1)
  · change FiniteTensorRestriction T.coeff S.coeff
    have he : S.coeff = fun x y z => T.coeff (ex.symm x) (ey.symm y) (ez.symm z) := by
      funext x y z
      simp only [h, Equiv.apply_symm_apply]
    rw [he]
    simpa only [mul_one] using
      finiteTensor_restrict_reindex_scale T.coeff ex.symm ey.symm ez.symm
        (fun _ => 1) (fun _ => 1) (fun _ => 1)

theorem FiniteTensor.tensor_directSum_distrib {K : Type} [CommSemiring K]
    (T S P : FiniteTensor K) :
    (T.directSum S).tensor P ≤ (T.tensor P).directSum (S.tensor P) ∧
    (T.tensor P).directSum (S.tensor P) ≤ (T.directSum S).tensor P := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.sumProdDistrib T.X S.X P.X) (Equiv.sumProdDistrib T.Y S.Y P.Y)
    (Equiv.sumProdDistrib T.Z S.Z P.Z)
  rintro ⟨x,u⟩ ⟨y,v⟩ ⟨z,w⟩
  cases x <;> cases y <;> cases z <;> first | rfl | exact zero_mul _

theorem FiniteTensor.directSum_assoc {K : Type} [CommSemiring K]
    (T S P : FiniteTensor K) :
    (T.directSum S).directSum P ≤ T.directSum (S.directSum P) ∧
    T.directSum (S.directSum P) ≤ (T.directSum S).directSum P := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.sumAssoc T.X S.X P.X) (Equiv.sumAssoc T.Y S.Y P.Y)
    (Equiv.sumAssoc T.Z S.Z P.Z)
  rintro ((x | x) | x) ((y | y) | y) ((z | z) | z) <;> rfl

theorem FiniteTensor.tensor_assoc {K : Type} [CommSemiring K]
    (T S P : FiniteTensor K) :
    (T.tensor S).tensor P ≤ T.tensor (S.tensor P) ∧
    T.tensor (S.tensor P) ≤ (T.tensor S).tensor P := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.prodAssoc T.X S.X P.X) (Equiv.prodAssoc T.Y S.Y P.Y)
    (Equiv.prodAssoc T.Z S.Z P.Z)
  intro x y z
  exact mul_assoc _ _ _

def FiniteTensor.empty (K : Type) : FiniteTensor K where
  X := Empty
  Y := Empty
  Z := Empty
  coeff := fun x => x.elim

def FiniteTensor.scalar (K : Type) [One K] : FiniteTensor K where
  X := Unit
  Y := Unit
  Z := Unit
  coeff := fun _ _ _ => 1

theorem FiniteTensor.directSum_comm {K : Type} [CommSemiring K] (T S : FiniteTensor K) :
    T.directSum S ≤ S.directSum T ∧ S.directSum T ≤ T.directSum S := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.sumComm T.X S.X) (Equiv.sumComm T.Y S.Y) (Equiv.sumComm T.Z S.Z)
  rintro (x | x) (y | y) (z | z) <;> rfl

theorem FiniteTensor.tensor_comm {K : Type} [CommSemiring K] (T S : FiniteTensor K) :
    T.tensor S ≤ S.tensor T ∧ S.tensor T ≤ T.tensor S := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.prodComm T.X S.X) (Equiv.prodComm T.Y S.Y) (Equiv.prodComm T.Z S.Z)
  intro x y z
  exact mul_comm _ _

theorem FiniteTensor.directSum_empty {K : Type} [CommSemiring K] (T : FiniteTensor K) :
    T.directSum (empty K) ≤ T ∧ T ≤ T.directSum (empty K) := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.sumEmpty T.X Empty) (Equiv.sumEmpty T.Y Empty) (Equiv.sumEmpty T.Z Empty)
  rintro (x | x) (y | y) (z | z) <;>
    first | rfl | exact Empty.elim x | exact Empty.elim y | exact Empty.elim z

theorem FiniteTensor.tensor_scalar {K : Type} [CommSemiring K] (T : FiniteTensor K) :
    T.tensor (scalar K) ≤ T ∧ T ≤ T.tensor (scalar K) := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.prodPUnit T.X) (Equiv.prodPUnit T.Y) (Equiv.prodPUnit T.Z)
  intro x y z
  exact mul_one _

theorem FiniteTensor.tensor_empty {K : Type} [CommSemiring K] (T : FiniteTensor K) :
    T.tensor (empty K) ≤ empty K ∧ empty K ≤ T.tensor (empty K) := by
  apply mutualRestriction_of_reindex _ _
    (Equiv.prodEmpty T.X) (Equiv.prodEmpty T.Y) (Equiv.prodEmpty T.Z)
  rintro ⟨x,⟨⟩⟩

/-- Tensor classes modulo mutual restriction, ordered by restriction. -/
abbrev FiniteTensorClass (K : Type) [CommSemiring K] :=
  Antisymmetrization (FiniteTensor K) (· ≤ ·)

def FiniteTensor.toClass {K : Type} [CommSemiring K] (T : FiniteTensor K) : FiniteTensorClass K :=
  toAntisymmetrization (· ≤ ·) T

theorem FiniteTensor.toClass_eq {K : Type} [CommSemiring K] {T S : FiniteTensor K}
    (h : T ≤ S ∧ S ≤ T) : T.toClass = S.toClass :=
  Quotient.sound h

namespace FiniteTensorClass

variable {K : Type} [CommSemiring K]

instance : Add (FiniteTensorClass K) :=
  ⟨Quotient.map₂ FiniteTensor.directSum fun _ _ h _ _ g =>
    ⟨FiniteTensor.directSum_mono h.1 g.1, FiniteTensor.directSum_mono h.2 g.2⟩⟩

instance : Mul (FiniteTensorClass K) :=
  ⟨Quotient.map₂ FiniteTensor.tensor fun _ _ h _ _ g =>
    ⟨FiniteTensor.tensor_mono h.1 g.1, FiniteTensor.tensor_mono h.2 g.2⟩⟩

instance : Zero (FiniteTensorClass K) := ⟨(FiniteTensor.empty K).toClass⟩
instance : One (FiniteTensorClass K) := ⟨(FiniteTensor.scalar K).toClass⟩

theorem mk_add (T S : FiniteTensor K) : T.toClass + S.toClass = (T.directSum S).toClass := rfl
theorem mk_mul (T S : FiniteTensor K) : T.toClass * S.toClass = (T.tensor S).toClass := rfl

theorem add_comm' (a b : FiniteTensorClass K) : a+b = b+a := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.directSum_comm _ _)

theorem mul_comm' (a b : FiniteTensorClass K) : a*b = b*a := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.tensor_comm _ _)

theorem add_zero' (a : FiniteTensorClass K) : a+0 = a := by
  induction a using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.directSum_empty _)

theorem mul_one' (a : FiniteTensorClass K) : a*1 = a := by
  induction a using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.tensor_scalar _)

theorem mul_zero' (a : FiniteTensorClass K) : a*0 = 0 := by
  induction a using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.tensor_empty _)

theorem right_distrib' (a b c : FiniteTensorClass K) : (a+b)*c = a*c+b*c := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  induction c using Antisymmetrization.induction_on
  exact FiniteTensor.toClass_eq (FiniteTensor.tensor_directSum_distrib _ _ _)

instance : CommSemiring (FiniteTensorClass K) where
  add_assoc a b c := by
    induction a using Antisymmetrization.induction_on
    induction b using Antisymmetrization.induction_on
    induction c using Antisymmetrization.induction_on
    exact FiniteTensor.toClass_eq (FiniteTensor.directSum_assoc _ _ _)
  add_comm := add_comm'
  zero_add a := (add_comm' _ _).trans (add_zero' a)
  add_zero := add_zero'
  nsmul := nsmulRec
  mul_assoc a b c := by
    induction a using Antisymmetrization.induction_on
    induction b using Antisymmetrization.induction_on
    induction c using Antisymmetrization.induction_on
    exact FiniteTensor.toClass_eq (FiniteTensor.tensor_assoc _ _ _)
  mul_comm := mul_comm'
  one_mul a := (mul_comm' _ _).trans (mul_one' a)
  mul_one := mul_one'
  zero_mul a := (mul_comm' _ _).trans (mul_zero' a)
  mul_zero := mul_zero'
  right_distrib := right_distrib'
  left_distrib a b c := by rw [mul_comm' a (b+c), right_distrib', mul_comm' b a, mul_comm' c a]

theorem mk_le_mk (T S : FiniteTensor K) : T.toClass ≤ S.toClass ↔ T ≤ S :=
  toAntisymmetrization_le_toAntisymmetrization_iff

theorem add_mono {a b c d : FiniteTensorClass K} (h : a ≤ b) (g : c ≤ d) :
    a+c ≤ b+d := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  induction c using Antisymmetrization.induction_on
  induction d using Antisymmetrization.induction_on
  exact (mk_le_mk _ _).2 (FiniteTensor.directSum_mono ((mk_le_mk _ _).1 h) ((mk_le_mk _ _).1 g))

theorem mul_mono {a b c d : FiniteTensorClass K} (h : a ≤ b) (g : c ≤ d) :
    a*c ≤ b*d := by
  induction a using Antisymmetrization.induction_on
  induction b using Antisymmetrization.induction_on
  induction c using Antisymmetrization.induction_on
  induction d using Antisymmetrization.induction_on
  exact (mk_le_mk _ _).2 (FiniteTensor.tensor_mono ((mk_le_mk _ _).1 h) ((mk_le_mk _ _).1 g))

end FiniteTensorClass

theorem FiniteTensor.diagonal_add {K : Type} [CommSemiring K] (m n : ℕ) :
    ((diagonal K m).directSum (diagonal K n)).toClass = (diagonal K (m+n)).toClass := by
  let e : ((Fin m × Unit) ⊕ (Fin n × Unit)) ≃ (Fin (m+n) × Unit) :=
    (Equiv.sumProdDistrib (Fin m) (Fin n) Unit).symm.trans
      (Equiv.prodCongr finSumFinEquiv (Equiv.refl Unit))
  have he (x : (Fin m × Unit) ⊕ (Fin n × Unit)) :
      (e x).1 = finSumFinEquiv (x.map Prod.fst Prod.fst) := by
    cases x <;> rfl
  apply toClass_eq
  apply mutualRestriction_of_reindex _ _ e e e
  intro x y z
  change (Fin m × Unit) ⊕ (Fin n × Unit) at x y z
  change finiteTensorDirectSum (diagonal K m).coeff (diagonal K n).coeff x y z =
    (if (e x).1 = (e y).1 ∧ (e x).1 = (e z).1 then 1 else 0)
  rw [he,he,he]
  simp only [Equiv.apply_eq_iff_eq]
  cases x <;> cases y <;> cases z <;> simp [finiteTensorDirectSum, diagonal, finiteTensorCopies]

theorem FiniteTensorClass.natCast_eq_diagonal {K : Type} [CommSemiring K] (n : ℕ) :
    (n : FiniteTensorClass K) = (FiniteTensor.diagonal K n).toClass := by
  have hzero : (0 : FiniteTensorClass K) = (FiniteTensor.diagonal K 0).toClass := by
    symm
    change (FiniteTensor.diagonal K 0).toClass = (FiniteTensor.empty K).toClass
    apply FiniteTensor.toClass_eq
    let e := Equiv.equivEmpty (Fin 0 × Unit)
    apply FiniteTensor.mutualRestriction_of_reindex _ _ e e e
    intro x _ _
    exact Fin.elim0 x.1
  have hone : (1 : FiniteTensorClass K) = (FiniteTensor.diagonal K 1).toClass := by
    symm
    change (FiniteTensor.diagonal K 1).toClass = (FiniteTensor.scalar K).toClass
    apply FiniteTensor.toClass_eq
    let e := (Equiv.prodPUnit (Fin 1)).trans (Equiv.ofUnique (Fin 1) Unit)
    apply FiniteTensor.mutualRestriction_of_reindex _ _ e e e
    intro x y z
    change (if x.1 = y.1 ∧ x.1 = z.1 then (1 : K) else 0) = 1
    simp [Subsingleton.elim x.1 y.1, Subsingleton.elim y.1 z.1]
  induction n with
  | zero => exact hzero
  | succ n ih =>
    rw [Nat.cast_succ, ih, hone, FiniteTensorClass.mk_add, FiniteTensor.diagonal_add]

theorem FiniteTensorClass.le_natCast_iff {K : Type} [CommSemiring K]
    (T : FiniteTensor K) (n : ℕ) :
    T.toClass ≤ (n : FiniteTensorClass K) ↔ FiniteTensorRankLE T.coeff n := by
  rw [natCast_eq_diagonal, mk_le_mk, FiniteTensor.le_diagonal_iff]

theorem FiniteTensorClass.exists_le_natCast {K : Type} [CommSemiring K]
    (a : FiniteTensorClass K) : ∃ n : ℕ, a ≤ (n : FiniteTensorClass K) := by
  induction a using Antisymmetrization.induction_on with
  | h T =>
    exact ⟨_, (le_natCast_iff T _).2 (finiteTensorRank_spec T.coeff)⟩

theorem FiniteTensorClass.zero_le_all {K : Type} [CommSemiring K] (a : FiniteTensorClass K) :
    0 ≤ a := by
  induction a using Antisymmetrization.induction_on with
  | h T =>
    apply (mk_le_mk (FiniteTensor.empty K) T).2
    refine ⟨fun _ => Empty.elim, fun _ => Empty.elim, fun _ => Empty.elim, ?_⟩
    intro x _ _
    exact Empty.elim x

theorem FiniteTensorClass.one_le_of_ne_zero {K : Type} [Field K]
    (a : FiniteTensorClass K) (ha : a ≠ 0) : 1 ≤ a := by
  induction a using Antisymmetrization.induction_on with
  | h T =>
    have hn : ∃ x y z, T.coeff x y z ≠ 0 := by
      by_contra! h
      apply ha
      apply FiniteTensor.toClass_eq
      refine ⟨?_, (mk_le_mk _ _).1 (zero_le_all T.toClass)⟩
      change FiniteTensorRestriction (FiniteTensor.empty K).coeff T.coeff
      refine ⟨Empty.elim, Empty.elim, Empty.elim, ?_⟩
      intro x y z
      haveI : IsEmpty (FiniteTensor.empty K).X := inferInstanceAs (IsEmpty Empty)
      simp [h x y z]
    obtain ⟨x,y,z,hxyz⟩ := hn
    apply (mk_le_mk (FiniteTensor.scalar K) T).2
    classical
    change FiniteTensorRestriction T.coeff (fun _ _ _ : Unit => (1 : K))
    simpa only [mul_inv_cancel₀ hxyz,mul_one] using
      finiteTensor_restrict_reindex_scale T.coeff (fun _ : Unit => x) (fun _ : Unit => y)
        (fun _ : Unit => z) (fun _ => (T.coeff x y z)⁻¹) (fun _ => 1) (fun _ => 1)

theorem FiniteTensor.diagonal_order_iff {K : Type} [Field K] (m n : ℕ) :
    diagonal K m ≤ diagonal K n ↔ m ≤ n := by
  refine ⟨?_, diagonal_mono⟩
  intro h
  have hr := (le_diagonal_iff _ _).1 h
  obtain ⟨A,B,C,hcoef⟩ := (finiteTensorRankLE_iff _ _).1 hr
  let M : Matrix (Fin m) (Fin n) K := fun i t => A t (i,())
  let N : Matrix (Fin n) (Fin m) K := fun t j => B t (j,()) * C t (j,())
  have hMN : M*N = 1 := by
    ext i j
    have hh := hcoef (i,()) (j,()) (j,())
    change (if i = j ∧ i = j then (1 : K) else 0) = _ at hh
    change (M*N) i j = (1 : Matrix (Fin m) (Fin m) K) i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [M,N,and_self,mul_assoc] using hh.symm
  calc
    m = Matrix.rank (1 : Matrix (Fin m) (Fin m) K) := by simp
    _ = (M*N).rank := by rw [hMN]
    _ ≤ M.rank := Matrix.rank_mul_le_left _ _
    _ ≤ n := Matrix.rank_le_width _

theorem FiniteTensorClass.natCast_order_iff {K : Type} [Field K] (m n : ℕ) :
    (m : FiniteTensorClass K) ≤ (n : FiniteTensorClass K) ↔ m ≤ n := by
  rw [natCast_eq_diagonal, natCast_eq_diagonal, mk_le_mk, FiniteTensor.diagonal_order_iff]

def FiniteTensor.ofCoefficients {K X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (T : X → Y → Z → K) : FiniteTensor K where
  X := X
  Y := Y
  Z := Z
  coeff := T

theorem FiniteTensorClass.mk_power_add {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (m n : ℕ) :
    (FiniteTensor.ofCoefficients (finiteTensorPower T (m+n))).toClass =
      (FiniteTensor.ofCoefficients (finiteTensorPower T m)).toClass *
        (FiniteTensor.ofCoefficients (finiteTensorPower T n)).toClass := by
  let e (V : Type) : (Fin (m+n) → V) ≃ (Fin m → V) × (Fin n → V) :=
    (Equiv.arrowCongr (finSumFinEquiv (m := m) (n := n)).symm (Equiv.refl V)).trans
      (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) V)
  rw [mk_mul]
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
  intro x y z
  change (∏ i : Fin (m+n), T (x i) (y i) (z i)) =
    (∏ i : Fin m, T (x (Fin.castAdd n i)) (y (Fin.castAdd n i)) (z (Fin.castAdd n i))) *
    (∏ i : Fin n, T (x (Fin.natAdd m i)) (y (Fin.natAdd m i)) (z (Fin.natAdd m i)))
  exact Fin.prod_univ_add _

theorem FiniteTensorClass.mk_power {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (n : ℕ) :
    (FiniteTensor.ofCoefficients (finiteTensorPower T n)).toClass =
      (FiniteTensor.ofCoefficients T).toClass ^ n := by
  have h₀ : (FiniteTensor.ofCoefficients (finiteTensorPower T 0)).toClass =
      (1 : FiniteTensorClass K) := by
    change _ = (FiniteTensor.scalar K).toClass
    apply FiniteTensor.toClass_eq
    let e (V : Type) : (Fin 0 → V) ≃ Unit := Equiv.ofUnique _ _
    apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
    intro x y z
    change (∏ i : Fin 0, T (x i) (y i) (z i)) = (1 : K)
    simp
  have h₁ : (FiniteTensor.ofCoefficients (finiteTensorPower T 1)).toClass =
      (FiniteTensor.ofCoefficients T).toClass := by
    apply FiniteTensor.toClass_eq
    let e (V : Type) : (Fin 1 → V) ≃ V :=
      ⟨fun f => f 0, fun v _ => v, fun f => funext fun i =>
        congrArg f (Subsingleton.elim 0 i), fun _ => rfl⟩
    apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
    intro x y z
    change (∏ i : Fin 1, T (x i) (y i) (z i)) = T (x 0) (y 0) (z 0)
    exact Fin.prod_univ_one _
  induction n with
  | zero => rw [pow_zero]; exact h₀
  | succ n ih => rw [pow_succ, ← ih, ← h₁, ← mk_power_add]

theorem FiniteTensorClass.mk_pow_le_natCast_iff {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (T : X → Y → Z → K) (k r : ℕ) :
    (FiniteTensor.ofCoefficients T).toClass ^ k ≤ (r : FiniteTensorClass K) ↔
      FiniteTensorRankLE (finiteTensorPower T k) r := by
  rw [← mk_power]
  exact le_natCast_iff _ _


theorem FiniteTensorClass.mk_wordProduct {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (n : ℕ) (T : Fin n → X → Y → Z → K) :
    (FiniteTensor.ofCoefficients (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) =>
      ∏ i, T i (x i) (y i) (z i))).toClass =
      ∏ i, (FiniteTensor.ofCoefficients (T i)).toClass := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    let S : X → Y → Z → K := fun _ _ _ => 1
    have he : finiteTensorPower S 0 = fun _ _ _ => 1 := by
      funext x y z
      simp [finiteTensorPower]
    have h := mk_power S 0
    rw [he,pow_zero] at h
    exact h
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih (fun i => T i.succ), mk_mul]
    let e (V : Type) : (Fin (n+1) → V) ≃ V × (Fin n → V) :=
      ⟨fun f => (f 0, fun i => f i.succ), fun p => Fin.cons p.1 p.2,
        by intro f; funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp,
        by intro p; simp⟩
    apply FiniteTensor.toClass_eq
    apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
    intro x y z
    exact Fin.prod_univ_succ _

theorem FiniteTensorClass.mk_copies {K X Y Z L : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [DecidableEq L] (T : X → Y → Z → K) :
    (FiniteTensor.ofCoefficients (finiteTensorCopies (L := L) T)).toClass =
      (Fintype.card L : FiniteTensorClass K) * (FiniteTensor.ofCoefficients T).toClass := by
  rw [natCast_eq_diagonal, mk_mul]
  let e (V : Type) : L × V ≃ (Fin (Fintype.card L) × Unit) × V :=
    Equiv.prodCongr ((Fintype.equivFin L).trans (Equiv.prodPUnit _).symm) (Equiv.refl V)
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
  intro x y z
  change L × X at x
  change L × Y at y
  change L × Z at z
  change (if x.1 = y.1 ∧ x.1 = z.1 then T x.2 y.2 z.2 else 0) =
    (if Fintype.equivFin L x.1 = Fintype.equivFin L y.1 ∧
      Fintype.equivFin L x.1 = Fintype.equivFin L z.1 then 1 else 0) * T x.2 y.2 z.2
  simp only [Equiv.apply_eq_iff_eq]
  split_ifs <;> simp

def indexedTensorSum {K X Y Z L : Type} [Zero K] [DecidableEq L]
    (T : L → X → Y → Z → K) : (L × X) → (L × Y) → (L × Z) → K :=
  fun x y z => if x.1 = y.1 ∧ x.1 = z.1 then T x.1 x.2 y.2 z.2 else 0

theorem FiniteTensorClass.mk_indexedSum_fin {K X Y Z : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] (n : ℕ) (T : Fin n → X → Y → Z → K) :
    (FiniteTensor.ofCoefficients (indexedTensorSum T)).toClass =
      ∑ i, (FiniteTensor.ofCoefficients (T i)).toClass := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    change _ = (FiniteTensor.empty K).toClass
    apply FiniteTensor.toClass_eq
    apply FiniteTensor.mutualRestriction_of_reindex _ _
      (Equiv.equivEmpty (Fin 0 × X)) (Equiv.equivEmpty (Fin 0 × Y)) (Equiv.equivEmpty (Fin 0 × Z))
    intro x _ _
    exact Fin.elim0 x.1
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih (fun i => T i.succ), mk_add]
    let e (V : Type) : V ⊕ (Fin n × V) ≃ Fin (n+1) × V :=
      (Equiv.sumCongr (Equiv.punitProd V).symm (Equiv.refl _)).trans
        ((Equiv.sumProdDistrib Unit (Fin n) V).symm.trans
          (Equiv.prodCongr
            ((Equiv.sumComm Unit (Fin n)).trans
              ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm))
            (Equiv.refl V)))
    have el (V : Type) (v : V) : e V (.inl v) = (0,v) := by
      simp [e]
    have er (V : Type) (v : Fin n × V) : e V (.inr v) = (v.1.succ,v.2) := by
      simp [e]
    symm
    apply FiniteTensor.toClass_eq
    apply FiniteTensor.mutualRestriction_of_reindex _ _ (e X) (e Y) (e Z)
    intro x y z
    change X ⊕ (Fin n × X) at x
    change Y ⊕ (Fin n × Y) at y
    change Z ⊕ (Fin n × Z) at z
    change finiteTensorDirectSum (T 0) (indexedTensorSum (fun i : Fin n => T i.succ)) x y z =
      indexedTensorSum T (e X x) (e Y y) (e Z z)
    have hzero (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    cases x <;> cases y <;> cases z <;>
      simp [el,er,finiteTensorDirectSum,indexedTensorSum, Fin.succ_ne_zero,hzero]

theorem FiniteTensorClass.mk_indexedSum {K X Y Z L : Type} [CommSemiring K]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [DecidableEq L]
    (T : L → X → Y → Z → K) :
    (FiniteTensor.ofCoefficients (fun (x : X × L) (y : L × Y) (z : L × Z) =>
      if x.2 = y.1 ∧ y.1 = z.1 then T y.1 x.1 y.2 z.2 else 0)).toClass =
      ∑ l, (FiniteTensor.ofCoefficients (T l)).toClass := by
  let e := Fintype.equivFin L
  let S (l : Fin (Fintype.card L)) := T (e.symm l)
  have he := mk_indexedSum_fin (Fintype.card L) S
  rw [Equiv.sum_comp e.symm (fun l => (FiniteTensor.ofCoefficients (T l)).toClass)] at he
  refine Eq.trans ?_ he
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex _ _
    ((Equiv.prodComm X L).trans (Equiv.prodCongr e (Equiv.refl X)))
    (Equiv.prodCongr e (Equiv.refl Y)) (Equiv.prodCongr e (Equiv.refl Z))
  intro x y z
  change X × L at x
  change L × Y at y
  change L × Z at z
  change (if x.2 = y.1 ∧ y.1 = z.1 then T y.1 x.1 y.2 z.2 else 0) =
    (if e x.2 = e y.1 ∧ e x.2 = e z.1 then T (e.symm (e x.2)) x.1 y.2 z.2 else 0)
  simp only [Equiv.apply_eq_iff_eq, Equiv.symm_apply_apply]
  by_cases h : x.2 = y.1 <;> simp [h]

/-- A monotone semiring homomorphism supplies the coefficient-level character laws. -/
def FiniteTensorCharacter.ofSemiringHom {K : Type} [CommSemiring K]
    (f : FiniteTensorClass K →+* ℝ) (hf : Monotone f) : FiniteTensorCharacter K where
  value T := f (FiniteTensor.ofCoefficients T).toClass
  nonneg T := by
    rw [← f.map_zero]
    exact hf (FiniteTensorClass.zero_le_all _)
  monotone h := hf ((FiniteTensorClass.mk_le_mk _ _).2 h)
  copies T := by rw [FiniteTensorClass.mk_copies, map_mul, map_natCast]
  directSum T := by rw [FiniteTensorClass.mk_indexedSum, map_sum]
  tensor T S := map_mul f (FiniteTensor.ofCoefficients T).toClass (FiniteTensor.ofCoefficients S).toClass
  wordProduct n T := by rw [FiniteTensorClass.mk_wordProduct, map_prod]
  power T n := by
    change f (FiniteTensor.ofCoefficients (finiteTensorPower T n)).toClass = _
    rw [FiniteTensorClass.mk_power, map_pow]

theorem FiniteTensorCharacter.ofSemiringHom_normalized {K : Type} [CommSemiring K]
    (f : FiniteTensorClass K →+* ℝ) (hf : Monotone f) :
    (FiniteTensorCharacter.ofSemiringHom f hf).value (fun _ _ _ : Unit => (1 : K)) = 1 := by
  change f (1 : FiniteTensorClass K) = 1
  exact map_one f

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
attribute [local instance] Classical.propDecidable  -- drift fix: open Classical no longer supplies the instance here



section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c≤m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_setOf_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_setOf_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_setOf_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_setOf_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_setOf_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

def child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.setOf_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 := hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          have h7 := h4 (Fin.ofNat _ j.1)  -- drift fix: rewrite h4 forwards instead of the goal backwards
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      -- drift fix: instance-argument elaboration of Finset.mem_filter; use simpa
      have hI' : complete_simplex SC2 SC2.n I := by
        have := Finset.mem_coe.mp hI
        have h := (@Finset.mem_filter _ (fun I => complete_simplex SC2 SC2.n I) (fun _ => Classical.propDecidable _) Finset.univ I).mp this
        exact h.2
      exact Finset.mem_coe.mpr ((@Finset.mem_filter _ (fun I => complete_boundary_face SC1 I) (fun _ => Classical.propDecidable _) Finset.univ (f2 I)).mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_setOf_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Finset.mem_coe.mpr ((@Finset.mem_filter _ (fun I => complete_simplex SC2 SC2.n I) (fun _ => Classical.propDecidable _) Finset.univ I).mpr ⟨Finset.mem_univ _, (hcomp I).mp (h4 ▸ h3)⟩)
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}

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
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_setOf_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}


end
end

section



/- Brouwer fixed-point theorem:
Every continuous function mapping a nonempty compact convex set to itself has a fixed point
(the set should be a subset of a finite dimensional vector space).

https://en.wikipedia.org/wiki/Brouwer_fixed-point_theorem
-/

@[expose] public section



theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}



end
end

section

/-!
# Lists: entries with a default, blocks, sums, counting, sorted lists

General facts about lists. Arrays are lists here, and entry `i` of a list is `l.getD i d`. The
sections:

* Entries with a default: `getD` of a list that was appended to, cut, tabulated, mapped or changed
  in one place.
* Blocks: `(List.range n).flatMap f` puts the blocks `f 0, …, f (n - 1)` one after the other. Where
  an entry of a block stands, for blocks of any lengths and for blocks of one length.
* Sums: partial sums, the triangle inequality, and the sum over a list that enumerates the image of
  a finite set.
* A running minimum.
* Counting: how often a value occurs among the first entries of a list, or among the values of a
  function on `Fin n`; the list of the `j < n` with a property.
* Sorted lists: what `dropWhile` and `takeWhile` leave of a strictly increasing list; first
  occurrences in a weakly increasing list.
* Two notions of this project: `AbsLe l U` says that all members of `l` have absolute value at most
  `U`, and `sumLists` is the entrywise sum of lists of one length.
-/

@[expose] public section

namespace List

variable {α β : Type*}

/-! ## Entries with a default -/

/-- What holds for the default and for every member of a list holds for every `getD`. -/
theorem getD_of_forall_mem {p : α → Prop} {l : List α} {d : α} (hd : p d) (h : ∀ x ∈ l, p x)
    (i : ℕ) : p (l.getD i d) := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem l d hi]
    exact h _ (List.getElem_mem hi)
  · rwa [List.getD_eq_default l d hi]

/-- Entry `j` of the second of two lists put together. -/
theorem getD_append_add (l l' : List α) (j : ℕ) (d : α) :
    (l ++ l').getD (l.length + j) d = l'.getD j d := by
  rw [List.getD_append_right l l' d _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Entry `j` of a list without its first `a` entries. -/
theorem getD_drop (l : List α) (a j : ℕ) (d : α) : (l.drop a).getD j d = l.getD (a + j) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- Entry `j < n` of the first `n` entries. -/
theorem getD_take_of_lt (l : List α) {n j : ℕ} (hj : j < n) (d : α) :
    (l.take n).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

/-- Entry `i < n` of the table `f 0, …, f (n - 1)`. -/
theorem getD_map_range (f : ℕ → α) {n i : ℕ} (hi : i < n) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- Entry `i < l.length` of `l.map f`, whatever the two defaults. Mathlib's `List.getD_map` is for
all `i`, with the default `f d`. -/
theorem getD_map_of_lt (f : α → β) {l : List α} {i : ℕ} (hi : i < l.length) (d : α) (d' : β) :
    (l.map f).getD i d' = f (l.getD i d) := by
  rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getD_eq_getElem _ _ hi,
    List.getElem_map]

/-- The entries of a list in which entry `q < l.length` was replaced by `a`. -/
theorem getD_set_of_lt {l : List α} {q : ℕ} (hq : q < l.length) (a d : α) (q' : ℕ) :
    (l.set q a).getD q' d = if q' = q then a else l.getD q' d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h1.symm h2
  · exact absurd (h3 ▸ hq) (by omega)
  · rfl

/-- One more member at the end changes the entry number `l.length` only. -/
theorem getD_append_singleton (l : List α) (a d : α) :
    (fun e => (l ++ [a]).getD e d) = Function.update (fun e => l.getD e d) l.length a := by
  funext e
  rcases Nat.lt_trichotomy e l.length with he | rfl | he
  · rw [Function.update_of_ne he.ne, List.getD_append _ _ _ _ he]
  · rw [Function.update_self, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
      List.getD_cons_zero]
  · rw [Function.update_of_ne he.ne', List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ he.le]

/-- The first `i + 1` entries are the first `i` entries and entry `i`. -/
theorem take_succ_getD (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l.take (i + 1) = l.take i ++ [l.getD i d] := by
  rw [List.take_add_one, List.getD_eq_getElem l d hi, List.getElem?_eq_getElem hi,
    Option.toList_some]

/-! ## Blocks one after the other -/

/-- Blocks of any lengths: entry `o` of block `r` stands after the blocks `0, …, r - 1`. -/
theorem getD_flatMap_range_sum (f : ℕ → List α) {n r o : ℕ} (hr : r < n) (ho : o < (f r).length)
    (d : α) :
    ((List.range n).flatMap f).getD (((List.range r).map fun s => (f s).length).sum + o) d =
      (f r).getD o d := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hr
  rw [Nat.add_assoc, List.range_add, List.flatMap_append, ← List.length_flatMap, getD_append_add,
    Nat.add_comm c 1, List.range_add, List.map_append, List.flatMap_append,
    List.getD_append _ _ _ _ (by simpa using ho)]
  simp

/-- The length of `n` blocks of length `k`. -/
theorem length_flatMap_range {k : ℕ} (n : ℕ) (f : ℕ → List α) (hf : ∀ z < n, (f z).length = k) :
    ((List.range n).flatMap f).length = n * k := by
  rw [List.length_flatMap,
    List.map_congr_left (g := fun _ => k) fun z hz => hf z (List.mem_range.1 hz)]
  simp

/-- Blocks of length `k`: entry `r` of block `z` has the index `z * k + r`. -/
theorem getD_flatMap_range {k n : ℕ} (f : ℕ → List α) (hf : ∀ z < n, (f z).length = k) {z r : ℕ}
    (hz : z < n) (hr : r < k) (d : α) :
    ((List.range n).flatMap f).getD (z * k + r) d = (f z).getD r d := by
  rw [← length_flatMap_range z f fun s hs => hf s (hs.trans hz), List.length_flatMap]
  exact getD_flatMap_range_sum f hz (hf z hz ▸ hr) d

/-- The length of `n` blocks of length `k`, numbered by `Fin n`. -/
theorem length_flatMap_finRange {n k : ℕ} (f : Fin n → List α) (hf : ∀ i, (f i).length = k) :
    ((List.finRange n).flatMap f).length = n * k := by
  simp [List.length_flatMap, hf]

/-- Blocks of length `k`, numbered by `Fin n`: entry `r` of block `i` has the index `i * k + r`. -/
theorem getD_flatMap_finRange {n k : ℕ} (f : Fin n → List α) (hf : ∀ i, (f i).length = k)
    (i : Fin n) {r : ℕ} (hr : r < k) (d : α) :
    ((List.finRange n).flatMap f).getD ((i : ℕ) * k + r) d = (f i).getD r d := by
  have hrange : (List.finRange n).flatMap f =
      (List.range n).flatMap fun z => if h : z < n then f ⟨z, h⟩ else [] := by
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
    exact List.flatMap_congr fun j _ => by simp
  rw [hrange, getD_flatMap_range _ (fun z hz => by simp [hz, hf]) i.isLt hr]
  simp

/-- A run of `n` blocks, cut out of a list of blocks of length `k`. -/
theorem take_drop_flatMap_range {k : ℕ} (m n c : ℕ) (f : ℕ → List α)
    (hf : ∀ z < m + n + c, (f z).length = k) :
    (((List.range (m + n + c)).flatMap f).drop (m * k)).take (n * k) =
      (List.range n).flatMap fun z => f (m + z) := by
  have hm : ((List.range m).flatMap f).length = m * k :=
    length_flatMap_range m f fun z hz => hf z (by omega)
  have hn : ((List.range n).flatMap fun z => f (m + z)).length = n * k :=
    length_flatMap_range n _ fun z hz => hf _ (by omega)
  rw [List.range_add, List.range_add, List.flatMap_append, List.flatMap_append, List.append_assoc,
    List.flatMap_map, ← hm, List.drop_left, ← hn, List.take_left]

/-- An entrywise operation on two lists of blocks of one length works block by block. -/
theorem zipWith_flatMap_range {γ : Type*} {k : ℕ} (g : α → β → γ) (n : ℕ) (f : ℕ → List α)
    (f' : ℕ → List β) (hf : ∀ z, (f z).length = k) (hf' : ∀ z, (f' z).length = k) :
    List.zipWith g ((List.range n).flatMap f) ((List.range n).flatMap f') =
      (List.range n).flatMap fun z => List.zipWith g (f z) (f' z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlen : ((List.range n).flatMap f).length = ((List.range n).flatMap f').length := by
      rw [length_flatMap_range n f fun z _ => hf z, length_flatMap_range n f' fun z _ => hf' z]
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_append,
      List.zipWith_append hlen, ih]
    simp

/-- Blocks of length at most `c`, one for each member of `l`, have length at most `l.length * c`
in all. -/
theorem length_flatMap_le (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ c) : (l.flatMap f).length ≤ l.length * c := by
  rw [List.length_flatMap]
  simpa using List.sum_le_card_nsmul (l.map fun a => (f a).length) c (by simpa using h)

/-! ## Sums -/

/-- The sum of the table `f 0, …, f (n - 1)` is the sum over `Finset.range n`. For a sum over
`Fin n` go on with `Finset.sum_range`. -/
theorem sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i :=
  rfl

/-- Partial sums of natural numbers grow. -/
theorem sum_map_range_mono (g : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    ((List.range a).map g).sum ≤ ((List.range b).map g).sum := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- One more term of a partial sum; beyond the end of the list the term is `0`. Within the list,
`List.sum_take_succ` has `l[j]` in place of `l.getD j 0`. -/
theorem sum_take_succ_getD {M : Type*} [AddMonoid M] (l : List M) (j : ℕ) :
    (l.take (j + 1)).sum = (l.take j).sum + l.getD j 0 := by
  rcases Nat.lt_or_ge j l.length with hj | hj
  · rw [List.sum_take_succ l j hj, List.getD_eq_getElem l 0 hj]
  · rw [List.getD_eq_default l 0 hj, List.take_of_length_le hj,
      List.take_of_length_le (Nat.le_succ_of_le hj), add_zero]

/-- One more term of a partial sum of the table `f 0, …, f (n - 1)`. -/
theorem sum_take_map_range_succ {M : Type*} [AddMonoid M] (f : ℕ → M) {n j : ℕ} (hj : j < n) :
    (((List.range n).map f).take (j + 1)).sum = (((List.range n).map f).take j).sum + f j := by
  rw [sum_take_succ_getD, getD_map_range f hj]

/-- A sum over a concatenation of lists is the sum of the sums over the lists. -/
theorem sum_flatMap_map {α β : Type*} (l : List α) (g : α → List β) (F : β → ℤ) :
    ((l.flatMap g).map F).sum = (l.map fun x => ((g x).map F).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih]

/-- A sum over the list of the indices with a property, as a sum over a finite set. -/
theorem sum_filter_finRange {m : ℕ} (p : Fin m → Prop) [DecidablePred p] (F : Fin m → ℤ) :
    (((List.finRange m).filter fun x => p x).map F).sum = ∑ x ∈ Finset.univ.filter p, F x := by
  rw [← List.sum_toFinset _ ((List.nodup_finRange m).filter _)]
  exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl

section

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- The triangle inequality for the sum of a list. -/
theorem abs_sum_le_sum_abs (l : List R) : |l.sum| ≤ (l.map fun x => |x|).sum :=
  Multiset.abs_sum_le_sum_abs (s := (l : Multiset R))

/-- The sum of an initial part of a list is at most the sum of the absolute values of the whole
list, in absolute value. -/
theorem abs_sum_take_le_sum_abs (l : List R) (k : ℕ) :
    |(l.take k).sum| ≤ (l.map fun x => |x|).sum := by
  refine (abs_sum_le_sum_abs _).trans ?_
  refine Sublist.sum_le_sum ((take_sublist k l).map _) fun a ha => ?_
  obtain ⟨x, -, rfl⟩ := mem_map.mp ha
  exact abs_nonneg x

end

/-- If `|f x| ≤ B` for all `x ∈ l`, then every initial part of the numbers `f x` has a sum of
absolute value at most `l.length * B`. -/
theorem abs_sum_take_map_le (l : List α) (f : α → ℤ) {B : ℤ} (h : ∀ x ∈ l, |f x| ≤ B) (k : ℕ) :
    |((l.map f).take k).sum| ≤ l.length * B := by
  refine (List.abs_sum_take_le_sum_abs _ k).trans ?_
  simpa using List.sum_le_card_nsmul ((l.map f).map fun x => |x|) B (by simpa using h)

/-- If `|f x| ≤ B` for all `x ∈ l`, then `|(l.map f).sum| ≤ l.length * B`. -/
theorem abs_sum_map_le (l : List α) (f : α → ℤ) {B : ℤ} (h : ∀ x ∈ l, |f x| ≤ B) :
    |(l.map f).sum| ≤ l.length * B := by
  have htake := abs_sum_take_map_le l f h l.length
  rwa [← List.length_map (f := f), List.take_length, List.length_map] at htake

/-- If `l` has no repetitions, every member of `l` is `g x` for some `x ∈ S`, `g` is injective and
`l` has as many members as `S` has elements, then the members of `l` are exactly the `g x` with
`x ∈ S`. -/
theorem toFinset_eq_image_of_length_eq_card [DecidableEq β] (l : List β) (hl : l.Nodup)
    (S : Finset α) (g : α → β)
    (hinj : Function.Injective g) (hsub : ∀ y ∈ l, ∃ x ∈ S, g x = y) (hcard : l.length = S.card) :
    l.toFinset = S.image g := by
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := hsub y (List.mem_toFinset.mp hy)
    exact Finset.mem_image_of_mem g hx
  · rw [Finset.card_image_of_injective S hinj, List.toFinset_card_of_nodup hl, hcard]

/-- Under the same hypotheses, a sum over `l` is a sum over `S`. -/
theorem sum_map_eq_sum_of_length_eq_card {M : Type*} [AddCommMonoid M] (l : List β) (hl : l.Nodup)
    (S : Finset α)
    (g : α → β) (hinj : Function.Injective g) (hsub : ∀ y ∈ l, ∃ x ∈ S, g x = y)
    (hcard : l.length = S.card) (F : β → M) : (l.map F).sum = ∑ x ∈ S, F (g x) := by
  classical
  rw [← List.sum_toFinset F hl, toFinset_eq_image_of_length_eq_card l hl S g hinj hsub hcard,
    Finset.sum_image fun x _ y _ hxy => hinj hxy]

/-! ## A running minimum -/

/-- A running minimum over `f 0, …, f m` is a lower bound of these values. -/
theorem foldl_min_le [LinearOrder β] (f : ℕ → β) (m : ℕ) {k : ℕ} (hk : k ≤ m) :
    (List.range m).foldl (fun acc j => min acc (f (j + 1))) (f 0) ≤ f k := by
  induction m with
  | zero => exact (Nat.le_zero.1 hk ▸ le_rfl : f 0 ≤ f k)
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases Nat.le_succ_iff.1 hk with h | rfl
    · exact (min_le_left _ _).trans (ih h)
    · exact min_le_right _ _

/-- A running minimum over `f 0, …, f m` is one of these values. -/
theorem exists_foldl_min_eq [LinearOrder β] (f : ℕ → β) (m : ℕ) :
    ∃ k ≤ m, (List.range m).foldl (fun acc j => min acc (f (j + 1))) (f 0) = f k := by
  induction m with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ m ih =>
    obtain ⟨k, hk, he⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, he]
    rcases le_total (f k) (f (m + 1)) with h | h
    · exact ⟨k, Nat.le_succ_of_le hk, min_eq_left h⟩
    · exact ⟨m + 1, le_rfl, min_eq_right h⟩

/-! ## Counting -/

/-- A count among the first `i + 1` entries, from the count among the first `i` and entry `i`. -/
theorem count_take_succ [DecidableEq α] (l : List α) (x : α) {i : ℕ}
    (hi : i < l.length) :
    (l.take (i + 1)).count x = (l.take i).count x + if l[i] = x then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hi, List.count_append, List.count_singleton]
  simp

/-- A count among the first `i + 1` entries, with entry `i` read by `getD`. -/
theorem count_take_succ_getD [DecidableEq α] (l : List α) (x : α) {i : ℕ} (hi : i < l.length)
    (d : α) :
    (l.take (i + 1)).count x = (l.take i).count x + if l.getD i d = x then 1 else 0 := by
  rw [List.count_take_succ l x hi, List.getD_eq_getElem l d hi]

/-- If entry `i < l.length` is `x`, then `x` occurs less often before place `i` than in the whole
list. -/
theorem count_take_lt [DecidableEq α] {l : List α} {i : ℕ} {x : α} (hi : i < l.length) (d : α)
    (hx : l.getD i d = x) : (l.take i).count x < l.count x := by
  have hle : (l.take (i + 1)).count x ≤ l.count x := (List.take_sublist _ _).count_le _
  rw [count_take_succ_getD l x hi d, if_pos hx] at hle
  omega

/-- The members with `t a < z + 1` are those with `t a < z` and those with `t a = z`. -/
theorem length_filter_lt_succ (t : α → ℕ) (z : ℕ) (l : List α) :
    (l.filter fun a => decide (t a < z + 1)).length =
      (l.filter fun a => decide (t a < z)).length +
        (l.filter fun a => decide (t a = z)).length := by
  simp only [← List.countP_eq_length_filter]
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons, ih, decide_eq_true_eq]
    split_ifs <;> omega

/-- The list of the `j < n` with `q j` has `Nat.count q n` members. -/
theorem length_filter_range (q : ℕ → Prop) [DecidablePred q] (n : ℕ) :
    ((List.range n).filter fun j => decide (q j)).length = Nat.count q n := by
  rw [Nat.count, List.countP_eq_length_filter]

/-- In the increasing list of the `j < n` with `q j`, the member `i` has the number
`Nat.count q i`. -/
theorem getD_filter_range_count (q : ℕ → Prop) [DecidablePred q] (n : ℕ) {i : ℕ}
    (hi : i < n) (hq : q i) :
    ((List.range n).filter fun j => decide (q j)).getD (Nat.count q i) 0 = i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · rw [List.getD_append _ _ _ _ (by
        rw [List.length_filter_range]
        exact (Nat.count_lt_count_succ_iff.2 hq).trans_le (Nat.count_monotone q h))]
      exact ih h
    · rw [List.getD_append_right _ _ _ _ (List.length_filter_range q i).le,
        List.length_filter_range, Nat.sub_self]
      simp [hq]

/-- How often a value occurs among the first `i` values of a function on `Fin n`. -/
theorem count_take_ofFn [DecidableEq α] {n : ℕ} (f : Fin n → α) (a : α) (i : ℕ) :
    ((List.ofFn f).take i).count a =
      (Finset.univ.filter fun j : Fin n => (j : ℕ) < i ∧ f j = a).card := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.ofFn_succ, List.take_succ_cons, List.count_cons, ih, Finset.card_filter,
        Finset.card_filter, Fin.sum_univ_succ, add_comm]
      simp

/-- How often a value occurs in the table of a function on `Fin n`. -/
theorem count_ofFn [DecidableEq α] {n : ℕ} (f : Fin n → α) (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter fun i => f i = a).card := by
  simpa [List.take_of_length_le] using count_take_ofFn f a n

/-! ## Sorted lists -/

section Sorted

variable [LinearOrder α]

/-- What remains of a strictly increasing list after the members below `a` are skipped. -/
theorem mem_dropWhile_lt {a c : α} {l : List α} (h : l.Pairwise (· < ·)) :
    (c ∈ l.dropWhile fun c => c < a) ↔ c ∈ l ∧ a ≤ c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    -- If `x < a`, then `x` is skipped. Otherwise nothing is skipped, and `xs` lies above `x ≥ a`.
    grind [List.dropWhile_cons, List.pairwise_cons]

/-- The members below `b` at the beginning of a strictly increasing list are all its members
below `b`. -/
theorem mem_takeWhile_lt {b c : α} {l : List α} (h : l.Pairwise (· < ·)) :
    (c ∈ l.takeWhile fun c => c < b) ↔ c ∈ l ∧ c < b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    -- If `x < b`, then `x` is taken. Otherwise nothing is taken, and `xs` lies above `x ≥ b`.
    grind [List.takeWhile_cons, List.pairwise_cons]

/-- In a weakly increasing list, an entry that is the first or differs from its predecessor has not
occurred before. -/
theorem getD_notMem_take_of_sorted {l : List α} (hs : l.Pairwise (· ≤ ·)) {i : ℕ}
    (hi : i < l.length)
    (d : α) (h : i = 0 ∨ l.getD i d ≠ l.getD (i - 1) d) : l.getD i d ∉ l.take i := by
  intro hm
  obtain ⟨j, hj, hsame⟩ := List.mem_iff_getElem.1 hm
  have hji : j < i := (List.length_take_le i l).trans_lt' hj
  rcases h with rfl | hne
  · omega
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (show i - 1 < l.length by omega)] at hne
  rw [List.getElem_take, List.getD_eq_getElem _ _ hi] at hsame
  have hpred : l[i - 1] ≤ l[i] := List.pairwise_iff_getElem.1 hs _ _ _ _ (by omega)
  have hle : l[j] ≤ l[i - 1] := by
    rcases Nat.lt_or_ge j (i - 1) with hlt | hge
    · exact List.pairwise_iff_getElem.1 hs _ _ _ _ hlt
    · exact le_of_eq (by congr 1; omega)
  -- `l[j] ≤ l[i - 1] ≤ l[i] = l[j]`, so `l[i - 1] = l[i]`
  exact hne (le_antisymm (hsame ▸ hle) hpred)

end Sorted

end List

namespace ThreeSumApsp

variable {α β : Type*}

/-! ## Lists of integers that are bounded in absolute value -/

/-- All members of the list `l` have absolute value at most `U`. -/
def AbsLe (l : List ℤ) (U : ℤ) : Prop := ∀ x ∈ l, |x| ≤ U

/-- A bound on the absolute values of all members bounds every entry. -/
theorem AbsLe.getElem {l : List ℤ} {U : ℤ} (h : AbsLe l U) {i : ℕ} (hi : i < l.length) :
    |l[i]| ≤ U :=
  h _ (List.getElem_mem hi)

/-- Two lists with a common bound, one after the other. -/
theorem AbsLe.append {l₁ l₂ : List ℤ} {U : ℤ} (h₁ : AbsLe l₁ U) (h₂ : AbsLe l₂ U) :
    AbsLe (l₁ ++ l₂) U :=
  List.forall_mem_append.2 ⟨h₁, h₂⟩

/-- A bound on the absolute values of all members bounds every `getD` with default `0`. -/
theorem AbsLe.abs_getD_le {l : List ℤ} {U : ℤ} (hU : 0 ≤ U) (h : AbsLe l U) (i : ℕ) :
    |l.getD i 0| ≤ U :=
  List.getD_of_forall_mem (p := fun x => |x| ≤ U) (by rwa [abs_zero]) h i

/-! ## The entrywise sum of lists -/

/-- The entrywise sum of lists of length `len`. -/
def sumLists (len : ℕ) (ls : List (List ℤ)) : List ℤ :=
  ls.foldl (fun acc l => List.zipWith (· + ·) acc l) (List.replicate len 0)

/-- The entrywise sum of lists that are images of one list. -/
theorem sumLists_map (l : List α) (ts : List β) (f : β → α → ℤ) :
    sumLists l.length (ts.map fun t => l.map (f t)) =
      l.map fun c => (ts.map fun t => f t c).sum := by
  have hfold : ∀ (ts : List β) (g : α → ℤ),
      (ts.map fun t => l.map (f t)).foldl (fun acc l' => List.zipWith (· + ·) acc l') (l.map g) =
        l.map fun c => g c + (ts.map fun t => f t c).sum := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      intro g
      rw [List.map_cons, List.foldl_cons, List.zipWith_map, List.zipWith_self, ih]
      simp only [List.map_cons, List.sum_cons, add_assoc]
  rw [sumLists, ← List.map_const', hfold]
  simp only [zero_add]

end ThreeSumApsp

end
end

section

/-!
# Bounds up to a constant factor, in several parameters

The paper writes `f = O(g)` for functions of several parameters that are tied by side conditions,
such as `D ^ 18 ≤ n` for the parameters `n`, `D`, `w`. `Dominated dom f g` says this: there is a
constant `C ≥ 0` with `f x ≤ C * g x` for every tuple `x` of parameters that satisfies `dom x`. If
there is no side condition, `dom` is `fun _ => True`. The type `α` of the parameters is best a
structure with one named field for each of them, so that a bound reads
`Dominated (fun p => p.D ^ 18 ≤ p.n) (fun p => cost p) fun p => p.n ^ 2 / p.D`.

The lemmas of this file are the steps that the paper takes without comment: such bounds can be
chained (`Dominated.trans`), added (`Dominated.add`, `Dominated.add_add`), multiplied and divided
(`Dominated.mul`, `Dominated.mul_left`, `Dominated.const_mul`, `Dominated.pow`,
`Dominated.div_right`), joined by a case distinction (`Dominated.ite`), restricted to a smaller
domain (`Dominated.mono_dom`) and specialized (`Dominated.comp`). With them no proof has to name a
constant. A bound enters the calculus by `Dominated.of_le`, `Dominated.of_le_const_mul` or
`Dominated.of_exists_const`, and leaves it by `obtain ⟨C, hC, hle⟩` or `Dominated.exists_const_and`.
For functions of one natural number, `Dominated.of_eventually` takes a bound for all large `n`,
`Dominated.isBigO` gives Mathlib's `f =O[atTop] g`, and `isBigO_comp_add_one` substitutes a size
that need not tend to infinity.

In every closure lemma the bound comes first and the side conditions follow.

For nonnegative `f` and `g` the notion is Mathlib's `f =O[𝓟 {x | dom x}] g`, big-O along the
principal filter of the domain (`dominated_iff_isBigO_principal`). The one-sided form is taken
because a running time is bounded from above only.

## The notions of "bounded up to a constant" in this library

* `f =O[atTop] g` of Mathlib bounds `|f|` for large `n`. In this sense `IsBigOPow f a` is `O(n^a)`,
  `IsPowPolylog f a` is `O(n^a (log n)^e)` for some `e`, and `IsPowLittleO f a` is `n^{a+o(1)}`.
  The exponents of the theorems are stated with them.
* `UpperBigOPow`, `UpperPowPolylog` and `UpperPowLittleO` are the same three classes as bounds on
  `f` and not on `|f|`, for running times. A two-sided bound gives the one-sided one
  (`IsBigOPow.upperBigOPow`, `IsPowPolylog.upperPowPolylog`, `IsPowLittleO.upperPowLittleO`).
* `Dominated dom f g` bounds `f` on the whole domain, for several parameters. It comes from a bound
  for large `n` by `Dominated.of_eventually` and gives one by `Dominated.isBigO`.
* `Scale.SoftO t e` says that a count `t` with values in `ℕ` is `Dominated` by a monomial with the
  exponents `e`, up to powers of one more quantity; the tactic `growth` reads the exponents off an
  explicit expression. It gives a `Dominated` bound by `Scale.SoftO.dominated`. Its instance
  `SoftOSqrtPow` gives `IsPowPolylog` by `SoftOSqrtPow.isPowPolylog`.
-/

@[expose] public section

open Filter Asymptotics

namespace ThreeSumApsp

/-- `f = O(g)` on the domain `dom`: there is a constant `C ≥ 0` with `f x ≤ C * g x` whenever
`dom x`. It is an upper bound on `f` and not on `|f|`. -/
def Dominated {α : Type*} (dom : α → Prop) (f g : α → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, dom x → f x ≤ C * g x

namespace Dominated

variable {α β : Type*} {dom dom' : α → Prop} {f f' g g' h k f₁ f₂ g₁ g₂ : α → ℝ}

/-! ### Entering the calculus -/

/-- A bound with an explicit nonnegative constant. -/
theorem of_le_const_mul {C : ℝ} (hC : 0 ≤ C) (hfg : ∀ x, dom x → f x ≤ C * g x) :
    Dominated dom f g :=
  ⟨C, hC, hfg⟩

/-- A bound with constant one. -/
theorem of_le (hfg : ∀ x, dom x → f x ≤ g x) : Dominated dom f g :=
  ⟨1, zero_le_one, fun x hx => by simpa only [one_mul] using hfg x hx⟩

/-- Every function is bounded by itself. -/
protected theorem refl (dom : α → Prop) (f : α → ℝ) : Dominated dom f f :=
  of_le fun _ _ => le_rfl

/-- A bound with a constant of unknown sign, when `g` is nonnegative on the domain. -/
theorem of_exists_const (hfg : ∃ C : ℝ, ∀ x, dom x → f x ≤ C * g x) (hg : ∀ x, dom x → 0 ≤ g x) :
    Dominated dom f g := by
  obtain ⟨C, hC⟩ := hfg
  exact ⟨|C|, abs_nonneg C, fun x hx =>
    (hC x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hg x hx))⟩

/-- For nonnegative functions, `Dominated` is Mathlib's big-O along the principal filter of the
domain. -/
theorem _root_.ThreeSumApsp.dominated_iff_isBigO_principal (hf : ∀ x, dom x → 0 ≤ f x)
    (hg : ∀ x, dom x → 0 ≤ g x) : Dominated dom f g ↔ f =O[𝓟 {x | dom x}] g := by
  have hnorm : ∀ (C : ℝ) x, dom x → (‖f x‖ ≤ C * ‖g x‖ ↔ f x ≤ C * g x) := fun C x hx => by
    rw [Real.norm_of_nonneg (hf x hx), Real.norm_of_nonneg (hg x hx)]
  rw [isBigO_principal]
  exact ⟨fun ⟨C, _, h⟩ => ⟨C, fun x hx => (hnorm C x hx).2 (h x hx)⟩,
    fun ⟨C, h⟩ => of_exists_const ⟨C, fun x hx => (hnorm C x hx).1 (h x hx)⟩ hg⟩

/-- A constant is `O(g)` when `g ≥ 1` on the domain. -/
protected theorem const (c : ℝ) (hg : ∀ x, dom x → 1 ≤ g x) : Dominated dom (fun _ => c) g :=
  ⟨|c|, abs_nonneg c, fun x hx =>
    (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c) (hg x hx))⟩

/-! ### Leaving the calculus -/

/-- Two bounds, by nonnegative functions, hold with one constant. -/
theorem exists_const_and (h₁ : Dominated dom f₁ g₁) (h₂ : Dominated dom f₂ g₂)
    (hg₁ : ∀ x, dom x → 0 ≤ g₁ x) (hg₂ : ∀ x, dom x → 0 ≤ g₂ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, dom x → f₁ x ≤ C * g₁ x ∧ f₂ x ≤ C * g₂ x := by
  obtain ⟨C, hC, h₁⟩ := h₁
  obtain ⟨D, hD, h₂⟩ := h₂
  exact ⟨C + D, add_nonneg hC hD, fun x hx =>
    ⟨(h₁ x hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (hg₁ x hx)),
      (h₂ x hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (hg₂ x hx))⟩⟩

/-! ### Chaining, restricting, substituting -/

/-- `f = O(g)` and `g = O(h)` give `f = O(h)`. -/
protected theorem trans (hfg : Dominated dom f g) (hgh : Dominated dom g h) :
    Dominated dom f h := by
  obtain ⟨C, hC, hf⟩ := hfg
  obtain ⟨D, hD, hg⟩ := hgh
  refine ⟨C * D, mul_nonneg hC hD, fun x hx => (hf x hx).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg x hx) hC

/-- A bound holds on every smaller domain. -/
theorem mono_dom (hfg : Dominated dom f g) (hdom : ∀ x, dom' x → dom x) : Dominated dom' f g := by
  obtain ⟨C, hC, hf⟩ := hfg
  exact ⟨C, hC, fun x hx => hf x (hdom x hx)⟩

/-- The left side may be replaced by a smaller function. -/
theorem mono_left (hfg : Dominated dom f g) (hle : ∀ x, dom x → f' x ≤ f x) : Dominated dom f' g :=
  (of_le hle).trans hfg

/-- The right side may be replaced by a larger function. -/
theorem mono_right (hfg : Dominated dom f g) (hle : ∀ x, dom x → g x ≤ g' x) : Dominated dom f g' :=
  hfg.trans (of_le hle)

/-- Both sides may be replaced by functions that agree with them on the domain. -/
protected theorem congr (hfg : Dominated dom f g) (hf : ∀ x, dom x → f x = f' x)
    (hg : ∀ x, dom x → g x = g' x) : Dominated dom f' g' :=
  (hfg.mono_left fun x hx => (hf x hx).ge).mono_right fun x hx => (hg x hx).le

/-- Substituting the parameters: a bound in `x` gives a bound in `y` at `x = φ y`, on every domain
that `φ` maps into `dom`. -/
protected theorem comp (hfg : Dominated dom f g) (φ : β → α) {dom' : β → Prop}
    (hφ : ∀ y, dom' y → dom (φ y)) : Dominated dom' (fun y => f (φ y)) fun y => g (φ y) := by
  obtain ⟨C, hC, hf⟩ := hfg
  exact ⟨C, hC, fun y hy => hf (φ y) (hφ y hy)⟩

/-! ### Sums and case distinctions -/

/-- `O(h) + O(h) = O(h)`. -/
protected theorem add (hf : Dominated dom f h) (hg : Dominated dom g h) :
    Dominated dom (fun x => f x + g x) h := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun x hx => ?_⟩
  rw [add_mul]
  exact add_le_add (hf x hx) (hg x hx)

/-- `O(g₁) + O(g₂) = O(g₁ + g₂)` for nonnegative `g₁`, `g₂`. -/
theorem add_add (h₁ : Dominated dom f₁ g₁) (h₂ : Dominated dom f₂ g₂) (hg₁ : ∀ x, dom x → 0 ≤ g₁ x)
    (hg₂ : ∀ x, dom x → 0 ≤ g₂ x) : Dominated dom (fun x => f₁ x + f₂ x) fun x => g₁ x + g₂ x :=
  (h₁.mono_right fun x hx => le_add_of_nonneg_right (hg₂ x hx)).add
    (h₂.mono_right fun x hx => le_add_of_nonneg_left (hg₁ x hx))

/-- A case distinction: a bound on `f₁` where `p` holds and a bound on `f₂` where it does not, both
by the same nonnegative `g`. -/
protected theorem ite {p : α → Prop} [DecidablePred p]
    (h₁ : Dominated (fun x => dom x ∧ p x) f₁ g) (h₂ : Dominated (fun x => dom x ∧ ¬p x) f₂ g)
    (hg : ∀ x, dom x → 0 ≤ g x) : Dominated dom (fun x => if p x then f₁ x else f₂ x) g := by
  obtain ⟨C, hC, h₁⟩ := h₁
  obtain ⟨D, hD, h₂⟩ := h₂
  refine ⟨C + D, add_nonneg hC hD, fun x hx => ?_⟩
  change (if p x then f₁ x else f₂ x) ≤ (C + D) * g x
  split_ifs with hp
  · exact (h₁ x ⟨hx, hp⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (hg x hx))
  · exact (h₂ x ⟨hx, hp⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (hg x hx))

/-! ### Products and quotients -/

/-- A nonnegative constant factor on the left side is absorbed. -/
theorem const_mul (hfg : Dominated dom f g) {c : ℝ} (hc : 0 ≤ c) :
    Dominated dom (fun x => c * f x) g := by
  obtain ⟨C, hC, hf⟩ := hfg
  refine ⟨c * C, mul_nonneg hc hC, fun x hx => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf x hx) hc

/-- A nonnegative constant factor on the left side is absorbed. -/
theorem mul_const (hfg : Dominated dom f g) {c : ℝ} (hc : 0 ≤ c) :
    Dominated dom (fun x => f x * c) g := by
  simpa only [mul_comm] using hfg.const_mul hc

/-- A constant factor of any sign in front of a function that is nonnegative on the domain is
absorbed. -/
theorem const_mul_of_nonneg (hfg : Dominated dom f g) (c : ℝ) (hf : ∀ x, dom x → 0 ≤ f x) :
    Dominated dom (fun x => c * f x) g :=
  (of_exists_const ⟨c, fun _ _ => le_rfl⟩ hf).trans hfg

/-- Both sides may be multiplied from the left by a function that is nonnegative on the domain. -/
theorem mul_left (hfg : Dominated dom f g) (hk : ∀ x, dom x → 0 ≤ k x) :
    Dominated dom (fun x => k x * f x) fun x => k x * g x := by
  obtain ⟨C, hC, hf⟩ := hfg
  refine ⟨C, hC, fun x hx => ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hf x hx) (hk x hx)

/-- Both sides may be multiplied from the right by a function that is nonnegative on the domain. -/
theorem mul_right (hfg : Dominated dom f g) (hk : ∀ x, dom x → 0 ≤ k x) :
    Dominated dom (fun x => f x * k x) fun x => g x * k x := by
  simpa only [mul_comm] using hfg.mul_left hk

/-- Both sides may be divided by a function that is nonnegative on the domain. -/
theorem div_right (hfg : Dominated dom f g) (hk : ∀ x, dom x → 0 ≤ k x) :
    Dominated dom (fun x => f x / k x) fun x => g x / k x := by
  simpa only [div_eq_mul_inv] using hfg.mul_right fun x hx => inv_nonneg.2 (hk x hx)

/-- `O(g₁) · O(g₂) = O(g₁ g₂)` for nonnegative `f₁`, `f₂`. -/
protected theorem mul (h₁ : Dominated dom f₁ g₁) (h₂ : Dominated dom f₂ g₂)
    (hf₁ : ∀ x, dom x → 0 ≤ f₁ x) (hf₂ : ∀ x, dom x → 0 ≤ f₂ x) :
    Dominated dom (fun x => f₁ x * f₂ x) fun x => g₁ x * g₂ x := by
  obtain ⟨C, hC, h₁⟩ := h₁
  obtain ⟨D, hD, h₂⟩ := h₂
  refine ⟨C * D, mul_nonneg hC hD, fun x hx => ?_⟩
  rw [mul_mul_mul_comm]
  exact mul_le_mul (h₁ x hx) (h₂ x hx) (hf₂ x hx) ((hf₁ x hx).trans (h₁ x hx))

/-- `O(g) ^ e = O(g ^ e)` for nonnegative `f`. -/
protected theorem pow (hfg : Dominated dom f g) (hf : ∀ x, dom x → 0 ≤ f x) (e : ℕ) :
    Dominated dom (fun x => f x ^ e) fun x => g x ^ e := by
  obtain ⟨C, hC, hle⟩ := hfg
  refine ⟨C ^ e, pow_nonneg hC e, fun x hx => ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (hf x hx) (hle x hx) e

/-! ### Functions of one natural number -/

/-- A bound that holds from some unknown point on. If `g` is positive from `n₀` on, the finitely
many values in between cost only a larger constant. -/
theorem of_eventually {f g : ℕ → ℝ} {C : ℝ} (hfg : ∀ᶠ n in atTop, f n ≤ C * g n) {n₀ : ℕ}
    (hg : ∀ n, n₀ ≤ n → 0 < g n) : Dominated (fun n => n₀ ≤ n) f g := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfg
  have hterm : ∀ m, 0 ≤ |f m| / |g m| := fun m => div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsum : 0 ≤ ∑ m ∈ Finset.range N, |f m| / |g m| := Finset.sum_nonneg fun m _ => hterm m
  refine ⟨|C| + ∑ m ∈ Finset.range N, |f m| / |g m|, add_nonneg (abs_nonneg C) hsum, fun n hn => ?_⟩
  have hgn : 0 < g n := hg n hn
  rw [add_mul]
  obtain hlt | hge := lt_or_ge n N
  · calc f n ≤ |f n| / |g n| * g n := by
          rw [abs_of_pos hgn, div_mul_cancel₀ _ hgn.ne']
          exact le_abs_self _
      _ ≤ (∑ m ∈ Finset.range N, |f m| / |g m|) * g n :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun m => |f m| / |g m|)
            (fun m _ => hterm m) (Finset.mem_range.2 hlt)) hgn.le
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (abs_nonneg C) hgn.le)
  · exact ((hN n hge).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hgn.le)).trans
      (le_add_of_nonneg_right (mul_nonneg hsum hgn.le))

/-- A bound by a nonnegative `g` that holds from some unknown point on gives a bound by `g + 1`
everywhere. -/
theorem of_eventually_add_one {f g : ℕ → ℝ} {C : ℝ} (hfg : ∀ᶠ n in atTop, f n ≤ C * g n)
    (hg : ∀ n, 0 ≤ g n) : Dominated (fun _ => True) f fun n => g n + 1 := by
  have hpos : ∀ n, 0 ≤ n → 0 < g n + 1 := fun n _ => add_pos_of_nonneg_of_pos (hg n) zero_lt_one
  refine (of_eventually (C := |C|) (hfg.mono fun n hn => hn.trans ?_) hpos).mono_dom
    fun n _ => n.zero_le
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (hg n)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg C))

/-- A bound on `|f|` from some point on is Mathlib's `f =O[atTop] g`. -/
theorem isBigO {f g : ℕ → ℝ} {n₀ : ℕ} (hfg : Dominated (fun n => n₀ ≤ n) (fun n => |f n|) g) :
    f =O[atTop] g := by
  obtain ⟨C, hC, hle⟩ := hfg
  refine IsBigO.of_bound C (eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hle n hn).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)

end Dominated

/-- If `G = O(g)` with `g ≥ 0`, then `G(size n) = O(g(size n) + 1)` for every `size : ℕ → ℕ`. The
sizes need not tend to infinity; the `+ 1` covers the finitely many sizes at which the bound does
not hold yet. -/
theorem isBigO_comp_add_one {G g : ℕ → ℝ} (hG : G =O[atTop] g) (hg : ∀ s, 0 ≤ g s)
    (size : ℕ → ℕ) : (fun n => G (size n)) =O[atTop] fun n => g (size n) + 1 := by
  obtain ⟨C, hC⟩ := hG.bound
  have hall : Dominated (fun _ => True) (fun s => |G s|) fun s => g s + 1 :=
    .of_eventually_add_one (C := C) (hC.mono fun s hs => by
      rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg s)] at hs) hg
  exact Dominated.isBigO (n₀ := 0) (hall.comp size fun _ _ => trivial)

end ThreeSumApsp

end
end

section

/-!
# Powers of `n` and of `log n` for large `n`

The facts behind the paper's `O(n^a)`, `Õ(n^a)` and `n^{a+o(1)}`, for functions of a natural number
`n` and in the language of Mathlib's `f =O[atTop] g`. Powers of `n` are monotone in the exponent
(`isBigO_rpow_rpow_of_le`, `isBigO_rpow_mul_log_pow_of_le`) and multiply by adding exponents
(`rpow_mul_rpow_eventuallyEq`). A constant or a power of `log n` is below every positive power of
`n` (`eventually_le_rpow`, `isLittleO_log_pow_rpow`). Hence `n ^ a * (log n) ^ e` is `o(n ^ b)` and
`O(n ^ b)` for `a < b` (`isLittleO_rpow_mul_log_pow_rpow`, `isBigO_rpow_mul_log_pow_rpow`), which is
where logarithms are absorbed for large `n`; with the constant absorbed too, this is
`eventually_mul_rpow_mul_log_pow_le`. The rounded power `⌈n ^ μ⌉` tends to infinity for `μ > 0`
(`tendsto_ceil_rpow_atTop`).
-/

public section

open Filter Asymptotics

namespace ThreeSumApsp

/-- A bound `|f n| ≤ C * g n` from some `n₀` on gives `f = O(g)`. -/
theorem isBigO_of_abs_le {f g : ℕ → ℝ} (C : ℝ) (n₀ : ℕ) (h : ∀ n, n₀ ≤ n → |f n| ≤ C * g n) :
    f =O[atTop] g := by
  refine IsBigO.of_bound |C| (eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
  exact (h n hn).trans (le_abs_self _)

/-- Every constant is eventually at most `n ^ η`, for `η > 0`. -/
theorem eventually_le_rpow (c : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) ^ η :=
  ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

/-- `⌈n ^ μ⌉` tends to infinity with `n`, for `μ > 0`. -/
theorem tendsto_ceil_rpow_atTop {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun n : ℕ => ⌈(n : ℝ) ^ μ⌉₊) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop hμ).comp tendsto_natCast_atTop_atTop)

/-- `n ^ a = O(n ^ b)` for `a ≤ b`. -/
theorem isBigO_rpow_rpow_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun n : ℕ => (n : ℝ) ^ a) =O[atTop] fun n : ℕ => (n : ℝ) ^ b := by
  refine isBigO_of_abs_le 1 1 fun n hn => ?_
  rw [one_mul, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg a)]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn) hab

/-- `n ^ a * n ^ b = n ^ (a + b)` for all large `n`. -/
theorem rpow_mul_rpow_eventuallyEq (a b : ℝ) :
    (fun n : ℕ => (n : ℝ) ^ a * (n : ℝ) ^ b) =ᶠ[atTop] fun n : ℕ => (n : ℝ) ^ (a + b) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.rpow_add (Nat.cast_pos.2 hn)]

/-- `(log n) ^ e = o(n ^ η)` for `η > 0`. -/
theorem isLittleO_log_pow_rpow {η : ℝ} (hη : 0 < η) (e : ℕ) :
    (fun n : ℕ => Real.log n ^ e) =o[atTop] fun n : ℕ => (n : ℝ) ^ η := by
  have h := (isLittleO_log_rpow_rpow_atTop (e : ℝ) hη).comp_tendsto tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def, Real.rpow_natCast] using h

/-- `(log n) ^ e = O((log n) ^ e')` for `e ≤ e'`. -/
theorem isBigO_log_pow_log_pow_of_le {e e' : ℕ} (he : e ≤ e') :
    (fun n : ℕ => Real.log n ^ e) =O[atTop] fun n : ℕ => Real.log n ^ e' := by
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hlog
  refine isBigO_of_abs_le 1 n₀ fun n hn => ?_
  rw [one_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans (hn₀ n hn)) e)]
  exact pow_le_pow_right₀ (hn₀ n hn) he

/-- `n ^ a * (log n) ^ e = O(n ^ b * (log n) ^ e')` for `a ≤ b` and `e ≤ e'`. -/
theorem isBigO_rpow_mul_log_pow_of_le {a b : ℝ} {e e' : ℕ} (hab : a ≤ b) (he : e ≤ e') :
    (fun n : ℕ => (n : ℝ) ^ a * Real.log n ^ e) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ b * Real.log n ^ e' :=
  (isBigO_rpow_rpow_of_le hab).mul (isBigO_log_pow_log_pow_of_le he)

/-- Logarithms are absorbed: `n ^ a * (log n) ^ e = o(n ^ b)` for `a < b`. -/
theorem isLittleO_rpow_mul_log_pow_rpow {a b : ℝ} (hab : a < b) (e : ℕ) :
    (fun n : ℕ => (n : ℝ) ^ a * Real.log n ^ e) =o[atTop] fun n : ℕ => (n : ℝ) ^ b := by
  have h := (isBigO_refl (fun n : ℕ => (n : ℝ) ^ a) atTop).mul_isLittleO
    (isLittleO_log_pow_rpow (sub_pos.2 hab) e)
  refine h.congr' EventuallyEq.rfl ?_
  simpa only [add_sub_cancel] using rpow_mul_rpow_eventuallyEq a (b - a)

/-- Logarithms are absorbed: `n ^ a * (log n) ^ e = O(n ^ b)` for `a < b`. -/
theorem isBigO_rpow_mul_log_pow_rpow {a b : ℝ} (hab : a < b) (e : ℕ) :
    (fun n : ℕ => (n : ℝ) ^ a * Real.log n ^ e) =O[atTop] fun n : ℕ => (n : ℝ) ^ b :=
  (isLittleO_rpow_mul_log_pow_rpow hab e).isBigO

/-- Constants are absorbed as well: `C * (n ^ a * (log n) ^ e) ≤ n ^ b` for all large `n`, if
`a < b`. -/
theorem eventually_mul_rpow_mul_log_pow_le (C : ℝ) {a b : ℝ} (hab : a < b) (e : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * ((n : ℝ) ^ a * Real.log n ^ e) ≤ (n : ℝ) ^ b := by
  have h := ((isLittleO_rpow_mul_log_pow_rpow hab e).const_mul_left C).def zero_lt_one
  filter_upwards [h] with n hn
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg b)] at hn
  exact (le_abs_self _).trans hn

/-- `C * n ^ a ≤ n ^ b` for all large `n`, if `a < b`. -/
theorem eventually_mul_rpow_le (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  simpa only [pow_zero, mul_one] using eventually_mul_rpow_mul_log_pow_le C hab 0

end ThreeSumApsp

end
end

section

/-!
# The prefixes of a binary representation, one bit at a time

The prefixes `⌊z/2^ℓ⌋` of a number `0 ≤ z < 2^L` are computed without division, from the level
`ℓ = L` down to `ℓ = 0`.  Next to the prefix `q = ⌊z/2^ℓ⌋` (`prefQ`) one keeps the rest of the
number, moved to the top: `r = (z mod 2^ℓ) 2^(L-ℓ) < 2^L` (`prefR`).  One step doubles `r`; if the
result reaches `2^L`, then the next bit of `z` is 1 (`pref_step`).  The bit is the binary digit
number `ℓ` of `z` (`testBit_iff_shift`).  One step on lists of numbers is `zipWith_shiftQ` and
`map_shiftR`.
-/

@[expose] public section

namespace ThreeSumApsp

/-! ## Prefixes, one bit at a time -/

/-- The prefix `⌊z/2^ℓ⌋`. -/
def prefQ (ℓ : ℕ) (z : ℤ) : ℤ := z / 2 ^ ℓ

/-- The rest `z mod 2^ℓ`, moved to the top of `L` bits. -/
def prefR (L ℓ : ℕ) (z : ℤ) : ℤ := z % 2 ^ ℓ * 2 ^ (L - ℓ)

/-- The new prefix after one step: the old one with the next bit appended. -/
def shiftQ (P q r : ℤ) : ℤ := if 2 * r < P then 2 * q else 2 * q + 1

/-- The new rest after one step. -/
def shiftR (P r : ℤ) : ℤ := if 2 * r < P then 2 * r else 2 * r - P

/-- At the top level the prefix is 0. -/
theorem prefQ_start {L : ℕ} {z : ℤ} (h0 : 0 ≤ z) (h : z < 2 ^ L) : prefQ L z = 0 :=
  Int.ediv_eq_zero_of_lt h0 h

/-- At the top level the rest is the number itself. -/
theorem prefR_start {L : ℕ} {z : ℤ} (h0 : 0 ≤ z) (h : z < 2 ^ L) : prefR L L z = z := by
  simp [prefR, Int.emod_eq_of_lt h0 h]

/-- **One step**: the prefix and the rest at the level `ℓ` are `shiftQ` and `shiftR` of those at the
level `ℓ + 1`. -/
theorem pref_step {L ℓ : ℕ} (h : ℓ + 1 ≤ L) (z : ℤ) :
    prefQ ℓ z = shiftQ (2 ^ L) (prefQ (ℓ + 1) z) (prefR L (ℓ + 1) z) ∧
      prefR L ℓ z = shiftR (2 ^ L) (prefR L (ℓ + 1) z) := by
  -- In terms of `m = 2^ℓ` and `s = 2^(L - ℓ - 1)`.
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [prefQ, prefR, shiftQ, shiftR, Nat.add_sub_cancel_left,
    show ℓ + 1 + j - ℓ = j + 1 by omega]
  rw [show (2 : ℤ) ^ (ℓ + 1 + j) = 2 * 2 ^ ℓ * 2 ^ j by ring,
    show (2 : ℤ) ^ (ℓ + 1) = 2 * 2 ^ ℓ by ring, show (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j by ring]
  have hm : (0 : ℤ) < 2 ^ ℓ := by positivity
  have hs : (0 : ℤ) < 2 ^ j := by positivity
  generalize (2 : ℤ) ^ ℓ = m at hm
  generalize (2 : ℤ) ^ j = s at hs
  -- Write `z = 2 m a + b` with `0 ≤ b < 2 m`; the next bit of `z` is 0 exactly if `b < m`.
  have hz := Int.mul_ediv_add_emod z (2 * m)
  have hb0 := Int.emod_nonneg z (show 2 * m ≠ 0 by omega)
  have hb2 := Int.emod_lt_of_pos z (show 0 < 2 * m by omega)
  generalize z / (2 * m) = a at hz
  generalize z % (2 * m) = b at hz hb0 hb2
  by_cases hb : b < m
  · have hcond : 2 * (b * s) < 2 * m * s := by linarith [mul_pos (sub_pos.2 hb) hs]
    obtain ⟨hq, hr⟩ := (Int.ediv_emod_unique hm (a := z) (q := 2 * a) (r := b)).2
      ⟨by linarith, hb0, hb⟩
    rw [if_pos hcond, if_pos hcond, hq, hr]
    exact ⟨rfl, by ring⟩
  · have hcond : ¬ 2 * (b * s) < 2 * m * s := by
      linarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hb)) hs.le]
    obtain ⟨hq, hr⟩ := (Int.ediv_emod_unique hm (a := z) (q := 2 * a + 1) (r := b - m)).2
      ⟨by linarith, by omega, by omega⟩
    rw [if_neg hcond, if_neg hcond, hq, hr]
    exact ⟨rfl, by ring⟩

/-- The prefixes of a nonnegative number are nonnegative. -/
theorem prefQ_nonneg {z : ℤ} (h0 : 0 ≤ z) (ℓ : ℕ) : 0 ≤ prefQ ℓ z :=
  Int.ediv_nonneg h0 (by positivity)

/-- The prefixes of a nonnegative number are at most the number. -/
theorem prefQ_le {z : ℤ} (h0 : 0 ≤ z) (ℓ : ℕ) : prefQ ℓ z ≤ z := Int.ediv_le_self _ h0

/-- The rests are nonnegative. -/
theorem prefR_nonneg (L ℓ : ℕ) (z : ℤ) : 0 ≤ prefR L ℓ z :=
  mul_nonneg (Int.emod_nonneg _ (by positivity)) (by positivity)

/-- The rests have `L` bits. -/
theorem prefR_lt {L ℓ : ℕ} (h : ℓ ≤ L) (z : ℤ) : prefR L ℓ z < 2 ^ L := by
  have hmod : z % 2 ^ ℓ < 2 ^ ℓ := Int.emod_lt_of_pos _ (by positivity)
  rw [prefR, ← Nat.add_sub_cancel' h, pow_add, Nat.add_sub_cancel' h]
  exact mul_lt_mul_of_pos_right hmod (by positivity)

/-- The prefix of a natural number is the quotient of natural numbers. -/
theorem prefQ_natCast (ℓ z : ℕ) : prefQ ℓ (z : ℤ) = ((z / 2 ^ ℓ : ℕ) : ℤ) := by
  simp [prefQ]

/-- The bit that a step moves from the rest to the prefix is the binary digit number `ℓ`. -/
theorem testBit_iff_shift {L ℓ : ℕ} (h : ℓ + 1 ≤ L) (z : ℕ) :
    z.testBit ℓ = true ↔ ¬ 2 * prefR L (ℓ + 1) (z : ℤ) < 2 ^ L := by
  have hstep := (pref_step h (z : ℤ)).1
  rw [prefQ_natCast, prefQ_natCast, shiftQ] at hstep
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  split_ifs at hstep with hc
  · exact iff_of_false (by omega) (not_not.2 hc)
  · exact iff_of_true (by omega) hc

/-! ## The lists of the prefixes and of the rests -/

/-- One step on the list of the prefixes. -/
theorem zipWith_shiftQ {L ℓ : ℕ} (h : ℓ + 1 ≤ L) (Z : List ℤ) :
    List.zipWith (shiftQ (2 ^ L)) (Z.map (prefQ (ℓ + 1))) (Z.map (prefR L (ℓ + 1))) =
      Z.map (prefQ ℓ) := by
  rw [List.zipWith_map, List.zipWith_self]
  exact List.map_congr_left fun z _ => (pref_step h z).1.symm

/-- One step on the list of the rests. -/
theorem map_shiftR {L ℓ : ℕ} (h : ℓ + 1 ≤ L) (Z : List ℤ) :
    (Z.map (prefR L (ℓ + 1))).map (shiftR (2 ^ L)) = Z.map (prefR L ℓ) := by
  rw [List.map_map]
  exact List.map_congr_left fun z _ => (pref_step h z).2.symm

/-- At the top level the rests are the numbers themselves. -/
theorem map_prefR_start {L : ℕ} {Z : List ℤ} (h : ∀ z ∈ Z, 0 ≤ z ∧ z < 2 ^ L) :
    Z.map (prefR L L) = Z := by
  conv_rhs => rw [← List.map_id Z]
  exact List.map_congr_left fun z hz => prefR_start (h z hz).1 (h z hz).2

end ThreeSumApsp

end
end

section

/-!
# Ceilings of quotients and logarithms, floors and ceilings of roots

General facts about natural and real numbers. The quotient of two natural numbers, rounded up, is
Mathlib's `a ⌈/⌉ b`. It is computed by `Nat.ceilDiv_eq_add_pred_div : a ⌈/⌉ b = (a + b - 1) / b`.
It is the ceiling of the real quotient (`Nat.ceil_div_eq_ceilDiv`) and the least `k` with
`a ≤ k * b` (`Nat.ceilDiv_le_iff`, `Nat.lt_ceilDiv_iff`), so `a ≤ a ⌈/⌉ b * b < a + b`
(`Nat.le_ceilDiv_mul`, `Nat.ceilDiv_mul_lt`). The power of `b` with exponent `⌈log_b n⌉` is at most
`b * n` (`Nat.pow_clog_le_mul`). A natural number is compared with an `e`-th root by its `e`-th
power (`Real.natCast_le_rpow_inv_iff`, `Real.rpow_inv_le_natCast_iff`). `cbrtCeil n` is the cube
root of `n`, rounded up.
-/

public section

namespace Nat

/-! ## The ceiling of a quotient of natural numbers -/

/-- `a ⌈/⌉ b ≤ k` says that `k` pieces of size `b` cover `a`. Mathlib's `ceilDiv_le_iff_le_mul` has
`b * k` on the right. -/
theorem ceilDiv_le_iff {a b k : ℕ} (hb : 0 < b) : a ⌈/⌉ b ≤ k ↔ a ≤ k * b := by
  rw [ceilDiv_le_iff_le_mul hb, Nat.mul_comm]

/-- `i < a ⌈/⌉ b` says that `i` pieces of size `b` do not cover `a`. -/
theorem lt_ceilDiv_iff {a b i : ℕ} (hb : 0 < b) : i < a ⌈/⌉ b ↔ i * b < a := by
  rw [← Nat.not_le, ceilDiv_le_iff hb, Nat.not_le]

/-- `a ⌈/⌉ b` pieces of size `b` cover `a`. -/
theorem le_ceilDiv_mul {a b : ℕ} (hb : 0 < b) : a ≤ a ⌈/⌉ b * b :=
  (ceilDiv_le_iff hb).1 le_rfl

/-- `a ⌈/⌉ b` pieces of size `b` overshoot `a` by less than one piece. -/
theorem ceilDiv_mul_lt {a b : ℕ} (hb : 0 < b) : a ⌈/⌉ b * b < a + b := by
  have := Nat.div_mul_le_self (a + b - 1) b
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

/-- More to cover needs at least as many pieces. -/
theorem ceilDiv_le_ceilDiv_right {a a' : ℕ} (h : a ≤ a') (b : ℕ) : a ⌈/⌉ b ≤ a' ⌈/⌉ b :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h b) 1)

/-- The ceiling of the real quotient of two natural numbers, in natural numbers. -/
theorem ceil_div_eq_ceilDiv (a : ℕ) {b : ℕ} (hb : 0 < b) : ⌈(a : ℝ) / (b : ℝ)⌉₊ = a ⌈/⌉ b := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.2 hb), ceilDiv_le_iff hb]
  exact_mod_cast Iff.rfl

/-! ## The ceiling of a logarithm

`Real.natCeil_logb_natCast : ⌈Real.logb b n⌉₊ = Nat.clog b n` passes from real to natural numbers,
and `Nat.le_pow_clog : 1 < b → x ≤ b ^ Nat.clog b x` is the lower bound. -/

/-- Rounding `n ≥ 1` up to a power of `b` costs at most a factor `b`. -/
theorem pow_clog_le_mul {b n : ℕ} (hb : 1 < b) (hn : 1 ≤ n) : b ^ Nat.clog b n ≤ b * n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn
  · simp [Nat.clog_one_right, hb.le]
  · have hpos : 0 < Nat.clog b n := Nat.clog_pos hb hn
    have hlt := Nat.pow_pred_clog_lt_self hb hn
    calc b ^ Nat.clog b n = b * b ^ (Nat.clog b n).pred := by
          rw [← Nat.pow_succ', Nat.succ_pred_eq_of_pos hpos]
      _ ≤ b * n := Nat.mul_le_mul_left b hlt.le

end Nat

namespace Real

/-! ## Roots

The `e`-th root of `t` is written `(t : ℝ) ^ ((e : ℝ)⁻¹)`. With these two lemmas,
`Nat.le_floor_iff` and `Nat.ceil_le`, its floor and its ceiling are described by powers of natural
numbers. -/

/-- `x` is at most the `e`-th root of `t` exactly if `x ^ e ≤ t`. -/
theorem natCast_le_rpow_inv_iff {e : ℕ} (he : e ≠ 0) (x t : ℕ) :
    (x : ℝ) ≤ (t : ℝ) ^ ((e : ℝ)⁻¹) ↔ x ^ e ≤ t := by
  rw [Real.le_rpow_inv_iff_of_pos x.cast_nonneg t.cast_nonneg
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero he)), Real.rpow_natCast]
  exact_mod_cast Iff.rfl

/-- The `e`-th root of `t` is at most `x` exactly if `t ≤ x ^ e`. -/
theorem rpow_inv_le_natCast_iff {e : ℕ} (he : e ≠ 0) (x t : ℕ) :
    (t : ℝ) ^ ((e : ℝ)⁻¹) ≤ (x : ℝ) ↔ t ≤ x ^ e := by
  rw [Real.rpow_inv_le_iff_of_pos t.cast_nonneg x.cast_nonneg
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero he)), Real.rpow_natCast]
  exact_mod_cast Iff.rfl

end Real

namespace ThreeSumApsp

/-- The cube root of `n`, rounded up: `⌈n^{1/3}⌉`. -/
@[expose] noncomputable def cbrtCeil (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 3 : ℝ)⌉₊

end ThreeSumApsp

end
end

section

/-!
# The instances and the scans (proofs of Theorems 17 and 19), as functions on lists

The reduction of Theorem 17 makes one instance of Lop-AE-SparseTri for each chunk of a residue class
`W_ϱ` and each piece `C_k` of `C`.  The middle vertices of the instance are the pairs `(c, σ)` with
`c ∈ C_k` and `σ ∈ ℤ_p`.  This file has the two 0/1 matrices of an instance in the form in which a
routine fills them (`xList`, `yList`), the scan of a piece for a witness (`scanHit`), and the search
through all triples for small instances (`hasZero`).

The weights of an instance of Exact Triangle on `n` vertices per part are three lists `AB`, `BC`,
`AC` of `n²` integers: `w(a,b)` at `a n + b`, `w(b,c)` at `b n + c`, `w(a,c)` at `a n + c`.  The
lists `RAC` and `RBC` hold the residues of the weights modulo `p`, and
`S(a,b,c) = w(a,b) + w(b,c) + w(a,c)`.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-- The matrix `X` of the instance for the residue `ϱ` and the piece `{c0, …, c0 + len - 1}`: the
middle vertex `(c, σ)` is the column `(c - c0) p + σ`, and `a ∼ (c, σ)` iff `σ ≡ w(a,c) + ϱ`.  `n`
rows of `D` entries. -/
def xList (n D p c0 len rho : ℕ) (RAC : List ℕ) : List ℤ :=
  (List.range (n * D)).map fun i =>
    if i % D / p < len ∧ i % D % p = (RAC.getD (i / D * n + c0 + i % D / p) 0 + rho) % p then 1
    else 0

/-- The matrix `Y`: `(c, σ) ∼ b` iff `σ ≡ -w(b,c)`.  `D` rows of `n` entries. -/
def yList (n D p c0 len : ℕ) (RBC : List ℕ) : List ℤ :=
  (List.range (D * n)).map fun i =>
    if i / n / p < len ∧ i / n % p = (p - RBC.getD (i % n * n + c0 + i / n / p) 0) % p then 1
    else 0

/-- "scan the piece C_k of its instance for a c with S(a,b,c) = 0". -/
def scanHit (n : ℕ) (AB BC AC : List ℤ) (a b c0 len : ℕ) : Bool :=
  (List.range len).any fun c =>
    AB.getD (a * n + b) 0 + BC.getD (b * n + c0 + c) 0 + AC.getD (a * n + c0 + c) 0 = 0

/-- Whether there is a zero triangle, by trying all triples (proof of Theorem 19: "smaller instances
are solved by brute force"). -/
def hasZero (n : ℕ) (AB BC AC : List ℤ) : Bool :=
  (List.range n).any fun a => (List.range n).any fun b => scanHit n AB BC AC a b 0 n

end ThreeSumApsp.Spec

end
end

section

/-!
# Orders of growth of counts

The time and the need of a program are natural numbers, given by explicit expressions in the
parameters of the input.  Only their order of growth is needed.  This file has one calculus
that reads the order of growth off such an expression, so that no constant is ever written out.

A *scale* (`Scale α ι`) fixes the parameters `x : α` for which bounds are claimed (`dom`) and some
quantities that are at least 1 there: the *bases* `base i`, whose powers are counted, and one more,
`hidden`, whose powers are not.  `s.SoftO t e` says that the count `t` is at most a constant times a
power of `hidden` times the monomial `∏ i, base i ^ e i`.  Three examples:

* bases `n`, `√D`, `κ log n` and `hidden = 1`: `s.SoftO t ![2, 1, 1]` is `t = O(n² √D κ log n)`;
* one base `√n` and `hidden = log n`: `s.SoftO t ![3]` is `t = Õ(n^{3/2})`;
* no base and `hidden = n U`: `s.SoftO t ![]` says that `t` is polynomially bounded.

So `SoftO` is `O` up to powers of `hidden`: it is `O` itself if `hidden = 1`, and `Õ` if `hidden` is
a logarithm.  The bounds hold on the whole domain and not only from some point on.

The exponents follow the expression.  A constant has the exponents 0 (`SoftO.const`), a sum the
larger ones (`SoftO.add`), a product their sum (`SoftO.mul`), a power their multiple (`SoftO.pow`).
Exponents may be raised (`SoftO.mono`), and the count may be replaced by a smaller one
(`SoftO.of_le`, `SoftO.of_forall_le`).  If every base is at most `2 ^ hidden`, the binary logarithm
of a bounded count has the exponents 0 (`SoftO.log2`).

The tactic `growth [h₁, h₂, …]` applies these rules from the outside to the inside of the
expression.  The facts `hᵢ` bound the quantities at which the rules stop: parameters, and functions
whose bound is a lemma of its own.  A function that is to be followed into its definition is
unfolded first.

A bound leaves the calculus by `SoftO.exists_le`, or as a `Dominated` statement by
`SoftO.dominated`.
-/

@[expose] public section

namespace ThreeSumApsp

/-- What upper bounds are measured in: quantities that are at least 1 on a domain. -/
structure Scale (α ι : Type*) where
  /-- The parameters for which bounds are claimed. -/
  dom : α → Prop
  /-- The quantity whose powers are not counted. -/
  hidden : α → ℝ
  /-- The quantities whose powers are counted. -/
  base : ι → α → ℝ
  /-- `hidden ≥ 1` on the domain. -/
  one_le_hidden : ∀ x, dom x → 1 ≤ hidden x
  /-- Every base is at least 1 on the domain. -/
  one_le_base : ∀ i x, dom x → 1 ≤ base i x

namespace Scale

/-- The scale with the given bases in which nothing is hidden. -/
def ofBases {α ι : Type*} (dom : α → Prop) (base : ι → α → ℝ)
    (h : ∀ i x, dom x → 1 ≤ base i x) : Scale α ι where
  dom := dom
  hidden _ := 1
  base := base
  one_le_hidden _ _ := le_rfl
  one_le_base := h

variable {α ι : Type*} [Fintype ι] (s : Scale α ι)

/-- The monomial `∏ i, base i ^ e i`. -/
noncomputable def mon (e : ι → ℕ) (x : α) : ℝ := ∏ i, s.base i x ^ e i

/-- The count `t` is at most a constant times a power of `hidden` times the monomial with the
exponents `e`, on the domain of the scale. -/
def SoftO (t : α → ℕ) (e : ι → ℕ) : Prop :=
  ∃ c : ℕ, Dominated s.dom (fun x => (t x : ℝ)) fun x => s.hidden x ^ c * s.mon e x

theorem mon_zero (x : α) : s.mon 0 x = 1 := by simp [mon]

theorem mon_add (e e' : ι → ℕ) (x : α) : s.mon (e + e') x = s.mon e x * s.mon e' x := by
  simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem mon_smul (k : ℕ) (e : ι → ℕ) (x : α) : s.mon (k • e) x = s.mon e x ^ k := by
  simp only [mon, Pi.smul_apply, smul_eq_mul, ← Finset.prod_pow, ← pow_mul, mul_comm k]

theorem mon_single [DecidableEq ι] (i : ι) (x : α) : s.mon (Pi.single i 1) x = s.base i x := by
  simp [mon, Pi.single_apply, pow_ite]

variable {s} {x : α} {e e' : ι → ℕ} {c c' : ℕ}

/-- All bases are at least 1, so a monomial grows with its exponents. -/
theorem mon_le_mon (he : ∀ i, e i ≤ e' i) (hx : s.dom x) : s.mon e x ≤ s.mon e' x :=
  Finset.prod_le_prod (fun i _ => pow_nonneg (zero_le_one.trans (s.one_le_base i x hx)) _)
    fun i _ => pow_le_pow_right₀ (s.one_le_base i x hx) (he i)

/-- A monomial is at least 1. -/
theorem one_le_mon (e : ι → ℕ) (hx : s.dom x) : 1 ≤ s.mon e x :=
  (s.mon_zero x).ge.trans (mon_le_mon (fun _ => Nat.zero_le _) hx)

/-- The bound grows with all exponents. -/
theorem pow_mul_mon_le (hc : c ≤ c') (he : ∀ i, e i ≤ e' i) (hx : s.dom x) :
    s.hidden x ^ c * s.mon e x ≤ s.hidden x ^ c' * s.mon e' x :=
  mul_le_mul (pow_le_pow_right₀ (s.one_le_hidden x hx) hc) (mon_le_mon he hx)
    (zero_le_one.trans (one_le_mon e hx)) (pow_nonneg (zero_le_one.trans (s.one_le_hidden x hx)) _)

namespace SoftO

variable {t t₁ t₂ : α → ℕ} {e₁ e₂ : ι → ℕ}

/-! ### Entering and leaving -/

/-- A count that is at most `hidden`. -/
theorem of_le_hidden (h : ∀ x, s.dom x → (t x : ℝ) ≤ s.hidden x) : s.SoftO t 0 :=
  ⟨1, .of_le fun x hx => by simpa only [pow_one, mon_zero, mul_one] using h x hx⟩

/-- A count that is at most a constant times a base. -/
theorem of_dominated_base [DecidableEq ι] (i : ι)
    (h : Dominated s.dom (fun x => (t x : ℝ)) (s.base i)) : s.SoftO t (Pi.single i 1) :=
  ⟨0, h.congr (fun _ _ => rfl) fun x _ => by rw [pow_zero, mon_single, one_mul]⟩

/-- A count that is at most a base. -/
theorem of_le_base [DecidableEq ι] (i : ι) (h : ∀ x, s.dom x → (t x : ℝ) ≤ s.base i x) :
    s.SoftO t (Pi.single i 1) :=
  of_dominated_base i (.of_le h)

/-- A count that is at most a constant times a monomial. -/
theorem of_dominated (h : Dominated s.dom (fun x => (t x : ℝ)) (s.mon e)) : s.SoftO t e :=
  ⟨0, by simpa only [pow_zero, one_mul] using h⟩

/-- The bound, written out. -/
theorem exists_le (h : s.SoftO t e) :
    ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ x, s.dom x → (t x : ℝ) ≤ C * (s.hidden x ^ c * s.mon e x) :=
  let ⟨c, C, hC, hle⟩ := h
  ⟨C, c, hC, hle⟩

/-- If `hidden = 1`, the bound is the monomial. -/
theorem dominated (h : s.SoftO t e) (hhidden : ∀ x, s.dom x → s.hidden x = 1) :
    Dominated s.dom (fun x => (t x : ℝ)) (s.mon e) :=
  let ⟨_, h⟩ := h
  h.congr (fun _ _ => rfl) fun x hx => by rw [hhidden x hx, one_pow, one_mul]

/-! ### The rules -/

/-- The exponents may be raised. -/
theorem mono (h : s.SoftO t e) (he : ∀ i, e i ≤ e' i) : s.SoftO t e' :=
  let ⟨c, h⟩ := h
  ⟨c, h.mono_right fun _ hx => pow_mul_mon_le le_rfl he hx⟩

/-- A smaller count has the same bound. -/
theorem of_le (h : s.SoftO t₂ e) (hle : ∀ x, s.dom x → t₁ x ≤ t₂ x) : s.SoftO t₁ e :=
  let ⟨c, h⟩ := h
  ⟨c, h.mono_left fun x hx => Nat.cast_le.2 (hle x hx)⟩

/-- A quantity `f` that is at most `g` everywhere has the bound of `g`, at any argument. -/
theorem of_forall_le {β : Type*} {f g : β → ℕ} (hle : ∀ y, f y ≤ g y) {u : α → β}
    (h : s.SoftO (fun x => g (u x)) e) : s.SoftO (fun x => f (u x)) e :=
  h.of_le fun _ _ => hle _

/-- A quantity `f` with two arguments that is at most `g` everywhere has the bound of `g`. -/
theorem of_forall_le₂ {β γ : Type*} {f g : β → γ → ℕ} (hle : ∀ y z, f y z ≤ g y z) {u : α → β}
    {v : α → γ} (h : s.SoftO (fun x => g (u x) (v x)) e) : s.SoftO (fun x => f (u x) (v x)) e :=
  h.of_le fun _ _ => hle _ _

/-- A constant has the exponents 0. -/
protected theorem const (k : ℕ) : s.SoftO (fun _ => k) 0 :=
  ⟨0, .const _ fun x _ => by rw [pow_zero, mon_zero, mul_one]⟩

/-- A sum has the larger exponents. -/
protected theorem add (h₁ : s.SoftO t₁ e₁) (h₂ : s.SoftO t₂ e₂) :
    s.SoftO (fun x => t₁ x + t₂ x) (e₁ ⊔ e₂) := by
  obtain ⟨c₁, h₁⟩ := h₁
  obtain ⟨c₂, h₂⟩ := h₂
  refine ⟨max c₁ c₂, ?_⟩
  simpa only [Nat.cast_add] using
    (h₁.mono_right fun _ hx =>
      pow_mul_mon_le (e' := e₁ ⊔ e₂) (le_max_left _ _) (fun _ => le_sup_left) hx).add
      (h₂.mono_right fun _ hx => pow_mul_mon_le (le_max_right _ _) (fun _ => le_sup_right) hx)

/-- A sum of two counts with the same bound. -/
theorem add_le (h₁ : s.SoftO t₁ e) (h₂ : s.SoftO t₂ e) : s.SoftO (fun x => t₁ x + t₂ x) e :=
  (h₁.add h₂).mono fun _ => (sup_idem _).le

/-- In a product the exponents add up. -/
protected theorem mul (h₁ : s.SoftO t₁ e₁) (h₂ : s.SoftO t₂ e₂) :
    s.SoftO (fun x => t₁ x * t₂ x) (e₁ + e₂) := by
  obtain ⟨c₁, h₁⟩ := h₁
  obtain ⟨c₂, h₂⟩ := h₂
  refine ⟨c₁ + c₂, ?_⟩
  simpa only [Nat.cast_mul] using
    (h₁.mul h₂ (fun _ _ => Nat.cast_nonneg _) fun _ _ => Nat.cast_nonneg _).congr (fun _ _ => rfl)
      fun x _ => by rw [mon_add, pow_add, mul_mul_mul_comm]

/-- The `k`-th power multiplies the exponents by `k`. -/
protected theorem pow (h : s.SoftO t e) (k : ℕ) : s.SoftO (fun x => t x ^ k) (k • e) := by
  obtain ⟨c, h⟩ := h
  refine ⟨c * k, ?_⟩
  simpa only [Nat.cast_pow] using
    (h.pow (fun _ _ => Nat.cast_nonneg _) k).congr (fun _ _ => rfl)
      fun x _ => by rw [mon_smul, mul_pow, pow_mul]

/-- A maximum has the larger exponents. -/
protected theorem max (h₁ : s.SoftO t₁ e₁) (h₂ : s.SoftO t₂ e₂) :
    s.SoftO (fun x => max (t₁ x) (t₂ x)) (e₁ ⊔ e₂) :=
  (h₁.add h₂).of_le fun _ _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

/-- A difference has the exponents of its first term. -/
protected theorem sub (h : s.SoftO t₁ e) (t₂ : α → ℕ) : s.SoftO (fun x => t₁ x - t₂ x) e :=
  h.of_le fun _ _ => Nat.sub_le _ _

/-- A quotient has the exponents of its numerator. -/
protected theorem div (h : s.SoftO t₁ e) (t₂ : α → ℕ) : s.SoftO (fun x => t₁ x / t₂ x) e :=
  h.of_le fun _ _ => Nat.div_le_self _ _

/-- A quotient that is rounded up has the larger exponents of numerator and denominator. -/
protected theorem ceilDiv (h₁ : s.SoftO t₁ e₁) (h₂ : s.SoftO t₂ e₂) :
    s.SoftO (fun x => t₁ x ⌈/⌉ t₂ x) (e₁ ⊔ e₂) :=
  (h₁.add h₂).of_le fun _ _ =>
    (Nat.ceilDiv_eq_add_pred_div _ _).trans_le ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))

/-- A logarithm is at most the number. -/
protected theorem log (h : s.SoftO t e) (b : ℕ) : s.SoftO (fun x => Nat.log b (t x)) e :=
  h.of_le fun _ _ => Nat.log_le_self _ _

/-- A square root is at most the number. -/
protected theorem sqrt (h : s.SoftO t e) : s.SoftO (fun x => Nat.sqrt (t x)) e :=
  h.of_le fun _ _ => Nat.sqrt_le_self _

/-- The binary logarithm of a bounded count is at most a constant times `hidden`, if every base is
at most `2 ^ hidden`. -/
theorem log2 (hs : ∀ i x, s.dom x → s.base i x ≤ 2 ^ s.hidden x) (h : s.SoftO t e) :
    s.SoftO (fun x => Nat.log 2 (t x)) 0 := by
  obtain ⟨C, c, hC, hle⟩ := h.exists_le
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt C (one_lt_two (α := ℝ))
  refine ⟨1, K + c + ∑ i, e i, by positivity, fun x hx => ?_⟩
  have hf : 1 ≤ s.hidden x := s.one_le_hidden x hx
  have hhidden : s.hidden x ≤ 2 ^ s.hidden x := by
    have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hf
    norm_num at this
    linarith
  have hbase := fun i => zero_le_one.trans (s.one_le_base i x hx)
  have hpow : (t x : ℝ) ≤ 2 ^ ((K + c + ∑ i, e i : ℕ) * s.hidden x) :=
    calc (t x : ℝ) ≤ C * (s.hidden x ^ c * s.mon e x) := hle x hx
      _ ≤ 2 ^ K * ((2 ^ s.hidden x) ^ c * ∏ i, (2 ^ s.hidden x) ^ e i) := by
          have hmon := zero_le_one.trans (one_le_mon e hx)
          gcongr
          exact Finset.prod_le_prod (fun i _ => pow_nonneg (hbase i) _)
            fun i _ => pow_le_pow_left₀ (hbase i) (hs i x hx) _
      _ ≤ (2 ^ s.hidden x) ^ K * ((2 ^ s.hidden x) ^ c * ∏ i, (2 ^ s.hidden x) ^ e i) := by
          gcongr
          exact (Real.rpow_one 2).ge.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hf)
      _ = 2 ^ ((K + c + ∑ i, e i : ℕ) * s.hidden x) := by
          rw [Finset.prod_pow_eq_pow_sum, ← pow_add, ← pow_add, ← add_assoc, ← Real.rpow_natCast,
            ← Real.rpow_mul zero_le_two, mul_comm]
  simp only [pow_one, mon_zero, mul_one]
  rcases Nat.eq_zero_or_pos (t x) with h0 | hpos
  · rw [h0, Nat.log_zero_right, Nat.cast_zero]
    positivity
  · have hlog : (2 : ℝ) ^ (Nat.log 2 (t x) : ℝ) ≤ t x := by
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 hpos.ne'
    exact_mod_cast (Real.rpow_le_rpow_left_iff one_lt_two).1 (hlog.trans hpow)

end SoftO

end Scale

/-- Takes a goal `s.SoftO t ?e` apart, from the outside to the inside of the expression `t`, and
finds the exponents.  Constants, sums, products, powers with a constant exponent, maxima,
differences and quotients are treated by the rules of the calculus.  Every other quantity needs one
of the given facts.  A fact may be a rule with hypotheses, such as `SoftO.of_forall_le h` for an
inequality `h`, or `SoftO.log`.  The quantities for which no fact is given remain as goals. -/
macro "growth_rules" "[" hs:term,* "]" : tactic =>
  `(tactic|
    repeat' with_reducible first
      | exact Scale.SoftO.const _
      $[| apply $hs]*
      | apply Scale.SoftO.add
      | apply Scale.SoftO.mul
      | apply Scale.SoftO.pow
      | apply Scale.SoftO.max
      | apply Scale.SoftO.sub
      | apply Scale.SoftO.div)

/-- Proves `s.SoftO t e`: finds the exponents of the expression `t` with `growth_rules` and the
given facts, and compares them with `e`.  If they are larger than `e`, the summands of `t` whose
exponents are larger remain as goals. -/
macro "growth" "[" hs:term,* "]" : tactic =>
  `(tactic|
    first
      | (apply Scale.SoftO.mono
         · growth_rules [$hs,*]
         · first
             | decide
             | exact isEmptyElim)
      | (fail_if_success (fail_if_success
          (apply Scale.SoftO.mono
           on_goal 1 => (growth_rules [$hs,*]; done)))
         repeat' with_reducible apply Scale.SoftO.add_le
         all_goals try
           (apply Scale.SoftO.mono
            · growth_rules [$hs,*]
            · decide))
      | (apply Scale.SoftO.mono
         · growth_rules [$hs,*]))

end ThreeSumApsp

end
end

section

/-!
# The table of the chunks (proof of Theorem 17)

"For ϱ ∈ ℤ_p let W_ϱ be the set of edges (a,b) ∈ A × B with w(a,b) ≡ ϱ (mod p), and cut it into
chunks of at most n²/√D query pairs."  The routine lists the pairs class after class (`sortedIdx`).
Then a class is a segment of the list, from `classStart ϱ` to `classStart (ϱ + 1)`, and a chunk is a
segment of a class.  The table `chunkTab` has one entry for each chunk: its residue, the place where
it starts, and its number of pairs.

* The list has every pair once (`sortedIdx_nodup`, `classStart_eq_sq`), and the places of a class
  hold pairs of that class (`getD_sortedIdx_class`).
* An entry of the table is a nonempty segment of at most `cap` places (`chunkTab_entry`) whose pairs
  have the residue of the entry (`chunkTab_class`).
* The chunks follow each other (`chunkTab_pairwise`), so every place lies in exactly one chunk
  (`chunkTab_cover`, `chunkTab_unique`).
* "There are at most p + √D ≤ 2√D chunks in all" (`length_chunkTab_le`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

variable {n p cap : ℕ} {RAB : List ℕ}

/-! ## The classes and the list of all the pairs -/

/-- The places `a n + b` of the pairs of the class `W_ϱ`, in increasing order; `RAB` holds the
residues. -/
def classIdx (n : ℕ) (RAB : List ℕ) (rho : ℕ) : List ℕ :=
  (List.range (n * n)).filter fun i => RAB.getD i 0 = rho

/-- All the places, class after class. -/
def sortedIdx (n p : ℕ) (RAB : List ℕ) : List ℕ := (List.range p).flatMap (classIdx n RAB)

/-- The rows of the pairs, class after class. -/
def queryRows (n p : ℕ) (RAB : List ℕ) : List ℕ := (sortedIdx n p RAB).map (· / n)

/-- The columns of the pairs, class after class. -/
def queryCols (n p : ℕ) (RAB : List ℕ) : List ℕ := (sortedIdx n p RAB).map (· % n)

/-- The places of a class. -/
theorem mem_classIdx {rho x : ℕ} : x ∈ classIdx n RAB rho ↔ x < n * n ∧ RAB.getD x 0 = rho := by
  simp [classIdx]

/-- The list holds places of pairs. -/
theorem lt_of_mem_sortedIdx {x : ℕ} (h : x ∈ sortedIdx n p RAB) : x < n * n := by
  obtain ⟨rho, -, hx⟩ := List.mem_flatMap.1 h
  exact (mem_classIdx.1 hx).1

/-- No pair is listed twice. -/
theorem sortedIdx_nodup (n p : ℕ) (RAB : List ℕ) : (sortedIdx n p RAB).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun rho _ => List.nodup_range.filter _, ?_⟩
  refine (List.nodup_range (n := p)).imp fun {a b} hab x hxa hxb => ?_
  exact hab ((mem_classIdx.1 hxa).2.symm.trans (mem_classIdx.1 hxb).2)

/-! ## The starts of the classes -/

/-- The place where the class `rho` starts: the number of pairs with a residue below `rho`. -/
def classStart (n : ℕ) (RAB : List ℕ) (rho : ℕ) : ℕ :=
  ((List.range rho).map fun r => (classIdx n RAB r).length).sum

/-- The table of the places where the classes start: entry `ϱ ≤ p` is `classStart n RAB ϱ`. -/
def classStarts (n p : ℕ) (RAB : List ℕ) : List ℕ := (List.range (p + 1)).map (classStart n RAB)

/-- The next class starts where the class ends. -/
theorem classStart_succ (n : ℕ) (RAB : List ℕ) (rho : ℕ) :
    classStart n RAB (rho + 1) = classStart n RAB rho + (classIdx n RAB rho).length :=
  List.sum_range_succ _ _

/-- Later classes start later. -/
theorem classStart_mono (n : ℕ) (RAB : List ℕ) {a b : ℕ} (h : a ≤ b) :
    classStart n RAB a ≤ classStart n RAB b :=
  List.sum_map_range_mono _ h

/-- The list `classStarts` holds the starts of the classes. -/
theorem getD_classStarts_eq (n p : ℕ) (RAB : List ℕ) {rho : ℕ} (h : rho ≤ p) :
    (classStarts n p RAB).getD rho 0 = classStart n RAB rho :=
  List.getD_map_range _ (Nat.lt_succ_of_le h) 0

/-- The list of all the pairs ends where the class `p` would start. -/
theorem length_sortedIdx_eq (n p : ℕ) (RAB : List ℕ) :
    (sortedIdx n p RAB).length = classStart n RAB p :=
  List.length_flatMap

/-- The class `p` starts after the pairs with a residue below `p`. -/
theorem classStart_eq_length_filter (n : ℕ) (RAB : List ℕ) (p : ℕ) :
    classStart n RAB p =
      ((List.range (n * n)).filter fun i => decide (RAB.getD i 0 < p)).length := by
  induction p with
  | zero => simp [classStart]
  | succ p ih =>
    rw [classStart_succ, ih, List.length_filter_lt_succ fun i => RAB.getD i 0]
    rfl

/-- All the pairs are listed if all the residues are below `p`. -/
theorem classStart_eq_sq (hlt : ∀ i < n * n, RAB.getD i 0 < p) : classStart n RAB p = n * n := by
  rw [classStart_eq_length_filter, List.filter_eq_self.2, List.length_range]
  exact fun i hi => decide_eq_true (hlt i (List.mem_range.1 hi))

/-- A place below the start of the class `p` lies in one of the classes before. -/
theorem exists_class {j : ℕ} (hj : j < classStart n RAB p) :
    ∃ rho < p, classStart n RAB rho ≤ j ∧ j < classStart n RAB (rho + 1) := by
  induction p with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ p ih =>
    by_cases h : j < classStart n RAB p
    · obtain ⟨rho, hrho, hseg⟩ := ih h
      exact ⟨rho, by omega, hseg⟩
    · exact ⟨p, by omega, by omega, hj⟩

/-- The places from the start of the class `rho` to the start of the next class hold pairs with the
residue `rho`. -/
theorem getD_sortedIdx_class {rho j : ℕ} (hrho : rho < p) (hlo : classStart n RAB rho ≤ j)
    (hhi : j < classStart n RAB (rho + 1)) : RAB.getD ((sortedIdx n p RAB).getD j 0) 0 = rho := by
  rw [classStart_succ] at hhi
  obtain ⟨o, rfl⟩ := Nat.exists_eq_add_of_le hlo
  have ho : o < (classIdx n RAB rho).length := by omega
  rw [sortedIdx, classStart, List.getD_flatMap_range_sum _ hrho ho, List.getD_eq_getElem _ 0 ho]
  exact (mem_classIdx.1 (List.getElem_mem ho)).2

/-! ## The chunks -/

/-- A chunk: a segment of the list of all the pairs that lies within one class. -/
structure Chunk where
  /-- The residue of the class. -/
  residue : ℕ
  /-- The place in the list where the chunk starts. -/
  start : ℕ
  /-- The number of places of the chunk. -/
  len : ℕ

/-- The place `j` lies in the chunk. -/
def Chunk.Contains (x : Chunk) (j : ℕ) : Prop := x.start ≤ j ∧ j < x.start + x.len

/-- The chunk has a residue below `p`, and it is a nonempty segment of at most `cap` of the `n²`
places. -/
structure Chunk.Fits (x : Chunk) (n p cap : ℕ) : Prop where
  residue_lt : x.residue < p
  len_pos : 1 ≤ x.len
  len_le : x.len ≤ cap
  end_le : x.start + x.len ≤ n * n

/-- The segment `[lo, hi)` of the class `rho`, cut into chunks of `cap` places; the last one may be
shorter. -/
def chunksOf (cap lo hi rho : ℕ) : List Chunk :=
  (List.range ((hi - lo) ⌈/⌉ cap)).map fun i => ⟨rho, lo + i * cap, min cap (hi - lo - i * cap)⟩

/-- The chunks of `p` segments, of which number `rho` goes from entry `rho` to entry `rho + 1` of
the list `C`. -/
def chunkTabOf (p cap : ℕ) (C : List ℕ) : List Chunk :=
  (List.range p).flatMap fun rho => chunksOf cap (C.getD rho 0) (C.getD (rho + 1) 0) rho

/-- The table of the chunks, with one entry for each chunk of each class. -/
def chunkTab (n p cap : ℕ) (RAB : List ℕ) : List Chunk := chunkTabOf p cap (classStarts n p RAB)

/-- Chunk number `i` of the class `rho`. -/
def chunkAt (n cap : ℕ) (RAB : List ℕ) (rho i : ℕ) : Chunk :=
  ⟨rho, classStart n RAB rho + i * cap, min cap ((classIdx n RAB rho).length - i * cap)⟩

/-- The table, in terms of the starts of the classes. -/
theorem chunkTab_eq (n p cap : ℕ) (RAB : List ℕ) :
    chunkTab n p cap RAB = (List.range p).flatMap fun rho =>
      (List.range ((classIdx n RAB rho).length ⌈/⌉ cap)).map (chunkAt n cap RAB rho) := by
  unfold chunkTab chunkTabOf
  refine List.flatMap_congr fun rho hrho => ?_
  have h := List.mem_range.1 hrho
  rw [getD_classStarts_eq n p RAB (by omega), getD_classStarts_eq n p RAB (by omega), chunksOf,
    classStart_succ, Nat.add_sub_cancel_left]
  rfl

/-- The entries of the table: chunk number `i` of the class `rho`. -/
theorem mem_chunkTab (x : Chunk) :
    x ∈ chunkTab n p cap RAB ↔
      ∃ rho < p, ∃ i < (classIdx n RAB rho).length ⌈/⌉ cap, x = chunkAt n cap RAB rho i := by
  simp only [chunkTab_eq, List.mem_flatMap, List.mem_range, List.mem_map, eq_comm (a := x)]

/-- An entry of the table has a residue below `p`, and it is a nonempty segment of at most `cap`
places of the list. -/
theorem chunkTab_entry (hcap : 1 ≤ cap) (hlt : ∀ i < n * n, RAB.getD i 0 < p) {x : Chunk}
    (hx : x ∈ chunkTab n p cap RAB) : x.Fits n p cap := by
  obtain ⟨rho, hrho, i, hi, rfl⟩ := (mem_chunkTab x).1 hx
  have hleft := (Nat.lt_ceilDiv_iff hcap).1 hi
  have hend := classStart_mono n RAB (show rho + 1 ≤ p by omega)
  rw [classStart_succ, classStart_eq_sq hlt] at hend
  constructor <;> simp only [chunkAt] <;> omega

/-- The pairs of a chunk have the residue of its entry. -/
theorem chunkTab_class (hcap : 1 ≤ cap) {x : Chunk} (hx : x ∈ chunkTab n p cap RAB) {i : ℕ}
    (hi : i < x.len) : RAB.getD ((sortedIdx n p RAB).getD (x.start + i) 0) 0 = x.residue := by
  obtain ⟨rho, hrho, i', hi', rfl⟩ := (mem_chunkTab x).1 hx
  have hleft := (Nat.lt_ceilDiv_iff hcap).1 hi'
  simp only [chunkAt] at hi ⊢
  exact getD_sortedIdx_class hrho (by omega) (by rw [classStart_succ]; omega)

/-- The chunks follow each other: a chunk ends where a later one starts, or before. -/
theorem chunkTab_pairwise (hcap : 1 ≤ cap) :
    (chunkTab n p cap RAB).Pairwise fun x y => x.start + x.len ≤ y.start := by
  rw [chunkTab_eq, List.pairwise_flatMap]
  constructor
  · -- two chunks of one class
    intro rho _
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp fun {i i'} hii => ?_
    have hmul : (i + 1) * cap ≤ i' * cap := Nat.mul_le_mul_right cap hii
    rw [Nat.add_mul, Nat.one_mul] at hmul
    simp only [chunkAt]
    omega
  · -- two chunks of different classes
    refine List.pairwise_lt_range.imp fun {rho rho'} hrr x hx y hy => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i', -, rfl⟩ := List.mem_map.1 hy
    have hleft := (Nat.lt_ceilDiv_iff hcap).1 (List.mem_range.1 hi)
    have hnext := classStart_mono n RAB (show rho + 1 ≤ rho' by omega)
    rw [classStart_succ] at hnext
    simp only [chunkAt]
    omega

/-- Every place lies in a chunk. -/
theorem chunkTab_cover (hcap : 1 ≤ cap) (hlt : ∀ i < n * n, RAB.getD i 0 < p) {j : ℕ}
    (hj : j < n * n) : ∃ x ∈ chunkTab n p cap RAB, x.Contains j := by
  -- The place `j` lies in a class `rho`, and there in chunk number `i = (j - start) / cap`.
  rw [← classStart_eq_sq hlt] at hj
  obtain ⟨rho, hrho, hlo, hhi⟩ := exists_class hj
  rw [classStart_succ] at hhi
  have hdiv := Nat.div_add_mod' (j - classStart n RAB rho) cap
  have hmod := Nat.mod_lt (j - classStart n RAB rho) hcap
  generalize (j - classStart n RAB rho) / cap = i at hdiv
  have hi : i < (classIdx n RAB rho).length ⌈/⌉ cap := (Nat.lt_ceilDiv_iff hcap).2 (by omega)
  refine ⟨_, (mem_chunkTab _).2 ⟨rho, hrho, i, hi, rfl⟩, ?_⟩
  -- `start + i cap ≤ j < start + i cap + min cap (len - i cap)`, from `hdiv`, `hmod` and `hhi`.
  simp only [Chunk.Contains, chunkAt]
  omega

/-- A place lies in one chunk only. -/
theorem chunkTab_unique (hcap : 1 ≤ cap) {j k k' : ℕ} (h : k < (chunkTab n p cap RAB).length)
    (h' : k' < (chunkTab n p cap RAB).length) (hj : (chunkTab n p cap RAB)[k].Contains j)
    (hj' : (chunkTab n p cap RAB)[k'].Contains j) : k = k' := by
  have hpair := List.pairwise_iff_getElem.1 (chunkTab_pairwise (n := n) (p := p) (RAB := RAB) hcap)
  obtain ⟨hlo, hhi⟩ := hj
  obtain ⟨hlo', hhi'⟩ := hj'
  rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
  · have := hpair k k' h h' hlt
    omega
  · exact heq
  · have := hpair k' k h' h hgt
    omega

/-- The number of chunks, class by class. -/
theorem length_chunkTab (n p cap : ℕ) (RAB : List ℕ) :
    (chunkTab n p cap RAB).length =
      ((List.range p).map fun rho => (classIdx n RAB rho).length ⌈/⌉ cap).sum := by
  rw [chunkTab_eq, List.length_flatMap]
  simp

/-- Proof of Theorem 17: "There are at most p + √D ≤ 2√D chunks in all", in the form: at most `p +
n²/cap`. -/
theorem length_chunkTab_le (hcap : 1 ≤ cap) (hlt : ∀ i < n * n, RAB.getD i 0 < p) :
    (chunkTab n p cap RAB).length ≤ p + n * n / cap := by
  -- The bound holds for the first `q` classes, for every `q`.
  rw [length_chunkTab, ← classStart_eq_sq hlt]
  generalize p = q
  induction q with
  | zero => simp
  | succ q ih =>
    -- One more class: `⌈x/cap⌉ ≤ x/cap + 1`, and rounding down is superadditive.
    have hceil : (classIdx n RAB q).length ⌈/⌉ cap ≤ (classIdx n RAB q).length / cap + 1 := by
      rw [Nat.ceilDiv_eq_add_pred_div, ← Nat.add_div_right _ hcap]
      exact Nat.div_le_div_right (by omega)
    have hfloor : classStart n RAB q / cap + (classIdx n RAB q).length / cap ≤
        (classStart n RAB q + (classIdx n RAB q).length) / cap := Nat.div_add_div_le_add_div
    rw [List.sum_range_succ, classStart_succ]
    omega

end ThreeSumApsp.Spec

end
end

section

/-!
# Cardinalities of finite sets

General facts about finite sets.

* A product with one value on `S` and another elsewhere (`Finset.prod_ite_mem_const`); two products
  that vanish unless one set lies in another (`Finset.prod_ite_ite_subset`,
  `Finset.prod_ite_ite_superset`); the number of sets of `k` elements inside a set or around a set
  (`Finset.sum_powersetCard_ite_subset`, `Finset.card_powersetCard_superset`).
* At most `c` elements of a set have a given quotient by `c` under an injective function
  (`Finset.card_filter_div_eq_le`).
* A finite subset of `Fin L` has `j` elements below its `j`-th lowest element
  (`Finset.card_filter_lt_orderEmbOfFin`, from `Finset.card_filter_lt_map` for any increasing
  sequence).

* A function `f : ι → α` has a property `p` at the place `i` if `p (f i)` holds. The number of
  functions `f` with `f i ∈ A i` that have `p` exactly at the places of a set `S` is a product over
  the places (`Finset.card_pi_places_eq`). The number of those that have `p` at exactly `k` places
  is the sum of these products over the sets `S` of `k` places (`Finset.card_pi_places_card`).
  Without the restriction to `A` it is a binomial coefficient times two powers
  (`Finset.card_places_card`).
-/

public section

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A product that takes the value `a` on `S` and `b` elsewhere. -/
theorem prod_ite_mem_const {M : Type*} [CommMonoid M] (S : Finset ι) (a b : M) :
    (∏ i, if i ∈ S then a else b) = a ^ #S * b ^ (Fintype.card ι - #S) := by
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, filter_not,
    filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl]

/-- A product with the factors `1` on `S ∩ Q`, `0` on `S \ Q`, `c` on `Q \ S` and `1` elsewhere: it
is `0` unless `S ⊆ Q`. -/
theorem prod_ite_ite_subset {M : Type*} [CommMonoidWithZero M] (Q S : Finset ι) (c : M) :
    (∏ i, if i ∈ S then (if i ∈ Q then 1 else 0) else (if i ∈ Q then c else 1))
      = if S ⊆ Q then c ^ (#Q - #S) else 0 := by
  split_ifs with h
  · have hterm : ∀ i, (if i ∈ S then (if i ∈ Q then 1 else 0) else (if i ∈ Q then c else 1))
        = if i ∈ Q \ S then c else 1 := fun i => by
      by_cases hS : i ∈ S
      · simp [hS, h hS]
      · simp [hS]
    simp_rw [hterm]
    rw [prod_ite_mem_const, one_pow, mul_one, card_sdiff_of_subset h]
  · obtain ⟨i, hiS, hiQ⟩ := not_subset.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hiS, hiQ])

/-- A product with the factor `0` on `T \ S` and `1` elsewhere: it is `0` unless `T ⊆ S`. -/
theorem prod_ite_ite_superset {M : Type*} [CommMonoidWithZero M] (T S : Finset ι) :
    (∏ i, if i ∈ S then 1 else (if i ∈ T then 0 else 1)) = if T ⊆ S then (1 : M) else 0 := by
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    by_cases hS : i ∈ S
    · simp [hS]
    · have hT : i ∉ T := fun hT => hS (h hT)
      simp [hS, hT]
  · obtain ⟨i, hiT, hiS⟩ := not_subset.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hiS, hiT])

/-- The number of sets of `k` elements inside `Q`, each counted `c` times. -/
theorem sum_powersetCard_ite_subset (Q : Finset ι) (k c : ℕ) :
    (∑ S ∈ powersetCard k (univ : Finset ι), if S ⊆ Q then c else 0) = (#Q).choose k * c := by
  rw [← sum_filter, sum_const, smul_eq_mul, ← card_powersetCard]
  congr 2
  ext S
  simp [mem_powersetCard, and_comm]

/-- The number of sets of `k` elements that contain `T`: choose the complement outside `T`. -/
theorem card_powersetCard_superset (T : Finset ι) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    #{S ∈ powersetCard k (univ : Finset ι) | T ⊆ S} =
      (Fintype.card ι - #T).choose (Fintype.card ι - k) := by
  rw [← card_compl, ← card_powersetCard]
  refine card_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) ?_ ?_ (fun _ _ => compl_compl _)
    (fun _ _ => compl_compl _)
  · intro S hS
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS
    simp [mem_powersetCard, hS.1, hS.2, card_compl]
  · intro S hS
    simp only [mem_powersetCard] at hS
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, card_compl, hS.2]
    exact ⟨by omega, by rw [← compl_subset_compl, compl_compl]; exact hS.1⟩

/-- At most `c` elements `x` of `s` have `⌊f x / c⌋ = k`, if `f` is injective on `s`: their values
lie in `[kc, kc + c)`. -/
theorem card_filter_div_eq_le {α : Type*} (s : Finset α) {f : α → ℕ} (hf : Set.InjOn f s)
    {c : ℕ} (hc : 0 < c) (k : ℕ) : (s.filter fun x => f x / c = k).card ≤ c := by
  have hmaps : ∀ x ∈ s.filter fun x => f x / c = k, f x ∈ Finset.Ico (k * c) (k * c + c) := by
    intro x hx
    obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_Ico, ← Nat.succ_mul]
    exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self _)⟩
  calc (s.filter fun x => f x / c = k).card ≤ (Finset.Ico (k * c) (k * c + c)).card :=
        Finset.card_le_card_of_injOn f hmaps (hf.mono fun x hx => (Finset.mem_filter.mp hx).1)
    _ = c := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]

/-! ## The elements below a bound -/

/-- An increasing sequence has `j` members below its member number `j`. -/
theorem card_filter_lt_map {L k : ℕ} (f : Fin k ↪o Fin L) (j : Fin k) :
    ((Finset.univ.map f.toEmbedding).filter fun x : Fin L => (x : ℕ) < (f j : ℕ)).card = j := by
  have hbelow : (Finset.univ.filter ((fun x : Fin L => (x : ℕ) < (f j : ℕ)) ∘ f.toEmbedding))
      = Finset.Iio j := by
    ext i
    simp
  rw [Finset.filter_map, Finset.card_map, hbelow, Fin.card_Iio]

/-- The number of elements of `s` below its `j`-th lowest element is `j`. -/
theorem card_filter_lt_orderEmbOfFin {L k : ℕ} (s : Finset (Fin L)) (h : s.card = k) (j : Fin k) :
    (s.filter fun x : Fin L => (x : ℕ) < (s.orderEmbOfFin h j : ℕ)).card = j := by
  simpa only [Finset.map_orderEmbOfFin_univ] using card_filter_lt_map (s.orderEmbOfFin h) j

/-! ## Functions by the set of places with a property -/

variable {α : Type*} [Fintype α]

/-- The number of functions `f` with `f i ∈ A i` whose set of places with `p` is exactly `S`: choose
a value with `p` at each place of `S` and one without `p` at every other place. -/
theorem card_pi_places_eq [DecidableEq α] (A : ι → Finset α) (p : α → Prop) [DecidablePred p]
    (S : Finset ι) :
    #{f : ι → α | (∀ i, f i ∈ A i) ∧ ({i | p (f i)} : Finset ι) = S} =
      ∏ i, if i ∈ S then #{a ∈ A i | p a} else #{a ∈ A i | ¬ p a} := by
  have hmem (i : ι) (x : α) : (x ∈ if i ∈ S then {a ∈ A i | p a} else {a ∈ A i | ¬ p a}) ↔
      x ∈ A i ∧ (p x ↔ i ∈ S) := by
    split_ifs with hi <;> simp [hi]
  simp_rw [← apply_ite Finset.card, ← Fintype.card_piFinset]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, hmem, forall_and,
    Finset.ext_iff]

/-- The number of functions `f` with `f i ∈ A i` that have `p` at exactly `k` places, as a sum over
the possible sets of these places. -/
theorem card_pi_places_card [DecidableEq α] (A : ι → Finset α) (p : α → Prop) [DecidablePred p]
    (k : ℕ) :
    #{f : ι → α | (∀ i, f i ∈ A i) ∧ #{i | p (f i)} = k} =
      ∑ S ∈ powersetCard k (univ : Finset ι),
        ∏ i, if i ∈ S then #{a ∈ A i | p a} else #{a ∈ A i | ¬ p a} := by
  rw [card_eq_sum_card_fiberwise (f := fun f : ι → α => ({i | p (f i)} : Finset ι))
    (t := powersetCard k (univ : Finset ι))
    fun f hf => mem_coe.2 (mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hf).2.2⟩)]
  refine sum_congr rfl fun S hS => ?_
  rw [← card_pi_places_eq, filter_filter]
  exact congrArg card (filter_congr fun f _ =>
    ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ (mem_powersetCard.1 hS).2⟩, h.2⟩⟩)

/-- The number of functions `ι → α` that have `p` at exactly `k` places. -/
theorem card_places_card (p : α → Prop) [DecidablePred p] (k : ℕ) :
    #{f : ι → α | #{i | p (f i)} = k} =
      (Fintype.card ι).choose k * (#{a | p a} ^ k * #{a | ¬ p a} ^ (Fintype.card ι - k)) := by
  classical
  have h := card_pi_places_card (ι := ι) (fun _ => (univ : Finset α)) p k
  simp only [mem_univ, implies_true, true_and] at h
  rw [h, sum_congr rfl fun S hS => by
    rw [prod_ite_mem_const, (mem_powersetCard.1 hS).2], sum_const, card_powersetCard, card_univ,
    smul_eq_mul]

end Finset

end
end

section

/-!
# Matrices in Z-order (Morton order)

The count of the proof of Theorem 17 needs a product of matrices over `ℤ[x]/(x^p - 1)`, "O(n^{log₂
7}) with Strassen's algorithm".  For the recursion of that algorithm a `2^K × 2^K` matrix is stored
in Z-order: the entry `(a, c)` stands at the place whose digits in base 4 are `2 a_i + c_i`, where
`a_i` and `c_i` are the binary digits of `a` and `c`.

* Places: `zIdx` maps a pair to its place, `zRow` and `zCol` map back (`zRow_zIdx`, `zCol_zIdx`,
  `zIdx_zRow_zCol`).  All three are computed one digit in base 4 at a time (`zIdx_eq`, `zRow_eq`,
  `zCol_eq`), and every proof is an induction along these equations.
* Lists: the entry `(a, c)` of `zList K M` starts at `zIdx a c * p` (`getD_zList`).
* **The four quadrants of a matrix are the four quarters of its list** (`quarter_zList`,
  `zList_succ`), which is what the recursion needs.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Places -/

/-- The binary digits of `i`, moved to the even places: the number with the same digits in
base 4. -/
def spread (i : ℕ) : ℕ := Nat.ofDigits 4 (Nat.digits 2 i)

/-- The table of `spread`. -/
def spreadList (N2 : ℕ) : List ℤ := (List.range N2).map fun i : ℕ => ((spread i : ℕ) : ℤ)

/-- The place of the entry `(a, c)` in Z-order. -/
def zIdx (a c : ℕ) : ℕ := 2 * spread a + spread c

/-- The row of the entry at place `z`. -/
def zRow (z : ℕ) : ℕ := Nat.ofDigits 2 ((Nat.digits 4 z).map (· / 2))

/-- The column of the entry at place `z`. -/
def zCol (z : ℕ) : ℕ := Nat.ofDigits 2 ((Nat.digits 4 z).map (· % 2))

/-- The last binary digit goes to the last digit in base 4. -/
theorem spread_eq (i : ℕ) : spread i = i % 2 + 4 * spread (i / 2) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [spread]
  · unfold spread
    rw [Nat.digits_eq_cons_digits_div (by norm_num) hi.ne', Nat.ofDigits_cons]

/-- The number 0 has no digits to move. -/
theorem spread_zero : spread 0 = 0 := by simp [spread]

/-- The row, one digit in base 4 at a time. -/
theorem zRow_eq (z : ℕ) : zRow z = z % 4 / 2 + 2 * zRow (z / 4) := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp [zRow]
  · unfold zRow
    rw [Nat.digits_eq_cons_digits_div (by norm_num) hz.ne', List.map_cons, Nat.ofDigits_cons]

/-- The column, one digit in base 4 at a time. -/
theorem zCol_eq (z : ℕ) : zCol z = z % 4 % 2 + 2 * zCol (z / 4) := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp [zCol]
  · unfold zCol
    rw [Nat.digits_eq_cons_digits_div (by norm_num) hz.ne', List.map_cons, Nat.ofDigits_cons]

/-- The place 0 is in row 0. -/
theorem zRow_zero : zRow 0 = 0 := by simp [zRow]

/-- The place 0 is in column 0. -/
theorem zCol_zero : zCol 0 = 0 := by simp [zCol]

/-- The place, one digit in base 4 at a time. -/
theorem zIdx_eq (a c : ℕ) : zIdx a c = (2 * (a % 2) + c % 2) + 4 * zIdx (a / 2) (c / 2) := by
  unfold zIdx
  rw [spread_eq a, spread_eq c]
  ring

/-- The places of a `2^K × 2^K` matrix are below `4^K`. -/
theorem zIdx_lt {K a c : ℕ} (ha : a < 2 ^ K) (hc : c < 2 ^ K) : zIdx a c < 4 ^ K := by
  induction K generalizing a c with
  | zero =>
    obtain rfl : a = 0 := by simpa using ha
    obtain rfl : c = 0 := by simpa using hc
    simp [zIdx, spread_zero]
  | succ K ih =>
    rw [pow_succ] at ha hc
    have h := ih (a := a / 2) (c := c / 2) (by omega) (by omega)
    rw [zIdx_eq, pow_succ]
    omega

/-- The row and the column of the place of `(a, c)` are `a` and `c`. -/
private theorem zRow_zCol_zIdx (a c : ℕ) : zRow (zIdx a c) = a ∧ zCol (zIdx a c) = c := by
  induction hm : a + c using Nat.strong_induction_on generalizing a c with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos (a + c) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 0 := by omega
      simp [zIdx, spread_zero, zRow_zero, zCol_zero]
    · obtain ⟨hrow, hcol⟩ := ih (a / 2 + c / 2) (by omega) (a / 2) (c / 2) rfl
      rw [zRow_eq, zCol_eq, zIdx_eq]
      generalize zIdx (a / 2) (c / 2) = z at hrow hcol
      rw [show (2 * (a % 2) + c % 2 + 4 * z) / 4 = z by omega, hrow, hcol]
      omega

/-- The row of the place of `(a, c)` is `a`. -/
theorem zRow_zIdx (a c : ℕ) : zRow (zIdx a c) = a := (zRow_zCol_zIdx a c).1

/-- The column of the place of `(a, c)` is `c`. -/
theorem zCol_zIdx (a c : ℕ) : zCol (zIdx a c) = c := (zRow_zCol_zIdx a c).2

/-- A place is the place of its row and its column. -/
theorem zIdx_zRow_zCol (z : ℕ) : zIdx (zRow z) (zCol z) = z := by
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp [zRow_zero, zCol_zero, zIdx, spread_zero]
    · have h := ih (z / 4) (by omega)
      rw [zIdx_eq, zRow_eq z, zCol_eq z]
      generalize zRow (z / 4) = a at h
      generalize zCol (z / 4) = c at h
      rw [show (z % 4 / 2 + 2 * a) / 2 = a by omega, show (z % 4 % 2 + 2 * c) / 2 = c by omega, h]
      omega

/-- The places of the quadrant number `t`: their rows and columns are those of the first quadrant,
moved by `2^K` down if `t ≥ 2` and to the right if `t` is odd. -/
theorem zRow_zCol_quadrant {K t z : ℕ} (ht : t < 4) (hz : z < 4 ^ K) :
    zRow (t * 4 ^ K + z) = zRow z + t / 2 * 2 ^ K ∧
      zCol (t * 4 ^ K + z) = zCol z + t % 2 * 2 ^ K := by
  induction K generalizing z with
  | zero =>
    obtain rfl : z = 0 := by simpa using hz
    rw [zRow_eq, zCol_eq, pow_zero, pow_zero, Nat.mul_one, Nat.add_zero, Nat.mod_eq_of_lt ht,
      Nat.div_eq_of_lt ht, zRow_zero, zCol_zero]
    omega
  | succ K ih =>
    obtain ⟨hrow, hcol⟩ := ih (z := z / 4) (by rw [pow_succ] at hz; omega)
    have hpow : t * 4 ^ (K + 1) = 4 * (t * 4 ^ K) := by rw [pow_succ]; ring
    rw [zRow_eq, zCol_eq, zRow_eq z, zCol_eq z, hpow,
      show (4 * (t * 4 ^ K) + z) % 4 = z % 4 by omega,
      show (4 * (t * 4 ^ K) + z) / 4 = t * 4 ^ K + z / 4 by omega, hrow, hcol, pow_succ 2]
    constructor <;> ring

/-! ## Matrices as lists -/

/-- A `2^K × 2^K` matrix of vectors, as one list, entry after entry in Z-order. -/
def zList (K : ℕ) (M : ℕ → ℕ → List ℤ) : List ℤ :=
  (List.range (4 ^ K)).flatMap fun z => M (zRow z) (zCol z)

/-- The quarter number `t` of a list of length `4 q`. -/
def quarter (q t : ℕ) (l : List ℤ) : List ℤ := (l.drop (t * q)).take q

/-- A matrix of vectors of length `p` has `4^K p` numbers. -/
theorem length_zList {p : ℕ} (K : ℕ) (M : ℕ → ℕ → List ℤ) (hM : ∀ a c, (M a c).length = p) :
    (zList K M).length = 4 ^ K * p :=
  List.length_flatMap_range _ _ fun _ _ => hM _ _

/-- The entry `(a, c)` of the matrix stands at the place `zIdx a c`. -/
theorem getD_zList {p K a c r : ℕ} (M : ℕ → ℕ → List ℤ) (hM : ∀ a c, (M a c).length = p)
    (ha : a < 2 ^ K) (hc : c < 2 ^ K) (hr : r < p) :
    (zList K M).getD (zIdx a c * p + r) 0 = (M a c).getD r 0 := by
  rw [zList, List.getD_flatMap_range _ (fun _ _ => hM _ _) (zIdx_lt ha hc) hr, zRow_zIdx, zCol_zIdx]

/-- **The quadrants of a matrix are the quarters of its list.** -/
theorem quarter_zList {p K t : ℕ} (M : ℕ → ℕ → List ℤ) (hM : ∀ a c, (M a c).length = p)
    (ht : t < 4) :
    quarter (4 ^ K * p) t (zList (K + 1) M) =
      zList K fun a c => M (a + t / 2 * 2 ^ K) (c + t % 2 * 2 ^ K) := by
  have hsplit : 4 ^ (K + 1) = t * 4 ^ K + 4 ^ K + (3 - t) * 4 ^ K := by
    calc 4 ^ (K + 1) = (t + 1 + (3 - t)) * 4 ^ K := by
          rw [show t + 1 + (3 - t) = 4 by omega, pow_succ, Nat.mul_comm]
      _ = _ := by ring
  rw [quarter, zList, hsplit, ← Nat.mul_assoc,
    List.take_drop_flatMap_range _ _ _ _ fun _ _ => hM _ _,
    zList]
  refine List.flatMap_congr fun z hz => ?_
  obtain ⟨hrow, hcol⟩ := zRow_zCol_quadrant ht (List.mem_range.1 hz)
  rw [hrow, hcol]

/-- A list of length `4 q` is put together from its four quarters. -/
private theorem eq_append_quarters {q : ℕ} {l : List ℤ} (hl : l.length = 4 * q) :
    l = quarter q 0 l ++ quarter q 1 l ++ quarter q 2 l ++ quarter q 3 l := by
  unfold quarter
  refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
  simp only [List.getElem_append, List.length_append, List.length_take, List.length_drop,
    List.getElem_take, List.getElem_drop]
  split_ifs <;> congr 1 <;> omega

/-- A matrix is put together from its four quadrants. -/
theorem zList_succ {p K : ℕ} (M : ℕ → ℕ → List ℤ) (hM : ∀ a c, (M a c).length = p) :
    zList (K + 1) M = zList K (fun a c => M a c) ++ zList K (fun a c => M a (c + 2 ^ K)) ++
      zList K (fun a c => M (a + 2 ^ K) c) ++ zList K fun a c => M (a + 2 ^ K) (c + 2 ^ K) := by
  have hlen : (zList (K + 1) M).length = 4 * (4 ^ K * p) := by
    rw [length_zList _ _ hM, pow_succ]
    ring
  conv_lhs => rw [eq_append_quarters hlen]
  rw [quarter_zList M hM (by norm_num), quarter_zList M hM (by norm_num),
    quarter_zList M hM (by norm_num), quarter_zList M hM (by norm_num)]
  simp only [Nat.reduceDiv, Nat.reduceMod, Nat.zero_mul, Nat.one_mul, Nat.add_zero]

end ThreeSumApsp.Spec

end
end

section

/-!
# Bounds on finite sums and products

General facts about sums and products over a finite set in an ordered ring or field.

* A sum of `s.card` numbers of absolute value at most `A` is at most `s.card * A` in absolute value
  (`Finset.abs_sum_le_card_mul`), also with coefficients of absolute value at most `1`
  (`Finset.abs_sum_mul_le`).
* A product of numbers of absolute value at most `1` has absolute value at most `1`
  (`Finset.abs_prod_le_one`). For integers, `Int.abs_le_one_iff` says that these are `0`, `1`, `-1`.
* A sum over the indices below `m * n` is a double sum (`Finset.sum_range_mul`).
* A part of a geometric series with ratio `0 < x < 1` is less than the whole series from its first
  term on (`geom_sum_Ico_lt_of_lt_one`).
-/

public section

namespace Finset

variable {ι R : Type*}

/-- If `|f i| ≤ A` for all `i ∈ s`, then `|∑ i ∈ s, f i| ≤ s.card * A`. -/
theorem abs_sum_le_card_mul [Ring R] [LinearOrder R] [IsOrderedRing R] (s : Finset ι) {f : ι → R}
    {A : R} (h : ∀ i ∈ s, |f i| ≤ A) : |∑ i ∈ s, f i| ≤ s.card * A :=
  (abs_sum_le_sum_abs f s).trans ((sum_le_card_nsmul s _ A h).trans_eq (nsmul_eq_mul _ _))

/-- If `|c i| ≤ 1` and `|a i| ≤ A` for all `i ∈ s`, then `|∑ i ∈ s, c i * a i| ≤ s.card * A`. -/
theorem abs_sum_mul_le [Ring R] [LinearOrder R] [IsOrderedRing R] (s : Finset ι) {c a : ι → R}
    {A : R} (hc : ∀ i ∈ s, |c i| ≤ 1) (ha : ∀ i ∈ s, |a i| ≤ A) :
    |∑ i ∈ s, c i * a i| ≤ s.card * A :=
  abs_sum_le_card_mul s fun i hi =>
    (abs_mul (c i) (a i)).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) (hc i hi)).trans (ha i hi))

/-- If `|f i| ≤ 1` for all `i ∈ s`, then `|∏ i ∈ s, f i| ≤ 1`. -/
theorem abs_prod_le_one [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (s : Finset ι)
    {f : ι → R} (h : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 :=
  (abs_prod s f).trans_le (prod_le_one (fun _ _ => abs_nonneg _) h)

/-- A sum over the indices below `m * n`, row by row: the index `a * n + b` has row `a` and column
`b`. -/
theorem sum_range_mul {M : Type*} [AddCommMonoid M] (m n : ℕ) (F : ℕ → M) :
    ∑ i ∈ range (m * n), F i = ∑ a ∈ range m, ∑ b ∈ range n, F (a * n + b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

end Finset

/-- For `0 < x < 1`, `∑ i ∈ Ico m n, x ^ i < x ^ m / (1 - x)`. Mathlib's
`geom_sum_Ico_le_of_lt_one` has `≤`, for `0 ≤ x`. -/
theorem geom_sum_Ico_lt_of_lt_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x : K} (hx : 0 < x) (hx1 : x < 1) (m n : ℕ) :
    ∑ i ∈ Finset.Ico m n, x ^ i < x ^ m / (1 - x) := by
  have hpos : 0 < 1 - x := sub_pos.2 hx1
  rcases le_total m n with hmn | hnm
  · rw [geom_sum_Ico' hx1.ne hmn]
    exact div_lt_div_of_pos_right (sub_lt_self _ (pow_pos hx n)) hpos
  · rw [Finset.Ico_eq_empty_of_le hnm, Finset.sum_empty]
    exact div_pos (pow_pos hx m) hpos

end
end

section

/-!
# Pure facts about the starts of the classes and the table of chunks

Proof of Theorem 17.  The `n²` pairs `(a, b)` are listed class after class, where the class
of a residue `ϱ < p` holds the pairs whose weight is congruent to `ϱ` modulo the prime `p`, and each
class is cut into chunks of at most `cap` pairs.  The list of the starts of the classes has `p + 1`
entries, none above `n²`; the table of chunks has at most `n² + p` entries.
-/

public section

namespace ThreeSumApsp.Spec

/-- The list of the starts of the classes has one entry for each residue, and one more for the
end. -/
theorem length_classStarts (n p : ℕ) (RAB : List ℕ) : (classStarts n p RAB).length = p + 1 := by
  simp [classStarts]

/-- A class starts at a place of the list of all n² pairs, or at its end. -/
theorem classStart_le_sq (n : ℕ) (RAB : List ℕ) (rho : ℕ) : classStart n RAB rho ≤ n * n := by
  rw [classStart_eq_length_filter]
  exact (List.length_filter_le _ _).trans (List.length_range).le

/-- No entry of the list of the starts of the classes is above n². -/
theorem le_of_mem_classStarts {n p : ℕ} {RAB : List ℕ} {x : ℕ} (hx : x ∈ classStarts n p RAB) :
    x ≤ n * n := by
  obtain ⟨rho, -, rfl⟩ := List.mem_map.1 hx
  exact classStart_le_sq n RAB rho

/-- If `cap ≥ 1` and every residue is below `p`, the table of chunks has at most `n² + p` entries.
This is the number of cells that the host procedure of Theorem 17 reserves for each of its three
components. -/
theorem length_chunkTab_le_add {n p cap : ℕ} {RAB : List ℕ} (hcap : 1 ≤ cap)
    (hlt : ∀ i < n * n, RAB.getD i 0 < p) : (chunkTab n p cap RAB).length ≤ n * n + p := by
  have hlen := length_chunkTab_le hcap hlt
  have hdiv := Nat.div_le_self (n * n) cap
  omega

end ThreeSumApsp.Spec

end
end

section

@[expose] public section


/-! # The two limits in the exterior split tree

At depth `a`, the tree has `2 ^ a` leaves. The resulting factor costs
`a * log 2 / log q` in the exponent and vanishes as the wire dimension
`q` grows. The remaining width error vanishes as the split depth grows.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Filter Real
open scoped Topology




/-- Letting the depth grow removes the width loss from repeated halving. -/
theorem relocation_width_limit {d B w : ℝ}
    (h : ∀ a : ℕ, d ≤ B + w / (2 : ℝ) ^ a) : d ≤ B := by
  have hw : Tendsto (fun a : ℕ ↦ w / (2 : ℝ) ^ a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact ge_of_tendsto' (by simpa using hw.const_add B) h



end SpectralBooks
end LinearAlgebra
end OAI

end
end

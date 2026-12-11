import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Int.Star
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Lean
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashMap.Lemmas
import Submission.M33
import Submission.M4
import Submission.M5
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

/-
Copyright (c) 2026 Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeroen Zuiddam
-/

/-! ### merged from `AsymptoticSpectrumDistance.Prerequisites.AsymptoticSpectrumDuality.Duality` -/

section

-- proof-shrink (lincert + CSE)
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

/-- Helper: spectral points preserve natural number powers -/
private theorem spectral_map_pow (φ : SpectralPoint p) (a : S) (n : ℕ) :
    φ (a ^ n) = (φ a) ^ n := by
  induction n with
  | zero => simp only [pow_zero, φ.map_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, φ.map_mul, ih]

/-- Helper: spectral points preserve natural number casts -/
private theorem spectral_map_nat (φ : SpectralPoint p) (n : ℕ) :
    φ (n : S) = (n : ℝ) := by
  induction n with
  | zero => simp only [Nat.cast_zero, φ.map_zero]
  | succ n ih =>
    simp only [Nat.cast_succ, φ.map_add, φ.map_one, ih]

/-- Forward direction: if a ≲_p b then φ(a) ≤ φ(b) for all spectral points φ -/
theorem asymp_implies_spectral (p : StrassenPreorder S) {a b : S}
    (hasym : AsympRel p a b) (φ : SpectralPoint p) : φ a ≤ φ b := by
  -- The key argument: if φ(a) > φ(b), then φ(a)^n grows faster than φ(b)^n * x(n)
  -- which contradicts a^n ≤ b^n * x(n) with x(n)^{1/n} → 1
  -- Convert to Tendsto form using AsympRel_iff_tendsto
  obtain ⟨x, hx_rel, hx_lim⟩ := (AsympRel_iff_tendsto p a b).mp hasym
  -- For each n ≥ 1, p.rel (a^n) (b^n * x(n)), so φ(a^n) ≤ φ(b^n * x(n))
  have hphi_bound : ∀ n, n ≥ 1 → φ a ^ n ≤ φ b ^ n * (x n : ℝ) := by
    intro n hn
    have hrel := hx_rel n hn
    have hmono := φ.monotone _ _ hrel
    rw [spectral_map_pow, φ.map_mul, spectral_map_pow, spectral_map_nat] at hmono
    exact hmono
  -- Now use the limit condition to get φ(a) ≤ φ(b)
  by_contra hgt
  push_neg at hgt
  -- hgt : φ b < φ a
  -- If φ(b) = 0, then φ(a) > 0, so φ(a)^n > 0 but φ(b)^n * x(n) = 0
  -- contradicting hphi_bound for n ≥ 1
  by_cases hb0 : φ b = 0
  · -- φ(b) = 0, so φ(a) > 0
    have ha_pos : 0 < φ a := by
      have := φ.nonneg a
      linarith
    -- For n = 1: φ(a) ≤ 0 * x(1) = 0, contradiction
    have h1 := hphi_bound 1 (Nat.le_refl 1)
    simp only [pow_one, hb0, zero_mul] at h1
    linarith
  · -- φ(b) > 0 (since φ(b) ≥ 0 by nonneg and φ(b) ≠ 0)
    have hb_pos : 0 < φ b := (φ.nonneg b).lt_of_ne' hb0
    -- For large n, (φ(a)/φ(b))^n > x(n), contradicting hphi_bound
    -- Since φ(a)/φ(b) > 1 and x(n)^{1/n} → 1
    have hratio : 1 < φ a / φ b := by
      rw [one_lt_div₀ hb_pos]
      exact hgt
    -- From hphi_bound: (φ(a)/φ(b))^n ≤ x(n)
    -- Since φ(a)/φ(b) > 1 and x(n)^{1/n} → 1, this is impossible for large n
    set r := φ a / φ b with hr_def
    have hr_pos : 0 < r := by positivity
    have heps : 0 < r - 1 := by linarith
    -- Since x(n)^{1/n} → 1 and r > 1, eventually x(n)^{1/n} < r
    have hlim_near : ∀ᶠ n in Filter.atTop, (x n : ℝ) ^ (1 / (n : ℝ)) < r := by
      have := Metric.tendsto_atTop.mp hx_lim (r - 1) heps
      simp only [Real.dist_eq] at this
      obtain ⟨N, hN⟩ := this
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      specialize hN n hn
      have hlt : (x n : ℝ) ^ (1 / (n : ℝ)) - 1 < r - 1 := (abs_lt.mp hN).2
      linarith
    -- Eventually x(n)^{1/n} < r, so x(n) < r^n
    have hxn_lt : ∀ᶠ n in Filter.atTop, (x n : ℝ) < r ^ n := by
      filter_upwards [hlim_near, Filter.eventually_ge_atTop 1] with n hlim hn
      have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
      have h1 : (x n : ℝ) ^ (1 / (n : ℝ)) < r := hlim
      have h2 : ((x n : ℝ) ^ (1 / (n : ℝ))) ^ (n : ℝ) < r ^ (n : ℝ) := by
        apply Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1
        exact hn_pos
      rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div, inv_mul_cancel₀ (ne_of_gt hn_pos),
          Real.rpow_one, Real.rpow_natCast] at h2
      exact h2
    -- But hphi_bound gives r^n ≤ x(n) for n ≥ 1
    have hphi_ratio : ∀ n, n ≥ 1 → r ^ n ≤ (x n : ℝ) := by
      intro n hn
      have hb := hphi_bound n hn
      have hb_pow_pos : 0 < φ b ^ n := by positivity
      rw [mul_comm] at hb
      calc r ^ n = (φ a / φ b) ^ n := by rfl
        _ = φ a ^ n / φ b ^ n := by rw [div_pow]
        _ ≤ (x n : ℝ) := by rwa [div_le_iff₀ hb_pow_pos]
    -- Contradiction: eventually r^n > x(n) but r^n ≤ x(n)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hxn_lt
    have hcontra := hN (max N 1) (le_max_left _ _)
    have hbound := hphi_ratio (max N 1) (le_max_right _ _)
    linarith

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

/-- Strassen's spectral duality theorem (abstract version):
    a ≲_p b iff φ(a) ≤ φ(b) for all spectral points of maximal extensions of p.

    This is the abstract algebraic statement. For the graph-theoretic version,
    we would instantiate S = GraphSemiring and p = cohomomorphism preorder. -/
theorem spectral_duality_abstract (p : StrassenPreorder S) (a b : S) :
    AsympRel p a b ↔
    ∀ q : StrassenPreorder S, ∀ _hpq : p ≤ q, ∀ hqmax : q.IsMaximal,
      (spectralPointOfMaximal q hqmax) a ≤
      (spectralPointOfMaximal q hqmax) b := by
  constructor
  · -- Forward
    intro hasym q hpq hqmax
    -- a ≲_p b and p ≤ q, so a ≲_q b
    have hasym_q : AsympRel q a b := by
      obtain ⟨x, hx_rel, hx_lim⟩ := hasym
      refine ⟨x, ?_, hx_lim⟩
      intro n hn
      exact hpq _ _ (hx_rel n hn)
    -- By completeness, a ≤_q b
    have hqab : q.rel a b := asymp_implies_maximal q hqmax hasym_q
    -- By phi_monotone, spectralPointOfMaximal q a ≤ spectralPointOfMaximal q b
    exact phi_monotone q hqab
  · -- Backward
    exact spectral_implies_asymp p

end AsymptoticSpectrumDuality

end

/-! ### merged from `PricePolygon` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators

/-- The interpolation weight on the second vertex lies in the open segment
when a cut has opposite strict signs at the two endpoints. -/
theorem crossing_weight (left right : ℝ) (hl : left < 0) (hr : 0 < right) :
    let t := -left / (right-left)
    0 < t ∧ t < 1 ∧ (1-t)*left+t*right = 0 := by
  have hd : 0 < right-left := sub_pos.mpr (hl.trans hr)
  dsimp
  refine ⟨div_pos (neg_pos.mpr hl) hd, (div_lt_one hd).2 (by linarith), ?_⟩
  field_simp
  ring

/-- Nonnegative profile coordinates permit replacing all affine coefficients
by the certified upper endpoints used in the replay. -/
theorem affine_interval_upper {S : Type*} [Fintype S]
    (profile slope : S → ℝ) (constant : ℝ)
    (slopeBounds : S → Interval) (constantBounds : Interval)
    (hn : ∀ s, 0 ≤ profile s)
    (hs : ∀ s, (slopeBounds s).Contains (slope s))
    (hc : constantBounds.Contains constant) :
    constant + (∑ s, slope s * profile s) ≤
      (constantBounds.hi : ℝ) + ∑ s, ((slopeBounds s).hi : ℝ) * profile s :=
  add_le_add hc.2 (Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_right (hs s).2 (hn s))

/-- A vertex check may use a different affine profile bound at every vertex. -/
theorem polygon_bound {I V S : Type*} [Fintype I] [Fintype V] [Fintype S]
    (v : V → I → ℝ) (weight : V → ℝ) (price excess : I → ℝ)
    (cap profile : S → ℝ) (mass budget : ℝ)
    (constant threshold : V → ℝ) (slope : V → S → ℝ)
    (hw : ∀ j, 0 ≤ weight j) (hnorm : ∑ j, weight j = 1)
    (hprice : ∀ i, price i = ∑ j, weight j * v j i)
    (hn : ∀ s, 0 ≤ profile s) (hc : ∀ s, profile s ≤ cap s)
    (hm : ∑ s, profile s = mass)
    (hmajor : ∀ j, (∑ i, v j i * excess i) ≤ constant j + ∑ s, slope j s * profile s)
    (hcheck : ∀ j, constant j + threshold j * mass +
      ∑ s, max 0 (slope j s - threshold j) * cap s ≤ budget) :
    (∑ i, price i * excess i) ≤ budget := by
  have hv j : (∑ i, v j i * excess i) ≤ budget :=
    (hmajor j).trans ((cappedSimplex_bound cap profile (slope j) mass
      (threshold j) (constant j) hn hc hm).trans (hcheck j))
  calc
    _ = ∑ j, weight j * ∑ i, v j i * excess i := by
      simp only [hprice, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ j, weight j * budget :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (hw j)
    _ = budget := by rw [← Finset.sum_mul, hnorm, one_mul]

/-- A closed binary partition allows either child on a cutting hyperplane. -/
inductive PricePartition (P A : Type*) where
  | leaf (action : A)
  | cut (side : P → ℝ) (inside outside : PricePartition P A)

namespace PricePartition

def Covers {P A : Type*} (valid : P → A → Prop) :
    PricePartition P A → Set P → Prop
  | .leaf a, domain => ∀ p ∈ domain, valid p a
  | .cut side inside outside, domain =>
      inside.Covers valid {p | p ∈ domain ∧ side p ≤ 0} ∧
      outside.Covers valid {p | p ∈ domain ∧ 0 ≤ side p}

theorem covers_sound {P A : Type*} (valid : P → A → Prop)
    (tree : PricePartition P A) (domain : Set P) (h : tree.Covers valid domain) :
    ∀ p ∈ domain, ∃ a, valid p a := by
  induction tree generalizing domain with
  | leaf a => exact fun p hp => ⟨a, h p hp⟩
  | cut side inside outside ihIn ihOut =>
      intro p hp
      rcases le_total (side p) 0 with hin | hout
      · exact ihIn _ h.1 p ⟨hp, hin⟩
      · exact ihOut _ h.2 p ⟨hp, hout⟩

end PricePartition
end APSP.PriceCertificate

end

/-! ### merged from `ClipCoverage` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators

/-- Checking a crossing interpolant is equivalent to its denominator-free
linear inequality. The cut may retain an endpoint already on the boundary. -/
theorem crossing_check (l r u v : ℝ) (hl : l ≤ 0) (hr : 0 < r)
    (h : (1 - (-l / (r-l))) * u + (-l / (r-l)) * v ≤ 0) :
    r*u-l*v ≤ 0 := by
  have hd : 0 < r-l := sub_pos.mpr (hl.trans_lt hr)
  have eq : (1 - (-l / (r-l))) * u + (-l / (r-l)) * v =
      (r*u-l*v)/(r-l) := by
    field_simp
    ring
  rw [eq] at h
  simpa only [zero_mul] using (div_le_iff₀ hd).mp h

/-- An affine inequality checked on retained vertices and every crossing pair
holds on the kept half of the hull. Values represent excess over the budget,
and side values are signed distances up to any common positive factor. -/
theorem clipped_affine_bound {L R : Type*} [Fintype L] [Fintype R]
    (wl : L → ℝ) (wr : R → ℝ) (leftSide leftValue : L → ℝ)
    (rightSide rightValue : R → ℝ)
    (hwl : ∀ i, 0 ≤ wl i) (hwr : ∀ j, 0 ≤ wr j)
    (hl : ∀ i, leftSide i ≤ 0) (hr : ∀ j, 0 < rightSide j)
    (hv : ∀ i, leftValue i ≤ 0)
    (cross : ∀ i j, rightSide j * leftValue i - leftSide i * rightValue j ≤ 0)
    (kept : (∑ i, wl i * leftSide i) + (∑ j, wr j * rightSide j) ≤ 0) :
    (∑ i, wl i * leftValue i) + (∑ j, wr j * rightValue j) ≤ 0 := by
  let A := ∑ i, wl i * (-leftSide i)
  let B := ∑ j, wr j * rightSide j
  let U := ∑ i, wl i * leftValue i
  let V := ∑ j, wr j * rightValue j
  change U + V ≤ 0
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hwl i) (neg_nonneg.mpr (hl i))
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => mul_nonneg (hwr j) (hr j).le
  have hU : U ≤ 0 := Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hwl i) (hv i)
  have hBA : B ≤ A := by
    dsimp [A, B]
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith
  rcases hA.eq_or_lt with ha | ha
  · have hb : B = 0 := le_antisymm (hBA.trans ha.ge) hB
    have zeroWeight (j : R) : wr j = 0 := by
      have single : wr j * rightSide j ≤ B :=
        Finset.single_le_sum (fun k _ => mul_nonneg (hwr k) (hr k).le) (Finset.mem_univ j)
      rw [hb] at single
      exact le_antisymm (nonpos_of_mul_nonpos_left single (hr j)) (hwr j)
    simpa [V, zeroWeight] using hU
  · have combined : B * U + A * V ≤ 0 := by
      dsimp [A, B, U, V]
      simp only [Finset.sum_mul, Finset.mul_sum]
      have swap :
          (∑ j : R, ∑ i : L, wl i * (-leftSide i) * (wr j * rightValue j)) =
          (∑ i : L, ∑ j : R, wl i * (-leftSide i) * (wr j * rightValue j)) :=
        Finset.sum_comm
      rw [swap]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_nonpos
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_nonpos
      intro j _
      convert mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hwl i) (hwr j)) (cross i j) using 1
      ring
    have scaled : A * (U+V) ≤ 0 := by
      have h := mul_le_mul_of_nonpos_right hBA hU
      linarith only [combined, h, mul_add A U V]
    exact nonpos_of_mul_nonpos_right scaled ha

section FiniteClip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interpolate to the cut between a retained point and a rejected point. -/
noncomputable def crossingPoint (side : E →L[ℝ] ℝ) (x y : E) : E :=
  let t := -side x / (side y-side x)
  (1-t) • x + t • y

/-- Retained vertices and intersections for all pairs that straddle the cut. -/
def clipCandidates (side : E →L[ℝ] ℝ) (vertices : Set E) : Set E :=
  {x | x ∈ vertices ∧ side x ≤ 0} ∪
    (fun p : E × E => crossingPoint side p.1 p.2) ''
      {p | p.1 ∈ vertices ∧ p.2 ∈ vertices ∧ side p.1 < 0 ∧ 0 < side p.2}

theorem clipCandidates_finite (side : E →L[ℝ] ℝ) {vertices : Set E}
    (hv : vertices.Finite) : (clipCandidates side vertices).Finite := by
  apply Set.Finite.union (hv.subset (fun _ h => h.1))
  apply Set.Finite.image
  exact (hv.prod hv).subset (fun _ h => ⟨h.1,h.2.1⟩)

/-- The all-pairs clipping rule covers the kept half of the original hull. -/
theorem convexHull_clipCandidates (side : E →L[ℝ] ℝ) {vertices : Set E}
    (hv : vertices.Finite) {x : E} (hx : x ∈ convexHull ℝ vertices)
    (hside : side x ≤ 0) :
    x ∈ convexHull ℝ (clipCandidates side vertices) := by
  classical
  let hull := convexHull ℝ (clipCandidates side vertices)
  by_contra hn
  have hd : Disjoint ({x} : Set E) hull :=
    Set.disjoint_left.mpr (by simpa only [Set.mem_singleton_iff, forall_eq] using hn)
  obtain ⟨f, lo, hi, hleft, hgap, hright⟩ :=
    geometric_hahn_banach_closed_compact (convex_singleton x) isClosed_singleton
      (convex_convexHull ℝ _) ((clipCandidates_finite side hv).isCompact_convexHull ℝ) hd
  let excess := fun p : E => hi - f p
  have hvalid (p : E) (hp : p ∈ clipCandidates side vertices) : excess p ≤ 0 :=
    sub_nonpos.mpr (hright p (subset_convexHull ℝ _ hp)).le
  obtain ⟨I, _, w, z, hw, hsum, hvertices, hz⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let P := fun i : I => side (z i) ≤ 0
  let L := {i : I // P i}
  let R := {i : I // ¬ P i}
  have hsumSide : ∑ i, w i * side (z i) = side x := by
    rw [← hz, map_sum]
    simp [smul_eq_mul]
  have hsumExcess : ∑ i, w i * excess (z i) = excess x := by
    have hsumF : ∑ i, w i * f (z i) = f x := by
      rw [← hz, map_sum]
      simp [smul_eq_mul]
    simp only [excess, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul] at *
    rw [hsumF]
  have hresult := clipped_affine_bound
    (fun i : L => w i.val) (fun j : R => w j.val)
    (fun i : L => side (z i.val)) (fun i : L => excess (z i.val))
    (fun j : R => side (z j.val)) (fun j : R => excess (z j.val))
    (fun i => hw i.val) (fun j => hw j.val) (fun i => i.property)
    (fun j => lt_of_not_ge j.property)
    (fun i => hvalid (z i.val) (Or.inl ⟨hvertices i.val,i.property⟩))
    (by
      intro i j
      have hj : 0 < side (z j.val) := lt_of_not_ge j.property
      rcases i.property.eq_or_lt with hzero | hlt
      · rw [hzero, zero_mul, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hj.le
          (hvalid (z i.val) (Or.inl ⟨hvertices i.val,i.property⟩))
      · have hp : crossingPoint side (z i.val) (z j.val) ∈ clipCandidates side vertices :=
          Or.inr ⟨(z i.val,z j.val), ⟨hvertices i.val,hvertices j.val,hlt,hj⟩, rfl⟩
        have hb := hvalid _ hp
        apply crossing_check _ _ _ _ i.property hj
        have he :
            excess (crossingPoint side (z i.val) (z j.val)) =
              (1-(-side (z i.val)/(side (z j.val)-side (z i.val)))) * excess (z i.val) +
              (-side (z i.val)/(side (z j.val)-side (z i.val))) * excess (z j.val) := by
          unfold crossingPoint excess
          simp only [map_add, map_smul, smul_eq_mul]
          ring
        exact he ▸ hb)
    (by
      rw [Fintype.sum_subtype_add_sum_subtype P (fun i => w i * side (z i)), hsumSide]
      exact hside)
  rw [Fintype.sum_subtype_add_sum_subtype P (fun i => w i * excess (z i)), hsumExcess] at hresult
  have hfx := hleft x (Set.mem_singleton x)
  dsimp [excess] at hresult
  linarith

end FiniteClip

abbrev RationalPrice (n : ℕ) := Fin n → ℚ

def realPrice {n : ℕ} (x : RationalPrice n) : Fin n → ℝ := fun i => x i

private def sumCoordinates : (n : ℕ) → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => f 0 + sumCoordinates n (fun i => f i.succ)

private theorem sumCoordinates_eq_sum (n : ℕ) (f : Fin n → ℚ) :
    sumCoordinates n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumCoordinates]
  | succ n ih => rw [sumCoordinates, Fin.sum_univ_succ, ih]

private def rationalSide {n : ℕ} (normal x : RationalPrice n) : ℚ :=
  sumCoordinates n (fun i => normal i * x i)

noncomputable def realPriceSide {n : ℕ} (normal : RationalPrice n) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, (normal i : ℝ) • ContinuousLinearMap.proj i

private theorem realPriceSide_cast {n : ℕ} (normal x : RationalPrice n) :
    realPriceSide normal (realPrice x) = (rationalSide normal x : ℝ) := by
  simp [realPriceSide, rationalSide, sumCoordinates_eq_sum, realPrice, smul_eq_mul, Rat.cast_sum]

private def rationalCrossing {n : ℕ} (normal x y : RationalPrice n) : RationalPrice n :=
  let t := -rationalSide normal x / (rationalSide normal y-rationalSide normal x)
  fun i => (1-t)*x i+t*y i

private theorem realPrice_crossing {n : ℕ} (normal x y : RationalPrice n) :
    realPrice (rationalCrossing normal x y) =
      crossingPoint (realPriceSide normal) (realPrice x) (realPrice y) := by
  ext i
  simp only [rationalCrossing, crossingPoint, realPriceSide_cast,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, realPrice]
  push_cast
  rfl

/-- The exact rational all-pairs clip retains boundary points and adds intersections
for pairs with strict opposite signs. -/
def clipRationalPrices {n : ℕ} (normal : RationalPrice n) (vertices : List (RationalPrice n)) :
    List (RationalPrice n) :=
  (vertices.filter fun x => rationalSide normal x ≤ 0) ++
  (vertices.filter fun x => rationalSide normal x < 0).flatMap fun x =>
    (vertices.filter fun y => 0 < rationalSide normal y).map (rationalCrossing normal x)

def priceSet {n : ℕ} (vertices : List (RationalPrice n)) : Set (Fin n → ℝ) :=
  realPrice '' {x | x ∈ vertices}

def simplexPriceVertices (n : ℕ) : List (RationalPrice n) :=
  (List.finRange n).map fun i j => if j = i then 1 else 0

theorem simplexPriceVertices_cover {n : ℕ} (price : Fin n → ℝ)
    (hn : ∀ i, 0 ≤ price i) (hs : ∑ i, price i = 1) :
    price ∈ convexHull ℝ (priceSet (simplexPriceVertices n)) := by
  let basis (i : Fin n) : RationalPrice n := fun j => if j = i then 1 else 0
  refine mem_convexHull_of_exists_fintype price (fun i => realPrice (basis i))
    hn hs (fun i => ⟨basis i, ?_, rfl⟩) ?_
  · exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  · ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realPrice, basis]
    simp [apply_ite]

theorem clipRationalPrices_covers {n : ℕ} (normal : RationalPrice n)
    (vertices : List (RationalPrice n)) (price : Fin n → ℝ)
    (hv : price ∈ convexHull ℝ (priceSet vertices)) (hp : realPriceSide normal price ≤ 0) :
    price ∈ convexHull ℝ (priceSet (clipRationalPrices normal vertices)) := by
  classical
  have hfinite : (priceSet vertices).Finite := (List.finite_toSet vertices).image _
  have hclip := convexHull_clipCandidates (realPriceSide normal) hfinite hv hp
  apply convexHull_mono _ hclip
  intro point hpoint
  rcases hpoint with hleft | hcross
  · obtain ⟨⟨x, hx, rfl⟩, hside⟩ := hleft
    have ht : rationalSide normal x ≤ 0 := by
      rw [realPriceSide_cast] at hside
      exact_mod_cast hside
    refine ⟨x, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, clipRationalPrices, List.mem_append, List.mem_filter,
      decide_eq_true_eq]
    exact Or.inl ⟨hx, ht⟩
  · obtain ⟨⟨x,y⟩, ⟨hx,hy,hxl,hyr⟩, rfl⟩ := hcross
    obtain ⟨qx, hqx, rfl⟩ := hx
    obtain ⟨qy, hqy, rfl⟩ := hy
    have hneg : rationalSide normal qx < 0 := by
      rw [realPriceSide_cast] at hxl
      exact_mod_cast hxl
    have hpos : 0 < rationalSide normal qy := by
      rw [realPriceSide_cast] at hyr
      exact_mod_cast hyr
    refine ⟨rationalCrossing normal qx qy, ?_, realPrice_crossing normal qx qy⟩
    simp only [Set.mem_ofPred_eq, clipRationalPrices, List.mem_append, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq]
    exact Or.inr ⟨qx, ⟨hqx,hneg⟩, List.mem_map.mpr
      ⟨qy, List.mem_filter.mpr ⟨hqy, decide_eq_true hpos⟩, rfl⟩⟩

private def onRationalSegment {n : ℕ} (point left right : RationalPrice n) : Bool :=
  (List.finRange n).any fun i =>
    if right i = left i then false
    else
      let t := (point i - left i) / (right i - left i)
      decide (0 ≤ t ∧ t ≤ 1) &&
        (List.finRange n).all fun j => decide (point j = (1-t)*left j+t*right j)

/-- A pruning check accepts when each source point is kept or lies on a
segment between two kept points. The check uses exact rational arithmetic. -/
def checkPricePruning {n : ℕ} (source kept : List (RationalPrice n)) : Bool :=
  source.all fun point =>
    (kept.any fun candidate => (List.finRange n).all fun i => decide (point i = candidate i)) ||
      kept.any fun left => kept.any fun right =>
      onRationalSegment point left right

theorem checkPricePruning_sound {n : ℕ} (source kept : List (RationalPrice n))
    (checked : checkPricePruning source kept = true) :
    convexHull ℝ (priceSet source) ⊆ convexHull ℝ (priceSet kept) := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨point,hpoint,rfl⟩
  have h := List.all_eq_true.mp checked point hpoint
  rw [Bool.or_eq_true] at h
  rcases h with hmem | hseg
  · obtain ⟨candidate, hcandidate, heq⟩ := List.any_eq_true.mp hmem
    have hpoint : point = candidate := funext fun i =>
      of_decide_eq_true (List.all_eq_true.mp heq i (List.mem_finRange i))
    exact subset_convexHull ℝ _ ⟨candidate, hcandidate, congrArg realPrice hpoint.symm⟩
  · obtain ⟨left,hl,hseg⟩ := List.any_eq_true.mp hseg
    obtain ⟨right,hr,hseg⟩ := List.any_eq_true.mp hseg
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hseg
    let t := (point i - left i) / (right i-left i)
    by_cases he : right i = left i
    · simp [he] at hi
    · simp only [if_neg he, Bool.and_eq_true, decide_eq_true_eq] at hi
      have hlo : (0 : ℝ) ≤ (t : ℚ) := by exact_mod_cast hi.1.1
      have hhi : ((t : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hi.1.2
      have hc := convex_convexHull ℝ (priceSet kept)
        (subset_convexHull ℝ _ ⟨left,hl,rfl⟩)
        (subset_convexHull ℝ _ ⟨right,hr,rfl⟩)
        (sub_nonneg.mpr hhi) hlo (show (1-(t : ℝ))+(t : ℝ) = 1 by ring)
      have hrep : realPrice point =
          (1-(t : ℝ)) • realPrice left+(t : ℝ) • realPrice right := by
        ext j
        have hj := of_decide_eq_true (List.all_eq_true.mp hi.2 j (List.mem_finRange j))
        change (point j : ℝ) = (1-(t : ℝ))*(left j : ℝ)+(t : ℝ)*(right j : ℝ)
        exact_mod_cast hj
      rw [hrep]
      exact hc

/-- A checked pruned output may replace the all-pairs clip in the tree traversal. -/
theorem checkedPriceClip_covers {n : ℕ} (normal : RationalPrice n)
    (source kept : List (RationalPrice n)) (price : Fin n → ℝ)
    (checked : checkPricePruning (clipRationalPrices normal source) kept = true)
    (hp : price ∈ convexHull ℝ (priceSet source)) (hside : realPriceSide normal price ≤ 0) :
    price ∈ convexHull ℝ (priceSet kept) :=
  checkPricePruning_sound _ _ checked (clipRationalPrices_covers normal source price hp hside)

inductive RationalPriceTree (n : ℕ) (A : Type*) where
  | leaf (action : A)
  | cut (normal : RationalPrice n) (left right : RationalPriceTree n A)

namespace RationalPriceTree

def vertexChecks {n : ℕ} {A : Type*} (check : A → RationalPrice n → Prop) :
    RationalPriceTree n A → List (RationalPrice n) → Prop
  | .leaf action, vertices => ∀ vertex ∈ vertices, check action vertex
  | .cut normal left right, vertices =>
    left.vertexChecks check (clipRationalPrices normal vertices) ∧
      right.vertexChecks check (clipRationalPrices (-normal) vertices)

/-- If the checks certify a linear inequality at every visited vertex, every
price in the starting hull has a leaf whose inequality holds. -/
theorem vertexChecks_sound {n : ℕ} {A : Type*}
    (measure : A → (Fin n → ℝ) →L[ℝ] ℝ) (bound : A → ℝ)
    (check : A → RationalPrice n → Prop)
    (sound : ∀ a v, check a v → measure a (realPrice v) < bound a)
    (tree : RationalPriceTree n A) (vertices : List (RationalPrice n))
    (checked : tree.vertexChecks check vertices)
    (price : Fin n → ℝ) (hp : price ∈ convexHull ℝ (priceSet vertices)) :
    ∃ a, measure a price < bound a := by
  induction tree generalizing vertices with
  | leaf a =>
    refine ⟨a, ?_⟩
    have hsub : priceSet vertices ⊆ {x | measure a x < bound a} := by
      rintro _ ⟨v,hv,rfl⟩
      exact sound a v (checked v hv)
    exact convexHull_min hsub
      (convex_halfSpace_lt (measure a).toLinearMap.isLinear (bound a)) hp
  | cut normal left right ihl ihr =>
    obtain ⟨hl,hr⟩ := checked
    rcases le_total (realPriceSide normal price) 0 with hs | hs
    · exact ihl _ hl (clipRationalPrices_covers normal vertices price hp hs)
    · have hneg : realPriceSide (-normal) price ≤ 0 := by
        simpa [realPriceSide, Finset.sum_neg_distrib] using (neg_nonpos.mpr hs)
      exact ihr _ hr (clipRationalPrices_covers (-normal) vertices price hp hneg)

end RationalPriceTree

end APSP.PriceCertificate

end

/-! ### merged from `PriceTreeReplay` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate.PriceTreeReplay

open Lean
open ActionReplay

/- Check a closed equality by kernel conversion, keeping a reflexivity
proof instead of serializing the arithmetic reduction trace. -/
open Lean Meta Elab Tactic in
elab "price_kernel_rfl" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    unless target.isAppOfArity ``Eq 3 && !target.hasFVar && !target.hasMVar do
      throwError "price_kernel_rfl expects a closed equality"
    let proof ← mkEqRefl target.appArg!
    let name ← withOptions (Elab.async.set · false) do
      mkAuxLemma [] target proof
    goal.assign (mkConst name)
    replaceMainGoal []

def rat (j : Json) : Except String ℚ := do
  let number ← match j with
    | .str s =>
      match (s.splitOn "/") with
      | [a,b] =>
        let some a := a.toInt? | throw "invalid rational numerator"
        let some b := b.toNat? | throw "invalid rational denominator"
        if b = 0 then throw "zero rational denominator"
        else return (a : ℚ)/b
      | _ =>
        let normalized := if s.startsWith "." then "0" ++ s
          else if s.startsWith "-." then "-0" ++ String.ofList (s.toList.drop 1) else s
        (← Json.parse normalized).getNum?
    | _ => j.getNum?
  return (number.mantissa : ℚ) / 10^number.exponent

private def rats (j : Json) : Except String (List ℚ) :=
  j.getArr?.bind fun a => a.toList.mapM rat

private def fieldRat (j : Json) (key : String) : Except String ℚ :=
  j.getObjVal? key >>= rat

private def dot (x y : List ℚ) : ℚ := (List.zipWith (· * ·) x y).sum

private def clip (polygon : List (List ℚ)) (normal : List ℚ) (sign : ℚ) :
    List (List ℚ) :=
  (polygon.zip (polygon.drop 1 ++ polygon.take 1)).flatMap fun (p,q) =>
    let a := sign * dot p normal
    let b := sign * dot q normal
    (if 0 ≤ a then [p] else []) ++
    (if a*b < 0 then [List.zipWith (fun x y => (a*y-b*x)/(a-b)) p q] else [])

private def listPrice (x : List ℚ) : RationalPrice 3 :=
  fun i => x[i.val]?.getD 0

def checkedClip (polygon : List (List ℚ)) (normal : List ℚ) (sign : ℚ) :
    Except String (List (List ℚ)) :=
  let kept := clip polygon normal sign
  if checkPricePruning
    (clipRationalPrices (fun i => -(sign * listPrice normal i)) (polygon.map listPrice))
    (kept.map listPrice) then .ok kept
  else .error "adjacent-edge clip does not cover the all-pairs clip"

private theorem checkedClip_covers (polygon kept : List (List ℚ)) (normal : List ℚ)
    (sign : ℚ) (price : Fin 3 → ℝ) (hcheck : checkedClip polygon normal sign = .ok kept)
    (hp : price ∈ convexHull ℝ (priceSet (polygon.map listPrice)))
    (hside : realPriceSide (fun i => -(sign * listPrice normal i)) price ≤ 0) :
    price ∈ convexHull ℝ (priceSet (kept.map listPrice)) := by
  dsimp only [checkedClip] at hcheck
  split at hcheck
  next hc =>
    have h := Except.ok.inj hcheck
    rw [← h]
    exact checkedPriceClip_covers _ _ _ _ hc hp hside
  next _ => contradiction

structure Action where
  depth : ℕ
  owners : List ℚ
  a : ℚ
  k : ℚ
  weight : ℚ

private def parseAction (j : Json) : Except String Action := do
  return ⟨← (← j.getArrVal? 0).getNat?, ← rats (← j.getArrVal? 1),
    ← rat (← j.getArrVal? 2), ← rat (← j.getArrVal? 3), ← rat (← j.getArrVal? 4)⟩

structure ReplayLeaf where
  actions : List Action
  reference : List ℚ
  hints : List (List ℚ × List ℚ) := []

private def parseLeaf (node : Json) : Except String ReplayLeaf := do
  let actions ← (← (← node.getObjVal? "mix").getArr?).toList.mapM parseAction
  let reference ← rats (← node.getObjVal? "r")
  let hints := ((node.getObjValD "refs").getArr?).toOption.getD #[]
  let hints ← hints.toList.mapM fun hint => do
    let seed ← rats (← hint.getArrVal? 0)
    if seed.length ≠ 3 then throw "invalid price hint"
    let r ← rats (← hint.getArrVal? 1)
    return (seed,r)
  return ⟨actions,reference,hints⟩

private def referenceAt (node : ReplayLeaf) (p : List ℚ) : Except String (List ℚ) :=
  match node.hints.find? (fun (seed,_) => (seed.zip p).all (fun (a,b) => |a-b| < 1/10^10)) with
  | some (_,r) => .ok r
  | none => .ok node.reference

inductive ReplayTree where
  | leaf (data : ReplayLeaf)
  | cut (normal : List ℚ) (inside outside : ReplayTree)

private def ReplayTree.leaves : ReplayTree → List ReplayLeaf
  | .leaf data => [data]
  | .cut _ inside outside => inside.leaves ++ outside.leaves

private def parseTree : ℕ → Json → Except String ReplayTree
  | 0, _ => .error "price tree exceeds its input size"
  | fuel+1, node => do
    if let .ok cut := node.getObjVal? "cut" then
      let normal ← rats cut
      if normal.length ≠ 3 then throw "invalid cut"
      return .cut normal (← parseTree fuel (← node.getObjVal? "inside"))
        (← parseTree fuel (← node.getObjVal? "outside"))
    else return .leaf (← parseLeaf node)

private def checkedLeaves (check : ReplayLeaf → List (List ℚ) → Prop) :
    ReplayTree → List (List ℚ) → Prop
  | .leaf data, polygon => polygon = [] ∨ check data polygon
  | .cut normal inside outside, polygon => polygon = [] ∨
    ∃ left right, checkedClip polygon normal (-1) = .ok left ∧
      checkedClip polygon normal 1 = .ok right ∧
      checkedLeaves check inside left ∧ checkedLeaves check outside right

/-- Coverage survives every checked pruning operation, including empty children.
The leaf hypothesis can be discharged by a vertex-cost checker. -/
private theorem checkedLeaves_cover (check : ReplayLeaf → List (List ℚ) → Prop)
    (valid : ReplayLeaf → (Fin 3 → ℝ) → Prop)
    (leaf_sound : ∀ data polygon, check data polygon → ∀ p,
      p ∈ convexHull ℝ (priceSet (polygon.map listPrice)) → valid data p)
    (tree : ReplayTree) (polygon : List (List ℚ)) (h : checkedLeaves check tree polygon)
    (price : Fin 3 → ℝ) (hp : price ∈ convexHull ℝ (priceSet (polygon.map listPrice))) :
    ∃ data ∈ tree.leaves, valid data price := by
  have nonempty (xs : List (List ℚ))
      (hx : price ∈ convexHull ℝ (priceSet (xs.map listPrice))) : xs ≠ [] := by
    intro he
    simp [he, priceSet] at hx
  induction tree generalizing polygon with
  | leaf data => exact ⟨data, by simp [ReplayTree.leaves], leaf_sound data polygon (h.resolve_left (nonempty polygon hp)) price hp⟩
  | cut normal inside outside ihl ihr =>
    obtain ⟨left,right,hleft,hright,hl,hr⟩ := h.resolve_left (nonempty polygon hp)
    let direction : RationalPrice 3 := fun i => listPrice normal i
    rcases le_total (realPriceSide direction price) 0 with hs | hs
    · have hs' : realPriceSide (fun i => -((-1 : ℚ)*listPrice normal i)) price ≤ 0 := by
        simpa [direction] using hs
      obtain ⟨data, hm, hd⟩ := ihl left hl (checkedClip_covers polygon left normal (-1) price hleft hp hs')
      exact ⟨data, List.mem_append_left _ hm, hd⟩
    · have hs' : realPriceSide (fun i => -((1 : ℚ)*listPrice normal i)) price ≤ 0 := by
        simpa [realPriceSide, direction, Finset.sum_neg_distrib] using neg_nonpos.mpr hs
      obtain ⟨data, hm, hd⟩ := ihr right hr (checkedClip_covers polygon right normal 1 price hright hp hs')
      exact ⟨data, List.mem_append_right _ hm, hd⟩

private def primeGain (c v : ℚ) : Interval :=
  let smul := fun (x : ℚ) y => Interval.mul scale (Interval.point x) y
  let a := smul (c-1+v) (logInterval (c-1+v))
  let b := smul (c-1) (logInterval (c-1))
  let d := smul (1-v) (logInterval (1-v))
  let ln₂ := logInterval 2
  let e := smul v (smul 2 ln₂)
  Interval.div scale (Interval.add scale (Interval.add scale
    (Interval.add scale a b.neg) d) e.neg) ln₂

noncomputable def realPrimeGain (c v : ℝ) : ℝ :=
  ((c-1+v)*Real.log (c-1+v) - (c-1)*Real.log (c-1) +
    (1-v)*Real.log (1-v) - v*(2*Real.log 2)) / Real.log 2

theorem primeGain_sound (c v : ℚ) (hc : 1 < c) (hv : 0 ≤ v) (hv' : v < 1) :
    (primeGain c v).Contains (realPrimeGain c v) := by
  have hs : 0 < scale := by decide
  have smul (a : ℚ) (iv : Interval) (x : ℝ) (h : iv.Contains x) :
      (Interval.mul scale (Interval.point a) iv).Contains ((a : ℝ)*x) :=
    Interval.mul_sound scale hs (Interval.point_sound a) h
  have hA := logInterval_sound_pos (c-1+v) (by linarith)
  have hB := logInterval_sound_pos (c-1) (by linarith)
  have hD := logInterval_sound_pos (1-v) (by linarith)
  have h₂ : (logInterval 2).Contains (Real.log 2) := by
    simpa only [Rat.cast_ofNat] using logInterval_sound_pos 2 (by decide)
  have hE := smul v _ _ (smul 2 _ _ h₂)
  have hnum := Interval.add_sound scale hs
    (Interval.add_sound scale hs
      (Interval.add_sound scale hs (smul (c-1+v) _ _ hA)
        (Interval.neg_sound (smul (c-1) _ _ hB)))
      (smul (1-v) _ _ hD)) (Interval.neg_sound hE)
  have hbound := Interval.div_sound scale hs hnum h₂ (Or.inl logInterval_two_pos)
  simpa only [realPrimeGain, primeGain, Rat.cast_sub, Rat.cast_one, Rat.cast_add, Rat.cast_neg,
    Rat.cast_ofNat, sub_eq_add_neg] using hbound

def replayBudgets (b c v reference decrease : ℚ) : List ℚ :=
  let reserve : ℚ := 3/10^10
  let delta := 3-reference+reserve
  [(primeGain c v).lo-delta/(2*b)-decrease,
    (b-delta)/(2*b)-decrease, (1-b-reserve)/(2*b)]

theorem replayBudgets_spec (b c v reference decrease : ℚ)
    (hc : 1 < c) (hv : 0 ≤ v) (hv' : v < 1) :
    let budgets := replayBudgets b c v reference decrease
    let delta := 3-(reference : ℝ)+3/10^10
    (((budgets[0]?.getD 0 : ℚ) : ℝ) ≤ realPrimeGain c v-delta/(2*(b : ℝ))-decrease) ∧
    (((budgets[1]?.getD 0 : ℚ) : ℝ) = ((b : ℝ)-delta)/(2*(b : ℝ))-decrease) ∧
    (((budgets[2]?.getD 0 : ℚ) : ℝ) = (1-(b : ℝ)-3/10^10)/(2*(b : ℝ))) := by
  have h := (primeGain_sound c v hc hv hv').1
  dsimp only
  simp only [replayBudgets, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_one]
  exact ⟨sub_le_sub_right (sub_le_sub_right h _) _, trivial, trivial⟩

structure Geometry where
  sizes : List ℚ
  c : ℚ
  v : ℚ
  xi : ℚ
  budgets : List ℚ

def addWeightedRows (weight : ℚ) (acc atom : List (List Interval)) : List (List Interval) :=
  List.zipWith (addWeightedRow weight) acc atom

private def zeroRows (n : ℕ) : List (List Interval) :=
  List.replicate 3 (List.replicate (n+1) (Interval.point 0))

def boundsRows (n : ℕ) (profile : List ℝ) (rows : List (List Interval))
    (costs : List ℝ) : Prop :=
  List.Forall₂ (fun row cost => row.length = n+1 ∧ cost ≤ evalUpperRow row profile) rows costs

private theorem zeroRows_upper (n : ℕ) (profile : List ℝ) :
    boundsRows n profile (zeroRows n) [0,0,0] := by
  have hrow : (List.replicate (n+1) (Interval.point 0)).length = n+1 ∧
      (0 : ℝ) ≤ evalUpperRow (List.replicate (n+1) (Interval.point 0)) profile :=
    ⟨List.length_replicate, (evalUpperRow_zero n profile).symm.le⟩
  exact .cons hrow (.cons hrow (.cons hrow .nil))

theorem addWeightedRows_upper (n : ℕ) (profile : List ℝ) (q : ℚ)
    (hq : 0 ≤ q) (hr : ∀ r ∈ profile, 0 ≤ r)
    (left right : List (List Interval)) (leftCost rightCost : List ℝ)
    (hl : boundsRows n profile left leftCost) (hh : boundsRows n profile right rightCost) :
    boundsRows n profile (addWeightedRows q left right)
      (leftCost.zipWith (fun x y => x + (q : ℝ)*y) rightCost) := by
  have hqR : 0 ≤ (q : ℝ) := by exact_mod_cast hq
  induction hl generalizing right rightCost with
  | nil => exact .nil
  | @cons leftRow cl left cls hleft _ ih =>
    cases hh with
    | nil => exact .nil
    | @cons rightRow cr right crs hright hrest =>
      have hne : leftRow ≠ [] := by
        intro hz
        have hs := hleft.1
        rw [hz] at hs
        simp at hs
      refine .cons ⟨?_, ?_⟩ (ih right crs hrest)
      · rw [addWeightedRow_length, hleft.1, hright.1, min_self]
      · exact (add_le_add hleft.2 (mul_le_mul_of_nonneg_left hright.2 hqR)).trans
          (addWeightedRow_upper q leftRow rightRow (hleft.1.trans hright.1.symm) hne
            profile hr)

/-- Combine certified action rows using the mixture's weights. -/
def mixRows (n : ℕ) (actions : List (ℚ × List (List Interval))) :
    List (List Interval) :=
  actions.foldl (fun acc (weight, atom) => addWeightedRows weight acc atom) (zeroRows n)

private noncomputable def mixCosts (actions : List (ℚ × List ℝ)) : List ℝ :=
  actions.foldl (fun acc (weight, cost) =>
    acc.zipWith (fun x y => x + (weight : ℝ)*y) cost) [0,0,0]

private theorem mixCosts_coordinates (items : List (ℚ × List ℝ))
    (hlen : ∀ item ∈ items, item.2.length = 3) :
    (mixCosts items).length = 3 ∧ ∀ i : Fin 3,
      (mixCosts items)[i.val]?.getD 0 =
        (items.map fun (w,c) => (w : ℝ)*c[i.val]?.getD 0).sum := by
  have fold (acc : List ℝ) (ha : acc.length = 3) :
      let out := items.foldl (fun r (w,c) => r.zipWith (fun s t => s + (w : ℝ)*t) c) acc
      out.length = 3 ∧ ∀ i : Fin 3, out[i.val]?.getD 0 = acc[i.val]?.getD 0 +
        (items.map fun (w,c) => (w : ℝ)*c[i.val]?.getD 0).sum := by
    induction items generalizing acc with
    | nil => exact ⟨ha, fun _ => by simp⟩
    | cons item rest ih =>
      obtain ⟨w,c⟩ := item
      let next := acc.zipWith (fun s t => s + (w : ℝ)*t) c
      have hclen := hlen (w,c) List.mem_cons_self
      have hnext : next.length = 3 := by simp only [next, List.length_zipWith, ha, hclen, min_self]
      obtain ⟨hl,hget⟩ := ih (fun a ha => hlen a (List.mem_cons_of_mem _ ha)) next hnext
      refine ⟨hl, ?_⟩
      intro i
      have hi₁ : i.val < acc.length := by rw [ha]; exact i.isLt
      have hi₂ : i.val < c.length := by rw [hclen]; exact i.isLt
      simpa only [List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc, next,
        List.getElem?_zipWith, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
        Option.getD_some] using hget i
  obtain ⟨hlen,hget⟩ := fold [0,0,0] rfl
  refine ⟨hlen, ?_⟩
  intro i
  have zero : ([0,0,0] : List ℝ)[i.val]?.getD 0 = 0 := by fin_cases i <;> rfl
  simpa only [mixCosts, zero, zero_add] using hget i

private def validAction (g : Geometry) (a : Action) : Prop :=
  a.depth < g.sizes.length ∧ a.depth+a.owners.length = g.sizes.length ∧
    a.weight > 0 ∧ a.a > 0 ∧ a.k > 1 ∧
    (a.owners.all fun u => 0 < u ∧ u < 1) = true

private instance (g : Geometry) (a : Action) : Decidable (validAction g a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ = true))

/-- One weighted action's interval rows, before summing the mixture. -/
def actionAtomWith (log : ℚ → Interval) (g : Geometry) (reference : List ℚ)
    (a : Action) : ℚ × List (List Interval) :=
  (a.weight, coefficientsWith log g.sizes reference g.c g.v a.depth a.owners a.a a.k g.xi)

private def actionRows (log : ℚ → Interval) (g : Geometry) (actions : List Action)
    (reference : List ℚ) : List (List Interval) :=
  mixRows g.sizes.length (actions.map (actionAtomWith log g reference))

noncomputable def actionMixtureCosts (g : Geometry) (actions : List Action)
    (profile : List ℝ) : List ℝ :=
  mixCosts (actions.map fun a =>
    (a.weight, replayActionCosts g.sizes g.sizes g.c g.v a.depth a.owners a.a a.k g.xi profile))

private theorem mixCosts_continuous (g : Geometry) (actions : List Action) (n : ℕ) :
    (∀ x : Fin n → ℝ, (actionMixtureCosts g actions (List.ofFn x)).length = 3) ∧
    (∀ i : Fin 3, Continuous (fun x : Fin n → ℝ =>
      (actionMixtureCosts g actions (List.ofFn x))[i.val]?.getD 0)) := by
  let cost (a : Action) (x : Fin n → ℝ) :=
    replayActionCosts g.sizes g.sizes g.c g.v a.depth a.owners a.a a.k g.xi (List.ofFn x)
  have fold (acc : (Fin n → ℝ) → List ℝ) (hlen : ∀ x, (acc x).length = 3)
      (hc : ∀ i : Fin 3, Continuous (fun x => (acc x)[i.val]?.getD 0)) :
      let out (x : Fin n → ℝ) := (actions.map fun a => (a.weight, cost a x)).foldl
        (fun r (w,c) => r.zipWith (fun s t => s + (w : ℝ)*t) c) (acc x)
      (∀ x, (out x).length = 3) ∧ (∀ i : Fin 3, Continuous (fun x => (out x)[i.val]?.getD 0)) := by
    induction actions generalizing acc with
    | nil => exact ⟨hlen,hc⟩
    | cons a rest ih =>
      let next (x : Fin n → ℝ) := (acc x).zipWith (fun s t => s + (a.weight : ℝ)*t) (cost a x)
      have hcostLen (x : Fin n → ℝ) : (cost a x).length = 3 := by simp [cost, replayActionCosts]
      have hnext (x : Fin n → ℝ) : (next x).length = 3 := by
        simp only [next, List.length_zipWith, hlen, hcostLen, min_self]
      have hnextCont (i : Fin 3) : Continuous (fun x => (next x)[i.val]?.getD 0) := by
        have heq (x : Fin n → ℝ) : (next x)[i.val]?.getD 0 =
            (acc x)[i.val]?.getD 0 + (a.weight : ℝ)*(cost a x)[i.val]?.getD 0 := by
          have hi₁ : i.val < (acc x).length := by rw [hlen]; exact i.isLt
          have hi₂ : i.val < (cost a x).length := by rw [hcostLen]; exact i.isLt
          simp only [next, List.getElem?_zipWith, List.getElem?_eq_getElem hi₁,
            List.getElem?_eq_getElem hi₂, Option.getD_some]
        simp only [heq]
        exact (hc i).add (continuous_const.mul
          (continuous_replayActionCosts n g.sizes g.sizes g.c g.v a.depth a.owners a.a a.k g.xi i.val))
      exact ih next hnext hnextCont
  exact fold (fun _ => [0,0,0]) (fun _ => rfl) (fun _ => continuous_const)

/-- The replay fold bounds the weighted real costs under row-width and per-action bounds. -/
theorem mixRows_upper (n : ℕ) (profile : List ℝ) (hr : ∀ r ∈ profile, 0 ≤ r)
    (rows : List (ℚ × List (List Interval))) (costs : List (ℚ × List ℝ))
    (h : List.Forall₂ (fun row cost =>
      row.1 = cost.1 ∧ 0 ≤ row.1 ∧ boundsRows n profile row.2 cost.2) rows costs) :
    boundsRows n profile (mixRows n rows) (mixCosts costs) := by
  have main (acc : List (List Interval)) (base : List ℝ)
      (ha : boundsRows n profile acc base) :
      boundsRows n profile (rows.foldl (fun a (q,row) => addWeightedRows q a row) acc)
        (costs.foldl (fun a (q,cost) => a.zipWith (fun x y => x + (q : ℝ)*y) cost) base) := by
    induction h generalizing acc base with
    | nil => exact ha
    | @cons row cost rows costs hc _ ih =>
      obtain ⟨q, row⟩ := row
      obtain ⟨w, cost⟩ := cost
      obtain ⟨he, hpos, hb⟩ := hc
      change q = w at he
      subst w
      exact ih _ _ (addWeightedRows_upper n profile q hpos hr _ _ _ _ ha hb)
  exact main _ _ (zeroRows_upper n profile)

private theorem actionRows_upper (g : Geometry) (actions : List Action)
    (reference : List ℚ) (profile : List ℝ)
    (ha : ∀ a ∈ actions, validAction g a)
    (hvalid : List.Forall₂ (fun (n : ℚ) r => 0 ≤ r ∧ r ≤ (n : ℝ)) g.sizes profile)
    (hn : ∀ r ∈ profile, 0 ≤ r)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (hprofile : profile.sum = (g.v : ℝ)) (href : reference.length = g.sizes.length) :
    boundsRows g.sizes.length profile (actionRows logInterval g actions reference)
      (actionMixtureCosts g actions profile) := by
  apply mixRows_upper g.sizes.length profile hn
  induction actions with
  | nil => exact .nil
  | cons a rest ih =>
    obtain ⟨_, hlen, hweight, hshape₁, hshape₂, howners⟩ := ha a List.mem_cons_self
    have hu : ∀ u ∈ a.owners, 0 ≤ u ∧ u ≤ 1 := by
      intro u hu
      have hb := of_decide_eq_true (List.all_eq_true.mp howners u hu)
      exact ⟨hb.1.le,hb.2.le⟩
    have hrow := coefficients_bound_action g.sizes reference g.c g.v a.depth a.owners
      a.a a.k g.xi profile hvalid hc hs hprofile hlen href hu hshape₁ hshape₂ hxi
    rw [replayActionCosts_reference g.sizes reference g.sizes g.c g.v a.depth
      a.owners a.a a.k g.xi profile href] at hrow
    exact .cons ⟨rfl,hweight.le,hrow⟩ (ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)))

private def greedySupport : List (ℚ × ℚ) → ℚ → ℚ × ℚ
  | [], mass => (mass, 0)
  | (slope, cap) :: rest, mass =>
    let take := min mass cap
    let tail := greedySupport rest (mass-take)
    (tail.1, slope*take + tail.2)

private theorem greedySupport_zero (sorted : List (ℚ × ℚ))
    (hcaps : ∀ sc ∈ sorted, 0 ≤ sc.2) :
    greedySupport sorted 0 = (0, 0) := by
  induction sorted with
  | nil => rfl
  | cons sc rest ih =>
    obtain ⟨s,c⟩ := sc
    have hc := hcaps (s,c) List.mem_cons_self
    have ht := ih (fun x hx => hcaps x (List.mem_cons_of_mem _ hx))
    simp [greedySupport, min_eq_left hc, ht]

private def supportPenalty (threshold : ℚ) (shells : List (ℚ × ℚ)) : ℚ :=
  (shells.map fun sc => max 0 (sc.1-threshold) * sc.2).sum

private theorem greedySupport_remaining (shells : List (ℚ × ℚ)) (mass : ℚ)
    (hm : 0 ≤ mass) (hc : ∀ sc ∈ shells, 0 ≤ sc.2) :
    (greedySupport shells mass).1 = max 0 (mass - (shells.map Prod.snd).sum) := by
  induction shells generalizing mass with
  | nil => simp [greedySupport, max_eq_right hm]
  | cons sc rest ih =>
    obtain ⟨s,c⟩ := sc
    have hc' := hc (s,c) List.mem_cons_self
    have htail : ∀ a ∈ rest, 0 ≤ a.2 := fun a ha => hc a (List.mem_cons_of_mem _ ha)
    have hsum : 0 ≤ (rest.map Prod.snd).sum := List.sum_nonneg fun cap hmem => by
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hmem
      exact he ▸ htail a ha
    simp only [greedySupport, List.map_cons, List.sum_cons]
    rw [ih _ (sub_nonneg.mpr (min_le_left _ _)) htail]
    by_cases h : mass ≤ c
    · rw [min_eq_left h, sub_self, max_eq_left (by linarith : _ - _ ≤ (0 : ℚ)),
        max_eq_left (by linarith : mass - (c + _) ≤ (0 : ℚ))]
    · rw [min_eq_right (le_of_not_ge h), sub_sub]

private theorem greedySupport_threshold (shells : List (ℚ × ℚ)) (mass threshold : ℚ)
    (hm : 0 ≤ mass) (hc : ∀ sc ∈ shells, 0 ≤ sc.2) :
    (greedySupport shells mass).2 ≤
      threshold * (mass - (greedySupport shells mass).1) + supportPenalty threshold shells := by
  induction shells generalizing mass with
  | nil => simp [greedySupport, supportPenalty]
  | cons sc rest ih =>
    obtain ⟨s,c⟩ := sc
    let take := min mass c
    let tail := greedySupport rest (mass-take)
    have hc' : 0 ≤ c := hc (s,c) List.mem_cons_self
    have htake : 0 ≤ take := le_min hm hc'
    have ht : tail.2 ≤ threshold * (mass-take-tail.1) + supportPenalty threshold rest :=
      ih _ (sub_nonneg.mpr (min_le_left _ _)) (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    have hpen : (s-threshold)*take ≤ max 0 (s-threshold)*c := calc
      _ ≤ max 0 (s-threshold)*take := mul_le_mul_of_nonneg_right (le_max_right _ _) htake
      _ ≤ _ := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_max_left _ _)
    change s*take + tail.2 ≤ threshold * (mass-tail.1) +
      (max 0 (s-threshold)*c + supportPenalty threshold rest)
    nlinarith only [ht, hpen]

private theorem greedySupport_dual (sorted : List (ℚ × ℚ))
    (hs : sorted.Pairwise (fun a b => b.1 ≤ a.1))
    (hc : ∀ sc ∈ sorted, 0 ≤ sc.2)
    (mass : ℚ) (hm : 0 ≤ mass) (hfilled : (greedySupport sorted mass).1 = 0)
    (hne : sorted ≠ []) :
    ∃ threshold ∈ sorted.map Prod.fst,
      (greedySupport sorted mass).2 = threshold*mass + supportPenalty threshold sorted := by
  induction sorted generalizing mass with
  | nil => contradiction
  | cons sc rest ih =>
    obtain ⟨s,c⟩ := sc
    obtain ⟨horder, hsorted⟩ := List.pairwise_cons.mp hs
    have htail : ∀ x ∈ rest, 0 ≤ x.2 := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    by_cases hsmall : mass ≤ c
    · refine ⟨s, by simp, ?_⟩
      have hpen : supportPenalty s rest = 0 := by
        unfold supportPenalty
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
        rw [max_eq_left (sub_nonpos.mpr (horder q hq)), zero_mul]
      simp [greedySupport, min_eq_left hsmall, greedySupport_zero rest htail,
        supportPenalty, show (List.map (fun sc => max 0 (sc.1-s) * sc.2) rest).sum = 0
          from hpen]
    · have hcM : c < mass := lt_of_not_ge hsmall
      have hremain : (greedySupport rest (mass-c)).1 = 0 := by
        simpa only [greedySupport, min_eq_right hcM.le] using hfilled
      have htne : rest ≠ [] := by
        intro he
        rw [he, greedySupport] at hremain
        linarith
      obtain ⟨t, ht, hsupport⟩ := ih hsorted htail (mass-c) (sub_nonneg.mpr hcM.le) hremain htne
      have ht' : t ≤ s := by
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
        exact horder x hx
      refine ⟨t, by simp [ht], ?_⟩
      simp only [greedySupport, min_eq_right hcM.le, hsupport, supportPenalty, List.map_cons,
        List.sum_cons, max_eq_right (sub_nonneg.mpr ht')]
      unfold supportPenalty at hsupport
      ring

private def rankedShells (shells : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  shells.mergeSort (fun a b => a.1 ≥ b.1)

/-- The optimizer used at a price vertex. The first output is the unfilled mass. -/
def maximizeCappedProfile (shells : List (ℚ × ℚ)) (mass : ℚ) : ℚ × ℚ :=
  greedySupport (rankedShells shells) mass

private theorem realProfile_dual (shells : List (ℚ × ℚ)) (profile : List ℝ)
    (hv : List.Forall₂ (fun (sc : ℚ × ℚ) r => 0 ≤ r ∧ r ≤ (sc.2 : ℝ)) shells profile)
    (t : ℚ) :
    (shells.zipWith (fun (sc : ℚ × ℚ) r => (sc.1 : ℝ)*r) profile).sum ≤
      (t : ℝ)*profile.sum + (supportPenalty t shells : ℝ) := by
  induction hv with
  | nil => simp [supportPenalty]
  | @cons x r xs rs hx _ ih =>
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right 0 ((x.1 : ℝ)-(t : ℝ))) hx.1
    have h₂ := mul_le_mul_of_nonneg_left hx.2 (le_max_left 0 ((x.1 : ℝ)-(t : ℝ)))
    have ht := h₁.trans h₂
    simp only [List.zipWith_cons_cons, List.sum_cons, supportPenalty, List.map_cons,
      Rat.cast_add, Rat.cast_mul, Rat.cast_max, Rat.cast_zero, Rat.cast_sub]
    rw [mul_add]
    unfold supportPenalty at ih
    linarith only [ht, ih, sub_mul (x.1 : ℝ) (t : ℝ) r]

/-- If the rational greedy scan fills the requested mass, its returned
support is an upper bound for every feasible real profile. -/
theorem maximizeCappedProfile_upper (shells : List (ℚ × ℚ)) (mass : ℚ) (profile : List ℝ)
    (hcap : ∀ sc ∈ shells, 0 ≤ sc.2) (hm : 0 ≤ mass)
    (hv : List.Forall₂ (fun (sc : ℚ × ℚ) r => 0 ≤ r ∧ r ≤ (sc.2 : ℝ)) shells profile)
    (hMass : profile.sum = (mass : ℝ)) (hfilled : (maximizeCappedProfile shells mass).1 = 0) :
    (shells.zipWith (fun (sc : ℚ × ℚ) r => (sc.1 : ℝ)*r) profile).sum ≤
      ((maximizeCappedProfile shells mass).2 : ℝ) := by
  cases shells with
  | nil => simp [maximizeCappedProfile, rankedShells, greedySupport]
  | cons x xs =>
    let shells := x :: xs
    let sorted := rankedShells shells
    have hp : sorted.Perm shells := List.mergeSort_perm _ _
    have hsortedBool : sorted.Pairwise (fun (a b : ℚ × ℚ) => decide (b.1 ≤ a.1) = true) := by
      unfold sorted rankedShells
      apply List.pairwise_mergeSort
      · intro a b c hab hbc
        exact decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab))
      · intro a b
        rcases le_total b.1 a.1 with h | h <;> simp [h]
    have hs : sorted.Pairwise (fun a b => b.1 ≤ a.1) := by
      simpa only [decide_eq_true_eq] using hsortedBool
    have hne : sorted ≠ [] := by
      intro he
      have hlen := hp.length_eq
      simp [he, shells] at hlen
    obtain ⟨t, _, hdual⟩ := greedySupport_dual sorted hs
      (fun sc hsc => hcap sc (hp.mem_iff.mp hsc)) mass hm hfilled hne
    have hpen : supportPenalty t sorted = supportPenalty t shells :=
      (hp.map (fun (sc : ℚ × ℚ) => max 0 (sc.1-t)*sc.2)).sum_eq
    change (shells.zipWith (fun (sc : ℚ × ℚ) r => (sc.1 : ℝ)*r) profile).sum ≤
      ((greedySupport sorted mass).2 : ℝ)
    rw [hdual, hpen, Rat.cast_add, Rat.cast_mul]
    exact (realProfile_dual shells profile hv t).trans_eq (by rw [hMass])

/-- The intercept plus the greedy support is the excess checked at a vertex. -/
def cappedRowExcess (row caps : List ℚ) (mass : ℚ) : ℚ × ℚ :=
  let result := maximizeCappedProfile (row.tail.zip caps) mass
  (result.1, row.headD 0 + result.2)

theorem cappedRowExcess_upper (row caps : List ℚ) (mass : ℚ) (profile : List ℝ)
    (hcap : ∀ cap ∈ caps, 0 ≤ cap) (hm : 0 ≤ mass)
    (hv : List.Forall₂ (fun (sc : ℚ × ℚ) r => 0 ≤ r ∧ r ≤ (sc.2 : ℝ))
      (row.tail.zip caps) profile)
    (hMass : profile.sum = (mass : ℝ)) (hfilled : (cappedRowExcess row caps mass).1 = 0) :
    evalRationalRow row profile ≤ ((cappedRowExcess row caps mass).2 : ℝ) := by
  have hzip (slopes caps : List ℚ) (prof : List ℝ)
      (h : (slopes.zip caps).length = prof.length) :
      ((slopes.zip caps).zipWith (fun (sc : ℚ × ℚ) r => (sc.1 : ℝ)*r) prof).sum =
        (slopes.zipWith (fun (s : ℚ) r => (s : ℝ)*r) prof).sum := by
    induction prof generalizing slopes caps with
    | nil => simp
    | cons r rs ih =>
      cases slopes <;> cases caps <;> simp_all
  have h := maximizeCappedProfile_upper (row.tail.zip caps) mass profile
    (fun sc hsc => hcap sc.2 (List.of_mem_zip hsc).2) hm hv hMass hfilled
  rw [hzip row.tail caps profile hv.length_eq] at h
  unfold evalRationalRow cappedRowExcess
  push_cast
  exact add_le_add le_rfl h

private def addPricedRow (acc row : List ℚ) (price : ℚ) : List ℚ :=
  acc.zipWith (fun a b => a + price*b) row

private def priceRows (n : ℕ) (rows : List (List ℚ)) (prices : List ℚ) : List ℚ :=
  (rows.zip prices).foldl (fun acc (row,p) => addPricedRow acc row p)
    (List.replicate (n+1) 0)

private theorem rationalDot_addPriced (left right : List ℚ)
    (hlen : left.length = right.length) (p : ℚ) (profile : List ℝ) :
    ((addPricedRow left right p).zipWith (fun (q : ℚ) r => (q : ℝ)*r) profile).sum =
      (left.zipWith (fun (q : ℚ) r => (q : ℝ)*r) profile).sum +
        (p : ℝ)*(right.zipWith (fun (q : ℚ) r => (q : ℝ)*r) profile).sum := by
  induction left generalizing right profile with
  | nil =>
    have he := List.eq_nil_of_length_eq_zero hlen.symm
    simp [he, addPricedRow]
  | cons l ls ih =>
    cases right with
    | nil => simp at hlen
    | cons r rs =>
      cases profile with
      | nil => simp
      | cons x xs =>
        simp only [addPricedRow, List.zipWith_cons_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul]
        have ht := ih rs (by simpa using hlen) xs
        unfold addPricedRow at ht
        rw [ht]
        ring

private theorem evalRationalRow_addPriced (left right : List ℚ)
    (hlen : left.length = right.length) (p : ℚ) (profile : List ℝ) :
    evalRationalRow (addPricedRow left right p) profile =
      evalRationalRow left profile + (p : ℝ)*evalRationalRow right profile := by
  cases left with
  | nil =>
    have he := List.eq_nil_of_length_eq_zero hlen.symm
    simp [he, addPricedRow, evalRationalRow]
  | cons l ls =>
    cases right with
    | nil => simp at hlen
    | cons r rs =>
      simp only [evalRationalRow, addPricedRow, List.zipWith_cons_cons, List.headD_cons,
        List.tail_cons, Rat.cast_add, Rat.cast_mul]
      have ht := rationalDot_addPriced ls rs (by simpa using hlen) p profile
      unfold addPricedRow at ht
      rw [ht]
      ring

private theorem evalRationalRow_zero (n : ℕ) (profile : List ℝ) :
    evalRationalRow (List.replicate (n+1) 0) profile = 0 := by
  have h (n : ℕ) (profile : List ℝ) :
      ((List.replicate n (0 : ℚ)).zipWith (fun (q : ℚ) r => (q : ℝ)*r) profile).sum = 0 := by
    induction n generalizing profile with
    | zero => simp
    | succ n ih => cases profile <;> simp [List.replicate_succ, ih]
  simp only [evalRationalRow, List.replicate_succ, List.headD_cons, List.tail_cons,
    Rat.cast_zero, zero_add]
  exact h n profile

private def budgetRows (weight : ℚ) (rows : List (List Interval)) (budgets : List ℚ) :
    List (List ℚ) :=
  (rows.zip budgets).map fun (row,budget) => budgetUpperRow row (weight*budget)

private theorem priceRows_width (n : ℕ) (profile : List ℝ) (weight : ℚ)
    (rows : List (List Interval)) (costs : List ℝ)
    (h : boundsRows n profile rows costs) (prices budgets : List ℚ) :
    (priceRows n (budgetRows weight rows budgets) prices).length = n+1 := by
  have hfold (acc : List ℚ) (ha : acc.length = n+1) :
      (((budgetRows weight rows budgets).zip prices).foldl
        (fun a (row,p) => addPricedRow a row p) acc).length = n+1 := by
    induction h generalizing acc prices budgets with
    | nil => exact ha
    | @cons row cost rows costs hrow _ ih =>
      cases prices with
      | nil => simpa using ha
      | cons p prices =>
        cases budgets with
        | nil => exact ha
        | cons b budgets =>
          have hrowlen : (budgetUpperRow row (weight*b)).length = n+1 := by
            cases row <;> simp_all [budgetUpperRow]
          have hstep : (addPricedRow acc (budgetUpperRow row (weight*b)) p).length = n+1 := by
            simp [addPricedRow, ha, hrowlen]
          exact ih prices budgets _ hstep
  exact hfold _ List.length_replicate

private theorem cappedProfile_zip (slopes caps : List ℚ) (profile : List ℝ)
    (h : List.Forall₂ (fun (c : ℚ) r => 0 ≤ r ∧ r ≤ (c : ℝ)) caps profile)
    (hwidth : slopes.length = caps.length) :
    List.Forall₂ (fun (sc : ℚ × ℚ) r => 0 ≤ r ∧ r ≤ (sc.2 : ℝ))
      (slopes.zip caps) profile := by
  induction h generalizing slopes with
  | nil => simp
  | @cons c r caps profile hv _ ih =>
    cases slopes with
    | nil => simp at hwidth
    | cons s slopes =>
      exact .cons hv (ih slopes (by simpa using hwidth))

private noncomputable def pricedCost (weight : ℚ) (prices budgets : List ℚ)
    (costs : List ℝ) : ℝ :=
  ((costs.zip budgets).zipWith
    (fun (cost, budget) (price : ℚ) => (price : ℝ)*(cost-((weight*budget : ℚ) : ℝ)))
    prices).sum

private noncomputable def budgetExcess (weight : ℚ) (budgets : List ℚ) (costs : List ℝ) :
    List ℝ :=
  (costs.zip budgets).map fun (cost,budget) => cost-((weight*budget : ℚ) : ℝ)

noncomputable def mixtureExcess (weight : ℚ) (budgets : List ℚ) (costs : List ℝ) :
    Fin 3 → ℝ := fun i => (budgetExcess weight budgets costs)[i.val]?.getD 0

noncomputable def priceFunctional (weight : ℚ) (budgets : List ℚ) (costs : List ℝ) :
    (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 3, ((listPrice [1,1,1/1000] i : ℝ) *
    mixtureExcess weight budgets costs i) • ContinuousLinearMap.proj i

private theorem priceFunctional_eq_sum (weight : ℚ) (budgets : List ℚ) (costs : List ℝ)
    (price : Fin 3 → ℝ) :
    priceFunctional weight budgets costs price =
      ∑ i, price i * ((listPrice [1,1,1/1000] i : ℝ) * mixtureExcess weight budgets costs i) := by
  unfold priceFunctional
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem priceFunctional_vertex (weight : ℚ) (budgets p : List ℚ) (costs : List ℝ)
    (hlen : p.length = 3) :
    priceFunctional weight budgets costs (realPrice (listPrice p)) =
      pricedCost weight (List.zipWith (· * ·) p [1,1,1/1000]) budgets costs := by
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp hlen
  let e := budgetExcess weight budgets costs
  have he : pricedCost weight (List.zipWith (· * ·) [x,y,z] [1,1,1/1000]) budgets costs =
      (e.zipWith (fun c (p : ℚ) => (p : ℝ)*c)
        (List.zipWith (· * ·) [x,y,z] [1,1,1/1000])).sum := by
    simp only [pricedCost, e, budgetExcess, List.zipWith_map_left]
  rw [he]
  simp only [priceFunctional, Fin.sum_univ_three]
  change (↑(listPrice [1,1,1/1000] 0) * e[0]?.getD 0) * (x : ℝ) +
      (↑(listPrice [1,1,1/1000] 1) * e[1]?.getD 0) * (y : ℝ) +
      (↑(listPrice [1,1,1/1000] 2) * e[2]?.getD 0) * (z : ℝ) = _
  cases e with
  | nil => simp
  | cons e₀ es =>
    cases es with
    | nil => simp [listPrice]; ring
    | cons e₁ es =>
      cases es with
      | nil => simp [listPrice]; ring
      | cons e₂ es => simp [listPrice, Rat.cast_mul]; ring

private theorem priceRows_upper (n : ℕ) (profile : List ℝ) (weight : ℚ)
    (rows : List (List Interval)) (costs : List ℝ)
    (h : boundsRows n profile rows costs) (prices budgets : List ℚ)
    (hp : ∀ p ∈ prices, 0 ≤ p) :
    pricedCost weight prices budgets costs ≤
      evalRationalRow (priceRows n (budgetRows weight rows budgets) prices) profile := by
  have main (acc : List ℚ) (ha : acc.length = n+1) :
      evalRationalRow acc profile + pricedCost weight prices budgets costs ≤
        evalRationalRow (((budgetRows weight rows budgets).zip prices).foldl
          (fun a (row,p) => addPricedRow a row p) acc) profile := by
    induction h generalizing acc prices budgets with
    | nil => simp [pricedCost, budgetRows]
    | @cons row cost rows costs hrow _ ih =>
      cases prices with
      | nil => simp [pricedCost]
      | cons p prices =>
        cases budgets with
        | nil => simp [pricedCost, budgetRows]
        | cons b budgets =>
          let bounded := budgetUpperRow row (weight*b)
          have hsize : bounded.length = n+1 := by
            have hne : row ≠ [] := by
              intro hnil
              rw [hnil] at hrow
              simp at hrow
            cases row <;> simp_all [bounded, budgetUpperRow]
          have hstep : (addPricedRow acc bounded p).length = n+1 := by
            simp [addPricedRow, ha, hsize]
          have hnext := ih prices budgets (fun q hq => hp q (List.mem_cons_of_mem _ hq))
            (addPricedRow acc bounded p) hstep
          have hprice : 0 ≤ (p : ℝ) := by exact_mod_cast hp p List.mem_cons_self
          have hlocal : (p : ℝ)*(cost-((weight*b : ℚ) : ℝ)) ≤
              (p : ℝ)*evalRationalRow bounded profile :=
            mul_le_mul_of_nonneg_left
              ((sub_le_sub_right hrow.2 _).trans (budgetUpperRow_sound row profile (weight*b))) hprice
          have heval := evalRationalRow_addPriced acc bounded (ha.trans hsize.symm) p profile
          rw [heval] at hnext
          change evalRationalRow acc profile + ((p : ℝ)*(cost-((weight*b : ℚ) : ℝ)) +
            pricedCost weight prices budgets costs) ≤ _
          exact (show _ ≤ evalRationalRow acc profile +
              (p : ℝ)*evalRationalRow bounded profile + pricedCost weight prices budgets costs
            by linarith only [hlocal]).trans hnext
  simpa only [priceRows, evalRationalRow_zero, zero_add] using
    main (List.replicate (n+1) 0) List.length_replicate

/-- A successful support replay at a price vertex bounds its weighted real cost excess. -/
theorem cappedPrice_upper (n : ℕ) (rows : List (List Interval)) (costs : List ℝ)
    (profile : List ℝ) (prices budgets caps : List ℚ) (weight mass : ℚ)
    (h : boundsRows n profile rows costs) (hp : ∀ p ∈ prices, 0 ≤ p)
    (hcap : ∀ c ∈ caps, 0 ≤ c) (hm : 0 ≤ mass) (hMass : profile.sum = (mass : ℝ)) :
    let coeff := priceRows n (budgetRows weight rows budgets) prices
    List.Forall₂ (fun (sc : ℚ × ℚ) r => 0 ≤ r ∧ r ≤ (sc.2 : ℝ))
      (coeff.tail.zip caps) profile →
    (cappedRowExcess coeff caps mass).1 = 0 →
    pricedCost weight prices budgets costs ≤ ((cappedRowExcess coeff caps mass).2 : ℝ) := by
  intro coeff hv hfilled
  exact (priceRows_upper n profile weight rows costs h prices budgets hp).trans
    (cappedRowExcess_upper coeff caps mass profile hcap hm hv hMass hfilled)

def checkedPriceExcess (n : ℕ) (rows : List (List Interval))
    (prices budgets caps : List ℚ) (weight mass : ℚ) : Except String ℚ :=
  let coeff := priceRows n (budgetRows weight rows budgets) prices
  let (remaining, excess) := cappedRowExcess coeff caps mass
  if remaining ≠ 0 then .error "infeasible profile mass"
  else if 0 ≤ excess then .error "nonnegative priced excess"
  else .ok excess

private def thresholdPriceCheck (coeff caps : List ℚ) (mass threshold : ℚ) : Bool :=
  let shells := coeff.tail.zip caps
  decide (0 ≤ mass) && shells.all (fun sc => decide (0 ≤ sc.2)) &&
    decide (mass ≤ (shells.map Prod.snd).sum) &&
    decide (coeff.headD 0 + threshold*mass + supportPenalty threshold shells < 0)

private theorem thresholdPriceCheck_sound (coeff caps : List ℚ) (mass threshold : ℚ)
    (h : thresholdPriceCheck coeff caps mass threshold = true) :
    (cappedRowExcess coeff caps mass).1 = 0 ∧ (cappedRowExcess coeff caps mass).2 < 0 := by
  let shells := coeff.tail.zip caps
  let sorted := rankedShells shells
  simp only [thresholdPriceCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm,hcap⟩,hfit⟩,hbound⟩ := h
  have hp : sorted.Perm shells := List.mergeSort_perm _ _
  have hcap' : ∀ sc ∈ sorted, 0 ≤ sc.2 := fun sc hsc => hcap sc (hp.mem_iff.mp hsc)
  have hfit' : mass ≤ (sorted.map Prod.snd).sum := by
    rw [(hp.map Prod.snd).sum_eq]
    exact hfit
  have hf : (greedySupport sorted mass).1 = 0 := by
    rw [greedySupport_remaining sorted mass hm hcap', max_eq_left (sub_nonpos.mpr hfit')]
  have hb := greedySupport_threshold sorted mass threshold hm hcap'
  have hpen : supportPenalty threshold sorted = supportPenalty threshold shells :=
    (hp.map (fun (sc : ℚ × ℚ) => max 0 (sc.1-threshold)*sc.2)).sum_eq
  rw [hf, sub_zero, hpen] at hb
  change (greedySupport sorted mass).1 = 0 ∧ coeff.headD 0 + (greedySupport sorted mass).2 < 0
  exact ⟨hf, by linarith only [hb, hbound]⟩

/-- Acceptance of the exact rational vertex check implies a strict negative
upper bound on the real priced excess at every feasible profile. -/
theorem checkedPriceExcess_sound (n : ℕ) (rows : List (List Interval)) (costs : List ℝ)
    (profile : List ℝ) (prices budgets caps : List ℚ) (weight mass excess : ℚ)
    (h : boundsRows n profile rows costs) (hp : ∀ p ∈ prices, 0 ≤ p)
    (hcap : ∀ c ∈ caps, 0 ≤ c) (hm : 0 ≤ mass) (hMass : profile.sum = (mass : ℝ))
    (hv : List.Forall₂ (fun (sc : ℚ × ℚ) r => 0 ≤ r ∧ r ≤ (sc.2 : ℝ))
      ((priceRows n (budgetRows weight rows budgets) prices).tail.zip caps) profile)
    (accepted : checkedPriceExcess n rows prices budgets caps weight mass = .ok excess) :
    pricedCost weight prices budgets costs ≤ (excess : ℝ) ∧ excess < 0 := by
  let result := cappedRowExcess (priceRows n (budgetRows weight rows budgets) prices) caps mass
  change (if result.1 ≠ 0 then _ else if 0 ≤ result.2 then _ else _) = _ at accepted
  split at accepted
  · contradiction
  next hfilled =>
    have hf : result.1 = 0 := not_ne_iff.mp hfilled
    split at accepted
    · contradiction
    next hneg =>
      have he : result.2 = excess := Except.ok.inj accepted
      rw [← he]
      exact ⟨cappedPrice_upper n rows costs profile prices budgets caps weight mass
        h hp hcap hm hMass hv hf, lt_of_not_ge hneg⟩

private def cachedLog (logs : Std.HashMap ℚ Interval) (y : ℚ) : Interval :=
  logs[y]?.getD (logInterval y)

private def cacheSound (logs : Std.HashMap ℚ Interval) : Prop :=
  ∀ y value, logs[y]? = some value → value = logInterval y

private theorem cachedLog_eq (logs : Std.HashMap ℚ Interval) (h : cacheSound logs) :
    cachedLog logs = logInterval := by
  funext y
  cases he : logs[y]? with
  | none => simp [cachedLog, he]
  | some value => simpa [cachedLog, he] using h y value he

private def fillLogCache (logs : Std.HashMap ℚ Interval) (args : List ℚ) :
    Std.HashMap ℚ Interval :=
  args.foldl (fun cache y => if cache.contains y then cache else cache.insert y (logInterval y)) logs

private theorem fillLogCache_sound (logs : Std.HashMap ℚ Interval) (args : List ℚ)
    (h : cacheSound logs) : cacheSound (fillLogCache logs args) := by
  induction args generalizing logs with
  | nil => exact h
  | cons y ys ih =>
    unfold fillLogCache
    rw [List.foldl_cons]
    apply ih
    split
    · exact h
    · intro x value hx
      rw [Std.HashMap.getElem?_insert] at hx
      split at hx
      next he =>
        have heq : y = x := eq_of_beq he
        subst x
        exact (Option.some.inj hx).symm
      next _ => exact h x value hx

private def pricedVertexFromRows (g : Geometry) (weights : ℚ) (p r : List ℚ)
    (rows : List (List Interval)) : Except String (ℚ × ℚ) := do
  if p.length ≠ 3 || !(p.all (· ≥ 0)) then
    throw "invalid price vertex"
  if r.length ≠ g.sizes.length || !(r.zip g.sizes).all (fun (x,n) => 0 ≤ x ∧ x ≤ n) then
    throw "invalid reference profile"
  let pi := List.zipWith (· * ·) p [1,1,1/1000]
  let excess ← checkedPriceExcess g.sizes.length rows pi g.budgets g.sizes weights g.v
  return (excess, (p.take 2).sum * weights)

private def pricedVertexWith (log : ℚ → Interval) (g : Geometry) (actions : List Action)
    (weights : ℚ) (p r : List ℚ) : Except String (ℚ × ℚ) :=
  pricedVertexFromRows g weights p r (actionRows log g actions r)

private def pricedVertex (logs : Std.HashMap ℚ Interval) :=
  pricedVertexWith (cachedLog logs)

private theorem pricedVertex_guards (logs : Std.HashMap ℚ Interval) (g : Geometry)
    (actions : List Action) (weights : ℚ) (p r : List ℚ) (value : ℚ × ℚ)
    (h : pricedVertex logs g actions weights p r = .ok value) :
    p.length = 3 ∧ ∀ x ∈ p, 0 ≤ x := by
  simp only [pricedVertex, pricedVertexWith, pricedVertexFromRows] at h
  split at h
  · contradiction
  next hguard =>
    have flags : p.length = 3 ∧ (p.all fun x => decide (0 ≤ x)) = true := by
      simpa using hguard
    exact ⟨flags.1, fun x hx => of_decide_eq_true (List.all_eq_true.mp flags.2 x hx)⟩

private theorem pricedVertex_uncached_check (g : Geometry) (actions : List Action) (weights : ℚ)
    (p r : List ℚ) (value : ℚ × ℚ)
    (h : pricedVertex {} g actions weights p r = .ok value) :
    let rows := mixRows g.sizes.length (actions.map fun a =>
      (a.weight, coefficients g.sizes r g.c g.v a.depth a.owners a.a a.k g.xi))
    let pi := List.zipWith (· * ·) p [1,1,1/1000]
    r.length = g.sizes.length ∧
      checkedPriceExcess g.sizes.length rows pi g.budgets g.sizes weights g.v = .ok value.1 := by
  have he : cachedLog ({} : Std.HashMap ℚ Interval) = logInterval :=
    cachedLog_eq _ (by intro y v hv; simp at hv)
  obtain ⟨hwidth, hsign⟩ := pricedVertex_guards {} g actions weights p r value h
  have hsign' : (p.all fun x => decide (0 ≤ x)) = true :=
    List.all_eq_true.mpr (fun x hx => decide_eq_true (hsign x hx))
  simp only [pricedVertex, pricedVertexWith, pricedVertexFromRows, he] at h
  simp only [hwidth, ne_self_iff_false, decide_false, hsign', Bool.not_true,
    Bool.false_or, Bool.false_eq_true, ite_false] at h
  split at h
  · contradiction
  next hg =>
    have hlen : r.length = g.sizes.length := by
      by_contra hn
      simp [hn] at hg
    refine ⟨hlen, ?_⟩
    let rows := mixRows g.sizes.length (actions.map fun a =>
      (a.weight, coefficients g.sizes r g.c g.v a.depth a.owners a.a a.k g.xi))
    let pi := List.zipWith (· * ·) p [1,1,1/1000]
    change Functor.map (fun e => (e, (p.take 2).sum * weights))
      (checkedPriceExcess g.sizes.length rows pi g.budgets g.sizes weights g.v) = .ok value at h
    cases hv : checkedPriceExcess g.sizes.length rows pi g.budgets g.sizes weights g.v with
    | error err => simp [hv, Functor.map, Except.map] at h
    | ok excess =>
      have hv' : (excess, (p.take 2).sum * weights) = value := by
        simpa [hv, Functor.map, Except.map] using h
      exact congrArg (fun pair : ℚ × ℚ => Except.ok pair.1) hv'

private theorem profile_signs (caps : List ℚ) (profile : List ℝ)
    (h : List.Forall₂ (fun (c : ℚ) r => 0 ≤ r ∧ r ≤ (c : ℝ)) caps profile) :
    (∀ c ∈ caps, 0 ≤ c) ∧ (∀ r ∈ profile, 0 ≤ r) ∧ 0 ≤ profile.sum := by
  induction h with
  | nil => simp
  | @cons cap r caps profile hv _ ih =>
    have hc : 0 ≤ cap := by exact_mod_cast hv.1.trans hv.2
    exact ⟨fun c hm => (List.mem_cons.mp hm).elim (fun e => e ▸ hc) (ih.1 c),
      fun x hm => (List.mem_cons.mp hm).elim (fun e => e ▸ hv.1) (ih.2.1 x),
      add_nonneg hv.1 ih.2.2⟩

/-- An accepted uncached vertex check bounds the true priced cost of its
fixed action mixture, regardless of the chosen reference profile. -/
private theorem pricedVertex_real_sound (g : Geometry) (actions : List Action)
    (p r : List ℚ) (value : ℚ × ℚ) (profile : List ℝ)
    (ha : ∀ a ∈ actions, validAction g a)
    (hvalid : List.Forall₂ (fun (c : ℚ) x => 0 ≤ x ∧ x ≤ (c : ℝ)) g.sizes profile)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (hprofile : profile.sum = (g.v : ℝ)) (hp : ∀ x ∈ p, 0 ≤ x)
    (accepted : pricedVertex {} g actions (actions.map Action.weight).sum p r = .ok value) :
    pricedCost (actions.map Action.weight).sum (List.zipWith (· * ·) p [1,1,1/1000])
      g.budgets (actionMixtureCosts g actions profile) ≤ (value.1 : ℝ) ∧ value.1 < 0 := by
  let rows := actionRows logInterval g actions r
  let prices := List.zipWith (· * ·) p [1,1,1/1000]
  let weight := (actions.map Action.weight).sum
  obtain ⟨href, hcheck⟩ := pricedVertex_uncached_check g actions weight p r value accepted
  obtain ⟨hcap, hn, hmass⟩ := profile_signs g.sizes profile hvalid
  have hmass' : 0 ≤ g.v := by rw [hprofile] at hmass; exact_mod_cast hmass
  have hb := actionRows_upper g actions r profile ha hvalid hn hc hxi hs hprofile href
  have hprices : ∀ x ∈ prices, 0 ≤ x := by
    intro x hx
    change x ∈ p.zipWith (· * ·) [1,1,1/1000] at hx
    have he := List.map_zip_eq_zipWith (f := fun q : ℚ × ℚ => q.1*q.2)
      (l := p) (l' := [1,1,1/1000])
    change (p.zip [1,1,1/1000]).map (fun q : ℚ × ℚ => q.1*q.2) =
      p.zipWith (· * ·) [1,1,1/1000] at he
    rw [← he] at hx
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ha,hb⟩ := List.of_mem_zip hab
    exact mul_nonneg (hp a ha) (by simp at hb; rcases hb with rfl | rfl <;> norm_num)
  let coeff := priceRows g.sizes.length (budgetRows weight rows g.budgets) prices
  have hwidth : coeff.tail.length = g.sizes.length := by
    rw [List.length_tail, priceRows_width _ _ _ _ _ hb]
    omega
  exact checkedPriceExcess_sound g.sizes.length rows _ profile prices g.budgets g.sizes
    weight g.v value.1 hb hprices hcap hmass' hprofile
    (cappedProfile_zip coeff.tail g.sizes profile hvalid hwidth) hcheck

structure Summary where
  leaves : ℕ := 0
  vertices : ℕ := 0
  headroom : Option ℚ := none
  deriving Repr

private def minOption (a b : Option ℚ) : Option ℚ :=
  match a,b with
  | some x, some y => some (min x y)
  | some x, none => some x
  | none, other => other

private def leafActions (g : Geometry) (node : ReplayLeaf) : Except String (List Action) := do
  let actions := node.actions
  if actions.isEmpty || !actions.all (fun a => decide (validAction g a)) then
    throw "invalid action mixture"
  return actions

private theorem leafActions_guards (g : Geometry) (node : ReplayLeaf) (actions : List Action)
    (h : leafActions g node = .ok actions) :
    actions ≠ [] ∧ ∀ a ∈ actions, validAction g a := by
  simp only [leafActions] at h
  split at h
  · contradiction
  next hcheck =>
    have heq : node.actions = actions := Except.ok.inj h
    subst actions
    have hflags : node.actions.isEmpty = false ∧
        (node.actions.all fun a => decide (validAction g a)) = true := by
      simpa using hcheck
    exact ⟨by intro hnil; simp [hnil] at hflags,
      fun a ha => of_decide_eq_true (List.all_eq_true.mp hflags.2 a ha)⟩

private def replayVertex (g : Geometry) (node : ReplayLeaf) (actions : List Action) (weights : ℚ)
    (price : List ℚ) (logs : Std.HashMap ℚ Interval) :
    Except String ((ℚ × ℚ) × Std.HashMap ℚ Interval) := do
  let r ← referenceAt node price
  let cache := actions.foldl (fun acc a =>
    fillLogCache acc (requiredLogs g.sizes r g.c g.v a.depth a.owners)) logs
  let result ← pricedVertex cache g actions weights price r
  return (result, cache)

private def replayVertices (g : Geometry) (node : ReplayLeaf) (actions : List Action) (weights : ℚ) :
    List (List ℚ) → Option ℚ → Std.HashMap ℚ Interval →
      Except String (Option ℚ × Std.HashMap ℚ Interval)
  | [], headroom, logs => .ok (headroom, logs)
  | price :: rest, headroom, logs => do
    let ((excess, sensitivity), logs) ← replayVertex g node actions weights price logs
    let next := if sensitivity > 0 then minOption headroom (some (-excess/sensitivity)) else headroom
    replayVertices g node actions weights rest next logs

private theorem replayVertex_uncached (g : Geometry) (node : ReplayLeaf) (actions : List Action)
    (weights : ℚ) (price : List ℚ) (logs : Std.HashMap ℚ Interval)
    (result : (ℚ × ℚ) × Std.HashMap ℚ Interval)
    (hs : cacheSound logs)
    (h : replayVertex g node actions weights price logs = .ok result) :
    cacheSound result.2 ∧ ∃ r, referenceAt node price = .ok r ∧
      pricedVertex {} g actions weights price r = .ok result.1 := by
  cases href : referenceAt node price with
  | error err => simp [replayVertex, href, Bind.bind, Except.bind] at h
  | ok r =>
    let cache := actions.foldl (fun acc a =>
      fillLogCache acc (requiredLogs g.sizes r g.c g.v a.depth a.owners)) logs
    have hfold (acts : List Action) (initial : Std.HashMap ℚ Interval)
        (hv : cacheSound initial) : cacheSound
        (acts.foldl (fun acc a =>
          fillLogCache acc (requiredLogs g.sizes r g.c g.v a.depth a.owners)) initial) := by
      induction acts generalizing initial with
      | nil => exact hv
      | cons a rest ih => exact ih _ (fillLogCache_sound _ _ hv)
    have hc : cacheSound cache := hfold actions logs hs
    have he : cachedLog ({} : Std.HashMap ℚ Interval) = logInterval := by
      apply cachedLog_eq
      intro y value hy
      simp at hy
    have hsame : pricedVertex cache g actions weights price r =
        pricedVertex {} g actions weights price r := by
      simp only [pricedVertex, cachedLog_eq cache hc, he]
    cases hv : pricedVertex cache g actions weights price r with
    | error err =>
      change (_ : Except String ((ℚ × ℚ) × Std.HashMap ℚ Interval)) = _ at h
      simp [replayVertex, href, Bind.bind, Except.bind, cache, hv] at h
    | ok pair =>
      have heq : (pair, cache) = result := by
        apply Except.ok.inj
        simpa only [replayVertex, href, Bind.bind, Except.bind, show
          pricedVertex (actions.foldl (fun acc a => fillLogCache acc
            (requiredLogs g.sizes r g.c g.v a.depth a.owners)) logs) g actions weights price r =
          .ok pair from hv, Functor.map, Except.map, Pure.pure, Except.pure] using h
      rw [← heq]
      exact ⟨hc, r, rfl, hsame.symm.trans hv⟩

private theorem replayVertices_checks (g : Geometry) (node : ReplayLeaf) (actions : List Action)
    (weights : ℚ) (polygon : List (List ℚ)) (headroom : Option ℚ)
    (logs : Std.HashMap ℚ Interval) (result : Option ℚ × Std.HashMap ℚ Interval)
    (sound : cacheSound logs)
    (accepted : replayVertices g node actions weights polygon headroom logs = .ok result) :
    cacheSound result.2 ∧ ∀ p ∈ polygon, ∃ r value, referenceAt node p = .ok r ∧
      pricedVertex {} g actions weights p r = .ok value := by
  induction polygon generalizing headroom logs result with
  | nil =>
    obtain rfl := Except.ok.inj accepted
    exact ⟨sound, by simp⟩
  | cons price rest ih =>
    cases he : replayVertex g node actions weights price logs with
    | error err =>
      simp [replayVertices, he, Bind.bind, Except.bind] at accepted
    | ok vertexResult =>
      obtain ⟨⟨excess, sensitivity⟩, nextCache⟩ := vertexResult
      have ht : replayVertices g node actions weights rest
          (if sensitivity > 0 then minOption headroom (some (-excess/sensitivity)) else headroom)
          nextCache = .ok result := by
        simpa only [replayVertices, Bind.bind, Except.bind, he] using accepted
      obtain ⟨hs, r, href, hvertex⟩ :=
        replayVertex_uncached g node actions weights price logs _ sound he
      obtain ⟨hs', hrest⟩ := ih _ _ _ hs ht
      refine ⟨hs', ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨r, _, href, hvertex⟩
      · exact hrest p hp

private def walkLeaf (clipOnly : Bool) (g : Geometry) (node : ReplayLeaf) (polygon : List (List ℚ))
    (logs : Std.HashMap ℚ Interval) : Except String (Summary × Std.HashMap ℚ Interval) := do
  if clipOnly then return (⟨1, polygon.length, none⟩, logs)
  let actions ← leafActions g node
  let (headroom, logs) ← replayVertices g node actions (actions.map Action.weight).sum polygon none logs
  return (⟨1, polygon.length, headroom⟩, logs)

private theorem walkLeaf_checks (g : Geometry) (node : ReplayLeaf) (polygon : List (List ℚ))
    (logs : Std.HashMap ℚ Interval) (result : Summary × Std.HashMap ℚ Interval)
    (sound : cacheSound logs)
    (h : walkLeaf false g node polygon logs = .ok result) :
    cacheSound result.2 ∧ ∃ actions, leafActions g node = .ok actions ∧
      ∀ p ∈ polygon, ∃ r value, referenceAt node p = .ok r ∧
        pricedVertex {} g actions (actions.map Action.weight).sum p r = .ok value := by
  cases ha : leafActions g node with
  | error err => simp [walkLeaf, ha, Bind.bind, Except.bind] at h
  | ok actions =>
    cases hv : replayVertices g node actions (actions.map Action.weight).sum polygon none logs with
    | error err => simp [walkLeaf, ha, hv, Bind.bind, Except.bind] at h
    | ok v =>
      obtain ⟨newSound, hvertices⟩ := replayVertices_checks _ _ _ _ _ _ _ _ sound hv
      have he : (⟨1, polygon.length, v.1⟩, v.2) = result := by
        apply Except.ok.inj (ε := String)
        simpa [walkLeaf, ha, hv, Bind.bind, Except.bind, Pure.pure, Except.pure] using h
      rw [← he]
      exact ⟨newSound, actions, rfl, hvertices⟩

private def walk (clipOnly : Bool) (g : Geometry) (tree : ReplayTree) (polygon : List (List ℚ))
    (logs : Std.HashMap ℚ Interval) : Except String (Summary × Std.HashMap ℚ Interval) := do
  if polygon.isEmpty then return ({}, logs)
  match tree with
  | .cut normal insideTree outsideTree =>
    let inside ← checkedClip polygon normal (-1)
    let outside ← checkedClip polygon normal 1
    let (x, logs) ← walk clipOnly g insideTree inside logs
    let (y, logs) ← walk clipOnly g outsideTree outside logs
    return (⟨x.leaves+y.leaves, x.vertices+y.vertices, minOption x.headroom y.headroom⟩, logs)
  | .leaf node => walkLeaf clipOnly g node polygon logs

private def leafAccepted (g : Geometry) (node : ReplayLeaf)
    (polygon : List (List ℚ)) : Prop :=
  ∃ actions, leafActions g node = .ok actions ∧
    ∀ p ∈ polygon, ∃ r value, referenceAt node p = .ok r ∧
      pricedVertex {} g actions (actions.map Action.weight).sum p r = .ok value

private theorem walk_checks (g : Geometry)
    (tree : ReplayTree) (polygon : List (List ℚ))
    (logs : Std.HashMap ℚ Interval) (result : Summary × Std.HashMap ℚ Interval)
    (sound : cacheSound logs) (h : walk false g tree polygon logs = .ok result) :
    cacheSound result.2 ∧ checkedLeaves (leafAccepted g) tree polygon := by
  induction tree generalizing polygon logs result with
  | leaf node =>
    cases polygon with
    | nil =>
      have he : ({}, logs) = result := Except.ok.inj h
      rw [← he]
      exact ⟨sound, Or.inl rfl⟩
    | cons head tail =>
      obtain ⟨hs, hv⟩ := walkLeaf_checks g node (head :: tail) logs result sound h
      exact ⟨hs, Or.inr hv⟩
  | cut normal inside outside ihl ihr =>
    cases polygon with
    | nil =>
      have he : ({}, logs) = result := Except.ok.inj h
      rw [← he]
      exact ⟨sound, Or.inl rfl⟩
    | cons head tail =>
      rw [walk] at h
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at h
      cases hl : checkedClip (head :: tail) normal (-1) with
      | error err => simp [hl, Bind.bind, Except.bind] at h
      | ok left =>
        cases hr : checkedClip (head :: tail) normal 1 with
        | error err => simp [hl, hr, Bind.bind, Except.bind] at h
        | ok right =>
          cases hil : walk false g inside left logs with
          | error err => simp [hl, hr, hil, Bind.bind, Except.bind] at h
          | ok resultLeft =>
            cases hir : walk false g outside right resultLeft.2 with
            | error err =>
              obtain ⟨summary, cache⟩ := resultLeft
              simp [hl, hr, hil, hir, Bind.bind, Except.bind] at h
            | ok resultRight =>
              obtain ⟨hsLeft, hvLeft⟩ := ihl _ _ _ sound hil
              obtain ⟨hsRight, hvRight⟩ := ihr _ _ _ hsLeft hir
              obtain ⟨summary, cache⟩ := resultLeft
              obtain ⟨summaryRight, cacheRight⟩ := resultRight
              have he : cacheRight = result.2 := by
                simp [hl, hr, hil, hir, Bind.bind, Except.bind,
                  Pure.pure, Except.pure] at h
                exact congrArg Prod.snd h
              exact ⟨he ▸ hsRight, Or.inr ⟨left,right,hl,hr,hvLeft,hvRight⟩⟩

private def rootPolygon : List (List ℚ) := [[1,0,0],[0,1,0],[0,0,1]]

private theorem leaf_priced_sound (g : Geometry) (node : ReplayLeaf) (polygon : List (List ℚ))
    (h : leafAccepted g node polygon)
    (profile : List ℝ)
    (hvalid : List.Forall₂ (fun (c : ℚ) x => 0 ≤ x ∧ x ≤ (c : ℝ)) g.sizes profile)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (hprofile : profile.sum = (g.v : ℝ)) :
    ∃ actions, leafActions g node = .ok actions ∧
      ∀ price ∈ convexHull ℝ (priceSet (polygon.map listPrice)),
        priceFunctional (actions.map Action.weight).sum g.budgets
          (actionMixtureCosts g actions profile) price < 0 := by
  obtain ⟨actions, ha, hvertices⟩ := h
  let measure := priceFunctional (actions.map Action.weight).sum g.budgets
    (actionMixtureCosts g actions profile)
  have hsub : priceSet (polygon.map listPrice) ⊆ {p | measure p < 0} := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    obtain ⟨r,value,_,hcheck⟩ := hvertices p hp
    obtain ⟨hlen,hsign⟩ := pricedVertex_guards {} g actions _ p r value hcheck
    obtain ⟨hbound,hneg⟩ := pricedVertex_real_sound g actions p r value profile
      (leafActions_guards g node actions ha).2 hvalid hc hxi hs hprofile hsign hcheck
    change measure (realPrice (listPrice p)) < 0
    dsimp only [measure]
    rw [priceFunctional_vertex _ _ _ _ hlen]
    exact hbound.trans_lt (by exact_mod_cast hneg)
  exact ⟨actions,ha,fun _ hp =>
    convexHull_min hsub (convex_halfSpace_lt measure.toLinearMap.isLinear 0) hp⟩

private theorem walk_simplex_cover (g : Geometry) (tree : ReplayTree)
    (logs : Std.HashMap ℚ Interval) (result : Summary × Std.HashMap ℚ Interval)
    (sound : cacheSound logs) (accepted : walk false g tree rootPolygon logs = .ok result)
    (valid : ReplayLeaf → (Fin 3 → ℝ) → Prop)
    (leafSound : ∀ data polygon, leafAccepted g data polygon → ∀ p,
      p ∈ convexHull ℝ (priceSet (polygon.map listPrice)) → valid data p)
    (price : Fin 3 → ℝ) (hn : ∀ i, 0 ≤ price i)
    (hs : (∑ i, price i) = 1) :
    ∃ data ∈ tree.leaves, valid data price := by
  have root : rootPolygon.map listPrice = simplexPriceVertices 3 := by decide
  apply checkedLeaves_cover _ valid leafSound tree rootPolygon
    (walk_checks g tree rootPolygon logs result sound accepted).2
  rw [root]
  exact simplexPriceVertices_cover price hn hs

private def leafMenu (g : Geometry) (tree : ReplayTree) : List (List Action) :=
  tree.leaves.filterMap fun data => (leafActions g data).toOption

private theorem checked_priced_sound (g : Geometry) (tree : ReplayTree)
    (checked : checkedLeaves (leafAccepted g) tree rootPolygon)
    (profile : List ℝ)
    (hvalid : List.Forall₂ (fun (c : ℚ) x => 0 ≤ x ∧ x ≤ (c : ℝ)) g.sizes profile)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (hprofile : profile.sum = (g.v : ℝ))
    (price : Fin 3 → ℝ) (hn : ∀ i, 0 ≤ price i) (hp : (∑ i, price i) = 1) :
    ∃ actions ∈ leafMenu g tree, priceFunctional (actions.map Action.weight).sum g.budgets
      (actionMixtureCosts g actions profile) price < 0 := by
  let valid (data : ReplayLeaf) (p : Fin 3 → ℝ) := ∃ actions,
    leafActions g data = .ok actions ∧
    priceFunctional (actions.map Action.weight).sum g.budgets
      (actionMixtureCosts g actions profile) p < 0
  have root : rootPolygon.map listPrice = simplexPriceVertices 3 := by decide
  have hroot : price ∈ convexHull ℝ (priceSet (rootPolygon.map listPrice)) := by
    rw [root]
    exact simplexPriceVertices_cover price hn hp
  obtain ⟨data, hmem, actions, hactions, h⟩ := checkedLeaves_cover _ valid
    (fun data polygon ha p hm => by
      obtain ⟨actions, ha, hs⟩ := leaf_priced_sound g data polygon ha profile hvalid hc hxi
        hs hprofile
      exact ⟨actions, ha, hs p hm⟩) tree rootPolygon checked price hroot
  exact ⟨actions, List.mem_filterMap.mpr ⟨data, hmem, by simp [hactions, Except.toOption]⟩, h⟩

private theorem walk_priced_sound (g : Geometry) (tree : ReplayTree)
    (result : Summary × Std.HashMap ℚ Interval)
    (accepted : walk false g tree rootPolygon {} = .ok result)
    (profile : List ℝ)
    (hvalid : List.Forall₂ (fun (c : ℚ) x => 0 ≤ x ∧ x ≤ (c : ℝ)) g.sizes profile)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (hprofile : profile.sum = (g.v : ℝ))
    (price : Fin 3 → ℝ) (hn : ∀ i, 0 ≤ price i) (hp : (∑ i, price i) = 1) :
    ∃ actions ∈ leafMenu g tree, priceFunctional (actions.map Action.weight).sum g.budgets
      (actionMixtureCosts g actions profile) price < 0 := by
  have cache : cacheSound ({} : Std.HashMap ℚ Interval) := by
    intro y v hv
    simp at hv
  exact checked_priced_sound g tree (walk_checks _ _ _ _ _ cache accepted).2
    profile hvalid hc hxi hs hprofile price hn hp

private def decodeReplay (decrease : ℚ) (witness : Json) : Except String (Geometry × ReplayTree) := do
  let b ← fieldRat witness "b"
  let c ← fieldRat witness "c"
  let v ← fieldRat witness "v"
  let xi ← fieldRat witness "matrix_exponent_slack"
  let reference ← fieldRat witness "dual_budget_reference"
  let edges := 0 :: (← rats (← witness.getObjVal? "balanced_mask_prefixes")) ++ [1]
  let sizes := List.zipWith (· - ·) edges.tail edges
  let budgets := replayBudgets b c v reference decrease
  if !(sizes.all (· > 0)) || b ≤ 0 || v ≤ 0 || 1 ≤ v then
    throw "invalid witness geometry"
  let treeJson ← witness.getObjVal? "dual_price_partition"
  let tree ← parseTree treeJson.compress.length treeJson
  return (⟨sizes,c,v,xi,budgets⟩, tree)

def witnessGeometry (witness : Json) (decrease : ℚ := 0) : Except String Geometry :=
  (decodeReplay decrease witness).map Prod.fst

def witnessMenu (witness : Json) (decrease : ℚ := 0) : Except String (List (List Action)) :=
  (decodeReplay decrease witness).map fun (g, tree) => leafMenu g tree

private theorem pricedVertex_empty (g : Geometry) (actions : List Action)
    (weights : ℚ) (p r : List ℚ) :
    pricedVertexWith logInterval g actions weights p r = pricedVertex {} g actions weights p r := by
  have he : cachedLog ({} : Std.HashMap ℚ Interval) = logInterval :=
    cachedLog_eq _ (by intro y value h; simp at h)
  simp only [pricedVertex, he]

private def checkVertexWithActions (log : ℚ → Interval) (g : Geometry)
    (node : ReplayLeaf) (actions : List Action)
    (price : List ℚ) : Bool :=
  ((referenceAt node price).bind fun r =>
    pricedVertexWith log g actions (actions.map Action.weight).sum price r).isOk

private def checkLeafVertexWith (log : ℚ → Interval) (g : Geometry)
    (node : ReplayLeaf) (price : List ℚ) : Bool :=
  match leafActions g node with
  | .error _ => false
  | .ok actions => checkVertexWithActions log g node actions price

/-- Verify one vertex and its leaf's common action list independently. -/
def checkLeafVertex (g : Geometry) (node : ReplayLeaf) (price : List ℚ) : Bool :=
  checkLeafVertexWith logInterval g node price

/-- Check the priced sum for already combined interval rows. -/
def checkVertexMixed (g : Geometry) (actions : List Action) (price reference : List ℚ)
    (rows : List (List Interval)) : Bool :=
  (pricedVertexFromRows g (actions.map Action.weight).sum price reference
    rows).isOk

/-- A dual support threshold certifies the price check without sorting the
shells in the concrete proof. -/
def checkVertexThreshold (g : Geometry) (actions : List Action) (price reference : List ℚ)
    (rows : List (List Interval)) (threshold : ℚ) : Bool :=
  let prices := List.zipWith (· * ·) price [1,1,1/1000]
  let weight := (actions.map Action.weight).sum
  let coeff := priceRows g.sizes.length (budgetRows weight rows g.budgets) prices
  !(price.length ≠ 3 || !(price.all (· ≥ 0))) &&
    !(reference.length ≠ g.sizes.length || !(reference.zip g.sizes).all (fun (x,n) => 0 ≤ x ∧ x ≤ n)) &&
    thresholdPriceCheck coeff g.sizes g.v threshold

theorem checkVertexThreshold_sound (g : Geometry) (actions : List Action) (price reference : List ℚ)
    (rows : List (List Interval)) (threshold : ℚ)
    (h : checkVertexThreshold g actions price reference rows threshold = true) :
    checkVertexMixed g actions price reference rows = true := by
  simp only [checkVertexThreshold, Bool.and_eq_true] at h
  obtain ⟨⟨hp,hr⟩,ht⟩ := h
  obtain ⟨hzero,hneg⟩ := thresholdPriceCheck_sound _ _ _ _ ht
  have hp' : (decide (price.length ≠ 3) || !(price.all (· ≥ 0))) = false := by simpa using hp
  have hr' : (decide (reference.length ≠ g.sizes.length) ||
      !(reference.zip g.sizes).all (fun (x,n) => 0 ≤ x ∧ x ≤ n)) = false := by simpa using hr
  simp only [checkVertexMixed, pricedVertexFromRows, hp', hr', Bool.false_eq_true,
    ↓reduceIte, checkedPriceExcess, hzero, hneg.not_ge, ne_self_iff_false]
  rfl

/-- Check the priced sum once the individual action rows have been computed. -/
def checkVertexAtoms (g : Geometry) (actions : List Action) (price reference : List ℚ)
    (atoms : List (ℚ × List (List Interval))) : Bool :=
  checkVertexMixed g actions price reference (mixRows g.sizes.length atoms)

theorem checkVertexAtoms_of_mixed (g : Geometry) (actions : List Action)
    (price reference : List ℚ) (atoms : List (ℚ × List (List Interval)))
    (rows : List (List Interval)) (computed : mixRows g.sizes.length atoms = rows)
    (checked : checkVertexMixed g actions price reference rows = true) :
    checkVertexAtoms g actions price reference atoms = true := by
  simpa only [checkVertexAtoms, computed] using checked

/-- Certified action rows compose into the original vertex check. -/
theorem checkLeafVertexFromAtoms_sound (g : Geometry) (node : ReplayLeaf)
    (price reference : List ℚ) (actions : List Action) (atoms : List (ℚ × List (List Interval)))
    (hact : leafActions g node = .ok actions) (href : referenceAt node price = .ok reference)
    (hatoms : actions.map (actionAtomWith logInterval g reference) = atoms)
    (accepted : checkVertexAtoms g actions price reference atoms = true) :
    checkLeafVertex g node price = true := by
  simp only [checkLeafVertex, checkLeafVertexWith, hact, checkVertexWithActions, href,
    Except.bind, pricedVertexWith, actionRows, hatoms]
  exact accepted

def certifiedLogTable (entries : List (ℚ × Interval)) : Prop :=
  ∀ entry ∈ entries, entry.2 = logInterval entry.1

theorem certifiedLogTable_nil : certifiedLogTable [] := by
  simp [certifiedLogTable]

theorem certifiedLogTable_cons {y : ℚ} {value : Interval} {entries : List (ℚ × Interval)}
    (hvalue : value = logInterval y) (hentries : certifiedLogTable entries) :
    certifiedLogTable ((y,value) :: entries) := by
  intro entry hm
  rcases List.mem_cons.mp hm with rfl | h
  · exact hvalue
  · exact hentries entry h

private def tableLog (entries : List (ℚ × Interval)) (y : ℚ) : Interval :=
  match entries.find? (fun entry => entry.1 == y) with
  | some entry => entry.2
  | none => logInterval y

private theorem tableLog_eq (entries : List (ℚ × Interval)) (h : certifiedLogTable entries) :
    tableLog entries = logInterval := by
  funext y
  unfold tableLog
  cases he : entries.find? (fun entry => entry.1 == y) with
  | none => rfl
  | some entry =>
    have hm := List.mem_of_find?_eq_some he
    have hk : entry.1 = y := eq_of_beq
      (List.find?_some (p := fun entry : ℚ × Interval => entry.1 == y) he)
    exact (h entry hm).trans (congrArg logInterval hk)

/-- Check a vertex with explicitly supplied interval values. -/
def checkLeafVertexFromTable (entries : List (ℚ × Interval)) (g : Geometry)
    (node : ReplayLeaf) (price : List ℚ) : Bool :=
  checkLeafVertexWith (tableLog entries) g node price

/-- Certified table entries can be shared across arbitrarily many vertex proofs. -/
theorem checkLeafVertexFromTable_sound (entries : List (ℚ × Interval))
    (h : certifiedLogTable entries) (g : Geometry) (node : ReplayLeaf) (price : List ℚ)
    (accepted : checkLeafVertexFromTable entries g node price = true) :
    checkLeafVertex g node price = true := by
  simpa only [checkLeafVertexFromTable, tableLog_eq entries h, checkLeafVertex] using accepted

def checkDecodedAt (g : Geometry) : ReplayTree → List (List ℚ) → Bool
  | _, [] => true
  | .leaf node, polygon => polygon.all (checkLeafVertex g node)
  | .cut normal inside outside, polygon =>
    match checkedClip polygon normal (-1), checkedClip polygon normal 1 with
    | .ok left, .ok right => checkDecodedAt g inside left && checkDecodedAt g outside right
    | _, _ => false

/-- A cache-free Boolean checker for typed data. -/
def checkDecoded (g : Geometry) (tree : ReplayTree) : Bool :=
  checkDecodedAt g tree rootPolygon

/-- Independently checked vertices compose into a leaf check. -/
theorem checkDecodedAt_leaf (g : Geometry) (node : ReplayLeaf)
    (polygon : List (List ℚ))
    (h : ∀ p ∈ polygon, checkLeafVertex g node p = true) :
    checkDecodedAt g (.leaf node) polygon = true := by
  cases polygon with
  | nil => rfl
  | cons p rest =>
    simpa only [checkDecodedAt] using List.all_eq_true.mpr h

/-- Independently checked clips and children compose into a cut check. -/
theorem checkDecodedAt_cut (g : Geometry) (normal : List ℚ) (inside outside : ReplayTree)
    (polygon left right : List (List ℚ))
    (hl : checkedClip polygon normal (-1) = .ok left)
    (hr : checkedClip polygon normal 1 = .ok right)
    (hin : checkDecodedAt g inside left = true)
    (hout : checkDecodedAt g outside right = true) :
    checkDecodedAt g (.cut normal inside outside) polygon = true := by
  cases polygon with
  | nil => rfl
  | cons p rest => simp [checkDecodedAt, hl, hr, hin, hout]

private theorem checkDecodedAt_leaves (g : Geometry) (tree : ReplayTree)
    (polygon : List (List ℚ)) (h : checkDecodedAt g tree polygon = true) :
    checkedLeaves (leafAccepted g) tree polygon := by
  induction tree generalizing polygon with
  | leaf node =>
    cases polygon with
    | nil => exact Or.inl rfl
    | cons head tail =>
      generalize he : leafActions g node = parsed
      simp only [checkDecodedAt] at h
      cases parsed with
      | error err =>
        have hv := List.all_eq_true.mp h head List.mem_cons_self
        simp [checkLeafVertex, checkLeafVertexWith, he] at hv
      | ok actions =>
        refine Or.inr ⟨actions,he,?_⟩
        intro p hp
        have hv := List.all_eq_true.mp h p hp
        simp only [checkLeafVertex, checkLeafVertexWith, he, checkVertexWithActions] at hv
        cases href : referenceAt node p with
        | error err => simp [href, Except.bind, Except.isOk, Except.toBool] at hv
        | ok r =>
          rw [show (referenceAt node p).bind _ =
            pricedVertexWith logInterval g actions (actions.map Action.weight).sum p r by
              rw [href]; rfl] at hv
          rw [pricedVertex_empty] at hv
          cases hr : pricedVertex {} g actions (actions.map Action.weight).sum p r with
          | error err => simp [hr, Except.isOk, Except.toBool] at hv
          | ok value => exact ⟨r,value,rfl,hr⟩
  | cut normal inside outside ihl ihr =>
    cases polygon with
    | nil => exact Or.inl rfl
    | cons head tail =>
      simp only [checkDecodedAt] at h
      cases hl : checkedClip (head :: tail) normal (-1) <;>
        cases hr : checkedClip (head :: tail) normal 1 <;> simp [hl,hr] at h
      case ok.ok left right =>
        exact Or.inr ⟨left,right,hl,hr,ihl left h.1,ihr right h.2⟩

theorem checkDecoded_sound (g : Geometry) (tree : ReplayTree)
    (accepted : checkDecoded g tree = true)
    (profile : List ℝ)
    (valid : List.Forall₂ (fun (c : ℚ) x => 0 ≤ x ∧ x ≤ (c : ℝ)) g.sizes profile)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (hprofile : profile.sum = (g.v : ℝ)) (price : Fin 3 → ℝ)
    (hn : ∀ i, 0 ≤ price i) (hp : (∑ i, price i) = 1) :
    ∃ actions ∈ leafMenu g tree, priceFunctional (actions.map Action.weight).sum g.budgets
      (actionMixtureCosts g actions profile) price < 0 :=
  checked_priced_sound g tree (checkDecodedAt_leaves g tree _ accepted)
    profile valid hc hxi hs hprofile price hn hp

/-- Check a typed rational witness without JSON parsing. -/
def replayDecoded (g : Geometry) (tree : ReplayTree) : Except String Summary :=
  (walk false g tree rootPolygon {}).map Prod.fst

def decodedMenu (g : Geometry) (tree : ReplayTree) : List (List Action) := leafMenu g tree

/-- Unnormalized budget excess of one stored mixture in the decoded menu. -/
noncomputable def decodedMixtureExcess (g : Geometry) (tree : ReplayTree) (profile : List ℝ)
    (a : Fin (decodedMenu g tree).length) (i : Fin 3) : ℝ :=
  let actions := (decodedMenu g tree).get a
  mixtureExcess (actions.map Action.weight).sum g.budgets (actionMixtureCosts g actions profile) i

/-- Index action occurrences by the leaf mixture containing them and their
position in that mixture. Repeated actions keep their individual weights. -/
abbrev MenuAction (g : Geometry) (tree : ReplayTree) :=
  Σ a : Fin (decodedMenu g tree).length, Fin ((decodedMenu g tree).get a).length

def MenuAction.action {g : Geometry} {tree : ReplayTree} (b : MenuAction g tree) : Action :=
  ((decodedMenu g tree).get b.1).get b.2

def menuActionWeight (g : Geometry) (tree : ReplayTree)
    (a : Fin (decodedMenu g tree).length) (b : MenuAction g tree) : ℚ :=
  if b.1 = a then b.action.weight else 0

noncomputable def actionBudgetExcess (g : Geometry) (profile : List ℝ)
    (a : Action) (i : Fin 3) : ℝ :=
  mixtureExcess 1 g.budgets
    (replayActionCosts g.sizes g.sizes g.c g.v a.depth a.owners a.a a.k g.xi profile) i

private theorem menu_actions_valid (g : Geometry) (tree : ReplayTree) (actions : List Action)
    (hm : actions ∈ decodedMenu g tree) : actions ≠ [] ∧ ∀ a ∈ actions, validAction g a := by
  obtain ⟨node,_,ha⟩ := List.mem_filterMap.mp hm
  cases he : leafActions g node with
  | error err => simp [he, Except.toOption] at ha
  | ok row =>
    have eq : row = actions := Option.some.inj (by simpa [he, Except.toOption] using ha)
    subst actions
    exact leafActions_guards g node row he

theorem menuActionWeight_nonneg (g : Geometry) (tree : ReplayTree)
    (a : Fin (decodedMenu g tree).length) (b : MenuAction g tree) :
    0 ≤ menuActionWeight g tree a b := by
  have hr := (menu_actions_valid g tree _ (List.get_mem _ b.1)).2 _ (List.get_mem _ b.2)
  have hw : 0 < b.action.weight := hr.2.2.1
  unfold menuActionWeight
  split <;> simp [hw.le]

theorem menuActionWeight_total_pos (g : Geometry) (tree : ReplayTree)
    (a : Fin (decodedMenu g tree).length) : 0 < ∑ b, menuActionWeight g tree a b := by
  let row := (decodedMenu g tree).get a
  have hvalid := menu_actions_valid g tree row (List.get_mem _ a)
  let _ : Nonempty (Fin row.length) := Fin.pos_iff_nonempty.mp (List.length_pos_iff.mpr hvalid.1)
  rw [Fintype.sum_sigma, Finset.sum_eq_single a]
  · simp only [menuActionWeight, ↓reduceIte]
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro j _
    exact (hvalid.2 (row.get j) (List.get_mem _ j)).2.2.1
  · intro b _ hne
    simp [menuActionWeight,hne]
  · simp

private theorem mixtureExcess_get (weight : ℚ) (budgets : List ℚ) (costs : List ℝ)
    (i : Fin 3) (hc : i.val < costs.length) (hb : i.val < budgets.length) :
    mixtureExcess weight budgets costs i = costs[i.val]?.getD 0 -
      ((weight : ℝ) * (budgets[i.val] : ℝ)) := by
  simp only [mixtureExcess, budgetExcess, List.getElem?_map, List.zip, List.getElem?_zipWith,
    List.getElem?_eq_getElem hc, List.getElem?_eq_getElem hb, Option.map_some, Option.getD_some,
    Rat.cast_mul]

theorem decodedMixtureExcess_eq_action_sum (g : Geometry) (tree : ReplayTree)
    (hbudgets : g.budgets.length = 3) (profile : List ℝ)
    (a : Fin (decodedMenu g tree).length) (i : Fin 3) :
    decodedMixtureExcess g tree profile a i =
      ∑ b : MenuAction g tree, (menuActionWeight g tree a b : ℝ)*actionBudgetExcess g profile b.action i := by
  classical
  let row := (decodedMenu g tree).get a
  let costs (act : Action) := replayActionCosts g.sizes g.sizes g.c g.v act.depth act.owners act.a act.k g.xi profile
  let entries := row.map fun act => (act.weight, costs act)
  have hlen (act : Action) : (costs act).length = 3 := by simp [costs, replayActionCosts]
  obtain ⟨hwidth,hcoord⟩ := mixCosts_coordinates entries (by
    intro item hmem
    obtain ⟨act,_,rfl⟩ := List.mem_map.mp hmem
    exact hlen act)
  have hb : i.val < g.budgets.length := by rw [hbudgets]; exact i.isLt
  have hw : i.val < (mixCosts entries).length := by rw [hwidth]; exact i.isLt
  have hex (act : Action) : actionBudgetExcess g profile act i =
      (costs act)[i.val]?.getD 0 - (g.budgets[i.val] : ℝ) := by
    have hi : i.val < (costs act).length := by rw [hlen]; exact i.isLt
    change mixtureExcess 1 g.budgets (costs act) i = _
    rw [mixtureExcess_get _ _ _ _ hi hb, Rat.cast_one, one_mul]
  have hsum : decodedMixtureExcess g tree profile a i =
      ∑ j : Fin row.length, (row.get j).weight * actionBudgetExcess g profile (row.get j) i := by
    change mixtureExcess (row.map Action.weight).sum g.budgets (mixCosts entries) i = _
    rw [mixtureExcess_get _ _ _ _ hw hb, hcoord i]
    simp only [entries, List.map_map, Function.comp_def, ← Fin.sum_univ_fun_getElem,
      List.get_eq_getElem, hex, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Rat.cast_sum]
  rw [hsum, Fintype.sum_sigma, Finset.sum_eq_single a]
  · simp [menuActionWeight, MenuAction.action, row]
  · intro b _ hne
    simp [menuActionWeight,hne]
  · simp

theorem continuous_decodedMixtureExcess (g : Geometry) (tree : ReplayTree) (n : ℕ)
    (a : Fin (decodedMenu g tree).length) (i : Fin 3) :
    Continuous (fun x : Fin n → ℝ => decodedMixtureExcess g tree (List.ofFn x) a i) := by
  let actions := (decodedMenu g tree).get a
  obtain ⟨hlen,hcont⟩ := mixCosts_continuous g actions n
  have hi (x : Fin n → ℝ) :
      i.val < (actionMixtureCosts g ((decodedMenu g tree).get a) (List.ofFn x)).length := by
    change i.val < (actionMixtureCosts g actions (List.ofFn x)).length
    rw [hlen]
    exact i.isLt
  cases hbudget : g.budgets[i.val]? with
  | none =>
    have heq (x : Fin n → ℝ) : decodedMixtureExcess g tree (List.ofFn x) a i = 0 := by
      simp only [decodedMixtureExcess, mixtureExcess, budgetExcess,
        List.getElem?_map, List.zip, List.getElem?_zipWith, List.getElem?_eq_getElem (hi x),
        hbudget, Option.map_none, Option.getD_none]
    simp only [heq]
    exact continuous_const
  | some b =>
    have heq (x : Fin n → ℝ) : decodedMixtureExcess g tree (List.ofFn x) a i =
        (actionMixtureCosts g actions (List.ofFn x))[i.val]?.getD 0 -
          (((actions.map Action.weight).sum*b : ℚ) : ℝ) := by
      simp only [decodedMixtureExcess, mixtureExcess, budgetExcess, actions,
        List.getElem?_map, List.zip, List.getElem?_zipWith, List.getElem?_eq_getElem (hi x),
        hbudget, Option.map_some, Option.getD_some]
    simp only [heq]
    exact (hcont i).sub continuous_const

/-- On a compact family of feasible profiles with continuous costs, typed
certificate acceptance gives one denominator for all mixtures. -/
theorem checkDecoded_uniform_grid {X : Type*} [TopologicalSpace X]
    (g : Geometry) (tree : ReplayTree) (accepted : checkDecoded g tree = true)
    (profiles : Set X) (compact : IsCompact profiles) (hne : profiles.Nonempty)
    (profile : X → List ℝ)
    (valid : ∀ x ∈ profiles, List.Forall₂ (fun (c : ℚ) r => 0 ≤ r ∧ r ≤ (c : ℝ)) g.sizes (profile x))
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (mass : ∀ x ∈ profiles, (profile x).sum = (g.v : ℝ))
    (cont : ∀ a i, ContinuousOn (fun x => decodedMixtureExcess g tree (profile x) a i) profiles) :
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ profiles, ∃ q : Fin (decodedMenu g tree).length → ℤ,
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = D) ∧
        ∀ i, (∑ a, (q a : ℝ)/D * decodedMixtureExcess g tree (profile x) a i) ≤ 0 := by
  let factor (i : Fin 3) : ℝ := (listPrice [1,1,1/1000] i : ℚ)
  let cost (x : X) (a : Fin (decodedMenu g tree).length) (i : Fin 3) :=
    factor i * decodedMixtureExcess g tree (profile x) a i
  have hprice (x : X) (hx : x ∈ profiles) (p : Fin 3 → ℝ) (hp : p ∈ stdSimplex ℝ (Fin 3)) :
      ∃ a, (∑ i, p i * cost x a i) < 0 := by
    obtain ⟨actions, hmem, hlt⟩ := checkDecoded_sound g tree accepted (profile x)
      (valid x hx) hc hxi hs (mass x hx) p hp.1 hp.2
    change actions ∈ decodedMenu g tree at hmem
    obtain ⟨a, rfl⟩ := List.get_of_mem hmem
    rw [priceFunctional_eq_sum] at hlt
    exact ⟨a,hlt⟩
  let _ : Nonempty (Fin (decodedMenu g tree).length) := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨a,_⟩ := hprice x hx _ (single_mem_stdSimplex ℝ (0 : Fin 3))
    exact ⟨a⟩
  obtain ⟨D,hD,grid⟩ := strict_prices_imply_uniform_grid profiles compact hne cost
    (fun a i => continuousOn_const.mul (cont a i)) hprice
  refine ⟨D,hD,?_⟩
  intro x hx
  obtain ⟨q,hn,hsum,hcost⟩ := grid x hx
  refine ⟨q,hn,hsum,?_⟩
  intro i
  have hpos : 0 < factor i := by fin_cases i <;> norm_num [factor, listPrice]
  apply nonpos_of_mul_nonpos_left _ hpos
  rw [Finset.sum_mul]
  exact (Finset.sum_congr rfl (fun a _ => by unfold cost; ring)).le.trans (hcost i)

/-- The fixed-dimensional shell box with the prescribed total mass is the
compact profile domain needed by the uniform grid theorem. -/
theorem checkDecoded_shell_grid (g : Geometry) (tree : ReplayTree)
    (accepted : checkDecoded g tree = true)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (nonnegative : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
    (hv : 0 ≤ g.v) (hv' : g.v ≤ 1) :
    let profiles := cappedProfiles (fun i : Fin g.sizes.length => (g.sizes.get i : ℝ)) (g.v : ℝ)
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ profiles, ∃ q : Fin (decodedMenu g tree).length → ℤ,
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = D) ∧
        ∀ i, (∑ a, (q a : ℝ)/D * decodedMixtureExcess g tree (List.ofFn x) a i) ≤ 0 := by
  let caps (i : Fin g.sizes.length) : ℝ := (g.sizes.get i : ℚ)
  have hsum : ∑ i, caps i = 1 := by
    unfold caps
    rw [← Rat.cast_sum, ← List.sum_ofFn, List.ofFn_get, hs, Rat.cast_one]
  have hne := cappedProfiles_nonempty caps (g.v : ℝ)
    (fun i => Rat.cast_nonneg.mpr (nonnegative i)) hsum (by exact_mod_cast hv) (by exact_mod_cast hv')
  refine checkDecoded_uniform_grid g tree accepted _ (isCompact_cappedProfiles caps _) hne
    List.ofFn ?_ hc hxi hs ?_ (fun a i => (continuous_decodedMixtureExcess g tree _ a i).continuousOn)
  · intro x hx
    apply List.forall₂_iff_get.mpr
    refine ⟨List.length_ofFn.symm, ?_⟩
    intro j hj hj'
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    exact ⟨hx.1.1 ⟨j,hj⟩, hx.1.2 ⟨j,hj⟩⟩
  · intro x hx
    rw [List.sum_ofFn]
    exact hx.2

/-- Accepted price data supplies action budgets and realizable quotas for
every shell profile using the same, arbitrarily large fixed part count. -/
theorem checkDecoded_shell_assignment (g : Geometry) (tree : ReplayTree)
    (accepted : checkDecoded g tree = true) (hbudgets : g.budgets.length = 3)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (nonnegative : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
    (hv : 0 ≤ g.v) (hv' : g.v ≤ 1) (minParts : ℕ) :
    let profiles := cappedProfiles (fun i : Fin g.sizes.length => (g.sizes.get i : ℝ)) (g.v : ℝ)
    let H := Fintype.card (MenuAction g tree)
    let decode := (Fintype.equivFin (MenuAction g tree)).symm
    ∃ F : ℕ, 0 < F ∧ minParts ≤ F ∧ ∀ x ∈ profiles, ∃ quota : Fin H → ℕ,
      (∑ b, quota b = F) ∧
      (∀ i, (∑ b, (quota b : ℝ)/F*actionBudgetExcess g (List.ofFn x) (decode b).action i) ≤ 0) ∧
      ∀ (dim : ℕ) (counts : Fin F → Fin dim → ℚ) (unit : Fin dim) (B : ℚ),
        (∀ f, counts f unit = 1) → 0 ≤ B → (∀ f j, |counts f j| ≤ B) →
        ∃ a, chooseAssignment counts (fun b => (quota b : ℚ)/F) quota B = some a := by
  classical
  let decode := (Fintype.equivFin (MenuAction g tree)).symm
  let weight (a : Fin (decodedMenu g tree).length) (b : Fin (Fintype.card (MenuAction g tree))) :=
    menuActionWeight g tree a (decode b)
  obtain ⟨D,hD,grid⟩ := checkDecoded_shell_grid g tree accepted hc hxi hs nonnegative hv hv'
  have hweight (a : Fin (decodedMenu g tree).length) : 0 < ∑ b, weight a b := by
    exact (decode.sum_comp (menuActionWeight g tree a)).symm ▸ menuActionWeight_total_pos g tree a
  obtain ⟨F,hF,hsize,assign⟩ := uniform_assignment_for_rational_menu (I := Fin 3)
    _ D minParts hD weight (fun a b => menuActionWeight_nonneg g tree a (decode b)) hweight
  refine ⟨F,hF,hsize,?_⟩
  intro x hx
  obtain ⟨q,hq,hsum,hex⟩ := grid x hx
  let qn (a : Fin (decodedMenu g tree).length) := (q a).toNat
  have hqn (a : Fin (decodedMenu g tree).length) : (qn a : ℤ) = q a := Int.toNat_of_nonneg (hq a)
  have hqsum : ∑ a, qn a = D := by
    have hh : ((∑ a, qn a : ℕ) : ℤ) = (D : ℤ) := by
      rw [Nat.cast_sum]
      simpa only [hqn] using hsum
    exact_mod_cast hh
  obtain ⟨quota,hquota,hcost,hsearch⟩ := assign qn hqsum
  refine ⟨quota,hquota,?_,hsearch⟩
  apply hcost (fun b => actionBudgetExcess g (List.ofFn x) (decode b).action)
  intro i
  have he (a : Fin (decodedMenu g tree).length) :
      (∑ b, (weight a b : ℝ)*actionBudgetExcess g (List.ofFn x) (decode b).action i) =
        decodedMixtureExcess g tree (List.ofFn x) a i := by
    rw [decodedMixtureExcess_eq_action_sum g tree hbudgets]
    exact decode.sum_comp (fun b => (menuActionWeight g tree a b : ℝ)*
      actionBudgetExcess g (List.ofFn x) b.action i)
  simp only [he]
  have hcast (a : Fin (decodedMenu g tree).length) : (qn a : ℝ) = (q a : ℝ) := by exact_mod_cast hqn a
  simp only [hcast]
  have hr := hex i
  simp only [div_mul_eq_mul_div, ← Finset.sum_div] at hr
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  simpa only [zero_mul] using (div_le_iff₀ hD').mp hr

private theorem continuous_actionBudgetExcess (g : Geometry) (n : ℕ)
    (a : Action) (i : Fin 3) :
    Continuous (fun x : Fin n → ℝ => actionBudgetExcess g (List.ofFn x) a i) := by
  let cost (x : Fin n → ℝ) :=
    replayActionCosts g.sizes g.sizes g.c g.v a.depth a.owners a.a a.k g.xi (List.ofFn x)
  have hi (x) : i.val < (cost x).length := by simpa [cost, replayActionCosts] using i.isLt
  dsimp only [cost] at hi
  cases h : g.budgets[i.val]? with
  | none =>
    have he (x : Fin n → ℝ) : actionBudgetExcess g (List.ofFn x) a i = 0 := by
      simp only [actionBudgetExcess, mixtureExcess, budgetExcess, List.getElem?_map, List.zip,
        List.getElem?_zipWith, List.getElem?_eq_getElem (hi x), h, Option.map_none, Option.getD_none]
    simp only [he]
    exact continuous_const
  | some b =>
    have he (x : Fin n → ℝ) : actionBudgetExcess g (List.ofFn x) a i =
        (cost x)[i.val]?.getD 0 - (b : ℝ) := by
      simp only [actionBudgetExcess, mixtureExcess, budgetExcess, List.getElem?_map, List.zip,
        List.getElem?_zipWith, List.getElem?_eq_getElem (hi x), h, Option.map_some, Option.getD_some, cost,
        one_mul]
    simp only [he, cost]
    exact (continuous_replayActionCosts n g.sizes g.sizes g.c g.v a.depth a.owners a.a a.k g.xi
      i.val).sub continuous_const

/-- One sufficiently large fixed part count transfers the accepted price
budgets to the actual action-specific means of the integral assignment.
The profile projection can discard bookkeeping coordinates. -/
theorem checkDecoded_assigned_cost_allowance (g : Geometry) (tree : ReplayTree)
    (accepted : checkDecoded g tree = true) (hbudgets : g.budgets.length = 3)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (nonnegative : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
    (hv : 0 ≤ g.v) (hv' : g.v ≤ 1)
    {dim : ℕ} (unit : Fin dim) (B : ℚ) (hB : 0 ≤ B)
    (domain : Set (Fin dim → ℝ)) (hcompact : IsCompact domain)
    (project : (Fin dim → ℝ) → (Fin g.sizes.length → ℝ)) (hproject : Continuous project)
    (ε : ℝ) (hε : 0 < ε) :
    let H := Fintype.card (MenuAction g tree)
    let decode := (Fintype.equivFin (MenuAction g tree)).symm
    ∃ F : ℕ, 0 < F ∧ ∀ (counts : Fin F → Fin dim → ℚ),
      (∀ f, counts f unit = 1) → (∀ f d, |counts f d| ≤ B) →
      meanPartCounts counts ∈ domain →
      project (meanPartCounts counts) ∈ cappedProfiles
        (fun i : Fin g.sizes.length => (g.sizes.get i : ℝ)) (g.v : ℝ) →
      (∀ (quota : Fin H → ℕ) (assign : Fin F → Fin H),
        assignmentOK counts (fun a => (quota a : ℚ)/F) quota B assign →
        ∀ a, actionPartCounts counts quota assign a ∈ domain) →
      ∃ (quota : Fin H → ℕ) (assign : Fin F → Fin H),
        (∑ a, quota a = F) ∧
        chooseAssignment counts (fun a => (quota a : ℚ)/F) quota B = some assign ∧
        ∀ i, (∑ a, (quota a : ℝ)/F *
          actionBudgetExcess g (List.ofFn (project (actionPartCounts counts quota assign a)))
            (decode a).action i) ≤ ε := by
  dsimp only
  let H := Fintype.card (MenuAction g tree)
  let decode := (Fintype.equivFin (MenuAction g tree)).symm
  let cost (x : Fin dim → ℝ) (a : Fin H) (i : Fin 3) :=
    actionBudgetExcess g (List.ofFn (project x)) (decode a).action i
  obtain ⟨ρ, hρ, hdiscrepancy⟩ := assignment_cost_allowance domain hcompact cost
    (fun a i => (continuous_actionBudgetExcess g _ (decode a).action i).comp hproject) ε hε
  obtain ⟨minParts, hparts⟩ := exists_nat_gt ((H*dim : ℝ)*B/ρ)
  obtain ⟨F, hF, hFmin, hpolicy⟩ := checkDecoded_shell_assignment g tree accepted hbudgets
    hc hxi hs nonnegative hv hv' minParts
  refine ⟨F, hF, ?_⟩
  intro counts hunit hcounts hmean hfeasible hdomain
  obtain ⟨quota, hquota, hbudget, hassign⟩ := hpolicy _ hfeasible
  obtain ⟨assign, hfind⟩ := hassign dim counts unit B hunit hB hcounts
  have hok := chooseAssignment_sound counts _ quota B assign hfind
  have hscale : (H*dim : ℝ)*B/F < ρ := by
    apply (div_lt_iff₀ (by exact_mod_cast hF)).mpr
    have hFReal : (minParts : ℝ) ≤ F := by exact_mod_cast hFmin
    have hh := (div_lt_iff₀ hρ).mp (hparts.trans_le hFReal)
    simpa only [mul_comm ρ] using hh
  refine ⟨quota, assign, hquota, hfind, fun i => ?_⟩
  have ha := hdiscrepancy F hF counts quota B assign hB hscale hquota hok hmean
    (hdomain quota assign hok) i
  exact ha.trans (add_le_of_nonpos_left (hbudget i))

/-- A nearby feasible profile supplies quotas for the actual counts.
Both the geometric assignment error and the profile repair are charged
to the same fixed cost allowance. -/
theorem checkDecoded_nearby_assignment (g : Geometry) (tree : ReplayTree)
    (accepted : checkDecoded g tree = true) (hbudgets : g.budgets.length = 3)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (nonnegative : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
    (hv : 0 ≤ g.v) (hv' : g.v ≤ 1)
    {dim : ℕ} (unit : Fin dim) (B : ℚ) (hB : 0 ≤ B)
    (domain : Set (Fin dim → ℝ)) (hcompact : IsCompact domain)
    (project : (Fin dim → ℝ) → (Fin g.sizes.length → ℝ)) (hproject : Continuous project)
    (ε : ℝ) (hε : 0 < ε) :
    let H := Fintype.card (MenuAction g tree)
    let decode := (Fintype.equivFin (MenuAction g tree)).symm
    ∃ F : ℕ, 0 < F ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ (counts : Fin F → Fin dim → ℚ),
      (∀ f, counts f unit = 1) → (∀ f d, |counts f d| ≤ B) →
      meanPartCounts counts ∈ domain →
      ∀ ideal ∈ domain, (∀ d, |meanPartCounts counts d - ideal d| < ρ) →
      project ideal ∈ cappedProfiles
        (fun i : Fin g.sizes.length => (g.sizes.get i : ℝ)) (g.v : ℝ) →
      (∀ (quota : Fin H → ℕ) (assign : Fin F → Fin H),
        assignmentOK counts (fun a => (quota a : ℚ)/F) quota B assign →
        ∀ a, actionPartCounts counts quota assign a ∈ domain) →
      ∃ (quota : Fin H → ℕ) (assign : Fin F → Fin H),
        (∑ a, quota a = F) ∧
        chooseAssignment counts (fun a => (quota a : ℚ)/F) quota B = some assign ∧
        ∀ i, (∑ a, (quota a : ℝ)/F *
          actionBudgetExcess g (List.ofFn (project (actionPartCounts counts quota assign a)))
            (decode a).action i) ≤ ε := by
  dsimp only
  let H := Fintype.card (MenuAction g tree)
  let decode := (Fintype.equivFin (MenuAction g tree)).symm
  let cost (x : Fin dim → ℝ) (a : Fin H) (i : Fin 3) :=
    actionBudgetExcess g (List.ofFn (project x)) (decode a).action i
  obtain ⟨δ, hδ, hdiscrepancy⟩ := weighted_action_cost_discrepancy domain hcompact cost
    (fun a i => (continuous_actionBudgetExcess g _ (decode a).action i).comp hproject) ε hε
  let ρ := δ/4
  have hρ : 0 < ρ := by positivity
  obtain ⟨minParts, hparts⟩ := exists_nat_gt ((H*dim : ℝ)*B/ρ)
  obtain ⟨F, hF, hFmin, hpolicy⟩ := checkDecoded_shell_assignment g tree accepted hbudgets
    hc hxi hs nonnegative hv hv' minParts
  refine ⟨F, hF, ρ, hρ, ?_⟩
  intro counts hunit hcounts _ ideal hideal hnear hfeasible hdomain
  obtain ⟨quota, hquota, hbudget, hassign⟩ := hpolicy _ hfeasible
  obtain ⟨assign, hfind⟩ := hassign dim counts unit B hunit hB hcounts
  have hok := chooseAssignment_sound counts _ quota B assign hfind
  have hscale : (H*dim : ℝ)*B/F < ρ := by
    apply (div_lt_iff₀ (by exact_mod_cast hF)).mpr
    have hFReal : (minParts : ℝ) ≤ F := by exact_mod_cast hFmin
    have hh := (div_lt_iff₀ hρ).mp (hparts.trans_le hFReal)
    simpa only [mul_comm ρ] using hh
  let weight (a : Fin H) : ℝ := (quota a : ℝ)/F
  have hn (a) : 0 ≤ weight a := by dsimp [weight]; positivity
  have hsW : ∑ a, weight a = 1 := by
    have hh : (∑ a, (quota a : ℝ)) = (F : ℝ) := by exact_mod_cast hquota
    change (∑ a : Fin H, (quota a : ℝ)/F) = 1
    rw [← Finset.sum_div, hh]
    exact div_self (by exact_mod_cast hF.ne')
  have herr (a : Fin H) (d : Fin dim) :
      |weight a * (actionPartCounts counts quota assign a d - ideal d)| < δ/2 := by
    have h₁ := (assignmentOK_weighted_discrepancy hF counts quota B hB assign hok a d).trans_lt hscale
    have hle : weight a ≤ 1 :=
      hsW ▸ Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ a)
    have h₂ : |weight a * (meanPartCounts counts d - ideal d)| < ρ := by
      rw [abs_mul, abs_of_nonneg (hn a)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans_lt (hnear d)
    have h := abs_add_le
      (weight a * (actionPartCounts counts quota assign a d - meanPartCounts counts d))
      (weight a * (meanPartCounts counts d - ideal d))
    rw [← mul_add, sub_add_sub_cancel] at h
    linarith only [h, h₁, h₂, show ρ = δ/4 from rfl]
  refine ⟨quota, assign, hquota, hfind, fun i => ?_⟩
  have ha := (abs_le.mp (hdiscrepancy ideal hideal (actionPartCounts counts quota assign)
    (hdomain quota assign hok) weight hn hsW herr i)).2
  have hb := hbudget i
  change (∑ a, weight a * cost ideal a i) ≤ 0 at hb
  change (∑ a, weight a * cost (actionPartCounts counts quota assign a) a i) ≤ ε
  linarith only [ha, hb]

/-- Bounded part counts give the compact domain automatically. Only
the projected overall shell profile needs a separate feasibility proof. -/
theorem checkDecoded_bounded_assignment (g : Geometry) (tree : ReplayTree)
    (accepted : checkDecoded g tree = true) (hbudgets : g.budgets.length = 3)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (nonnegative : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
    (hv : 0 ≤ g.v) (hv' : g.v ≤ 1)
    {dim : ℕ} (unit : Fin dim) (B : ℚ) (hB : 0 ≤ B)
    (project : (Fin dim → ℝ) → (Fin g.sizes.length → ℝ)) (hproject : Continuous project)
    (ε : ℝ) (hε : 0 < ε) :
    let H := Fintype.card (MenuAction g tree)
    let decode := (Fintype.equivFin (MenuAction g tree)).symm
    ∃ F : ℕ, 0 < F ∧ ∀ (counts : Fin F → Fin dim → ℚ),
      (∀ f, counts f unit = 1) → (∀ f d, |counts f d| ≤ B) →
      project (meanPartCounts counts) ∈ cappedProfiles
        (fun i : Fin g.sizes.length => (g.sizes.get i : ℝ)) (g.v : ℝ) →
      ∃ (quota : Fin H → ℕ) (assign : Fin F → Fin H),
        (∑ a, quota a = F) ∧
        chooseAssignment counts (fun a => (quota a : ℚ)/F) quota B = some assign ∧
        ∀ i, (∑ a, (quota a : ℝ)/F *
          actionBudgetExcess g (List.ofFn (project (actionPartCounts counts quota assign a)))
            (decode a).action i) ≤ ε := by
  dsimp only
  obtain ⟨F, hF, hpolicy⟩ := checkDecoded_assigned_cost_allowance g tree accepted hbudgets
    hc hxi hs nonnegative hv hv' unit B hB (Set.Icc (fun _ => -(B : ℝ)) (fun _ => (B : ℝ)))
    isCompact_Icc project hproject ε hε
  refine ⟨F, hF, ?_⟩
  intro counts hunit hcounts hfeasible
  exact hpolicy counts hunit hcounts (meanPartCounts_mem_box hF counts B hcounts) hfeasible
    (fun quota assign hok a => actionPartCounts_mem_box hF counts quota B hcounts assign hok a)

theorem replayDecoded_sound (g : Geometry) (tree : ReplayTree) (summary : Summary)
    (accepted : replayDecoded g tree = .ok summary)
    (profile : List ℝ)
    (valid : List.Forall₂ (fun (c : ℚ) x => 0 ≤ x ∧ x ≤ (c : ℝ)) g.sizes profile)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (hprofile : profile.sum = (g.v : ℝ)) (price : Fin 3 → ℝ)
    (hn : ∀ i, 0 ≤ price i) (hp : (∑ i, price i) = 1) :
    ∃ actions ∈ decodedMenu g tree, priceFunctional (actions.map Action.weight).sum g.budgets
      (actionMixtureCosts g actions profile) price < 0 := by
  cases hw : walk false g tree rootPolygon {} with
  | error err => simp [replayDecoded, hw, Except.map] at accepted
  | ok result =>
    exact walk_priced_sound g tree result hw profile valid hc hxi hs hprofile price hn hp

private def replayWith (clipOnly : Bool) (decrease : ℚ) (witness : Json) : Except String Summary := do
  let (g, tree) ← decodeReplay decrease witness
  if clipOnly then return (← walk true g tree rootPolygon {}).1
  else replayDecoded g tree

/-- Check the price certificate directly at tightened startup and read budgets. -/
def replayAtBudgetDecrease (decrease : ℚ) : Json → Except String Summary :=
  replayWith false decrease

def replay : Json → Except String Summary := replayAtBudgetDecrease 0

def replayClipCoverage : Json → Except String Summary := replayWith true 0

/-- Conditional on successful exact replay, each normalized nonnegative price
admits a certified action mixture with strictly negative real priced excess. -/
theorem replay_sound (witness : Json) (decrease : ℚ) (summary : Summary) (g : Geometry)
    (menu : List (List Action)) (hmenu : witnessMenu witness decrease = .ok menu)
    (accepted : replayAtBudgetDecrease decrease witness = .ok summary)
    (decoded : witnessGeometry witness decrease = .ok g)
    (profile : List ℝ)
    (valid : List.Forall₂ (fun (c : ℚ) x => 0 ≤ x ∧ x ≤ (c : ℝ)) g.sizes profile)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (hprofile : profile.sum = (g.v : ℝ)) (price : Fin 3 → ℝ)
    (hn : ∀ i, 0 ≤ price i) (hp : (∑ i, price i) = 1) :
    ∃ actions ∈ menu, priceFunctional (actions.map Action.weight).sum g.budgets
      (actionMixtureCosts g actions profile) price < 0 := by
  cases he : decodeReplay decrease witness with
  | error err => simp [witnessGeometry, he, Except.map] at decoded
  | ok input =>
    obtain ⟨geometry, tree⟩ := input
    have hg : geometry = g := by
      exact Except.ok.inj (ε := String) (by simpa [witnessGeometry, he, Except.map] using decoded)
    subst g
    have hm : leafMenu geometry tree = menu := by
      exact Except.ok.inj (ε := String) (by simpa [witnessMenu, he, Except.map] using hmenu)
    subst menu
    cases hw : walk false geometry tree rootPolygon {} with
    | error err => simp [replayAtBudgetDecrease, replayWith, replayDecoded, he, hw, Bind.bind, Except.bind, Except.map] at accepted
    | ok result =>
      exact walk_priced_sound geometry tree result hw profile valid hc hxi hs
        hprofile price hn hp

/-- Exact replay acceptance certifies a convex combination of finitely many
witness mixtures whose excess is nonpositive in all three budgets. -/
theorem replay_mixture_budget (witness : Json) (decrease : ℚ) (summary : Summary) (g : Geometry)
    (menu : List (List Action)) (hmenu : witnessMenu witness decrease = .ok menu)
    (accepted : replayAtBudgetDecrease decrease witness = .ok summary)
    (decoded : witnessGeometry witness decrease = .ok g)
    (profile : List ℝ)
    (valid : List.Forall₂ (fun (c : ℚ) x => 0 ≤ x ∧ x ≤ (c : ℝ)) g.sizes profile)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (hprofile : profile.sum = (g.v : ℝ)) :
    ∃ (J : Type) (_ : Fintype J) (weight : J → ℝ) (actions : J → Fin menu.length),
      (∀ j, 0 ≤ weight j) ∧ ∑ j, weight j = 1 ∧
      ∀ i, (∑ j, weight j *
        mixtureExcess ((menu.get (actions j)).map Action.weight).sum g.budgets
          (actionMixtureCosts g (menu.get (actions j)) profile) i) ≤ 0 := by
  let excess (j : Fin menu.length) :=
    mixtureExcess ((menu.get j).map Action.weight).sum g.budgets
      (actionMixtureCosts g (menu.get j) profile)
  let scaled (j : Fin menu.length) (i : Fin 3) :=
    (listPrice [1,1,1/1000] i : ℝ) * excess j i
  have hpriced (price : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ price i)
      (hpsum : ∑ i, price i = 1) :
      ∃ j, (∑ i, price i * scaled j i) ≤ 0 := by
    obtain ⟨actions, hm, hh⟩ := replay_sound witness decrease summary g menu hmenu accepted decoded
      profile valid hc hxi hs hprofile price hp hpsum
    obtain ⟨j, rfl⟩ := List.get_of_mem hm
    rw [priceFunctional_eq_sum] at hh
    exact ⟨j, hh.le⟩
  have hnonempty : Nonempty (Fin menu.length) := by
    obtain ⟨j,_⟩ := hpriced (fun _ => 1/3) (fun _ => by norm_num)
      (by norm_num [Fin.sum_univ_three])
    exact ⟨j⟩
  obtain ⟨J, inst, weight, actions, hn, hsum, hcost⟩ :=
    prices_imply_mixture scaled hpriced hnonempty
  let _ : Fintype J := inst
  refine ⟨J, inst, weight, actions, hn, hsum, ?_⟩
  intro i
  have hpos : (0 : ℝ) < (listPrice [1,1,1/1000] i : ℚ) := by
    fin_cases i <;> norm_num [listPrice]
  change (∑ j, weight j * excess (actions j) i) ≤ 0
  apply nonpos_of_mul_nonpos_left _ hpos
  rw [Finset.sum_mul]
  exact (Finset.sum_congr rfl (fun j _ => by unfold scaled; ring)).le.trans (hcost i)

end APSP.PriceCertificate.PriceTreeReplay

def main (args : List String) : IO Unit := do
  let (path, replay) ← match args with
    | [path] => pure (path, APSP.PriceCertificate.PriceTreeReplay.replay)
    | ["--clip-only", path] => pure (path, APSP.PriceCertificate.PriceTreeReplay.replayClipCoverage)
    | ["--decrease", amount, path] =>
      match APSP.PriceCertificate.PriceTreeReplay.rat (.str amount) with
      | .ok value => pure (path, APSP.PriceCertificate.PriceTreeReplay.replayAtBudgetDecrease value)
      | .error err => throw (IO.userError err)
    | _ => throw (IO.userError "usage: PriceTreeReplay [--clip-only | --decrease RATIONAL] WITNESS.json")
  let raw ← IO.FS.readFile path
  match Lean.Json.parse raw >>= replay with
  | .ok report => IO.println (repr report)
  | .error err => throw (IO.userError err)

end

/-! ### merged from `BudgetHeadroom` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open Filter
open ActionReplay (logInterval logInterval_sound_pos)

/-- Reserve one rational grid unit below the computed headroom. -/
def budgetDecrease (headroom : ℚ) : ℚ :=
  (max 0 (⌊headroom * 10^14⌋ - 1) : ℤ) / (10^14 : ℚ)

theorem budgetDecrease_lt (headroom : ℚ) (h : 0 < headroom) :
    budgetDecrease headroom < headroom := by
  unfold budgetDecrease
  apply (div_lt_iff₀ (by norm_num)).2
  by_cases hh : 0 ≤ ⌊headroom * 10^14⌋ - 1
  · rw [max_eq_right hh, Int.cast_sub, Int.cast_one]
    have bound := Int.floor_le (headroom * (10^14 : ℚ))
    linarith
  · rw [max_eq_left (le_of_not_ge hh), Int.cast_zero]
    positivity

/-- With positive sensitivity, the strict certificate margin is preserved
when both priced budgets decrease by less than their common headroom. -/
theorem tightened_excess {excess sensitivity headroom decrease : ℝ}
    (hs : 0 < sensitivity) (hr : headroom ≤ -excess/sensitivity)
    (hd : decrease < headroom) : excess + sensitivity*decrease < 0 := by
  have h := (lt_div_iff₀ hs).mp (hd.trans_le hr)
  linarith only [h, mul_comm sensitivity decrease]

theorem tightened_excess_zero_sensitivity {excess decrease : ℝ}
    (hexcess : excess < 0) : excess + 0*decrease < 0 := by
  simpa using hexcess

/-- Startup and reads both inherit the same added saving after the two
budgets are lowered. The exact high gain can only improve startup. -/
theorem charged_final_savings (e b gain gainLower reference reserve eps eta tau decrease : ℝ)
    (he : 0 ≤ e) (lower : gainLower ≤ gain) :
    let delta := 3-reference+reserve
    let startupBudget := gainLower-delta/e-decrease
    let readBudget := (b-delta)/e-decrease
    e ≠ 0 →
    delta + e*(decrease-eps)-eta-tau ≤ e*(gain-startupBudget-eps)-eta-tau ∧
    b-e*(readBudget+eps)-eta-tau = delta + e*(decrease-eps)-eta-tau := by
  dsimp only
  intro hn
  constructor
  · have cancel : e * ((3-reference+reserve)/e) = 3-reference+reserve := by field_simp
    nlinarith only [cancel, mul_le_mul_of_nonneg_left lower he]
  · field_simp
    ring

/-- A rational threshold sufficient for the final startup and read savings of
the saved endpoint, with the stated balance, prime-pool and overhead charges. -/
theorem savedEndpoint_savings (decrease : ℝ) (h : (20342514 : ℝ)/10^15 ≤ decrease) :
    3 - (299135195 : ℝ)/10^8 + 3/10^10 +
      (8920555190270674 / 10^17 : ℝ)*(decrease - 1/10^10) -
      (4460277595135337 / 10^17 : ℝ)/10^12 - 1/10^13 >
      3 - (29913519478954 : ℝ)/10^13 + 1/10^12 := by
  linarith only [h]

/-- This single exact comparison on the replay output suffices for the
rounded decrease required by the saved endpoint. -/
theorem savedEndpoint_headroom (headroom : ℚ) (h : (2034253 : ℚ)/10^14 ≤ headroom) :
    (20342514 : ℚ)/10^15 ≤ budgetDecrease headroom := by
  have hmul : (2034253 : ℚ) ≤ headroom * 10^14 := by linarith
  have hfloor : (2034253 : ℤ) ≤ ⌊headroom * 10^14⌋ := by
    exact Int.le_floor.mpr (by exact_mod_cast hmul)
  unfold budgetDecrease
  apply (le_div_iff₀ (by norm_num)).2
  have hmax : (2034252 : ℤ) ≤ max 0 (⌊headroom * 10^14⌋ - 1) :=
    (by omega : (2034252 : ℤ) ≤ ⌊headroom * 10^14⌋ - 1).trans (le_max_right _ _)
  have hr : (2034252 : ℚ) ≤ ((max 0 (⌊headroom * 10^14⌋ - 1) : ℤ) : ℚ) := by
    exact_mod_cast hmax
  exact (show (20342514 : ℚ)/10^15 * 10^14 ≤ 2034252 by norm_num).trans hr

/-- The rational value returned by the full executable replay. The
comparison here is checked by the kernel. -/
def reportedHeadroom : ℚ :=
  7010785692179398146858626046833894349462541772736082948875 /
  344636228365349063198918105481875550285966391204794871179225595904

theorem reportedHeadroom_sufficient : (2034253 : ℚ)/10^14 ≤ reportedHeadroom := by
  norm_num [reportedHeadroom]

/-- A direct budget decrease that suffices for the saved endpoint. -/
def savedBudgetDecrease : ℚ := 20342514 / 10^15

theorem savedBudgetDecrease_below_report : savedBudgetDecrease < reportedHeadroom := by
  exact (show savedBudgetDecrease < (2034253 : ℚ)/10^14 by
    norm_num [savedBudgetDecrease]).trans_le reportedHeadroom_sufficient

/-- The two final-phase savings follow directly from the tightened budgets
used by the executable price checker. -/
theorem saved_replay_final_phase :
    let b : ℚ := 4460277595135337 / 10^17
    let c : ℚ := 10107 / 1000
    let v : ℚ := 8024864471460624 / 10^17
    let e : ℝ := 2*(b : ℝ)
    let budgets := PriceTreeReplay.replayBudgets b c v (299135195/10^8) savedBudgetDecrease
    let target : ℝ := 3-29913519478954/10^13+1/10^12
    target < e*(PriceTreeReplay.realPrimeGain c v -
      ((budgets[0]?.getD 0 : ℚ) : ℝ) - 1/10^10) - (b : ℝ)/10^12 - 1/10^13 ∧
    target < (b : ℝ)-e*(((budgets[1]?.getD 0 : ℚ) : ℝ)+1/10^10) -
      (b : ℝ)/10^12 - 1/10^13 := by
  dsimp only
  obtain ⟨hstart, hread, _⟩ := PriceTreeReplay.replayBudgets_spec
    (4460277595135337/10^17) (10107/1000) (8024864471460624/10^17)
    (299135195/10^8) savedBudgetDecrease (by norm_num) (by norm_num) (by norm_num)
  have hmargin := savedEndpoint_savings (savedBudgetDecrease : ℝ) (by
    norm_num [savedBudgetDecrease])
  norm_num [savedBudgetDecrease] at hstart hread hmargin ⊢
  constructor <;> linarith only [hstart, hread, hmargin]

/-- The saved high-group startup and read savings and the high-column
guard hold throughout the full-fold prime schedule. -/
theorem saved_replay_high_phases (x : ℝ) :
    let b : ℚ := 4460277595135337 / 10^17
    let c : ℚ := 10107 / 1000
    let v : ℚ := 8024864471460624 / 10^17
    let budgets := PriceTreeReplay.replayBudgets b c v (299135195/10^8) savedBudgetDecrease
    let target : ℝ := 3-29913519478954/10^13+1/10^12
    let startup : ℝ := PriceTreeReplay.realPrimeGain c v -
      ((budgets[0]?.getD 0 : ℚ) : ℝ) - 1/10^10
    let reads : ℝ := ((budgets[1]?.getD 0 : ℚ) : ℝ) + 1/10^10
    let columns : ℝ := ((budgets[2]?.getD 0 : ℚ) : ℝ) + 1/10^10
    let charge : ℝ := (b : ℝ)/10^12 + 1/10^13
    0 ≤ x → x ≤ (b : ℝ) →
      target < (b : ℝ)-x+((b : ℝ)+x)*startup-charge ∧
      target < (b : ℝ)-((b : ℝ)+x)*reads-charge ∧
      1/10^12 < 1-(b : ℝ)-((b : ℝ)+x)*columns := by
  dsimp only
  intro hx hxb
  obtain ⟨hgroup, hread⟩ := saved_replay_final_phase
  obtain ⟨_, _, hcolumns⟩ := PriceTreeReplay.replayBudgets_spec
    (4460277595135337/10^17) (10107/1000) (8024864471460624/10^17)
    (299135195/10^8) savedBudgetDecrease (by norm_num) (by norm_num) (by norm_num)
  try dsimp only at hcolumns
  rw [hcolumns]
  set b : ℝ := ((4460277595135337 / 10^17 : ℚ) : ℝ)
  have hb : b = 4460277595135337 / 10^17 := by norm_num [b]
  have hleft : -b ≤ x := by linarith [hx, hb]
  set target : ℝ := 3-29913519478954/10^13+1/10^12
  have hendL : target < 2*b-(b/10^12+1/10^13) := by norm_num [target, hb]
  have hendR : target < b-(b/10^12+1/10^13) := by norm_num [target, hb]
  constructor
  · by_cases hs : 0 ≤ PriceTreeReplay.realPrimeGain (10107/1000 : ℚ) (8024864471460624/10^17 : ℚ) -
        ((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
          (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[0]?.getD 0 : ℚ) -
          1/10^10 - 1
    · have hp := mul_nonneg (show 0 ≤ x+b by linarith) hs
      nlinarith
    · have hp := mul_nonneg (show 0 ≤ b-x by linarith) (neg_nonneg.mpr (le_of_not_ge hs))
      nlinarith
  · constructor
    · by_cases hs : 0 ≤ ((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
          (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[1]?.getD 0 : ℚ) + (1/10^10 : ℝ)
      · have hp := mul_nonneg (show 0 ≤ b-x by linarith) hs
        nlinarith
      · have hp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b+x by linarith) (le_of_not_ge hs)
        nlinarith
    · have hpos : 0 ≤ (1-b-3/10^10)/(2*b)+1/10^10 := by norm_num [hb]
      have hp := mul_nonneg (show 0 ≤ b-x by linarith) hpos
      have hf : (1/10^12 : ℝ) < 1-b-(2*b)*((1-b-3/10^10)/(2*b)+1/10^10) := by
        norm_num [hb]
      nlinarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The mask-preparation positive part uses the saved startup budget
itself, since that rational budget is positive. -/
theorem saved_replay_startup_budget_pos :
    0 < ((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
      (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[0]?.getD 0 : ℚ) := by
  decide +kernel

/-- Mask preparation obeys the charged endpoint throughout the prime
schedule, using the same startup budget as the high groups. -/
theorem saved_replay_mask_preparation (x : ℝ) :
    let b : ℚ := 4460277595135337 / 10^17
    let c : ℚ := 10107 / 1000
    let v : ℚ := 8024864471460624 / 10^17
    let budgets := PriceTreeReplay.replayBudgets b c v (299135195/10^8) savedBudgetDecrease
    let target : ℝ := 3-29913519478954/10^13+1/10^12
    let charge : ℝ := (b : ℝ)/10^12 + 1/10^13
    0 ≤ x → x ≤ (b : ℝ) →
      target < (b : ℝ)-x+((b : ℝ)+x)*(PriceTreeReplay.realPrimeGain c v -
        max 0 ((budgets[0]?.getD 0 : ℚ) : ℝ) - 1/10^10)-charge := by
  dsimp only
  intro hx hxb
  have hpos : (0 : ℝ) < ((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
      (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[0]?.getD 0 : ℚ) := by
    exact_mod_cast saved_replay_startup_budget_pos
  rw [max_eq_right hpos.le]
  exact (saved_replay_high_phases x hx hxb).1

/-- The high-base, dense initialization, bookkeeping, and witness-scan
charges meet the saved endpoint throughout the full-fold phases. -/
theorem saved_replay_full_fold_basic_phases (x : ℝ) :
    let b : ℚ := 4460277595135337 / 10^17
    let c : ℚ := 10107 / 1000
    let v : ℚ := 8024864471460624 / 10^17
    let target : ℝ := 3-29913519478954/10^13+1/10^12
    let charge : ℝ := (b : ℝ)/10^12 + 1/10^13
    0 ≤ x → x ≤ (b : ℝ) →
      target < (b : ℝ)-x+((b : ℝ)+x)*PriceTreeReplay.realPrimeGain c v-charge ∧
      target < 1-(3/2 : ℝ)*x-charge ∧
      target < (b : ℝ)-charge ∧
      target < 1-(b : ℝ)-charge := by
  dsimp only
  intro hx hxb
  have hstartup := (saved_replay_high_phases x hx hxb).1
  have hpos : (0 : ℝ) < ((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
      (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[0]?.getD 0 : ℚ) := by
    exact_mod_cast saved_replay_startup_budget_pos
  have he : 0 ≤ (((4460277595135337 / 10^17 : ℚ) : ℝ) + x) := by positivity
  have hdiff := mul_nonneg he (show 0 ≤
      (((PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
        (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease)[0]?.getD 0 : ℚ) : ℝ)
        + 1/10^10 by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [hstartup, hdiff]
  · norm_num at hxb ⊢
    linarith
  · norm_num
  · norm_num

/-- Band-width exponent per unit folded dimension at the saved aspect. -/
noncomputable def savedFullFoldBandRate : ℝ :=
  9107/1000 + ((10107/1000)*Real.log (10107/1000) -
    (9107/1000)*Real.log (9107/1000))/(2*Real.log 2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem savedFullFoldBandRate_upper : savedFullFoldBandRate < 57300323/5000000 := by
  have hq : (10107/1000 : ℚ)*(logInterval (10107/1000)).hi -
      (9107/1000 : ℚ)*(logInterval (9107/1000)).lo <
        (57300323/5000000-9107/1000)*2*(logInterval 2).lo := by
    decide +kernel
  have hqR : (10107/1000 : ℝ)*((logInterval (10107/1000)).hi : ℝ) -
      (9107/1000 : ℝ)*((logInterval (9107/1000)).lo : ℝ) <
        (57300323/5000000-9107/1000)*2*((logInterval 2).lo : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt.mpr hq : ((_ : ℚ) : ℝ) < ((_ : ℚ) : ℝ))
  have h₁ := (logInterval_sound_pos (10107/1000) (by norm_num)).2
  have h₂ := (logInterval_sound_pos (9107/1000) (by norm_num)).1
  have h₃ := (logInterval_sound_pos 2 (by norm_num)).1
  have hden : 0 < 2*Real.log 2 := by positivity
  unfold savedFullFoldBandRate
  rw [add_comm]
  apply (lt_sub_iff_add_lt).mp
  rw [div_lt_iff₀ hden]
  norm_num at h₁ h₂ h₃
  linarith only [hqR, h₁, h₂, h₃]

/-- The saved band and low-column guards hold at every full-fold phase.
Combining the band margin with the base-product saving pays for the
high encoder in the same phases. -/
theorem saved_replay_band_encoder_phases (x : ℝ) :
    let b : ℚ := 4460277595135337 / 10^17
    let c : ℚ := 10107 / 1000
    let v : ℚ := 8024864471460624 / 10^17
    let target : ℝ := 3-29913519478954/10^13+1/10^12
    let charge : ℝ := (b : ℝ)/10^12+1/10^13
    0 ≤ x → x ≤ (b : ℝ) →
      1/10^12 < 1+x/2-((b : ℝ)+x)*savedFullFoldBandRate ∧
      1/10^12 < 1-(b : ℝ)-((b : ℝ)+x)*(1/5)*11 ∧
      target < 1+(b : ℝ)-x/2-((b : ℝ)+x)*
        (savedFullFoldBandRate-PriceTreeReplay.realPrimeGain c v)-charge := by
  dsimp only
  intro hx hxb
  have hbase := (saved_replay_full_fold_basic_phases x hx hxb).1
  have hp := mul_nonneg (show 0 ≤ (((4460277595135337 / 10^17 : ℚ) : ℝ) + x) by positivity)
    (le_of_lt (sub_pos.mpr savedFullFoldBandRate_upper))
  have hband : (1/10^12 : ℝ) < 1+x/2-
      (((4460277595135337 / 10^17 : ℚ) : ℝ)+x)*savedFullFoldBandRate := by
    norm_num at hxb hp ⊢
    nlinarith only [hp, hxb]
  refine ⟨hband, ?_, ?_⟩
  · norm_num at hxb ⊢
    linarith only [hxb]
  · nlinarith only [hbase, hband]

private theorem binaryEntropy_upper_from_logs (p bound : ℚ) (hp : 0 < p) (hp' : p < 1)
    (hbound : 0 ≤ bound)
    (h : -p*(logInterval p).lo-(1-p)*(logInterval (1-p)).lo <
      bound*(logInterval 2).lo) :
    binomialEntropy 1 (p : ℝ) < (bound : ℝ) := by
  have hR : -(p : ℝ)*((logInterval p).lo : ℝ) - (1-(p : ℝ))*((logInterval (1-p)).lo : ℝ) <
      (bound : ℝ)*((logInterval 2).lo : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_neg, Rat.cast_one] using
      (Rat.cast_lt.mpr h : ((_ : ℚ) : ℝ) < ((_ : ℚ) : ℝ))
  have h₁ := (logInterval_sound_pos p hp).1
  have h₂ := (logInterval_sound_pos (1-p) (by linarith)).1
  have h₃ := (logInterval_sound_pos 2 (by decide)).1
  have hpR : 0 ≤ (p : ℝ) := by exact_mod_cast hp.le
  have hqR : 0 ≤ 1-(p : ℝ) := by exact_mod_cast (show 0 ≤ 1-p by linarith)
  have hbR : 0 ≤ (bound : ℝ) := by exact_mod_cast hbound
  simp only [Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] at h₂ h₃
  have ha := mul_le_mul_of_nonneg_left h₁ hpR
  have hb := mul_le_mul_of_nonneg_left h₂ hqR
  have hc := mul_le_mul_of_nonneg_left h₃ hbR
  rw [binomialEntropy_mul_log, div_lt_iff₀ (Real.log_pos (by norm_num))]
  simp only [Real.log_one, mul_zero, zero_sub]
  linarith only [hR, ha, hb, hc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem savedFullFoldLowEntropy_upper :
    binomialEntropy 1 ((8024864471460624/10^17 : ℚ) : ℝ) < 40305471/10^8 := by
  have h := binaryEntropy_upper_from_logs (8024864471460624/10^17) (40305471/10^8)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using h

/-- The saved low-read phase uses the rational rectangular bound
12.1 at shape (1.1, 1, 11), with its positive multiplication loss. -/
theorem saved_replay_low_read_phases (x : ℝ) :
    let b : ℚ := 4460277595135337 / 10^17
    let v : ℚ := 8024864471460624 / 10^17
    let target : ℝ := 3-29913519478954/10^13+1/10^12
    let charge : ℝ := (b : ℝ)/10^12+1/10^13
    let W : ℝ := 121/10+1/10^13
    0 ≤ x → x ≤ (b : ℝ) →
      target < (b : ℝ)-((b : ℝ)+x)*(binomialEntropy 1 v + (1/5)*(W-11-11/10))-charge := by
  dsimp only
  intro hx hxb
  have hp := mul_nonneg (show 0 ≤ (((4460277595135337 / 10^17 : ℚ) : ℝ) + x) by positivity)
    (le_of_lt (sub_pos.mpr savedFullFoldLowEntropy_upper))
  norm_num at hxb hp ⊢
  nlinarith only [hxb, hp]

noncomputable def savedFullFoldGamma : ℝ :=
  binomialEntropy 1 (((1/2-8024864471460624/10^17)/(9107/1000) : ℚ) : ℝ)/2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem savedFullFoldGamma_bounds : 0 < savedFullFoldGamma ∧ savedFullFoldGamma < 135/1000 := by
  let p : ℚ := (1/2-8024864471460624/10^17)/(9107/1000)
  have hp : 0 < (p : ℝ) := by norm_num [p]
  have hp' : (p : ℝ) < 1 := by norm_num [p]
  have hu := binaryEntropy_upper_from_logs p (27/100)
    (by norm_num [p]) (by norm_num [p]) (by norm_num) (by decide +kernel)
  change 0 < binomialEntropy 1 (p : ℝ)/2 ∧ binomialEntropy 1 (p : ℝ)/2 < 135/1000
  constructor
  · unfold binomialEntropy
    simp only [div_one, one_mul]
    have h₁ := Real.log_neg hp hp'
    have h₂ := Real.log_neg (show 0 < 1-(p : ℝ) by linarith) (show 1-(p : ℝ) < 1 by linarith)
    have he : 0 < -(p : ℝ)*Real.log (p : ℝ) - (1-(p : ℝ))*Real.log (1-(p : ℝ)) := by
      exact sub_pos.mpr (lt_trans (mul_neg_of_pos_of_neg (by linarith) h₂)
        (mul_pos_of_neg_of_neg (neg_neg_of_pos hp) h₁))
    exact div_pos (div_pos he (Real.log_pos (by norm_num))) (by norm_num)
  · norm_num at hu ⊢
    linarith

/-- The root and residual encoder rates fit the saved endpoint at all
full-fold phases. -/
theorem saved_replay_low_encoder_phases (x : ℝ) :
    let b : ℚ := 4460277595135337 / 10^17
    let v : ℚ := 8024864471460624 / 10^17
    let target : ℝ := 3-29913519478954/10^13+1/10^12
    let charge : ℝ := (b : ℝ)/10^12+1/10^13
    let W : ℝ := 121/10+1/10^13
    let root := savedFullFoldBandRate-2*(9107/1000) +
      (2*(10107/1000)-1)*Real.log 3/(2*Real.log 2) + binomialEntropy 1 v
    let residual := savedFullFoldBandRate+binomialEntropy 1 v+(1/5)*(W-11) -
      (1/5)/(2*savedFullFoldGamma)
    0 ≤ x → x ≤ (b : ℝ) →
      target < 1+(b : ℝ)-x/2-((b : ℝ)+x)*root-charge ∧
      target < 1+(b : ℝ)-x/2-((b : ℝ)+x)*residual-charge := by
  dsimp only
  intro hx hxb
  have hlog := Real.log_lt_log (show 0 < (3 : ℝ)^5 by positivity)
    (show (3 : ℝ)^5 < (2 : ℝ)^8 by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog
  have hrootlog : (2*(10107/1000)-1)*Real.log 3/(2*Real.log 2) < 16 := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.log 2)]
    norm_num at hlog ⊢
    linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  obtain ⟨hg, hg'⟩ := savedFullFoldGamma_bounds
  have hrebate : (74/100 : ℝ) < (1/5)/(2*savedFullFoldGamma) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2*savedFullFoldGamma)]
    linarith
  have ht := savedFullFoldBandRate_upper
  have hv := savedFullFoldLowEntropy_upper
  have he : 0 ≤ (((4460277595135337/10^17 : ℚ) : ℝ) + x) := by positivity
  have hroot : savedFullFoldBandRate-2*(9107/1000) +
      (2*(10107/1000)-1)*Real.log 3/(2*Real.log 2) +
      binomialEntropy 1 ((8024864471460624/10^17 : ℚ) : ℝ) ≤ 10 := by
    linarith only [ht, hv, hrootlog]
  have hres : savedFullFoldBandRate+binomialEntropy 1 ((8024864471460624/10^17 : ℚ) : ℝ) +
      (1/5)*(121/10+1/10^13-11) - (1/5)/(2*savedFullFoldGamma) ≤ 11344/1000 := by
    linarith only [ht, hv, hrebate]
  have hR := mul_le_mul_of_nonneg_left hroot he
  have hS := mul_le_mul_of_nonneg_left hres he
  constructor <;> norm_num at hxb hR hS ⊢ <;> nlinarith only [hxb, hR, hS]

private theorem binaryEntropy_lower_from_logs (p bound : ℚ) (hp : 0 < p) (hp' : p < 1)
    (hbound : 0 ≤ bound)
    (h : bound*(logInterval 2).hi <
      -p*(logInterval p).hi-(1-p)*(logInterval (1-p)).hi) :
    (bound : ℝ) < binomialEntropy 1 (p : ℝ) := by
  have hR : (bound : ℝ)*((logInterval 2).hi : ℝ) <
      -(p : ℝ)*((logInterval p).hi : ℝ) - (1-(p : ℝ))*((logInterval (1-p)).hi : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_neg, Rat.cast_one] using
      (Rat.cast_lt.mpr h : ((_ : ℚ) : ℝ) < ((_ : ℚ) : ℝ))
  have h₁ := (logInterval_sound_pos p hp).2
  have h₂ := (logInterval_sound_pos (1-p) (by linarith)).2
  have h₃ := (logInterval_sound_pos 2 (by decide)).2
  have hpR : 0 ≤ (p : ℝ) := by exact_mod_cast hp.le
  have hqR : 0 ≤ 1-(p : ℝ) := by exact_mod_cast (show 0 ≤ 1-p by linarith)
  have hbR : 0 ≤ (bound : ℝ) := by exact_mod_cast hbound
  simp only [Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat] at h₂ h₃
  have ha := mul_le_mul_of_nonneg_left h₁ hpR
  have hb := mul_le_mul_of_nonneg_left h₂ hqR
  have hc := mul_le_mul_of_nonneg_left h₃ hbR
  rw [binomialEntropy_mul_log, lt_div_iff₀ (Real.log_pos (by norm_num))]
  simp only [Real.log_one, mul_zero, zero_sub]
  linarith only [hR, ha, hb, hc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem savedFullFoldGamma_lower : (13/100 : ℝ) < savedFullFoldGamma := by
  have h := binaryEntropy_lower_from_logs ((1/2-8024864471460624/10^17)/(9107/1000)) (26/100)
    (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  unfold savedFullFoldGamma
  norm_num at h ⊢
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The designated window fits even at twice the saved cutoff fraction. -/
theorem saved_replay_window_capacity :
    let p : ℚ := (1/2-2*(8024864471460624/10^17))/(9107/1000)
    (1/10^12 : ℝ) < (9107/1000)*(binomialEntropy 1 (p : ℝ)/2)-1/5 := by
  have h := binaryEntropy_lower_from_logs ((1/2-2*(8024864471460624/10^17))/(9107/1000))
    (1/5) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  dsimp only
  norm_num at h ⊢
  linarith

/-- The residual-window derivative guard at the saved cutoff. -/
theorem saved_replay_window_derivative :
    let v : ℝ := 8024864471460624/10^17
    let c : ℝ := 10107/1000
    let gp := -Real.log ((c-1)/(1/2-v)-1)/((c-1)*(2*Real.log 2))
    (1/10^12 : ℝ) < Real.log ((1-v)/v)/Real.log 2 +
      (1/5)*gp/(2*savedFullFoldGamma^2) := by
  dsimp only
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg := savedFullFoldGamma_lower
  have hg0 : 0 < savedFullFoldGamma := by linarith
  have h₁ := Real.log_lt_log (show 0 < (2 : ℝ)^3 by positivity)
    (show (2 : ℝ)^3 < (1-8024864471460624/10^17)/(8024864471460624/10^17) by norm_num)
  have h₂ := Real.log_lt_log
    (show 0 < (10107/1000-1 : ℝ)/(1/2-8024864471460624/10^17)-1 by norm_num)
    (show (10107/1000-1 : ℝ)/(1/2-8024864471460624/10^17)-1 < (2 : ℝ)^5 by norm_num)
  rw [Real.log_pow] at h₁ h₂
  have hmain : (3 : ℝ) < Real.log ((1-8024864471460624/10^17)/(8024864471460624/10^17))/Real.log 2 := by
    rw [lt_div_iff₀ hl]
    exact_mod_cast h₁
  have hp : (-(5/((10107/1000-1)*2)) : ℝ) <
      -Real.log ((10107/1000-1)/(1/2-8024864471460624/10^17)-1)/
        ((10107/1000-1)*(2*Real.log 2)) := by
    rw [lt_div_iff₀ (by positivity : 0 < (10107/1000-1 : ℝ)*(2*Real.log 2))]
    norm_num at h₂ ⊢
    linarith only [h₂]
  have hpenalty : (-2 : ℝ) <
      (1/5)*(-Real.log ((10107/1000-1)/(1/2-8024864471460624/10^17)-1)/
        ((10107/1000-1)*(2*Real.log 2)))/(2*savedFullFoldGamma^2) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2*savedFullFoldGamma^2)]
    have hsq := mul_pos (sub_pos.mpr hg) (show 0 < savedFullFoldGamma+13/100 by positivity)
    norm_num at hp ⊢
    nlinarith only [hp, hsq]
  linarith only [hmain, hpenalty]

/-- The verified word-RAM copy uses `16 * len + 6` steps. The count
payload length includes the ceiling in the number of middle blocks. -/
theorem savedFullFoldCopyWork_le (n blockSize : ℕ) (hn : 1 ≤ n)
    (hs : 0 < blockSize)
    (hblock : (n : ℝ) ^ (4460277595135337/10^17 : ℝ) ≤ 2 * (blockSize : ℝ)) :
    (↑(16 * ((n + blockSize - 1) / blockSize * (n*n)) + 6 : ℕ) : ℝ) ≤
      54 * (n : ℝ) ^ (29913519478954/10^13-1/10^12 : ℝ) := by
  let b : ℝ := 4460277595135337/10^17
  let blocks := (n + blockSize - 1) / blockSize
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by positivity
  have hs' : (0 : ℝ) < blockSize := by exact_mod_cast hs
  have hdiv : (blocks : ℝ) * blockSize ≤ n + blockSize := by
    exact_mod_cast (Nat.div_mul_le_self (n + blockSize - 1) blockSize).trans (Nat.sub_le _ _)
  have hp : (n : ℝ)^b * (n : ℝ)^(1-b) = n := by
    rw [← Real.rpow_add hpos]
    ring_nf
    rw [Real.rpow_one]
  have hk : 1 ≤ (n : ℝ)^(1-b) :=
    Real.one_le_rpow hn' (by norm_num [b])
  have hblocks : (blocks : ℝ) ≤ 3*(n : ℝ)^(1-b) := by
    apply le_of_mul_le_mul_right _ hs'
    have h := mul_le_mul_of_nonneg_right hblock (show 0 ≤ (n : ℝ)^(1-b) by positivity)
    have h' := mul_le_mul_of_nonneg_left hk hs'.le
    change (n : ℝ)^b * (n : ℝ)^(1-b) ≤ _ at h
    rw [hp] at h
    nlinarith only [hdiv, h, h']
  have hlen := mul_le_mul_of_nonneg_right hblocks (show 0 ≤ (n : ℝ)^2 by positivity)
  have hsq : (n : ℝ)^2 = (n : ℝ)^(2 : ℝ) := by
    rw [← Real.rpow_natCast]
    norm_num
  have hlen' : (blocks : ℝ) * (n : ℝ)^2 ≤ 3 * (n : ℝ)^(1-b+2) := by
    calc
      _ ≤ 3 * (n : ℝ)^(1-b) * (n : ℝ)^2 := hlen
      _ = _ := by rw [mul_assoc, hsq, ← Real.rpow_add hpos]
  have hexp : 1-b+2 ≤ (29913519478954/10^13-1/10^12 : ℝ) := by norm_num [b]
  have hpow := Real.rpow_le_rpow_of_exponent_le hn' hexp
  have hupper : 1 ≤ (n : ℝ)^(29913519478954/10^13-1/10^12 : ℝ) :=
    Real.one_le_rpow hn' (by norm_num)
  change (↑(16 * (blocks * (n*n)) + 6 : ℕ) : ℝ) ≤ _
  push_cast
  rw [← pow_two]
  have hsize := hlen'.trans (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 3))
  have h54 (u : ℝ) (hu : 1 ≤ u) : 6 + 16 * (3 * u) ≤ 54 * u := by linarith
  simpa only [add_comm] using (add_le_add_right (mul_le_mul_of_nonneg_left hsize (by norm_num : (0 : ℝ) ≤ 16)) 6).trans
    (h54 _ hupper)

/-- Charged savings for the eleven terms of the saved full-fold ledger. -/
noncomputable def savedFullFoldPhaseSavings (x : ℝ) : List ℝ :=
  let b : ℚ := 4460277595135337 / 10^17
  let c : ℚ := 10107 / 1000
  let v : ℚ := 8024864471460624 / 10^17
  let e := (b : ℝ)+x
  let charge := (b : ℝ)/10^12+1/10^13
  let gain := PriceTreeReplay.realPrimeGain c v
  let budgets := PriceTreeReplay.replayBudgets b c v (299135195/10^8) savedBudgetDecrease
  let startup := ((budgets[0]?.getD 0 : ℚ) : ℝ)
  let reads := ((budgets[1]?.getD 0 : ℚ) : ℝ)
  let W : ℝ := 121/10+1/10^13
  let psi := binomialEntropy 1 v
  let root := savedFullFoldBandRate-2*(9107/1000) +
    (2*(10107/1000)-1)*Real.log 3/(2*Real.log 2)+psi
  let residual := savedFullFoldBandRate+psi+(1/5)*(W-11)-(1/5)/(2*savedFullFoldGamma)
  [(b : ℝ)-x+e*gain-charge,
    1-(3/2 : ℝ)*x-charge,
    (b : ℝ)-charge,
    1-(b : ℝ)-charge,
    (b : ℝ)-x+e*(gain-startup-1/10^10)-charge,
    (b : ℝ)-e*(reads+1/10^10)-charge,
    (b : ℝ)-x+e*(gain-max 0 startup-1/10^10)-charge,
    1+(b : ℝ)-x/2-e*(savedFullFoldBandRate-gain)-charge,
    (b : ℝ)-e*(psi+(1/5)*(W-11-11/10))-charge,
    1+(b : ℝ)-x/2-e*root-charge,
    1+(b : ℝ)-x/2-e*residual-charge]

theorem savedFullFoldPhaseSavings_lower (x : ℝ)
    (hx : 0 ≤ x) (hxb : x ≤ ((4460277595135337/10^17 : ℚ) : ℝ))
    (s : ℝ) (hs : s ∈ savedFullFoldPhaseSavings x) :
    3-29913519478954/10^13+1/10^12 < s := by
  obtain ⟨hbase, hdense, hbook, hwitness⟩ := saved_replay_full_fold_basic_phases x hx hxb
  obtain ⟨hgroup, hread, _⟩ := saved_replay_high_phases x hx hxb
  have hmask := saved_replay_mask_preparation x hx hxb
  have hhigh := (saved_replay_band_encoder_phases x hx hxb).2.2
  have hlow := saved_replay_low_read_phases x hx hxb
  obtain ⟨hroot, hresidual⟩ := saved_replay_low_encoder_phases x hx hxb
  simp only [savedFullFoldPhaseSavings, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h | h | h <;> subst s <;> assumption

/-- Summing all power-law bounds in any prime phase retains the full
certified margin below the saved endpoint. -/
theorem savedFullFoldPhaseWork_le (n x : ℝ) (hn : 1 ≤ n)
    (hx : 0 ≤ x) (hxb : x ≤ ((4460277595135337/10^17 : ℚ) : ℝ)) :
    ((savedFullFoldPhaseSavings x).map (fun s => n^(3-s))).sum ≤
      11*n^(29913519478954/10^13-1/10^12 : ℝ) := by
  let upper := n^(29913519478954/10^13-1/10^12 : ℝ)
  have hpow (s : ℝ) (hs : s ∈ savedFullFoldPhaseSavings x) : n^(3-s) ≤ upper := by
    apply Real.rpow_le_rpow_of_exponent_le hn
    linarith only [savedFullFoldPhaseSavings_lower x hx hxb s hs]
  have hsum (xs : List ℝ) (hxs : ∀ s ∈ xs, n^(3-s) ≤ upper) :
      (xs.map (fun s => n^(3-s))).sum ≤ (xs.length : ℝ)*upper := by
    induction xs with
    | nil => simp
    | cons s ss ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul]
      rw [add_comm ((ss.length : ℝ)*upper) upper]
      exact add_le_add (hxs s List.mem_cons_self) (ih fun t ht => hxs t (List.mem_cons_of_mem s ht))
  have h := hsum (savedFullFoldPhaseSavings x) hpow
  have hlen : (savedFullFoldPhaseSavings x).length = 11 := rfl
  simpa only [hlen, Nat.cast_ofNat] using h

/-- The phase of an actual trial is indexed by the number of factors in
its test modulus, including the newly appended candidate prime. -/
theorem savedFullFoldPhaseWork_by_factorCount (n factors : ℕ) (hn : 1 ≤ n)
    (hfactors : factors ≤ APSPResearch.fullFoldWitnessPrimeRounds) :
    let x := APSPResearch.fullFoldWitnessBlockExponent * (factors : ℝ) /
      APSPResearch.fullFoldWitnessPrimeRounds
    ((savedFullFoldPhaseSavings x).map (fun s => (n : ℝ)^(3-s))).sum ≤
      11*(n : ℝ)^(29913519478954/10^13-1/10^12 : ℝ) := by
  dsimp only
  have hround : (0 : ℝ) < APSPResearch.fullFoldWitnessPrimeRounds := by
    norm_num [APSPResearch.fullFoldWitnessPrimeRounds]
  have hb : 0 ≤ APSPResearch.fullFoldWitnessBlockExponent := by
    norm_num [APSPResearch.fullFoldWitnessBlockExponent]
  apply savedFullFoldPhaseWork_le _ _ (by exact_mod_cast hn) (by positivity)
  have h :=
    (div_le_iff₀ hround).2
      (mul_le_mul_of_nonneg_left (show (factors : ℝ) ≤ APSPResearch.fullFoldWitnessPrimeRounds
        by exact_mod_cast hfactors) hb)
  norm_num [APSPResearch.fullFoldWitnessBlockExponent] at h ⊢
  exact h

/-- The certified margin absorbs any fixed power of the logarithm,
uniformly across the full-fold prime phases. -/
theorem savedFullFoldPhaseWork_polylog (p : ℝ) :
    ∀ᶠ n : ℝ in Filter.atTop, ∀ x : ℝ, 0 ≤ x →
      x ≤ ((4460277595135337/10^17 : ℚ) : ℝ) →
      Real.log n ^ p * ((savedFullFoldPhaseSavings x).map (fun s => n^(3-s))).sum ≤
        11*n^(29913519478954/10^13 : ℝ) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop p
    (show (0 : ℝ) < 1/10^12 by norm_num)).eventuallyLE
  filter_upwards [hlog, Filter.eventually_ge_atTop (1 : ℝ)] with n hnlog hn x hx hxb
  have hpos : 0 < n := by linarith
  have hnlog' : Real.log n ^ p ≤ n^(1/10^12 : ℝ) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)] using hnlog)
  calc
    _ ≤ Real.log n ^ p * (11*n^(29913519478954/10^13-1/10^12 : ℝ)) :=
      mul_le_mul_of_nonneg_left (savedFullFoldPhaseWork_le n x hn hx hxb)
        (Real.rpow_nonneg (Real.log_nonneg hn) _)
    _ ≤ n^(1/10^12 : ℝ) * (11*n^(29913519478954/10^13-1/10^12 : ℝ)) :=
      mul_le_mul_of_nonneg_right hnlog' (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add hpos]
      congr 2
      ring

/-- Discharge the saved phase budget for measured costs with different
constants and exponent allowances. In particular, the tensor-depth allowance
can be charged to just the prepared tile terms that incur it. -/
theorem savedFullFoldChargedWork_le (n x : ℝ) (hn : 1 ≤ n)
    (hx : 0 ≤ x) (hxb : x ≤ ((4460277595135337/10^17 : ℚ) : ℝ))
    (cost constant allowance : Fin (savedFullFoldPhaseSavings x).length → ℝ)
    (hconst : ∀ term, 0 ≤ constant term)
    (hallowance : ∀ term, allowance term ≤ 1/10^12)
    (hcost : ∀ term, cost term ≤ constant term *
      n^(3-(savedFullFoldPhaseSavings x).get term+allowance term)) :
    (∑ term, cost term) ≤
      (∑ term, constant term)*n^(29913519478954/10^13 : ℝ) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro term _
  refine (hcost term).trans (mul_le_mul_of_nonneg_left ?_ (hconst term))
  apply Real.rpow_le_rpow_of_exponent_le hn
  have hs := savedFullFoldPhaseSavings_lower x hx hxb _ (List.get_mem _ term)
  linarith [hallowance term]

/-- Sum the eleven certified terms across all admissible factor counts.
The outer indexing permits phase-specific programs and constants. -/
theorem savedFullFoldChargedSchedule_le (n : ℝ) (hn : 1 ≤ n) :
    let rounds := APSPResearch.fullFoldWitnessPrimeRounds
    let phase := fun j : Fin (rounds+1) =>
      (4460277595135337/10^17 : ℝ)*(j.val : ℝ)/(rounds : ℝ)
    ∀ (cost constant allowance : ∀ j : Fin (rounds+1),
        Fin (savedFullFoldPhaseSavings (phase j)).length → ℝ),
      (∀ j term, 0 ≤ constant j term) →
      (∀ j term, allowance j term ≤ 1/10^12) →
      (∀ j term, cost j term ≤ constant j term *
        n^(3-(savedFullFoldPhaseSavings (phase j)).get term+allowance j term)) →
      (∑ j, ∑ term, cost j term) ≤
        (∑ j, ∑ term, constant j term)*n^(29913519478954/10^13 : ℝ) := by
  intro rounds phase cost constant allowance hconst hallowance hcost
  have hrounds : 0 < (rounds : ℝ) := by
    norm_num [rounds, APSPResearch.fullFoldWitnessPrimeRounds]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hj : (j.val : ℝ) ≤ rounds := by
    exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hphase0 : 0 ≤ phase j := by
    dsimp [phase]
    positivity
  have hphaseCap : phase j ≤ ((4460277595135337/10^17 : ℚ) : ℝ) := by
    dsimp [phase]
    apply (div_le_iff₀ hrounds).2
    exact (mul_le_mul_of_nonneg_left hj (by norm_num : 0 ≤ (4460277595135337/10^17 : ℝ))).trans
      (by push_cast; exact le_rfl)
  exact savedFullFoldChargedWork_le n (phase j) hn hphase0 hphaseCap
    (cost j) (constant j) (allowance j) (hconst j) (hallowance j) (hcost j)

/-- Charge every actual trial, including several candidate primes with the same
factor count. The trial multiplicity remains visible in the sum of constants. -/
theorem savedFullFoldChargedTrials_le {Trial : Type*} (attempts : Finset Trial)
    (n : ℝ) (hn : 1 ≤ n) (factors : Trial → ℕ)
    (hfactors : ∀ trial ∈ attempts, factors trial ≤ APSPResearch.fullFoldWitnessPrimeRounds) :
    let phase := fun trial =>
      (4460277595135337/10^17 : ℝ)*(factors trial : ℝ)/
        (APSPResearch.fullFoldWitnessPrimeRounds : ℝ)
    ∀ (cost constant allowance : ∀ trial,
        Fin (savedFullFoldPhaseSavings (phase trial)).length → ℝ),
      (∀ trial ∈ attempts, ∀ term, 0 ≤ constant trial term) →
      (∀ trial ∈ attempts, ∀ term, allowance trial term ≤ 1/10^12) →
      (∀ trial ∈ attempts, ∀ term, cost trial term ≤ constant trial term *
        n^(3-(savedFullFoldPhaseSavings (phase trial)).get term+allowance trial term)) →
      (∑ trial ∈ attempts, ∑ term, cost trial term) ≤
      (∑ trial ∈ attempts, ∑ term, constant trial term)*n^(29913519478954/10^13 : ℝ) := by
  intro phase cost constant allowance hconst hallowance hcost
  have hrounds : 0 < (APSPResearch.fullFoldWitnessPrimeRounds : ℝ) := by
    norm_num [APSPResearch.fullFoldWitnessPrimeRounds]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro trial ht
  have hc : (factors trial : ℝ) ≤ APSPResearch.fullFoldWitnessPrimeRounds := by
    exact_mod_cast hfactors trial ht
  have hphase0 : 0 ≤ phase trial := by
    dsimp [phase]
    positivity
  have hphaseCap : phase trial ≤ ((4460277595135337/10^17 : ℚ) : ℝ) := by
    dsimp [phase]
    apply (div_le_iff₀ hrounds).2
    exact (mul_le_mul_of_nonneg_left hc (by norm_num : 0 ≤ (4460277595135337/10^17 : ℝ))).trans
      (by push_cast; exact le_rfl)
  exact savedFullFoldChargedWork_le n (phase trial) hn hphase0 hphaseCap
    (cost trial) (constant trial) (allowance trial) (hconst trial ht)
    (hallowance trial ht) (hcost trial ht)

/-- The candidate-pool power is paid once. Individual trial rates omit that
charge, and the finite pool count reinstates it when summing attempted trials. -/
theorem savedFullFoldTrialMultiplicity_withAllowance_le {Trial : Type*} (attempts : Finset Trial)
    (n : ℝ) (hn : 1 ≤ n) (factors : Trial → ℕ)
    (hfactors : ∀ trial ∈ attempts, factors trial ≤ APSPResearch.fullFoldWitnessPrimeRounds)
    (C poolConstant : ℝ) (hC : 0 ≤ C)
    (hcount : (attempts.card : ℝ) ≤ poolConstant *
      n^(APSPResearch.fullFoldWitnessBlockExponent/APSPResearch.fullFoldWitnessPrimeRounds))
    (allowance : ℝ) :
    let η := APSPResearch.fullFoldWitnessBlockExponent/APSPResearch.fullFoldWitnessPrimeRounds
    let phase := fun trial => η*(factors trial : ℝ)
    ∀ (cost : ∀ trial, Fin (savedFullFoldPhaseSavings (phase trial)).length → ℝ),
      (∀ trial ∈ attempts, ∀ term, cost trial term ≤ C *
        n^(3-(savedFullFoldPhaseSavings (phase trial)).get term-η+allowance)) →
      (∑ trial ∈ attempts, ∑ term, cost trial term) ≤
        (11*C*poolConstant)*n^(29913519478954/10^13-1/10^12+allowance : ℝ) := by
  intro η phase cost hcost
  have hrounds : 0 < (APSPResearch.fullFoldWitnessPrimeRounds : ℝ) := by
    norm_num [APSPResearch.fullFoldWitnessPrimeRounds]
  have hb0 : 0 ≤ APSPResearch.fullFoldWitnessBlockExponent := by
    norm_num [APSPResearch.fullFoldWitnessBlockExponent]
  have hη : 0 ≤ η := div_nonneg hb0 hrounds.le
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hcount' : (attempts.card : ℝ) ≤ poolConstant*n^η := hcount
  let α : ℝ := 29913519478954/10^13-1/10^12+allowance
  have htrial (trial : Trial) (ht : trial ∈ attempts) :
      (∑ term, cost trial term) ≤ 11*C*n^(α-η) := by
    have hphase0 : 0 ≤ phase trial := mul_nonneg hη (Nat.cast_nonneg _)
    have hc : (factors trial : ℝ) ≤ APSPResearch.fullFoldWitnessPrimeRounds := by
      exact_mod_cast hfactors trial ht
    have hphaseCap : phase trial ≤ ((4460277595135337/10^17 : ℚ) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hc hη
      have he : η*(APSPResearch.fullFoldWitnessPrimeRounds : ℝ) =
          APSPResearch.fullFoldWitnessBlockExponent := div_mul_cancel₀ _ hrounds.ne'
      rw [he] at hm
      have hp : APSPResearch.fullFoldWitnessBlockExponent =
          ((4460277595135337/10^17 : ℚ) : ℝ) := by
        norm_num [APSPResearch.fullFoldWitnessBlockExponent]
      exact hm.trans_eq hp
    calc
      _ ≤ ∑ _term : Fin (savedFullFoldPhaseSavings (phase trial)).length, C*n^(α-η) := by
        apply Finset.sum_le_sum
        intro term _
        refine (hcost trial ht term).trans (mul_le_mul_of_nonneg_left ?_ hC)
        apply Real.rpow_le_rpow_of_exponent_le hn
        have hs := savedFullFoldPhaseSavings_lower (phase trial) hphase0 hphaseCap _
          (List.get_mem _ term)
        change _ ≤ α-η
        dsimp only [α]
        linarith
      _ = _ := by
        have hlen : (savedFullFoldPhaseSavings (phase trial)).length = 11 := rfl
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hlen, nsmul_eq_mul,
          Nat.cast_ofNat, mul_assoc]
  calc
    _ ≤ ∑ _trial ∈ attempts, 11*C*n^(α-η) := Finset.sum_le_sum htrial
    _ = (attempts.card : ℝ)*(11*C*n^(α-η)) := by simp
    _ ≤ (poolConstant*n^η)*(11*C*n^(α-η)) :=
      mul_le_mul_of_nonneg_right hcount' (by positivity)
    _ = _ := by
      change _ = (11*C*poolConstant)*n^α
      calc
        _ = (11*C*poolConstant)*(n^η*n^(α-η)) := by ring
        _ = _ := by rw [← Real.rpow_add hn0, show η+(α-η) = α by ring]

theorem savedFullFoldTrialMultiplicity_le {Trial : Type*} (attempts : Finset Trial)
    (n : ℝ) (hn : 1 ≤ n) (factors : Trial → ℕ)
    (hfactors : ∀ trial ∈ attempts, factors trial ≤ APSPResearch.fullFoldWitnessPrimeRounds)
    (C poolConstant : ℝ) (hC : 0 ≤ C) (_hpool : 0 ≤ poolConstant)
    (hcount : (attempts.card : ℝ) ≤ poolConstant *
      n^(APSPResearch.fullFoldWitnessBlockExponent/APSPResearch.fullFoldWitnessPrimeRounds)) :
    let η := APSPResearch.fullFoldWitnessBlockExponent/APSPResearch.fullFoldWitnessPrimeRounds
    let phase := fun trial => η*(factors trial : ℝ)
    ∀ (cost : ∀ trial, Fin (savedFullFoldPhaseSavings (phase trial)).length → ℝ),
      (∀ trial ∈ attempts, ∀ term, cost trial term ≤ C *
        n^(3-(savedFullFoldPhaseSavings (phase trial)).get term-η+1/10^12)) →
      (∑ trial ∈ attempts, ∑ term, cost trial term) ≤
        (11*C*poolConstant)*n^(29913519478954/10^13 : ℝ) := by
  intro η phase cost hcost
  simpa only [sub_add_cancel] using savedFullFoldTrialMultiplicity_withAllowance_le
    attempts n hn factors hfactors C poolConstant hC hcount (1/10^12) cost hcost

/-- Each stage can test at most the initial sieve pool, even when the same
prime is tested during several stages. This is the count used by the saved
prime-pool exponent charge. -/
theorem savedFullFoldPrimeAttemptCount_le {Stage : Type*} [DecidableEq Stage]
    (stages : Finset Stage) (attempts : Finset (Stage × ℕ))
    (n cutoff gapBits : ℕ) (hn : 1 ≤ n) (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (hAttempt : attempts ⊆ stages ×ˢ
      (APSPResearch.foldedPrimePoolList
        (APSPResearch.foldedPrimePoolStart cutoff gapBits (APSPResearch.fullFoldWitnessBlock n)
          APSPResearch.fullFoldWitnessPrimeRounds)).toFinset) :
    (attempts.card : ℝ) ≤
      ((stages.card : ℝ)*(2*cutoff+72*gapBits)) *
        (n : ℝ)^(APSPResearch.fullFoldWitnessBlockExponent/APSPResearch.fullFoldWitnessPrimeRounds) := by
  let P := APSPResearch.foldedPrimePoolStart cutoff gapBits (APSPResearch.fullFoldWitnessBlock n)
    APSPResearch.fullFoldWitnessPrimeRounds
  let pool := APSPResearch.foldedPrimePoolList P
  let η := APSPResearch.fullFoldWitnessBlockExponent/APSPResearch.fullFoldWitnessPrimeRounds
  have hcount : attempts.card ≤ stages.card*pool.length := by
    refine (Finset.card_le_card hAttempt).trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul_left _ (List.toFinset_card_le pool)
  have hpool := (APSPResearch.fullFoldWitnessSchedule_rate hn hcutoff hgap [] (by simp)).2.2
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hη : 0 ≤ η := by
    unfold η APSPResearch.fullFoldWitnessBlockExponent
    positivity
  have hpow := Real.one_le_rpow hnR hη
  have hcap : (pool.length : ℝ) ≤ (2*cutoff+72*gapBits)*(n : ℝ)^η := by
    change (pool.length : ℝ) ≤ 2*cutoff+72*gapBits*(n : ℝ)^η at hpool
    refine hpool.trans ?_
    rw [add_mul]
    have hconst := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 2*cutoff by positivity)
    linarith
  calc
    _ ≤ (stages.card : ℝ)*pool.length := by exact_mod_cast hcount
    _ ≤ (stages.card : ℝ)*((2*cutoff+72*gapBits)*(n : ℝ)^η) :=
      mul_le_mul_of_nonneg_left hcap (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

/-- Charge the saved candidate-prime budget directly against the sieve pool.
Different stages may use the same prime, with every stage/prime pair
accounted for. -/
theorem savedFullFoldSieveTrialWork_le {Stage : Type*} [DecidableEq Stage]
    (stages : Finset Stage) (attempts : Finset (Stage × ℕ))
    (n cutoff gapBits : ℕ) (hn : 1 ≤ n) (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (factors : Stage × ℕ → ℕ)
    (hfactors : ∀ trial ∈ attempts, factors trial ≤ APSPResearch.fullFoldWitnessPrimeRounds)
    (hAttempt : attempts ⊆ stages ×ˢ
      (APSPResearch.foldedPrimePoolList
        (APSPResearch.foldedPrimePoolStart cutoff gapBits (APSPResearch.fullFoldWitnessBlock n)
          APSPResearch.fullFoldWitnessPrimeRounds)).toFinset)
    (C : ℝ) (hC : 0 ≤ C) :
    let η := APSPResearch.fullFoldWitnessBlockExponent/APSPResearch.fullFoldWitnessPrimeRounds
    let phase := fun trial => η*(factors trial : ℝ)
    ∀ (cost : ∀ trial, Fin (savedFullFoldPhaseSavings (phase trial)).length → ℝ),
      (∀ trial ∈ attempts, ∀ term, cost trial term ≤ C *
        (n : ℝ)^(3-(savedFullFoldPhaseSavings (phase trial)).get term-η+1/10^12)) →
      (∑ trial ∈ attempts, ∑ term, cost trial term) ≤
        (11*C*((stages.card : ℝ)*(2*cutoff+72*gapBits))) *
          (n : ℝ)^(29913519478954/10^13 : ℝ) := by
  exact savedFullFoldTrialMultiplicity_le attempts n (by exact_mod_cast hn) factors hfactors
    C ((stages.card : ℝ)*(2*cutoff+72*gapBits)) hC (by positivity)
    (savedFullFoldPrimeAttemptCount_le stages attempts n cutoff gapBits hn hcutoff hgap hAttempt)

/-- The sieve charge and a polylogarithmic number of stages fit the endpoint
when the phase routines use at most half of the certified overhead reserve. -/
theorem savedFullFoldSieveTrialWork_polylog {Stage : Type*} [DecidableEq Stage]
    (p K C : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (cutoff gapBits : ℕ) (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (stages : Finset Stage) (attempts : Finset (Stage × ℕ))
        (factors : Stage × ℕ → ℕ),
        (stages.card : ℝ) ≤ K * Real.log n ^ p →
        (∀ trial ∈ attempts, factors trial ≤ APSPResearch.fullFoldWitnessPrimeRounds) →
        attempts ⊆ stages ×ˢ
          (APSPResearch.foldedPrimePoolList
            (APSPResearch.foldedPrimePoolStart cutoff gapBits (APSPResearch.fullFoldWitnessBlock n)
              APSPResearch.fullFoldWitnessPrimeRounds)).toFinset →
        let η := APSPResearch.fullFoldWitnessBlockExponent/APSPResearch.fullFoldWitnessPrimeRounds
        let phase := fun trial => η*(factors trial : ℝ)
        ∀ (cost : ∀ trial, Fin (savedFullFoldPhaseSavings (phase trial)).length → ℝ),
          (∀ trial ∈ attempts, ∀ term, cost trial term ≤ C *
            (n : ℝ)^(3-(savedFullFoldPhaseSavings (phase trial)).get term-η+1/(2*10^12))) →
          (∑ trial ∈ attempts, ∑ term, cost trial term) ≤
            (11*C*K*(2*cutoff+72*gapBits))*(n : ℝ)^(29913519478954/10^13 : ℝ) := by
  let δ : ℝ := 1/(2*10^12)
  have hδ : 0 < δ := by norm_num [δ]
  have hlog := (isLittleO_log_rpow_rpow_atTop p hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [hlogNat, Filter.eventually_ge_atTop (1 : ℕ)] with n hnlog hn
  intro stages attempts factors hstages hfactors hAttempt η phase cost hcost
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hlog' : Real.log n ^ p ≤ (n : ℝ)^δ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)] using hnlog)
  let M : ℝ := 2*cutoff+72*gapBits
  let E : ℝ := 29913519478954/10^13-1/10^12+δ
  have hM : 0 ≤ M := by unfold M; positivity
  have hcount := savedFullFoldPrimeAttemptCount_le stages attempts n cutoff gapBits hn hcutoff hgap hAttempt
  have hcard : (stages.card : ℝ) ≤ K*(n : ℝ)^δ :=
    hstages.trans (mul_le_mul_of_nonneg_left hlog' hK)
  calc
    _ ≤ (11*C*((stages.card : ℝ)*M))*(n : ℝ)^E :=
      savedFullFoldTrialMultiplicity_withAllowance_le attempts n hnR factors hfactors C
        ((stages.card : ℝ)*M) hC hcount δ cost hcost
    _ ≤ (11*C*(K*(n : ℝ)^δ*M))*(n : ℝ)^E := by
      gcongr
    _ = (11*C*K*M)*(n : ℝ)^(29913519478954/10^13 : ℝ) := by
      rw [show (11*C*(K*(n : ℝ)^δ*M))*(n : ℝ)^E =
        (11*C*K*M)*((n : ℝ)^δ*(n : ℝ)^E) by ring, ← Real.rpow_add hpos]
      rw [show δ+E = (29913519478954/10^13 : ℝ) by norm_num [δ, E]]

/-- The equality-stage budget is logarithmic in the matrix dimension when
the input incidence count is bounded by a fixed polynomial. -/
theorem equalityStageBudget_log_le {n incidences degree : ℕ} (hn : 2 ≤ n)
    (hincidences : incidences ≤ n^degree) :
    ((Nat.log 2 incidences+1 : ℕ) : ℝ) ≤
      ((degree : ℝ)+1) / Real.log 2 * Real.log n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
  have hpow : (2 : ℝ)^(Nat.log 2 incidences) ≤ (n : ℝ)^degree := by
    exact_mod_cast (show 2^(Nat.log 2 incidences) ≤ n^degree by
      by_cases hzero : incidences = 0
      · subst incidences
        simp only [Nat.log_zero_right, pow_zero]
        exact Nat.succ_le_of_lt (by positivity)
      · exact (Nat.pow_log_le_self 2 hzero).trans hincidences)
  have hm := Real.log_le_log (show 0 < (2 : ℝ)^(Nat.log 2 incidences) by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hm
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linarith only [hm, hlogn]

/-- Charge the actual range of equality stages from its initial incidence bound. -/
theorem savedFullFoldEqualityTrialWork_le (degree cutoff gapBits : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ incidences ≤ n^degree,
      ∀ (attempts : Finset (ℕ × ℕ)) (factors : ℕ × ℕ → ℕ),
        (∀ trial ∈ attempts, factors trial ≤ APSPResearch.fullFoldWitnessPrimeRounds) →
        attempts ⊆ (Finset.range (Nat.log 2 incidences+1)) ×ˢ
          (APSPResearch.foldedPrimePoolList
            (APSPResearch.foldedPrimePoolStart cutoff gapBits (APSPResearch.fullFoldWitnessBlock n)
              APSPResearch.fullFoldWitnessPrimeRounds)).toFinset →
        let η := APSPResearch.fullFoldWitnessBlockExponent/APSPResearch.fullFoldWitnessPrimeRounds
        let phase := fun trial => η*(factors trial : ℝ)
        ∀ (cost : ∀ trial, Fin (savedFullFoldPhaseSavings (phase trial)).length → ℝ),
          (∀ trial ∈ attempts, ∀ term, cost trial term ≤ C *
            (n : ℝ)^(3-(savedFullFoldPhaseSavings (phase trial)).get term-η+1/(2*10^12))) →
          (∑ trial ∈ attempts, ∑ term, cost trial term) ≤
            (11*C*(((degree : ℝ)+1)/Real.log 2)*(2*cutoff+72*gapBits))*
              (n : ℝ)^(29913519478954/10^13 : ℝ) := by
  let K := ((degree : ℝ)+1)/Real.log 2
  have hK : 0 ≤ K := div_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  filter_upwards [savedFullFoldSieveTrialWork_polylog (Stage := ℕ) 1 K C hK hC cutoff gapBits
    hcutoff hgap, Filter.eventually_ge_atTop (2 : ℕ)] with n hbudget hn
  intro incidences hincidences attempts factors hfactors hAttempt
  refine hbudget _ attempts factors ?_ hfactors hAttempt
  simpa only [Finset.card_range, Real.rpow_one] using equalityStageBudget_log_le hn hincidences

end APSP.PriceCertificate

end

/-! ### merged from `CertificateReflectionArith` -/

section

/-!
Kernel-friendly exact rational arithmetic for the price certificate.

`F` stores the rational `num / (den+1)` without normalization, so each
operation is a few GMP-accelerated `Nat`/`Int` steps in the kernel. Every
operation has a value lemma, so mirrored computations equal the original
`ℚ` computations exactly, including outward rounding.
-/

namespace APSP.PriceCertificate.CertificateReflection

open APSP.PriceCertificate

/-- The rational `num / (den+1)`. -/
structure F where
  num : Int
  den : Nat

namespace F

def val (x : F) : ℚ := (x.num : ℚ) / ((x.den : ℚ) + 1)

theorem den_pos (x : F) : (0 : ℚ) < (x.den : ℚ) + 1 := by positivity

def ofRat (q : ℚ) : F := ⟨q.num, q.den - 1⟩
def ofInt (n : Int) : F := ⟨n, 0⟩
def zero : F := ⟨0, 0⟩

def add (x y : F) : F :=
  if Nat.beq x.den y.den then ⟨x.num + y.num, x.den⟩
  else ⟨x.num * ((y.den + 1 : Nat) : Int) + y.num * ((x.den + 1 : Nat) : Int),
    x.den * y.den + x.den + y.den⟩

def neg (x : F) : F := ⟨-x.num, x.den⟩
def sub (x y : F) : F := add x (neg y)
def mul (x y : F) : F := ⟨x.num * y.num, x.den * y.den + x.den + y.den⟩

def inv (x : F) : F :=
  match x.num with
  | .ofNat 0 => zero
  | .ofNat (n+1) => ⟨((x.den + 1 : Nat) : Int), n⟩
  | .negSucc n => ⟨-((x.den + 1 : Nat) : Int), n⟩

def div (x y : F) : F := mul x (inv y)

def le (x y : F) : Bool := decide (x.num * ((y.den + 1 : Nat) : Int) ≤ y.num * ((x.den + 1 : Nat) : Int))
def lt (x y : F) : Bool := decide (x.num * ((y.den + 1 : Nat) : Int) < y.num * ((x.den + 1 : Nat) : Int))

def min (x y : F) : F := if le x y then x else y
def max (x y : F) : F := if le x y then y else x

def floor (x : F) : Int := x.num / ((x.den + 1 : Nat) : Int)

/-- Signed power through the accelerated `Nat.pow`. -/
def pow (x : F) (n : Nat) : F :=
  let m : Int := ((x.num.natAbs ^ n : Nat) : Int)
  ⟨if x.num < 0 ∧ n % 2 = 1 then -m else m, (x.den + 1) ^ n - 1⟩

theorem den_cast (x : F) : (((x.den + 1 : Nat) : Int) : ℚ) = (x.den : ℚ) + 1 := by push_cast; ring

theorem val_eq (x : F) : x.val = (x.num : ℚ) / (((x.den + 1 : Nat) : Int) : ℚ) := by
  rw [den_cast]; rfl

@[simp] theorem val_ofRat (q : ℚ) : (ofRat q).val = q := by
  have h : ((q.den - 1 : ℕ) : ℚ) + 1 = q.den := by
    have := q.den_pos
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  simp only [val, ofRat, h, Rat.num_div_den]

@[simp] theorem val_ofInt (n : Int) : (ofInt n).val = n := by simp [val, ofInt]

@[simp] theorem val_zero : zero.val = 0 := by simp [val, zero]

@[simp] theorem val_add (x y : F) : (add x y).val = x.val + y.val := by
  have hx := x.den_pos
  have hy := y.den_pos
  unfold add
  split
  next h =>
    have h' : x.den = y.den := Nat.eq_of_beq_eq_true h
    simp only [val, h', Int.cast_add, add_div]
  next =>
    simp only [val]
    push_cast
    field_simp
    ring

@[simp] theorem val_neg (x : F) : (neg x).val = -x.val := by
  simp [val, neg, neg_div]

@[simp] theorem val_sub (x y : F) : (sub x y).val = x.val - y.val := by
  simp [sub, sub_eq_add_neg]

@[simp] theorem val_mul (x y : F) : (mul x y).val = x.val * y.val := by
  have hx := x.den_pos
  have hy := y.den_pos
  simp only [val, mul]
  push_cast
  field_simp
  ring

@[simp] theorem val_inv (x : F) : (inv x).val = x.val⁻¹ := by
  obtain ⟨num, den⟩ := x
  have hd : (0 : ℚ) < (den : ℚ) + 1 := by positivity
  cases num with
  | ofNat n =>
    cases n with
    | zero => simp [inv, val, zero]
    | succ n =>
      simp only [inv, val, Int.ofNat_eq_natCast]
      push_cast
      field_simp
  | negSucc n =>
    simp only [inv, val, Int.cast_negSucc]
    push_cast
    have hn : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    field_simp

@[simp] theorem val_div (x y : F) : (div x y).val = x.val / y.val := by
  simp [div, div_eq_mul_inv]

theorem le_iff (x y : F) : le x y = decide (x.val ≤ y.val) := by
  have hx := x.den_pos
  have hy := y.den_pos
  unfold le
  congr 1
  apply propext
  rw [val, val, div_le_div_iff₀ hx hy, ← den_cast, ← den_cast]
  exact_mod_cast Iff.rfl

theorem lt_iff (x y : F) : lt x y = decide (x.val < y.val) := by
  have hx := x.den_pos
  have hy := y.den_pos
  unfold lt
  congr 1
  apply propext
  rw [val, val, div_lt_div_iff₀ hx hy, ← den_cast, ← den_cast]
  exact_mod_cast Iff.rfl

@[simp] theorem val_min (x y : F) : (min x y).val = Min.min x.val y.val := by
  unfold min
  rw [le_iff]
  by_cases h : x.val ≤ y.val
  · simp [h, min_eq_left h]
  · simp [h, min_eq_right (le_of_not_ge h)]

@[simp] theorem val_max (x y : F) : (max x y).val = Max.max x.val y.val := by
  unfold max
  rw [le_iff]
  by_cases h : x.val ≤ y.val
  · simp [h, max_eq_right h]
  · simp [h, max_eq_left (le_of_not_ge h)]

theorem floor_eq (x : F) : floor x = ⌊x.val⌋ := by
  rw [val_eq, show (((x.den + 1 : Nat) : Int) : ℚ) = ((x.den + 1 : Nat) : ℚ) by push_cast; ring,
    Rat.floor_intCast_div_natCast]
  rfl

@[simp] theorem val_pow (x : F) (n : Nat) : (pow x n).val = x.val ^ n := by
  have hx := x.den_pos
  have hden : (((x.den + 1) ^ n - 1 : ℕ) : ℚ) + 1 = ((x.den : ℚ) + 1) ^ n := by
    have : 1 ≤ (x.den + 1) ^ n := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub this]; push_cast; ring
  have habs : (((x.num.natAbs ^ n : ℕ) : ℤ) : ℚ) = |(x.num : ℚ)| ^ n := by
    push_cast
    rfl
  simp only [val, pow, hden, div_pow]
  congr 1
  split
  next h =>
    obtain ⟨hneg, hodd⟩ := h
    have hodd' : Odd n := Nat.odd_iff.mpr hodd
    rw [Int.cast_neg, habs, abs_of_neg (by exact_mod_cast hneg), hodd'.neg_pow, neg_neg]
  next h =>
    rw [habs]
    by_cases hneg : x.num < 0
    · have heven : Even n := by
        rw [Nat.even_iff]
        by_contra hc
        exact h ⟨hneg, by omega⟩
      rw [abs_of_neg (by exact_mod_cast hneg), heven.neg_pow]
    · rw [abs_of_nonneg (by exact_mod_cast (not_lt.mp hneg))]

end F

/-- The certificate's rounding scale as a fraction denominator. -/
abbrev scaleDen : Nat := 2^96 - 1

namespace F

/-- `roundDown (2^96)`, short-circuiting values already on the grid. -/
def down (x : F) : F :=
  if Nat.beq x.den scaleDen then x
  else ⟨(x.num * ((2^96 : Nat) : Int)) / ((x.den + 1 : Nat) : Int), scaleDen⟩

def up (x : F) : F := neg (down (neg x))

theorem val_down (x : F) : (down x).val = roundDown ActionReplay.scale x.val := by
  have hS : ((scaleDen : ℕ) : ℚ) + 1 = ((2^96 : ℕ) : ℚ) := by norm_num [scaleDen]
  unfold down roundDown
  split
  next h =>
    have h' : x.den = scaleDen := Nat.eq_of_beq_eq_true h
    have hv : x.val = (x.num : ℚ) / ((2^96 : ℕ) : ℚ) := by simp only [val, h', hS]
    rw [hv, show (ActionReplay.scale : ℚ) = ((2^96 : ℕ) : ℚ) from rfl,
      div_mul_cancel₀ _ (by norm_num), Int.floor_intCast]
  next =>
    have hfl : (x.num * ((2^96 : Nat) : Int)) / ((x.den + 1 : Nat) : Int) =
        ⌊x.val * (ActionReplay.scale : ℚ)⌋ := by
      have := floor_eq ⟨x.num * ((2^96 : Nat) : Int), x.den⟩
      simp only [floor] at this
      rw [this]
      congr 1
      simp only [val, ActionReplay.scale]
      push_cast
      ring
    simp only [val, hfl, hS]

theorem val_up (x : F) : (up x).val = roundUp ActionReplay.scale x.val := by
  simp [up, val_down, roundUp]

end F

/-- Intervals with `F` endpoints. -/
structure FI where
  lo : F
  hi : F

namespace FI

def val (a : FI) : Interval := ⟨a.lo.val, a.hi.val⟩

def point (x : F) : FI := ⟨x, x⟩
def enclose (lo hi : F) : FI := ⟨F.down lo, F.up hi⟩
def addSlow (a b : FI) : FI := enclose (F.add a.lo b.lo) (F.add a.hi b.hi)
def onGrid (a : FI) : Bool := Nat.beq a.lo.den scaleDen && Nat.beq a.hi.den scaleDen
def add (a b : FI) : FI :=
  if onGrid a && onGrid b then ⟨⟨a.lo.num + b.lo.num, scaleDen⟩, ⟨a.hi.num + b.hi.num, scaleDen⟩⟩
  else addSlow a b
def neg (a : FI) : FI := ⟨F.neg a.hi, F.neg a.lo⟩
def sub (a b : FI) : FI := add a (neg b)
def mul (a b : FI) : FI :=
  enclose (F.min (F.min (F.mul a.lo b.lo) (F.mul a.lo b.hi)) (F.min (F.mul a.hi b.lo) (F.mul a.hi b.hi)))
    (F.max (F.max (F.mul a.lo b.lo) (F.mul a.lo b.hi)) (F.max (F.mul a.hi b.lo) (F.mul a.hi b.hi)))
/-- Multiplication by a point interval, with two products instead of four. -/
def mulPtSlow (x : F) (b : FI) : FI :=
  let p := F.mul x b.lo
  let q := F.mul x b.hi
  if F.le p q then enclose p q else enclose q p

/-- Grid case: one integer product and one division per endpoint. -/
def mulPtGrid (x : F) (L H : Int) : FI :=
  let D : Int := ((x.den + 1 : Nat) : Int)
  let p := x.num * L
  let q := x.num * H
  if p ≤ q then ⟨⟨p / D, scaleDen⟩, ⟨-((-q) / D), scaleDen⟩⟩
  else ⟨⟨q / D, scaleDen⟩, ⟨-((-p) / D), scaleDen⟩⟩

def mulPt (x : F) (b : FI) : FI :=
  if Nat.beq b.lo.den scaleDen && Nat.beq b.hi.den scaleDen then mulPtGrid x b.lo.num b.hi.num
  else mulPtSlow x b
def inv (a : FI) : FI := enclose (F.inv a.hi) (F.inv a.lo)
def div (a b : FI) : FI := mul a (inv b)

@[simp] theorem val_point (x : F) : (point x).val = Interval.point x.val := rfl

theorem val_enclose (lo hi : F) : (enclose lo hi).val = Interval.enclose ActionReplay.scale lo.val hi.val := by
  simp [enclose, val, Interval.enclose, F.val_down, F.val_up]

theorem val_addSlow (a b : FI) : (addSlow a b).val = Interval.add ActionReplay.scale a.val b.val := by
  unfold addSlow; rw [val_enclose]; simp [Interval.add, val]

@[simp] theorem val_add (a b : FI) : (add a b).val = Interval.add ActionReplay.scale a.val b.val := by
  unfold add
  split
  next h =>
    simp only [onGrid, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rw [← val_addSlow]
    unfold addSlow enclose F.up F.down F.add F.neg
    simp [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4]
  next => exact val_addSlow a b

@[simp] theorem val_neg (a : FI) : (neg a).val = a.val.neg := by
  simp [neg, val, Interval.neg]

@[simp] theorem val_sub (a b : FI) :
    (sub a b).val = Interval.add ActionReplay.scale a.val b.val.neg := by
  simp [sub]

@[simp] theorem val_mul (a b : FI) : (mul a b).val = Interval.mul ActionReplay.scale a.val b.val := by
  unfold mul; rw [val_enclose]; simp [Interval.mul, val]

theorem val_sorted (p q : F) :
    (if F.le p q then enclose p q else enclose q p).val =
      Interval.enclose ActionReplay.scale (Min.min p.val q.val) (Max.max p.val q.val) := by
  rw [F.le_iff]
  by_cases h : p.val ≤ q.val
  · simp only [h, decide_true, ite_true, val_enclose, min_eq_left h, max_eq_right h]
  · have h' := le_of_not_ge h
    simp only [h, decide_false, Bool.false_eq_true, ite_false, val_enclose,
      min_eq_right h', max_eq_left h']

theorem val_mulPtSlow (x : F) (b : FI) :
    (mulPtSlow x b).val = Interval.mul ActionReplay.scale (Interval.point x.val) b.val := by
  simp only [mulPtSlow]
  rw [val_sorted]
  simp [Interval.mul, Interval.point, val]

theorem hS96 : ((scaleDen : ℕ) : ℚ) + 1 = (2 : ℚ)^96 := by norm_num [scaleDen]

theorem grid_down (n : Int) (d : Nat) :
    (⟨n / ((d + 1 : Nat) : Int), scaleDen⟩ : F).val =
      roundDown ActionReplay.scale ((⟨n, d⟩ : F).val / (2 : ℚ)^96) := by
  have h := F.floor_eq ⟨n, d⟩
  simp only [F.floor] at h
  simp only [roundDown, F.val, hS96, h, ActionReplay.scale]
  push_cast
  congr 3
  field_simp
  norm_num

theorem grid_up (n : Int) (d : Nat) :
    (⟨-((-n) / ((d + 1 : Nat) : Int)), scaleDen⟩ : F).val =
      roundUp ActionReplay.scale ((⟨n, d⟩ : F).val / (2 : ℚ)^96) := by
  have h := grid_down (-n) d
  simp only [roundUp]
  rw [← neg_div, show -(⟨n, d⟩ : F).val = (⟨-n, d⟩ : F).val by simp [F.val, neg_div], ← h]
  simp [F.val, neg_div]

theorem val_mulPtGrid (x : F) (L H : Int) :
    (mulPtGrid x L H).val = Interval.mul ActionReplay.scale (Interval.point x.val)
      ⟨(⟨L, scaleDen⟩ : F).val, (⟨H, scaleDen⟩ : F).val⟩ := by
  have hP : ∀ M : Int, (⟨x.num * M, x.den⟩ : F).val / (2 : ℚ)^96 = x.val * (⟨M, scaleDen⟩ : F).val := by
    intro M
    simp only [F.val, hS96]
    push_cast
    ring
  have hpos : (0 : ℚ) < ((x.den : ℚ) + 1) * (2 : ℚ)^96 := by positivity
  have hcmp : (x.num * L ≤ x.num * H) ↔ x.val * (⟨L, scaleDen⟩ : F).val ≤ x.val * (⟨H, scaleDen⟩ : F).val := by
    rw [← hP, ← hP]
    simp only [F.val]
    rw [div_div, div_div, div_le_div_iff_of_pos_right hpos]
    exact_mod_cast Iff.rfl
  unfold mulPtGrid
  simp only [Interval.mul, Interval.point, min_self, max_self, Interval.enclose]
  split
  next h =>
    have h' := hcmp.mp h
    simp only [val, grid_down, grid_up, hP, min_eq_left h', max_eq_right h']
  next h =>
    have h' := le_of_lt (lt_of_not_ge (fun hh => h (hcmp.mpr hh)))
    simp only [val, grid_down, grid_up, hP, min_eq_right h', max_eq_left h']

@[simp] theorem val_mulPt (x : F) (b : FI) :
    (mulPt x b).val = Interval.mul ActionReplay.scale (Interval.point x.val) b.val := by
  unfold mulPt
  split
  next h =>
    simp only [Bool.and_eq_true] at h
    have h1 : b.lo.den = scaleDen := Nat.eq_of_beq_eq_true h.1
    have h2 : b.hi.den = scaleDen := Nat.eq_of_beq_eq_true h.2
    rw [val_mulPtGrid]
    congr 2
    · show (⟨b.lo.num, scaleDen⟩ : F).val = b.lo.val
      rw [← h1]
    · show (⟨b.hi.num, scaleDen⟩ : F).val = b.hi.val
      rw [← h2]
  next => exact val_mulPtSlow x b

@[simp] theorem val_inv (a : FI) : (inv a).val = Interval.inv ActionReplay.scale a.val := by
  unfold inv; rw [val_enclose]; simp [Interval.inv, val]

@[simp] theorem val_div (a b : FI) : (div a b).val = Interval.div ActionReplay.scale a.val b.val := by
  simp [div, Interval.div]

end FI

end APSP.PriceCertificate.CertificateReflection

end

/-! ### merged from `CertificateReflectionLog` -/

section

/-!
Exact `F`-arithmetic mirror of `ActionReplay.logInterval` and of the
certificate's entropy tangents, with a lazily built memo trie over the
16-bit tangent index. The kernel caches the evaluated trie leaves, so each
tangent pair is computed at most once per kernel check.
-/

namespace APSP.PriceCertificate.CertificateReflection

open APSP.PriceCertificate ActionReplay

open private logPartialSum from Submission.M5
open private logTwo pt from Submission.M5

namespace F
def one : F := ⟨1, 0⟩
def two : F := ⟨2, 0⟩
@[simp] theorem val_one : one.val = 1 := by simp [one, val]
@[simp] theorem val_two : two.val = 2 := by norm_num [two, val]
end F

/-! ### Logarithm -/

def fsum : List F → F
  | [] => F.zero
  | x :: xs => F.add x (fsum xs)

@[simp] theorem val_fsum (xs : List F) : (fsum xs).val = (xs.map F.val).sum := by
  induction xs with
  | nil => simp [fsum]
  | cons x xs ih => simp [fsum, ih]

def fLogPartial (N : Nat) (z : F) : F :=
  fsum ((List.range N).map fun k => F.div (F.mul F.two (F.pow z (2*k+1))) ⟨(2*k+1 : Nat), 0⟩)

theorem val_fLogPartial (N : Nat) (z : F) : (fLogPartial N z).val = logPartialSum N z.val := by
  simp only [fLogPartial, val_fsum, logPartialSum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, F.val_div, F.val_mul, F.val_two, F.val_pow]
  congr 1
  simp [F.val]

def fLogUnit (y : F) : F × F :=
  let z := F.div (F.sub y F.one) (F.add y F.one)
  let truncated := fLogPartial 32 z
  let tail := F.div (F.mul F.two (F.pow z (2*32+1)))
    (F.mul ⟨(2*32+1 : Nat), 0⟩ (F.sub F.one (F.pow z 2)))
  (F.down truncated, F.up (F.add truncated tail))

theorem val_fLogUnit (y : F) :
    ((fLogUnit y).1.val, (fLogUnit y).2.val) = logUnitInterval scale 32 y.val := by
  simp only [fLogUnit, logUnitInterval, F.val_down, F.val_up, F.val_add, F.val_div, F.val_mul,
    F.val_sub, F.val_one, F.val_two, F.val_pow, val_fLogPartial]
  congr 3
  norm_num [F.val]

/-! Single-denominator evaluation of the series for `y ≥ 1`. -/

def oddLcm : Nat := 18472920064106597929865025

theorem odd_dvd_oddLcm : ∀ k < 32, (2*k+1) ∣ 2 * oddLcm := by decide +kernel

theorem oddLcm_pos : 0 < oddLcm := by decide +kernel

attribute [irreducible] oddLcm

def seriesNum (p q : Nat) : Nat :=
  ((List.range 32).map fun k => (2 * oddLcm / (2*k+1)) * p^(2*k+1) * q^(62-2*k)).sum

theorem sum_div_map (ks : List ℕ) (f : ℕ → ℕ) (g : ℕ → ℚ) (D : ℚ)
    (h : ∀ k ∈ ks, (f k : ℚ)/D = g k) : (((ks.map f).sum : ℕ) : ℚ)/D = (ks.map g).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    rw [h k List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem seriesNum_eq (p q : Nat) (hq : 0 < q) :
    (seriesNum p q : ℚ) / ((oddLcm : ℚ) * (q : ℚ)^63) = logPartialSum 32 ((p : ℚ)/q) := by
  unfold seriesNum logPartialSum
  apply sum_div_map
  intro k hk
  have hk' : k < 32 := List.mem_range.mp hk
  have hdvd := odd_dvd_oddLcm k hk'
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hL : (0 : ℚ) < oddLcm := by exact_mod_cast oddLcm_pos
  have hc : ((2 * oddLcm / (2*k+1) : ℕ) : ℚ) = 2 * (oddLcm : ℚ) / (2*k+1) := by
    rw [Nat.cast_div hdvd (by positivity)]; push_cast; ring
  have h63 : (q : ℚ)^63 = (q : ℚ)^(2*k+1) * (q : ℚ)^(62-2*k) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [hc, h63, div_pow]
  field_simp

theorem toNat_val (y : F) (hy : ((y.den + 1 : Nat) : Int) ≤ y.num) :
    y.val = ((y.num.toNat : ℕ) : ℚ) / ((y.den + 1 : ℕ) : ℚ) := by
  have h : ((y.num.toNat : ℕ) : ℤ) = y.num := Int.toNat_of_nonneg (by omega)
  rw [F.val]
  congr 1
  · exact_mod_cast h.symm
  · push_cast; ring

/-- `logUnitInterval scale 32` with a single exact denominator when `y ≥ 1`. -/
def fLogUnitFast (y : F) : F × F :=
  if ((y.den + 1 : Nat) : Int) ≤ y.num then
    let b : Nat := y.den + 1
    let a : Nat := y.num.toNat
    let p := a - b
    let q := a + b
    let trunc : F := ⟨seriesNum p q, oddLcm * q^63 - 1⟩
    let tail : F := ⟨2 * p^65, 65 * q^63 * (q^2 - p^2) - 1⟩
    (F.down trunc, F.up (F.add trunc tail))
  else fLogUnit y

theorem val_fLogUnitFast (y : F) :
    ((fLogUnitFast y).1.val, (fLogUnitFast y).2.val) = logUnitInterval scale 32 y.val := by
  unfold fLogUnitFast
  split
  next hy =>
    set b : ℕ := y.den + 1 with hb
    set a : ℕ := y.num.toNat with ha
    have hab : b ≤ a := by
      have : ((a : ℕ) : ℤ) = y.num := Int.toNat_of_nonneg (by omega)
      omega
    have hb0 : 0 < b := by omega
    set p := a - b
    set q := a + b
    have hq : 0 < q := by omega
    have hpq : p < q := by omega
    have hyv : y.val = (a : ℚ) / b := toNat_val y hy
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb0
    have hz : (y.val - 1) / (y.val + 1) = (p : ℚ) / q := by
      rw [hyv]
      have hp : (p : ℚ) = a - b := by push_cast [p, Nat.cast_sub hab]; ring
      have hq' : (q : ℚ) = a + b := by push_cast [q]; ring
      rw [hp, hq']
      have : (a : ℚ) + b ≠ 0 := by positivity
      field_simp
    have hL : 1 ≤ oddLcm * q^63 := Nat.mul_pos oddLcm_pos (pow_pos hq 63)
    have htrunc : (⟨seriesNum p q, oddLcm * q^63 - 1⟩ : F).val = logPartialSum 32 ((p : ℚ)/q) := by
      have hD : ((oddLcm * q^63 - 1 : ℕ) : ℚ) + 1 = (oddLcm : ℚ) * (q : ℚ)^63 := by
        rw [Nat.cast_sub hL]; push_cast; ring
      rw [← seriesNum_eq p q hq]
      simp only [F.val, hD, Int.cast_natCast]
    have hsq : p^2 < q^2 := Nat.pow_lt_pow_left hpq (by norm_num)
    have hT : 1 ≤ 65 * q^63 * (q^2 - p^2) :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hq 63)) (Nat.sub_pos_of_lt hsq)
    have htail : (⟨2 * p^65, 65 * q^63 * (q^2 - p^2) - 1⟩ : F).val =
        2 * ((p : ℚ)/q)^(2*32+1) / ((2*(32 : ℚ)+1) * (1 - ((p : ℚ)/q)^2)) := by
      rw [F.val, Nat.cast_sub hT]
      have hq' : (0 : ℚ) < q := by exact_mod_cast hq
      have hsq' : ((p : ℚ))^2 < (q : ℚ)^2 := by exact_mod_cast hsq
      have hne : (q : ℚ)^2 - (p : ℚ)^2 ≠ 0 := (sub_pos.mpr hsq').ne'
      have h1 : 1 - ((p : ℚ)/q)^2 = ((q : ℚ)^2 - (p : ℚ)^2)/(q : ℚ)^2 := by
        field_simp
      push_cast [Nat.cast_sub hsq.le]
      rw [h1, div_pow]
      field_simp
      ring
    simp only [logUnitInterval, hz, F.val_down, F.val_up, F.val_add]
    rw [show a - b = p from rfl, show a + b = q from rfl, htrunc, htail]
    norm_num
  next => exact val_fLogUnit y

def logTwoLo : F := F.ofRat certificateLogTwo.1
def logTwoHi : F := F.ofRat certificateLogTwo.2

def fLogReduced (y : F) (e : Int) : FI :=
  let u := fLogUnitFast y
  let ef := F.ofInt e
  let prodLo := F.down (F.min (F.mul ef logTwoLo) (F.mul ef logTwoHi))
  let prodHi := F.up (F.max (F.mul ef logTwoLo) (F.mul ef logTwoHi))
  ⟨F.down (F.add u.1 prodLo), F.up (F.add u.2 prodHi)⟩

theorem val_fLogReduced (y : F) (e : Int) :
    (fLogReduced y e).val = reducedLogInterval scale 32 y.val e := by
  have hu := val_fLogUnitFast y
  simp only [reducedLogInterval, logReducedInterval, scale, logTwoInterval_exact,
    logReducedIntervalWithTwo]
  rw [← hu]
  simp [fLogReduced, FI.val, F.val_down, F.val_up, logTwoLo, logTwoHi, scale]

def fNormLoop : Nat → F → Int → F × Int
  | 0, y, e => (y, e)
  | fuel+1, y, e =>
    if F.lt y F.one then fNormLoop fuel (F.mul F.two y) (e-1)
    else if F.lt F.two y then fNormLoop fuel (F.div y F.two) (e+1)
    else (y, e)

theorem fNormLoop_val (fuel : Nat) (y : F) (e : Int) :
    ((fNormLoop fuel y e).1.val, (fNormLoop fuel y e).2) = normalizeLoop fuel y.val e := by
  induction fuel generalizing y e with
  | zero => rfl
  | succ fuel ih =>
    simp only [fNormLoop, normalizeLoop, F.lt_iff, F.val_one, F.val_two]
    by_cases h₁ : y.val < 1
    · simp only [h₁, decide_true, ite_true]
      rw [ih]; simp
    · by_cases h₂ : 2 < y.val
      · simp only [h₁, h₂, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
        rw [ih]; simp
      · simp [h₁, h₂]

/-- Exact mirror of `logInterval`. -/
def fLog (y : F) : FI :=
  let q := y.val
  let r := fNormLoop (Nat.log 2 q.num.natAbs + Nat.log 2 q.den + 2) y 0
  fLogReduced r.1 r.2

theorem val_fLog (y : F) : (fLog y).val = logInterval y.val := by
  have h := fNormLoop_val (Nat.log 2 y.val.num.natAbs + Nat.log 2 y.val.den + 2) y 0
  simp only [fLog, logInterval, val_fLogReduced]
  rw [show ActionReplay.normalize y.val = normalizeLoop
    (Nat.log 2 y.val.num.natAbs + Nat.log 2 y.val.den + 2) y.val 0 from rfl, ← h]

/-! ### Entropy terms -/

def logTwoF : FI := ⟨logTwoLo, logTwoHi⟩

theorem val_logTwoF : logTwoF.val = logTwo := by
  simp [logTwoF, FI.val, logTwo, logTwoLo, logTwoHi]

def fEntropy (p : F) (logP logC : FI) : FI :=
  if p.num == 0 || p.num == ((p.den + 1 : Nat) : Int) then FI.point F.zero
  else FI.add (FI.mulPt (F.neg p) logP) (FI.mulPt (F.neg (F.sub F.one p)) logC)

theorem F.val_eq_zero (p : F) : p.val = 0 ↔ p.num = 0 := by
  have := p.den_pos
  simp [F.val, div_eq_zero_iff, this.ne']

theorem F.val_eq_one (p : F) : p.val = 1 ↔ p.num = ((p.den + 1 : Nat) : Int) := by
  have := p.den_pos
  rw [F.val, div_eq_one_iff_eq this.ne', ← F.den_cast]
  exact_mod_cast Iff.rfl

theorem val_fEntropy (p : F) (logP logC : FI) :
    (fEntropy p logP logC).val = entropyInterval scale p.val logP.val logC.val := by
  unfold fEntropy entropyInterval
  by_cases h : p.val = 0 ∨ p.val = 1
  · have h' : (p.num == 0 || p.num == ((p.den + 1 : Nat) : Int)) = true := by
      rw [Bool.or_eq_true]
      rcases h with h | h
      · exact Or.inl (beq_iff_eq.mpr ((F.val_eq_zero p).mp h))
      · exact Or.inr (beq_iff_eq.mpr ((F.val_eq_one p).mp h))
    rw [if_pos h', if_pos h]
    simp [FI.val, FI.point, Interval.point]
  · have h1 : p.num ≠ 0 := fun e => h (Or.inl ((F.val_eq_zero p).mpr e))
    have h2 : p.num ≠ ((p.den + 1 : Nat) : Int) := fun e => h (Or.inr ((F.val_eq_one p).mpr e))
    have h' : (p.num == 0 || p.num == ((p.den + 1 : Nat) : Int)) = false := by
      rw [Bool.or_eq_false_iff]
      exact ⟨beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2⟩
    rw [if_neg (by rw [h']; exact Bool.false_ne_true), if_neg h]
    simp

def fBinary (y : F) : FI :=
  FI.div (fEntropy y (fLog y) (fLog (F.sub F.one y))) logTwoF

theorem val_fBinary (y : F) : (fBinary y).val = binaryWith logInterval y.val := by
  simp [fBinary, binaryWith, val_fEntropy, val_fLog, val_logTwoF]

def fBinomial (n k : F) : FI :=
  if n.num == 0 then FI.point F.zero
  else FI.div (FI.mulPt n (fEntropy (F.div k n) (fLog (F.div k n))
    (fLog (F.sub F.one (F.div k n))))) logTwoF

theorem val_fBinomial (n k : F) : (fBinomial n k).val = binomialWith logInterval n.val k.val := by
  unfold fBinomial binomialWith
  by_cases h : n.val = 0
  · rw [if_pos (by simp [(F.val_eq_zero n).mp h]), if_pos h]
    simp [FI.val, FI.point, pt, Interval.point]
  · rw [if_neg (by simpa [F.val_eq_zero] using h), if_neg h]
    simp [val_fEntropy, val_fLog, val_logTwoF, pt]

/-! ### Tangent pairs and their memo trie -/

def fTangentPair (k : Nat) : FI × FI :=
  let first := FI.div (FI.neg (fLog ⟨65536 - (k : Int), 65535⟩)) logTwoF
  let second := FI.div (FI.neg (fLog ⟨k, 65535⟩)) logTwoF
  (first, FI.add second (FI.neg first))

theorem fTangentPair_val (k : Nat) :
    ((fTangentPair k).1.val, (fTangentPair k).2.val) =
      tangentIntervals scale logTwo (logInterval ((k : ℚ)/65536)) (logInterval (1 - (k : ℚ)/65536)) := by
  have h₁ : (⟨65536 - (k : Int), 65535⟩ : F).val = 1 - (k : ℚ)/65536 := by
    simp only [F.val]; push_cast; ring
  have h₂ : (⟨k, 65535⟩ : F).val = (k : ℚ)/65536 := by
    simp only [F.val]; push_cast; ring
  simp [fTangentPair, tangentIntervals, val_fLog, h₁, h₂, val_logTwoF]

inductive Trie (α : Type) where
  | leaf (a : α)
  | node (l r : Trie α)

def mkTrie {α : Type} (f : Nat → α) : Nat → Nat → Nat → Trie α
  | 0, acc, _ => .leaf (f acc)
  | d+1, acc, pow => .node (mkTrie f d acc (2*pow)) (mkTrie f d (acc+pow) (2*pow))

def Trie.get {α : Type} : Trie α → Nat → α
  | .leaf a, _ => a
  | .node l r, i => if i % 2 = 0 then l.get (i/2) else r.get (i/2)

theorem mkTrie_get {α : Type} (f : Nat → α) (d : Nat) :
    ∀ acc pow i, (mkTrie f d acc pow).get i = f (acc + pow * (i % 2^d)) := by
  induction d with
  | zero => intro acc pow i; simp [mkTrie, Trie.get, Nat.mod_one]
  | succ d ih =>
    intro acc pow i
    have hmod : i % 2^(d+1) = i % 2 + 2 * (i / 2 % 2^d) := by
      rw [pow_succ, mul_comm, Nat.mod_mul]
    simp only [mkTrie, Trie.get]
    split
    next h => rw [ih, hmod, h]; congr 1; ring
    next h =>
      have h1 : i % 2 = 1 := by omega
      rw [ih, hmod, h1]; congr 1; ring

/-- The lazily expanded memo table of tangent pairs. -/
def tanTrie : Trie (FI × FI) := mkTrie fTangentPair 16 0 1

theorem tanTrie_get (i : Nat) (hi : i < 65536) : tanTrie.get i = fTangentPair i := by
  rw [tanTrie, mkTrie_get, Nat.mod_eq_of_lt (by simpa using hi)]
  simp

def fTangentIdx (n k : F) : Int :=
  if n.num == 0 then 32768
  else max 1 (min 65535 (F.floor (F.add (F.div (F.mul ⟨65536, 0⟩ k) n) ⟨1, 1⟩)))

theorem fTangentIdx_range (n k : F) : 1 ≤ fTangentIdx n k ∧ fTangentIdx n k ≤ 65535 := by
  unfold fTangentIdx
  split
  · omega
  · constructor
    · exact le_max_left _ _
    · exact max_le (by omega) (min_le_left _ _)

theorem tangentPoint_eq (n k : F) :
    tangentPoint n.val k.val = (fTangentIdx n k : ℚ)/65536 := by
  unfold tangentPoint fTangentIdx
  by_cases h : n.val = 0
  · rw [if_pos h, if_pos (by simp [(F.val_eq_zero n).mp h])]
  · have hv : (F.add (F.div (F.mul ⟨65536, 0⟩ k) n) ⟨1, 1⟩).val = 65536 * k.val / n.val + 1/2 := by
      simp only [F.val_add, F.val_div, F.val_mul]
      norm_num [F.val]
    rw [if_neg h, if_neg (by simpa [F.val_eq_zero] using h), F.floor_eq, hv]

def fTangent (n k : F) : FI × FI := tanTrie.get (fTangentIdx n k).toNat

theorem fTangent_val (n k : F) :
    ((fTangent n k).1.val, (fTangent n k).2.val) = tangentWith logInterval n.val k.val := by
  obtain ⟨h1, h2⟩ := fTangentIdx_range n k
  have hlt : (fTangentIdx n k).toNat < 65536 := by omega
  have hcast : (((fTangentIdx n k).toNat : ℕ) : ℚ) = (fTangentIdx n k : ℚ) := by
    have : ((fTangentIdx n k).toNat : ℤ) = fTangentIdx n k := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  unfold fTangent tangentWith
  rw [tanTrie_get _ hlt, fTangentPair_val, hcast, tangentPoint_eq]

/-! ### Precomputed tangent tables

A sparse binary trie of literal values, checked once against `fTangentPair`
in separate modules and then shared by every shard. -/

def FI.eqb (a b : FI) : Bool :=
  a.lo.num == b.lo.num && Nat.beq a.lo.den b.lo.den && a.hi.num == b.hi.num &&
    Nat.beq a.hi.den b.hi.den

theorem FI.eq_of_eqb {a b : FI} (h : FI.eqb a b = true) : a = b := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := a
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := b
  simp only [FI.eqb, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  subst h1 h2 h3 h4
  rfl

inductive OTrie where
  | none
  | leaf (v : FI × FI)
  | node (l r : OTrie)

def OTrie.get : OTrie → Nat → Option (FI × FI)
  | .none, _ => Option.none
  | .leaf v, i => if Nat.beq i 0 then some v else Option.none
  | .node l r, i => if Nat.beq (i % 2) 0 then l.get (i / 2) else r.get (i / 2)

/-- Every stored value agrees with `fTangentPair` at its index `acc + pow * path`. -/
def OTrie.ok : OTrie → Nat → Nat → Bool
  | .none, _, _ => true
  | .leaf v, acc, _ => (FI.eqb v.1 (fTangentPair acc).1) && (FI.eqb v.2 (fTangentPair acc).2)
  | .node l r, acc, pow => l.ok acc (2 * pow) && r.ok (acc + pow) (2 * pow)

theorem OTrie.get_sound : ∀ (t : OTrie) (acc pow i : Nat) (v : FI × FI),
    t.ok acc pow = true → t.get i = some v → v = fTangentPair (acc + pow * i)
  | .none, _, _, _, _, _, h => by simp [OTrie.get] at h
  | .leaf w, acc, pow, i, v, hok, h => by
    simp only [OTrie.get] at h
    split at h
    next hi =>
      have hi' : i = 0 := Nat.eq_of_beq_eq_true hi
      subst hi'
      simp only [Option.some.injEq] at h
      subst h
      simp only [OTrie.ok, Bool.and_eq_true] at hok
      obtain ⟨⟨w1, w2⟩⟩ := w
      have e1 := FI.eq_of_eqb hok.1
      have e2 := FI.eq_of_eqb hok.2
      simp only at e1 e2
      simp [e1, e2]
    next => contradiction
  | .node l r, acc, pow, i, v, hok, h => by
    simp only [OTrie.ok, Bool.and_eq_true] at hok
    simp only [OTrie.get] at h
    have hdm := Nat.div_add_mod i 2
    split at h
    next he =>
      have he' : i % 2 = 0 := Nat.eq_of_beq_eq_true he
      rw [OTrie.get_sound l acc (2 * pow) (i / 2) v hok.1 h]
      congr 1
      rw [he'] at hdm
      calc acc + 2 * pow * (i / 2) = acc + pow * (2 * (i / 2)) := by ring
        _ = acc + pow * i := by rw [show 2 * (i / 2) = i by omega]
    next he =>
      have he' : i % 2 = 1 := by
        have := Nat.mod_two_eq_zero_or_one i
        rcases this with h0 | h1
        · exact absurd (by simp [h0]) he
        · exact h1
      rw [OTrie.get_sound r (acc + pow) (2 * pow) (i / 2) v hok.2 h]
      congr 1
      rw [he'] at hdm
      calc acc + pow + 2 * pow * (i / 2) = acc + pow * (2 * (i / 2) + 1) := by ring
        _ = acc + pow * i := by rw [show 2 * (i / 2) + 1 = i by omega]

/-- Tangent lookup through a checked table, falling back to the lazy trie. -/
def fTangentWith (t : OTrie) (n k : F) : FI × FI :=
  match t.get (fTangentIdx n k).toNat with
  | some v => v
  | Option.none => fTangent n k

theorem fTangentWith_eq (t : OTrie) (ht : t.ok 0 1 = true) (n k : F) :
    fTangentWith t n k = fTangent n k := by
  unfold fTangentWith
  split
  next v hv =>
    have := OTrie.get_sound t 0 1 _ v ht hv
    simp only [zero_add, one_mul] at this
    rw [this]
    unfold fTangent
    have hr := fTangentIdx_range n k
    have hlt : (fTangentIdx n k).toNat < 65536 := by omega
    rw [tanTrie_get _ hlt]
  next => rfl

/-! ### Normalisation -/

/-- Divide out the common factor of numerator and denominator. -/
def F.norm (x : F) : F :=
  let g := Nat.gcd x.num.natAbs (x.den + 1)
  ⟨x.num / (g : Int), (x.den + 1) / g - 1⟩

@[simp] theorem F.val_norm (x : F) : x.norm.val = x.val := by
  unfold F.norm F.val
  set g := Nat.gcd x.num.natAbs (x.den + 1) with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgd : g ∣ x.den + 1 := Nat.gcd_dvd_right _ _
  have hgn : (g : Int) ∣ x.num := Int.natAbs_dvd_natAbs.mp (by simpa using Nat.gcd_dvd_left _ _)
  have hq : 1 ≤ (x.den + 1) / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgd) hgpos
  have hden : (((x.den + 1) / g - 1 : ℕ) : ℚ) + 1 = ((x.den : ℚ) + 1) / g := by
    rw [Nat.cast_sub hq, Nat.cast_div hgd (by exact_mod_cast hgpos.ne')]
    push_cast; ring
  have hnum : ((x.num / (g : Int) : Int) : ℚ) = (x.num : ℚ) / g := by
    rw [Int.cast_div hgn (by exact_mod_cast hgpos.ne')]; rfl
  rw [hden, hnum]
  have : (g : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
  field_simp

/-! ### Checked value tables keyed by exact rationals

Entries are `(key, argument, value)`; the routing keys only guide the search,
soundness comes from the structural comparison of the argument. -/

def F.eqb (x y : F) : Bool := x.num == y.num && Nat.beq x.den y.den

theorem F.eq_of_eqb {x y : F} (h : F.eqb x y = true) : x = y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [F.eqb, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- Routing key of a nonnegative rational argument. -/
def ekey (x : F) : Nat := x.den * 2^64 + x.num.toNat

inductive ETree where
  | none
  | branch (key : Nat) (l r : ETree)
  | chunk (entries : List (Nat × F × FI))

def ETree.find (k : Nat) (q : F) : List (Nat × F × FI) → Option FI
  | [] => Option.none
  | e :: es => if Nat.beq e.1 k && F.eqb e.2.1 q then some e.2.2 else ETree.find k q es

def ETree.get : ETree → Nat → F → Option FI
  | .none, _, _ => Option.none
  | .branch key l r, k, q => if Nat.blt k key then l.get k q else r.get k q
  | .chunk es, k, q => ETree.find k q es

def ETree.okList (f : F → FI) : List (Nat × F × FI) → Bool
  | [] => true
  | e :: es => FI.eqb e.2.2 (f e.2.1) && ETree.okList f es

def ETree.ok (f : F → FI) : ETree → Bool
  | .none => true
  | .branch _ l r => l.ok f && r.ok f
  | .chunk es => ETree.okList f es

theorem ETree.find_sound (f : F → FI) (k : Nat) (q : F) (v : FI) :
    ∀ es, ETree.okList f es = true → ETree.find k q es = some v → v = f q
  | [], _, h => by simp [ETree.find] at h
  | e :: es, hok, h => by
    simp only [ETree.okList, Bool.and_eq_true] at hok
    simp only [ETree.find] at h
    split at h
    next he =>
      simp only [Bool.and_eq_true] at he
      have hq := F.eq_of_eqb he.2
      simp only [Option.some.injEq] at h
      rw [← h, FI.eq_of_eqb hok.1, hq]
    next => exact ETree.find_sound f k q v es hok.2 h

theorem ETree.get_sound (f : F → FI) :
    ∀ (t : ETree) (k : Nat) (q : F) (v : FI), t.ok f = true → t.get k q = some v → v = f q
  | .none, _, _, _, _, h => by simp [ETree.get] at h
  | .branch _ l r, k, q, v, hok, h => by
    simp only [ETree.ok, Bool.and_eq_true] at hok
    simp only [ETree.get] at h
    split at h
    · exact ETree.get_sound f l k q v hok.1 h
    · exact ETree.get_sound f r k q v hok.2 h
  | .chunk es, k, q, v, hok, h => ETree.find_sound f k q v es hok h

/-- Lookup with fallback to direct evaluation. -/
def ETree.eval (t : ETree) (f : F → FI) (q : F) : FI :=
  match t.get (ekey q) q with
  | some v => v
  | Option.none => f q

theorem ETree.eval_eq (t : ETree) (f : F → FI) (ht : t.ok f = true) (q : F) :
    t.eval f q = f q := by
  unfold ETree.eval
  split
  next v hv => exact ETree.get_sound f t _ q v ht hv
  next => rfl

/-- The binomial combination of a prefix mass, tabulated per geometry. -/
def fBin (c v d : F) : FI :=
  FI.sub (FI.sub (fBinomial c d) (fBinomial F.one d)) (fBinomial c (F.sub F.one v))

end APSP.PriceCertificate.CertificateReflection

end

/-! ### merged from `CertificateReflectionKArith` -/

section

/-!
Kernel-reduction-friendly versions of the `F`/`FI` arithmetic.

The kernel only accelerates `Nat` literals. `Int` arithmetic through the
`HAdd`/`HMul`/`HDiv` instances, `decide` on `Int` comparisons and the
equation-compiled `List` functions (`brecOn`) cost many reduction steps
each. The definitions here match directly on `Int` constructors, call the
`Nat` primitives, branch with `cond`, and recurse through the raw
recursors. Each one is proved equal to its `F`/`FI`/`List` counterpart, so
a computation written with them can be rewritten into the original.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection

/-! ### Lists through the raw recursor -/

def lmap {α β : Type} (f : α → β) (l : List α) : List β :=
  List.rec [] (fun x _ r => f x :: r) l

def lzw {α β γ : Type} (f : α → β → γ) (l : List α) : List β → List γ :=
  List.rec (fun _ => []) (fun x _ r ys => List.rec (motive := fun _ => List γ) [] (fun y ys _ => f x y :: r ys) ys) l

def lfoldl {α β : Type} (f : α → β → α) (l : List β) : α → α :=
  List.rec (fun a => a) (fun x _ r a => r (f a x)) l

def lrep {α : Type} (n : Nat) (a : α) : List α := Nat.rec [] (fun _ r => a :: r) n

def lapp {α : Type} (l m : List α) : List α := List.rec m (fun x _ r => x :: r) l

def ltake {α : Type} (l : List α) : Nat → List α :=
  List.rec (fun _ => []) (fun x _ r n => Nat.rec (motive := fun _ => List α) [] (fun n _ => x :: r n) n) l

def llen {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ r => Nat.succ r) l

@[simp] theorem lmap_eq {α β : Type} (f : α → β) (l : List α) : lmap f l = l.map f := by
  induction l <;> simp_all [lmap]

@[simp] theorem lzw_eq {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) :
    lzw f l m = List.zipWith f l m := by
  induction l generalizing m with
  | nil => rfl
  | cons x xs ih => cases m <;> simp_all [lzw]

@[simp] theorem lfoldl_eq {α β : Type} (f : α → β → α) (l : List β) (a : α) :
    lfoldl f l a = l.foldl f a := by
  induction l generalizing a <;> simp_all [lfoldl]

@[simp] theorem lrep_eq {α : Type} (n : Nat) (a : α) : lrep n a = List.replicate n a := by
  induction n <;> simp_all [lrep, List.replicate_succ]

@[simp] theorem lapp_eq {α : Type} (l m : List α) : lapp l m = l ++ m := by
  induction l <;> simp_all [lapp]

@[simp] theorem ltake_eq {α : Type} (l : List α) (n : Nat) : ltake l n = l.take n := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih => cases n <;> simp_all [ltake]

@[simp] theorem llen_eq {α : Type} (l : List α) : llen l = l.length := by
  induction l <;> simp_all [llen]

/-! ### Integers: equation-compiled specifications -/

def sisubNN (m n : Nat) : Int :=
  cond (Nat.ble n m) (Int.ofNat (Nat.sub m n)) (Int.negSucc (Nat.sub (Nat.sub n m) 1))

def sinegN (n : Nat) : Int := cond (Nat.beq n 0) (Int.ofNat 0) (Int.negSucc (Nat.sub n 1))

def sineg : Int → Int
  | .ofNat m => sinegN m
  | .negSucc m => .ofNat (Nat.succ m)

def siadd : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (Nat.add m n)
  | .ofNat m, .negSucc n => sisubNN m (Nat.succ n)
  | .negSucc m, .ofNat n => sisubNN n (Nat.succ m)
  | .negSucc m, .negSucc n => .negSucc (Nat.succ (Nat.add m n))

def simul : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (Nat.mul m n)
  | .ofNat m, .negSucc n => sinegN (Nat.mul m (Nat.succ n))
  | .negSucc m, .ofNat n => sinegN (Nat.mul (Nat.succ m) n)
  | .negSucc m, .negSucc n => .ofNat (Nat.mul (Nat.succ m) (Nat.succ n))

/-- `a * (d+1)`. -/
def simulS : Int → Nat → Int
  | .ofNat m, d => .ofNat (Nat.mul m (Nat.succ d))
  | .negSucc m, d => .negSucc (Nat.sub (Nat.mul (Nat.succ m) (Nat.succ d)) 1)

/-- `a / (d+1)` (floor). -/
def sidivS : Int → Nat → Int
  | .ofNat m, d => .ofNat (Nat.div m (Nat.succ d))
  | .negSucc m, d => .negSucc (Nat.div m (Nat.succ d))

/-- `-((-a) / (d+1))` (ceiling). -/
def siceilS : Int → Nat → Int
  | .ofNat m, d => cond (Nat.beq m 0) (Int.ofNat 0)
      (Int.ofNat (Nat.succ (Nat.div (Nat.sub m 1) (Nat.succ d))))
  | .negSucc m, d => sinegN (Nat.div (Nat.succ m) (Nat.succ d))

/-- `a / g`. -/
def sidivN : Int → Nat → Int
  | .ofNat m, g => .ofNat (Nat.div m g)
  | .negSucc m, g => cond (Nat.beq g 0) (Int.ofNat 0) (.negSucc (Nat.div m g))

def sile : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.ble n m

def silt : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.blt m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.blt n m

def sieq : Int → Int → Bool
  | .ofNat m, .ofNat n => Nat.beq m n
  | .negSucc m, .negSucc n => Nat.beq m n
  | _, _ => false

def siz : Int → Bool
  | .ofNat m => Nat.beq m 0
  | .negSucc _ => false

attribute [local simp] Nat.sub_eq Nat.add_eq Nat.mul_eq Nat.div_eq Int.ofNat_eq_natCast
  Int.negSucc_eq Nat.succ_eq_add_one

@[simp] theorem sisubNN_eq (m n : Nat) : sisubNN m n = (m : Int) - n := by
  unfold sisubNN
  cases h : Nat.ble n m
  · have : m < n := Nat.lt_of_not_le (fun h' => by simp [Nat.ble_eq_true_of_le h'] at h)
    simp only [Bool.cond_false, Nat.sub_eq, Int.negSucc_eq]; omega
  · have : n ≤ m := Nat.le_of_ble_eq_true h
    simp only [Bool.cond_true, Nat.sub_eq, Int.ofNat_eq_natCast]; omega

@[simp] theorem sinegN_eq (n : Nat) : sinegN n = -(n : Int) := by
  unfold sinegN
  cases n with
  | zero => rfl
  | succ n => simp [Nat.beq]

@[simp] theorem sineg_eq (a : Int) : sineg a = -a := by
  cases a <;> simp [sineg] <;> omega

@[simp] theorem siadd_eq (a b : Int) : siadd a b = a + b := by
  cases a <;> cases b <;> simp [siadd] <;> omega

@[simp] theorem simul_eq (a b : Int) : simul a b = a * b := by
  cases a <;> cases b <;> simp [simul] <;> ring

@[simp] theorem simulS_eq (a : Int) (d : Nat) : simulS a d = a * ((d + 1 : Nat) : Int) := by
  cases a with
  | ofNat m => simp [simulS]
  | negSucc m =>
    simp only [simulS, Int.negSucc_eq, Nat.sub_eq, Nat.mul_eq, Nat.succ_eq_add_one]
    have h : 1 ≤ (m+1)*(d+1) := Nat.mul_pos (by omega) (by omega)
    push_cast [Nat.cast_sub h]
    ring

@[simp] theorem sidivS_eq (a : Int) (d : Nat) : sidivS a d = a / ((d + 1 : Nat) : Int) := by
  cases a <;> rfl

theorem siceilS_eq' (a : Int) (d : Nat) : siceilS a d = sineg (sidivS (sineg a) d) := by
  cases a with
  | ofNat m =>
    cases m with
    | zero =>
      show Int.ofNat 0 = sineg (Int.ofNat (Nat.div 0 (d+1)))
      rw [show Nat.div 0 (d+1) = 0 from Nat.zero_div _]; rfl
    | succ m => rfl
  | negSucc m => rfl

@[simp] theorem siceilS_eq (a : Int) (d : Nat) :
    siceilS a d = -((-a) / ((d + 1 : Nat) : Int)) := by
  rw [siceilS_eq', sineg_eq, sidivS_eq, sineg_eq]

@[simp] theorem sidivN_eq (a : Int) (g : Nat) : sidivN a g = a / (g : Int) := by
  cases a with
  | ofNat m => rfl
  | negSucc m =>
    cases g with
    | zero => rfl
    | succ g => rfl

@[simp] theorem sile_eq (a b : Int) : sile a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; cases a <;> cases b <;> simp [sile] <;> omega

@[simp] theorem silt_eq (a b : Int) : silt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; cases a <;> cases b <;> simp [silt] <;> omega

@[simp] theorem sieq_eq (a b : Int) : sieq a b = (a == b) := by
  rw [Bool.eq_iff_iff]; cases a <;> cases b <;> simp [sieq] <;> omega

@[simp] theorem siz_eq (a : Int) : siz a = (a == 0) := by
  rw [Bool.eq_iff_iff]; cases a <;> simp [siz] <;> omega

end APSP.PriceCertificate.CertificateReflection.K

end
end

/-! ### merged from `CertificateReflectionKInt` -/

section

/-!
Raw-recursor `Int` operations (see `CertificateReflectionKArith`), each proved
equal to the `Int` instance operation.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection

attribute [local simp] Nat.sub_eq Nat.add_eq Nat.mul_eq Nat.div_eq Int.ofNat_eq_natCast
  Int.negSucc_eq Nat.succ_eq_add_one

/-! ### Integers: raw recursors

`kif c then a else b` is a raw `Bool.rec`, avoiding the matcher of `cond`. -/

scoped macro "kif " c:term " then " a:term " else " b:term : term =>
  `(Bool.rec (motive := fun _ => _) $b $a $c)

scoped macro "kand " a:term:max b:term:max : term => `(Bool.rec (motive := fun _ => Bool) false $b $a)

@[simp] theorem kif_eq {α : Type} (c : Bool) (a b : α) :
    (Bool.rec (motive := fun _ => α) b a c) = cond c a b := by cases c <;> rfl

@[simp] theorem kand_eq (a b : Bool) : (Bool.rec (motive := fun _ => Bool) false b a) = (a && b) := by
  cases a <;> rfl

theorem kcond_and (a b : Bool) : cond a b false = (a && b) := by cases a <;> rfl

theorem kite_and (a b : Bool) : (if a = true then b else false) = (a && b) := by cases a <;> rfl

def isubNN (m n : Nat) : Int :=
  kif Nat.ble n m then Int.ofNat (Nat.sub m n) else Int.negSucc (Nat.sub (Nat.sub n m) 1)

def inegN (n : Nat) : Int := kif Nat.beq n 0 then Int.ofNat 0 else Int.negSucc (Nat.sub n 1)

def ineg (a : Int) : Int := Int.rec (motive := fun _ => Int) (fun m => inegN m)
  (fun m => Int.ofNat (Nat.succ m)) a

def iadd (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.add m n))
      (fun n => isubNN m (Nat.succ n)) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => isubNN n (Nat.succ m))
      (fun n => Int.negSucc (Nat.succ (Nat.add m n))) b) a

def imul (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => Int.ofNat (Nat.mul m n))
      (fun n => inegN (Nat.mul m (Nat.succ n))) b)
    (fun m => Int.rec (motive := fun _ => Int) (fun n => inegN (Nat.mul (Nat.succ m) n))
      (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) b) a

def imulS (a : Int) (d : Nat) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => Int.ofNat (Nat.mul m (Nat.succ d)))
    (fun m => Int.negSucc (Nat.sub (Nat.mul (Nat.succ m) (Nat.succ d)) 1)) a

def idivS (a : Int) (d : Nat) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => Int.ofNat (Nat.div m (Nat.succ d)))
    (fun m => Int.negSucc (Nat.div m (Nat.succ d))) a

def iceilS (a : Int) (d : Nat) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun m => kif Nat.beq m 0 then Int.ofNat 0
      else Int.ofNat (Nat.succ (Nat.div (Nat.sub m 1) (Nat.succ d))))
    (fun m => inegN (Nat.div (Nat.succ m) (Nat.succ d))) a

def idivN (a : Int) (g : Nat) : Int :=
  Int.rec (motive := fun _ => Int) (fun m => Int.ofNat (Nat.div m g))
    (fun m => kif Nat.beq g 0 then Int.ofNat 0 else Int.negSucc (Nat.div m g)) a

def ile (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.ble m n) (fun _ => false) b)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => true) (fun n => Nat.ble n m) b) a

def ilt (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.blt m n) (fun _ => false) b)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => true) (fun n => Nat.blt n m) b) a

def ieq (a b : Int) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.beq m n) (fun _ => false) b)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => false) (fun n => Nat.beq m n) b) a

def iz (a : Int) : Bool := Int.rec (motive := fun _ => Bool) (fun m => Nat.beq m 0) (fun _ => false) a

@[simp] theorem isubNN_eq (m n : Nat) : isubNN m n = (m : Int) - n := by
  rw [← sisubNN_eq]; unfold isubNN sisubNN; cases Nat.ble n m <;> rfl

@[simp] theorem inegN_eq (n : Nat) : inegN n = -(n : Int) := by
  rw [← sinegN_eq]; unfold inegN sinegN; cases Nat.beq n 0 <;> rfl

@[simp] theorem ineg_eq (a : Int) : ineg a = -a := by
  cases a with
  | ofNat m => show inegN m = _; rw [inegN_eq]; rfl
  | negSucc m => rfl

@[simp] theorem iadd_eq (a b : Int) : iadd a b = a + b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n => show isubNN m (Nat.succ n) = _; rw [isubNN_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring
  | negSucc m =>
    cases b with
    | ofNat n => show isubNN n (Nat.succ m) = _; rw [isubNN_eq, Int.negSucc_eq, Int.ofNat_eq_natCast]; push_cast; ring
    | negSucc n => rfl

@[simp] theorem imul_eq (a b : Int) : imul a b = a * b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n =>
      show inegN (Nat.mul m (Nat.succ n)) = _; rw [inegN_eq, Int.negSucc_eq, Nat.mul_eq, Int.ofNat_eq_natCast]; push_cast; ring
  | negSucc m =>
    cases b with
    | ofNat n =>
      show inegN (Nat.mul (Nat.succ m) n) = _; rw [inegN_eq, Int.negSucc_eq, Nat.mul_eq, Int.ofNat_eq_natCast]; push_cast; ring
    | negSucc n => rfl

@[simp] theorem imulS_eq (a : Int) (d : Nat) : imulS a d = a * ((d + 1 : Nat) : Int) := by
  rw [← simulS_eq]; cases a <;> rfl

@[simp] theorem idivS_eq (a : Int) (d : Nat) : idivS a d = a / ((d + 1 : Nat) : Int) := by
  rw [← sidivS_eq]; cases a <;> rfl

@[simp] theorem iceilS_eq (a : Int) (d : Nat) :
    iceilS a d = -((-a) / ((d + 1 : Nat) : Int)) := by
  rw [← siceilS_eq]
  cases a with
  | ofNat m =>
    show (kif Nat.beq m 0 then _ else _) = siceilS (Int.ofNat m) d
    simp only [siceilS]; cases Nat.beq m 0 <;> rfl
  | negSucc m => show inegN _ = _; simp only [siceilS, inegN_eq, sinegN_eq]

@[simp] theorem idivN_eq (a : Int) (g : Nat) : idivN a g = a / (g : Int) := by
  rw [← sidivN_eq]
  cases a with
  | ofNat m => rfl
  | negSucc m =>
    show (kif Nat.beq g 0 then _ else _) = sidivN (Int.negSucc m) g
    simp only [sidivN]; cases Nat.beq g 0 <;> rfl

@[simp] theorem ile_eq (a b : Int) : ile a b = decide (a ≤ b) := by
  rw [← sile_eq]; cases a <;> cases b <;> rfl

@[simp] theorem ilt_eq (a b : Int) : ilt a b = decide (a < b) := by
  rw [← silt_eq]; cases a <;> cases b <;> rfl

@[simp] theorem ieq_eq (a b : Int) : ieq a b = (a == b) := by
  rw [← sieq_eq]; cases a <;> cases b <;> rfl

@[simp] theorem iz_eq (a : Int) : iz a = (a == 0) := by
  rw [← siz_eq]; cases a <;> rfl

end APSP.PriceCertificate.CertificateReflection.K

end
end

/-! ### merged from `CertificateReflectionKF` -/

section

/-!
Kernel-friendly `F`/`FI` operations, each equal to its `CertificateReflection` original.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection

/-- `scaleDen` as a literal. -/
def SD : Nat := 79228162514264337593543950335

theorem SD_eq : SD = scaleDen := by norm_num [SD, scaleDen]

theorem SD_succ : ((SD + 1 : Nat) : Int) = ((2^96 : Nat) : Int) := by norm_num [SD]

def fadd (x y : F) : F :=
  (kif Nat.beq x.den y.den then ⟨iadd x.num y.num, x.den⟩ else ⟨iadd (imulS x.num y.den) (imulS y.num x.den),
      Nat.add (Nat.add (Nat.mul x.den y.den) x.den) y.den⟩)

def fneg (x : F) : F := ⟨ineg x.num, x.den⟩

def fsub (x y : F) : F := fadd x (fneg y)

def fmul (x y : F) : F :=
  ⟨imul x.num y.num, Nat.add (Nat.add (Nat.mul x.den y.den) x.den) y.den⟩

def finv (x : F) : F :=
  match x with
  | ⟨.ofNat m, d⟩ => (kif Nat.beq m 0 then ⟨.ofNat 0, 0⟩ else ⟨.ofNat (Nat.succ d), Nat.sub m 1⟩)
  | ⟨.negSucc n, d⟩ => ⟨.negSucc d, n⟩

def fdiv (x y : F) : F := fmul x (finv y)

def fle (x y : F) : Bool := ile (imulS x.num y.den) (imulS y.num x.den)

def flt (x y : F) : Bool := ilt (imulS x.num y.den) (imulS y.num x.den)

def fmin (x y : F) : F := (kif fle x y then x else y)

def fmax (x y : F) : F := (kif fle x y then y else x)

def ffloor (x : F) : Int := idivS x.num x.den

def fdown (x : F) : F := (kif Nat.beq x.den SD then x else ⟨idivS (imulS x.num SD) x.den, SD⟩)

def fup (x : F) : F := fneg (fdown (fneg x))

def fnorm (x : F) : F :=
  let g := Nat.gcd (Int.natAbs x.num) (Nat.succ x.den)
  ⟨idivN x.num g, Nat.sub (Nat.div (Nat.succ x.den) g) 1⟩

def feqb (x y : F) : Bool := kand (ieq x.num y.num) (Nat.beq x.den y.den)

attribute [local simp] Bool.cond_eq_ite Nat.add_eq Nat.mul_eq Nat.sub_eq Nat.div_eq

@[simp] theorem fadd_eq (x y : F) : fadd x y = F.add x y := by
  unfold fadd F.add; simp only [kif_eq]; cases Nat.beq x.den y.den <;> simp

@[simp] theorem fneg_eq (x : F) : fneg x = F.neg x := by simp [fneg, F.neg]

@[simp] theorem fsub_eq (x y : F) : fsub x y = F.sub x y := by simp [fsub, F.sub]

@[simp] theorem fmul_eq (x y : F) : fmul x y = F.mul x y := by simp [fmul, F.mul]

@[simp] theorem finv_eq (x : F) : finv x = F.inv x := by
  obtain ⟨num, d⟩ := x
  cases num with
  | ofNat m =>
    cases m with
    | zero => rfl
    | succ m => simp [finv, F.inv]
  | negSucc n => simp [finv, F.inv]; rw [Int.negSucc_eq]; ring

@[simp] theorem fdiv_eq (x y : F) : fdiv x y = F.div x y := by simp [fdiv, F.div]

@[simp] theorem fle_eq (x y : F) : fle x y = F.le x y := by simp [fle, F.le]

@[simp] theorem flt_eq (x y : F) : flt x y = F.lt x y := by simp [flt, F.lt]

@[simp] theorem fmin_eq (x y : F) : fmin x y = F.min x y := by simp [fmin, F.min]

@[simp] theorem fmax_eq (x y : F) : fmax x y = F.max x y := by simp [fmax, F.max]

@[simp] theorem ffloor_eq (x : F) : ffloor x = F.floor x := by simp [ffloor, F.floor]

@[simp] theorem fdown_eq (x : F) : fdown x = F.down x := by
  unfold fdown F.down
  simp only [kif_eq]
  rw [← SD_eq]
  cases Nat.beq x.den SD <;> simp [SD]

@[simp] theorem fup_eq (x : F) : fup x = F.up x := by simp [fup, F.up]

@[simp] theorem fnorm_eq (x : F) : fnorm x = F.norm x := by
  unfold fnorm F.norm; simp only [idivN_eq]; rfl

@[simp] theorem feqb_eq (x y : F) : feqb x y = F.eqb x y := by
  simp only [feqb, F.eqb, kand_eq, kcond_and, kite_and, ieq_eq]

/-! ### Intervals -/

def ienclose (lo hi : F) : FI := ⟨fdown lo, fup hi⟩

def ionGrid (a : FI) : Bool := kand (Nat.beq a.lo.den SD) (Nat.beq a.hi.den SD)

def iaddI (a b : FI) : FI :=
  (kif kand (ionGrid a) (ionGrid b) then ⟨⟨iadd a.lo.num b.lo.num, SD⟩, ⟨iadd a.hi.num b.hi.num, SD⟩⟩ else (ienclose (fadd a.lo b.lo) (fadd a.hi b.hi)))

def inegI (a : FI) : FI := ⟨fneg a.hi, fneg a.lo⟩

def isubI (a b : FI) : FI := iaddI a (inegI b)

def imulPtSlow (x : F) (b : FI) : FI :=
  let p := fmul x b.lo
  let q := fmul x b.hi
  (kif fle p q then (ienclose p q) else (ienclose q p))

def imulPtGrid (x : F) (L H : Int) : FI :=
  let p := imul x.num L
  let q := imul x.num H
  (kif ile p q then ⟨⟨idivS p x.den, SD⟩, ⟨iceilS q x.den, SD⟩⟩ else ⟨⟨idivS q x.den, SD⟩, ⟨iceilS p x.den, SD⟩⟩)

def imulPt (x : F) (b : FI) : FI :=
  (kif kand (Nat.beq b.lo.den SD) (Nat.beq b.hi.den SD) then (imulPtGrid x b.lo.num b.hi.num) else (imulPtSlow x b))

def ieqbI (a b : FI) : Bool :=
  kand (kand (kand (ieq a.lo.num b.lo.num) (Nat.beq a.lo.den b.lo.den)) (ieq a.hi.num b.hi.num))
    (Nat.beq a.hi.den b.hi.den)

@[simp] theorem ienclose_eq (lo hi : F) : ienclose lo hi = FI.enclose lo hi := by
  simp [ienclose, FI.enclose]

@[simp] theorem ionGrid_eq (a : FI) : ionGrid a = FI.onGrid a := by
  simp only [ionGrid, kand_eq, kcond_and, kite_and]; simp [ionGrid, FI.onGrid, SD_eq]

@[simp] theorem iaddI_eq (a b : FI) : iaddI a b = FI.add a b := by
  unfold iaddI FI.add
  simp only [kif_eq, kand_eq, kcond_and, kite_and]
  rw [ionGrid_eq, ionGrid_eq, ← SD_eq]
  cases FI.onGrid a && FI.onGrid b <;> simp [FI.addSlow]

@[simp] theorem inegI_eq (a : FI) : inegI a = FI.neg a := by simp [inegI, FI.neg]

@[simp] theorem isubI_eq (a b : FI) : isubI a b = FI.sub a b := by simp [isubI, FI.sub]

@[simp] theorem imulPtSlow_eq (x : F) (b : FI) : imulPtSlow x b = FI.mulPtSlow x b := by
  unfold imulPtSlow FI.mulPtSlow
  simp only [kif_eq]
  simp only [fmul_eq, fle_eq, ienclose_eq]
  cases F.le (F.mul x b.lo) (F.mul x b.hi) <;> simp

@[simp] theorem imulPtGrid_eq (x : F) (L H : Int) : imulPtGrid x L H = FI.mulPtGrid x L H := by
  unfold imulPtGrid FI.mulPtGrid
  simp only [kif_eq]
  rw [← SD_eq]
  by_cases h : x.num * L ≤ x.num * H <;> simp [h]

@[simp] theorem imulPt_eq (x : F) (b : FI) : imulPt x b = FI.mulPt x b := by
  unfold imulPt FI.mulPt
  simp only [kif_eq, kand_eq, kcond_and, kite_and]
  rw [← SD_eq]
  cases Nat.beq b.lo.den SD && Nat.beq b.hi.den SD <;> simp

@[simp] theorem ieqbI_eq (a b : FI) : ieqbI a b = FI.eqb a b := by
  simp only [ieqbI, FI.eqb, kand_eq, kcond_and, kite_and, ieq_eq]

/-! ### Constants -/

def kone : F := ⟨.ofNat 1, 0⟩

@[simp] theorem kone_eq : kone = F.one := rfl

def kzero : F := ⟨.ofNat 0, 0⟩

@[simp] theorem kzero_eq : kzero = F.zero := rfl

end APSP.PriceCertificate.CertificateReflection.K

end
end

/-! ### merged from `CertificateReflectionKLog` -/

section

/-!
Kernel-friendly mirror of the logarithm, entropy, binomial and tangent
evaluations, and of the table checks `OTrie.ok`/`ETree.ok`. The generated
table modules check `kOOk`/`kEOk` and rewrite back with `kOOk_eq`/`kEOk_eq`.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection

open private logPartialSum from Submission.M5

/-! ### Series and unit logarithm -/

def kseriesTerm (p q k : Nat) : Nat :=
  Nat.mul (Nat.mul (Nat.div (Nat.mul 2 oddLcm) (Nat.succ (Nat.mul 2 k))) (Nat.pow p (Nat.succ (Nat.mul 2 k))))
    (Nat.pow q (Nat.sub 62 (Nat.mul 2 k)))

def kseriesN (p q n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k acc => Nat.add acc (kseriesTerm p q k)) n

theorem kseriesN_eq (p q n : Nat) :
    kseriesN p q n = ((List.range n).map fun k => (2 * oddLcm / (2*k+1)) * p^(2*k+1) * q^(62-2*k)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add (kseriesN p q n) (kseriesTerm p q n) = _
    rw [ih, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rfl

theorem kseries_eq (p q : Nat) : kseriesN p q 32 = seriesNum p q := by
  rw [kseriesN_eq]; rfl

def kLogUnitFast (y : F) : F × F :=
  kif ile (Int.ofNat (Nat.succ y.den)) y.num then
    (let b := Nat.succ y.den
     let a := Int.toNat y.num
     let p := Nat.sub a b
     let q := Nat.add a b
     let trunc : F := ⟨Int.ofNat (kseriesN p q 32), Nat.sub (Nat.mul oddLcm (Nat.pow q 63)) 1⟩
     let tail : F := ⟨Int.ofNat (Nat.mul 2 (Nat.pow p 65)),
       Nat.sub (Nat.mul (Nat.mul 65 (Nat.pow q 63)) (Nat.sub (Nat.pow q 2) (Nat.pow p 2))) 1⟩
     (fdown trunc, fup (fadd trunc tail)))
  else fLogUnit y

theorem kLogUnitFast_eq (y : F) : kLogUnitFast y = fLogUnitFast y := by
  unfold kLogUnitFast fLogUnitFast
  simp only [kif_eq, ile_eq, Bool.cond_decide]
  by_cases h : ((y.den + 1 : Nat) : Int) ≤ y.num
  · have h' : Int.ofNat (Nat.succ y.den) ≤ y.num := h
    rw [if_pos h', if_pos h]
    simp only [kseries_eq, fdown_eq, fup_eq, fadd_eq]
    rfl
  · have h' : ¬ Int.ofNat (Nat.succ y.den) ≤ y.num := h
    rw [if_neg h', if_neg h]

/-! ### Reduction and normalisation -/

def kLogReduced (y : F) (e : Int) : FI :=
  let u := kLogUnitFast y
  let ef : F := ⟨e, 0⟩
  let m1 := fmul ef logTwoLo
  let m2 := fmul ef logTwoHi
  ⟨fdown (fadd u.1 (fdown (fmin m1 m2))), fup (fadd u.2 (fup (fmax m1 m2)))⟩

theorem kLogReduced_eq (y : F) (e : Int) : kLogReduced y e = fLogReduced y e := by
  simp only [kLogReduced, fLogReduced, kLogUnitFast_eq, fdown_eq, fup_eq, fadd_eq, fmul_eq,
    fmin_eq, fmax_eq]
  rfl

def ktwo : F := ⟨.ofNat 2, 0⟩

def kNormLoop (fuel : Nat) : F → Int → F × Int :=
  Nat.rec (motive := fun _ => F → Int → F × Int) (fun y e => (y, e))
    (fun _ r y e =>
      kif flt y kone then r (fmul ktwo y) (iadd e (Int.negSucc 0))
      else kif flt ktwo y then r (fdiv y ktwo) (iadd e (Int.ofNat 1)) else (y, e)) fuel

theorem kNormLoop_eq (fuel : Nat) (y : F) (e : Int) : kNormLoop fuel y e = fNormLoop fuel y e := by
  induction fuel generalizing y e with
  | zero => rfl
  | succ n ih =>
    show (kif flt y kone then kNormLoop n (fmul ktwo y) (iadd e (Int.negSucc 0))
      else kif flt ktwo y then kNormLoop n (fdiv y ktwo) (iadd e (Int.ofNat 1)) else (y, e)) = _
    simp only [ih, kif_eq, flt_eq, fmul_eq, fdiv_eq, iadd_eq, fNormLoop, Bool.cond_eq_ite]
    rfl

theorem val_num_natAbs (y : F) :
    y.val.num.natAbs = Int.natAbs y.num / Nat.gcd (Int.natAbs y.num) (y.den + 1) ∧
      y.val.den = (y.den + 1) / Nat.gcd (Int.natAbs y.num) (y.den + 1) := by
  have hv : y.val = mkRat y.num (y.den + 1) := by
    rw [Rat.mkRat_eq_div, F.val]; push_cast; ring
  rw [hv, Rat.num_mkRat, Rat.den_mkRat, if_neg (by omega), Nat.gcd_comm]
  refine ⟨?_, by simp⟩
  rw [Int.natAbs_ediv_of_dvd]
  · simp
  · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)

def kLog (y : F) : FI :=
  let g := Nat.gcd (Int.natAbs y.num) (Nat.succ y.den)
  let fuel := Nat.add (Nat.add (Nat.log2 (Nat.div (Int.natAbs y.num) g))
    (Nat.log2 (Nat.div (Nat.succ y.den) g))) 2
  let r := kNormLoop fuel y (Int.ofNat 0)
  kLogReduced r.1 r.2

theorem kLog_eq (y : F) : kLog y = fLog y := by
  obtain ⟨h1, h2⟩ := val_num_natAbs y
  simp only [kLog, fLog, kNormLoop_eq, kLogReduced_eq, h1, h2, ← Nat.log2_eq_log_two]
  rfl

/-! ### Interval division, entropy, binomials, tangents -/

def imulI (a b : FI) : FI :=
  let p1 := fmul a.lo b.lo
  let p2 := fmul a.lo b.hi
  let p3 := fmul a.hi b.lo
  let p4 := fmul a.hi b.hi
  ienclose (fmin (fmin p1 p2) (fmin p3 p4)) (fmax (fmax p1 p2) (fmax p3 p4))

theorem imulI_eq (a b : FI) : imulI a b = FI.mul a b := by
  simp only [imulI, FI.mul, fmul_eq, fmin_eq, fmax_eq, ienclose_eq]

def idivI (a b : FI) : FI := imulI a (ienclose (finv b.hi) (finv b.lo))

theorem idivI_eq (a b : FI) : idivI a b = FI.div a b := by
  simp only [idivI, FI.div, FI.inv, imulI_eq, ienclose_eq, finv_eq]

def kEntropy (p : F) (logP logC : FI) : FI :=
  kif iz p.num then FI.point kzeroF
  else kif ieq p.num (Int.ofNat (Nat.succ p.den)) then FI.point kzeroF
  else iaddI (imulPt (fneg p) logP) (imulPt (fneg (fsub kone p)) logC)
where kzeroF : F := ⟨.ofNat 0, 0⟩

theorem kEntropy_eq (p : F) (logP logC : FI) : kEntropy p logP logC = fEntropy p logP logC := by
  unfold kEntropy fEntropy
  simp only [kif_eq, iz_eq, ieq_eq, iaddI_eq, imulPt_eq, fneg_eq, fsub_eq, kone_eq]
  cases h1 : p.num == 0 <;> cases h2 : p.num == ((p.den + 1 : Nat) : Int) <;>
    simp_all [kEntropy.kzeroF, F.zero] <;> rfl

def kBinary (y : F) : FI := idivI (kEntropy y (kLog y) (kLog (fsub kone y))) logTwoF

theorem kBinary_eq (y : F) : kBinary y = fBinary y := by
  simp only [kBinary, fBinary, idivI_eq, kEntropy_eq, kLog_eq, fsub_eq, kone_eq]

def kBinomial (n k : F) : FI :=
  kif iz n.num then FI.point ⟨.ofNat 0, 0⟩
  else
    (let r := fdiv k n
     idivI (imulPt n (kEntropy r (kLog r) (kLog (fsub kone r)))) logTwoF)

theorem kBinomial_eq (n k : F) : kBinomial n k = fBinomial n k := by
  unfold kBinomial fBinomial
  simp only [kif_eq, iz_eq, idivI_eq, imulPt_eq, kEntropy_eq, kLog_eq, fsub_eq, fdiv_eq, kone_eq]
  cases n.num == 0 <;> rfl

def kBin (c v d : F) : FI :=
  isubI (isubI (kBinomial c d) (kBinomial kone d)) (kBinomial c (fsub kone v))

theorem kBin_eq (c v d : F) : kBin c v d = fBin c v d := by
  simp only [kBin, fBin, isubI_eq, kBinomial_eq, fsub_eq, kone_eq]

def kTangentPair (k : Nat) : FI × FI :=
  let first := idivI (inegI (kLog ⟨isubNN 65536 k, 65535⟩)) logTwoF
  let second := idivI (inegI (kLog ⟨Int.ofNat k, 65535⟩)) logTwoF
  (first, iaddI second (inegI first))

theorem kTangentPair_eq (k : Nat) : kTangentPair k = fTangentPair k := by
  simp only [kTangentPair, fTangentPair, idivI_eq, inegI_eq, kLog_eq, iaddI_eq, isubNN_eq]
  rfl

/-! ### Table checks -/

def kOOk (t : OTrie) : Nat → Nat → Bool :=
  OTrie.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun v acc _ =>
      let w := kTangentPair acc
      kand (ieqbI v.1 w.1) (ieqbI v.2 w.2))
    (fun _ _ gl gr acc pow => kand (gl acc (Nat.mul 2 pow)) (gr (Nat.add acc pow) (Nat.mul 2 pow))) t

theorem kOOk_eq (t : OTrie) (acc pow : Nat) : kOOk t acc pow = t.ok acc pow := by
  induction t generalizing acc pow with
  | none => rfl
  | leaf v =>
    show kand (ieqbI v.1 (kTangentPair acc).1) (ieqbI v.2 (kTangentPair acc).2) = _
    simp only [kand_eq, kcond_and, kif_eq, ieqbI_eq, kTangentPair_eq, OTrie.ok]
  | node l r ihl ihr =>
    show kand (kOOk l acc (Nat.mul 2 pow)) (kOOk r (Nat.add acc pow) (Nat.mul 2 pow)) = _
    simp only [kand_eq, kcond_and, kif_eq, ihl, ihr, OTrie.ok]
    rfl

def kEOkList (f : F → FI) (es : List (Nat × F × FI)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun e _ r => kand (ieqbI e.2.2 (f e.2.1)) r) es

def kEOk (f : F → FI) (t : ETree) : Bool :=
  ETree.rec (motive := fun _ => Bool) true (fun _ _ _ gl gr => kand gl gr)
    (fun es => kEOkList f es) t

theorem kEOk_eq (f : F → FI) (t : ETree) : kEOk f t = t.ok f := by
  induction t with
  | none => rfl
  | branch key l r ihl ihr =>
    show kand (kEOk f l) (kEOk f r) = _
    simp only [kand_eq, kcond_and, kif_eq, ihl, ihr, ETree.ok]
  | chunk es =>
    show kEOkList f es = _
    simp only [ETree.ok]
    induction es with
    | nil => rfl
    | cons e es ih =>
      show kand (ieqbI e.2.2 (f e.2.1)) (kEOkList f es) = _
      simp only [kand_eq, kcond_and, kif_eq, ieqbI_eq, ih, ETree.okList]

theorem kBinary_fun : kBinary = fBinary := funext kBinary_eq

theorem kBin_fun (c v : F) : kBin c v = fBin c v := funext (kBin_eq c v)

end APSP.PriceCertificate.CertificateReflection.K

end
end

/-! ### merged from `MaskCatalog` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators

def coveredQueries {S : Type*} [DecidableEq S]
    (queries : Finset (Finset S)) (mask : Finset S) : Finset (Finset S) :=
  queries.filter fun query => mask ⊆ query

/-- Double-count containments between uncovered queries and candidate masks. -/
theorem mask_incidence_count {S : Type*} [DecidableEq S]
    (sites : Finset S) (queries : Finset (Finset S)) (q d : ℕ)
    (valid : ∀ query ∈ queries, query ⊆ sites ∧ query.card = q) :
    (∑ mask ∈ sites.powersetCard d, (coveredQueries queries mask).card) =
      queries.card * q.choose d := by
  calc
    _ = ∑ mask ∈ sites.powersetCard d, ∑ query ∈ queries,
          if mask ⊆ query then (1 : ℕ) else 0 := by
      simp only [coveredQueries, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ query ∈ queries, ∑ mask ∈ sites.powersetCard d,
          if mask ⊆ query then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ _query ∈ queries, q.choose d := by
      apply Finset.sum_congr rfl
      intro query hq
      have masks : (sites.powersetCard d).filter (fun mask => mask ⊆ query) =
          query.powersetCard d := by
        ext mask
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,
          fun h => ⟨⟨h.1.trans (valid query hq).1, h.2⟩,h.1⟩⟩
      rw [← Finset.sum_filter, masks, ← Finset.card_eq_sum_ones,
        Finset.card_powersetCard, (valid query hq).2]
    _ = _ := by simp

/-- A greedy mask covers at least the fraction
`choose(q,d) / choose(sites.card,d)` of the current uncovered queries. -/
theorem greedy_mask_fraction {S : Type*} [DecidableEq S]
    (sites : Finset S) (queries : Finset (Finset S)) (q d : ℕ)
    (hd : d ≤ sites.card)
    (valid : ∀ query ∈ queries, query ⊆ sites ∧ query.card = q) :
    ∃ mask ∈ sites.powersetCard d,
      queries.card * q.choose d ≤ (sites.card.choose d) * (coveredQueries queries mask).card := by
  have nonempty : (sites.powersetCard d).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hd
  obtain ⟨mask, hmem, maximal⟩ := Finset.exists_max_image
    (sites.powersetCard d) (fun m => (coveredQueries queries m).card) nonempty
  refine ⟨mask,hmem,?_⟩
  rw [← mask_incidence_count sites queries q d valid, ← Finset.card_powersetCard]
  calc
    _ ≤ ∑ _m ∈ sites.powersetCard d, (coveredQueries queries mask).card :=
      Finset.sum_le_sum maximal
    _ = _ := by simp

/-- Selecting such a mask contracts the uncovered count in the
denominator-cleared recurrence used to size the catalog. -/
theorem greedy_mask_remaining {S : Type*} [DecidableEq S]
    (sites : Finset S) (queries : Finset (Finset S)) (q d : ℕ)
    (hd : d ≤ sites.card)
    (valid : ∀ query ∈ queries, query ⊆ sites ∧ query.card = q) :
    ∃ mask ∈ sites.powersetCard d,
      sites.card.choose d * (queries \ coveredQueries queries mask).card ≤
        (sites.card.choose d - q.choose d) * queries.card := by
  obtain ⟨mask,hmem,h⟩ := greedy_mask_fraction sites queries q d hd valid
  refine ⟨mask,hmem,?_⟩
  have partition := Finset.card_sdiff_add_card_eq_card
    (Finset.filter_subset (fun query => mask ⊆ query) queries)
  have balance := congrArg (fun n : ℕ => sites.card.choose d*n) partition
  rw [Nat.mul_add] at balance
  rw [Nat.sub_mul]
  have h' : q.choose d * queries.card ≤ sites.card.choose d * (coveredQueries queries mask).card := by
    simpa only [mul_comm (q.choose d) queries.card] using h
  change sites.card.choose d * (queries \ coveredQueries queries mask).card +
    sites.card.choose d * (coveredQueries queries mask).card = _ at balance
  omega

def remainingQueries {S : Type*} [DecidableEq S]
    (queries : Finset (Finset S)) (masks : List (Finset S)) : Finset (Finset S) :=
  match masks with
  | [] => queries
  | mask :: rest => remainingQueries (queries \ coveredQueries queries mask) rest

private def enumerateMaskSublists {S : Type*} : List S → ℕ → List (List S)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | site :: rest, d + 1 =>
    enumerateMaskSublists rest (d + 1) ++ (enumerateMaskSublists rest d).map (List.cons site)

private theorem enumerateMaskSublists_eq {S : Type*} (sites : List S) (d : ℕ) :
    enumerateMaskSublists sites d = sites.sublistsLen d := by
  induction sites generalizing d with
  | nil => cases d <;> simp [enumerateMaskSublists]
  | cons site rest ih => cases d <;> simp [enumerateMaskSublists, ih]

/-- Count recursion visits and list steps in fixed-size subset enumeration. -/
def enumerateMaskSublistsCounted {S : Type*} : List S → ℕ → List (List S) × ℕ
  | _, 0 => ([[]], 1)
  | [], _ + 1 => ([], 1)
  | site :: rest, d + 1 =>
    let (skip, skipWork) := enumerateMaskSublistsCounted rest (d + 1)
    let (take, takeWork) := enumerateMaskSublistsCounted rest d
    (skip ++ take.map (List.cons site), skipWork + takeWork + skip.length + take.length + 1)

theorem enumerateMaskSublistsCounted_spec {S : Type*} (sites : List S) (d : ℕ) :
    let result := enumerateMaskSublistsCounted sites d
    result.1 = sites.sublistsLen d ∧
    result.2 ≤ 3 * (sites.length + 1) * 2 ^ sites.length := by
  induction sites generalizing d with
  | nil => cases d <;> simp [enumerateMaskSublistsCounted]
  | cons site rest ih =>
    cases d with
    | zero =>
      refine ⟨by simp [enumerateMaskSublistsCounted], ?_⟩
      change 1 ≤ 3 * ((site :: rest).length + 1) * 2 ^ (site :: rest).length
      have hp : 0 < 2 ^ (site :: rest).length := by positivity
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by simp) hp.ne')
    | succ d =>
      obtain ⟨hskip, hskipWork⟩ := ih (d + 1)
      obtain ⟨htake, htakeWork⟩ := ih d
      have hskipLen : (enumerateMaskSublistsCounted rest (d + 1)).1.length ≤
          2 ^ rest.length := by
        rw [hskip, List.length_sublistsLen]
        exact Nat.choose_le_two_pow _ _
      have htakeLen : (enumerateMaskSublistsCounted rest d).1.length ≤ 2 ^ rest.length := by
        rw [htake, List.length_sublistsLen]
        exact Nat.choose_le_two_pow _ _
      dsimp only
      rw [enumerateMaskSublistsCounted]
      constructor
      · change (enumerateMaskSublistsCounted rest (d + 1)).1 ++
          (enumerateMaskSublistsCounted rest d).1.map (List.cons site) = _
        rw [hskip, htake, List.sublistsLen_succ_cons]
      · change (enumerateMaskSublistsCounted rest (d + 1)).2 +
          (enumerateMaskSublistsCounted rest d).2 +
          (enumerateMaskSublistsCounted rest (d + 1)).1.length +
          (enumerateMaskSublistsCounted rest d).1.length + 1 ≤ _
        simp only [List.length_cons, pow_succ]
        have hp : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
        calc
          _ ≤ 3 * (rest.length + 1) * 2 ^ rest.length +
              3 * (rest.length + 1) * 2 ^ rest.length +
              2 ^ rest.length + 2 ^ rest.length + 2 ^ rest.length := by omega
          _ ≤ _ := by
            calc
              _ = (6 * (rest.length + 1) + 3) * 2 ^ rest.length := by ring
              _ ≤ (6 * (rest.length + 1) + 6) * 2 ^ rest.length :=
                Nat.mul_le_mul_right _ (by omega)
              _ = _ := by ring

/-- Enumerate fixed-size subsets in the order induced by the supplied site list. -/
def maskCandidates {S : Type*} [DecidableEq S] (sites : List S) (d : ℕ) :
    List (Finset S) :=
  (enumerateMaskSublists sites d).map List.toFinset

@[simp]
theorem mem_maskCandidates {S : Type*} [DecidableEq S] (sites : List S)
    (hn : sites.Nodup) (d : ℕ) (mask : Finset S) :
    mask ∈ maskCandidates sites d ↔ mask ∈ sites.toFinset.powersetCard d := by
  unfold maskCandidates
  rw [enumerateMaskSublists_eq]
  constructor
  · intro hm
    obtain ⟨picked, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hp
    exact Finset.mem_powersetCard.mpr
      ⟨fun x hx => List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hx)),
        (List.toFinset_card_of_nodup (hn.sublist hsub)).trans hlen⟩
  · intro hm
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hm
    let picked := sites.filter (fun x => x ∈ mask)
    have heq : picked.toFinset = mask := by
      ext x
      simp only [picked, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hx => ⟨List.mem_toFinset.mp (hsub hx), hx⟩⟩
    have hlist : List.Sublist picked sites := List.filter_sublist
    have hlen := List.toFinset_card_of_nodup (hn.sublist hlist)
    rw [heq, hcard] at hlen
    exact List.mem_map.mpr ⟨picked, List.mem_sublistsLen.mpr ⟨hlist, hlen.symm⟩, heq⟩

private def dropCovered {S : Type*} [DecidableEq S]
    (queries : Finset (Finset S)) (mask : Finset S) : Finset (Finset S) :=
  queries.filter (fun query => ¬ mask ⊆ query)

@[simp] private theorem dropCovered_eq {S : Type*} [DecidableEq S]
    (queries : Finset (Finset S)) (mask : Finset S) :
    dropCovered queries mask = queries \ coveredQueries queries mask := by
  ext q
  simp only [dropCovered, coveredQueries, Finset.mem_sdiff, Finset.mem_filter]
  tauto

/-- Run a fixed number of greedy rounds, breaking ties by the candidate order. -/
def runGreedyMasks {S : Type*} [DecidableEq S] (candidates : List (Finset S)) :
    ℕ → Finset (Finset S) → List (Finset S)
  | 0, _ => []
  | rounds + 1, queries =>
    match candidates.argmax (fun mask => (coveredQueries queries mask).card) with
    | none => []
    | some mask => mask :: runGreedyMasks candidates rounds (dropCovered queries mask)

/-- The executable argmax achieves at least the coverage of the averaging witness. -/
theorem runGreedyMasks_bound {S : Type*} [DecidableEq S]
    (sites : Finset S) (q d : ℕ) (hd : d ≤ sites.card) (rounds : ℕ)
    (queries : Finset (Finset S))
    (valid : ∀ query ∈ queries, query ⊆ sites ∧ query.card = q)
    (candidates : List (Finset S))
    (hcandidates : ∀ m, m ∈ candidates ↔ m ∈ sites.powersetCard d) :
    let masks := runGreedyMasks candidates rounds queries
    masks.length = rounds ∧
      (∀ mask ∈ masks, mask ∈ sites.powersetCard d) ∧
      (sites.card.choose d) ^ rounds * (remainingQueries queries masks).card ≤
        (sites.card.choose d - q.choose d) ^ rounds * queries.card := by
  induction rounds generalizing queries with
  | zero => exact ⟨rfl, by simp [runGreedyMasks], by simp [runGreedyMasks, remainingQueries]⟩
  | succ rounds ih =>
    obtain ⟨witness, hw, hwstep⟩ := greedy_mask_remaining sites queries q d hd valid
    let score := fun mask => (coveredQueries queries mask).card
    cases he : candidates.argmax score with
    | none =>
      have hempty := List.argmax_eq_none.mp he
      have hm := (hcandidates witness).mpr hw
      rw [hempty] at hm
      exact (List.not_mem_nil hm).elim
    | some mask =>
      have hm : mask ∈ candidates.argmax score := by simp [he]
      have hmask := (hcandidates mask).mp (List.argmax_mem hm)
      have hscore := List.le_of_mem_argmax ((hcandidates witness).mpr hw) hm
      have hremaining (m : Finset S) :
          (queries \ coveredQueries queries m).card + (coveredQueries queries m).card =
            queries.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have hle : (queries \ coveredQueries queries mask).card ≤
          (queries \ coveredQueries queries witness).card := by
        dsimp [score] at hscore
        have hwitness := hremaining witness
        have hselected := hremaining mask
        omega
      have hstep := (Nat.mul_le_mul_left (sites.card.choose d) hle).trans hwstep
      obtain ⟨hlength, hrest, hbound⟩ := ih (queries \ coveredQueries queries mask)
        (fun query hquery => valid query (Finset.mem_sdiff.mp hquery).1)
      let rest := runGreedyMasks candidates rounds (queries \ coveredQueries queries mask)
      dsimp only
      rw [runGreedyMasks, show candidates.argmax (fun m => (coveredQueries queries m).card) =
        some mask from he]
      simp only [dropCovered_eq]
      change (mask :: rest).length = rounds + 1 ∧ _ ∧ _
      refine ⟨by simp [rest, hlength], ?_, ?_⟩
      · intro m hmem
        rcases List.mem_cons.mp hmem with h | h
        · exact h ▸ hmask
        · exact hrest m h
      · simp only [remainingQueries, pow_succ]
        calc
          _ = sites.card.choose d * ((sites.card.choose d) ^ rounds *
                (remainingQueries (queries \ coveredQueries queries mask) rest).card) := by ac_rfl
          _ ≤ sites.card.choose d * ((sites.card.choose d - q.choose d) ^ rounds *
                (queries \ coveredQueries queries mask).card) := Nat.mul_le_mul_left _ hbound
          _ = (sites.card.choose d - q.choose d) ^ rounds *
                (sites.card.choose d * (queries \ coveredQueries queries mask).card) := by ac_rfl
          _ ≤ (sites.card.choose d - q.choose d) ^ rounds *
                ((sites.card.choose d - q.choose d) * queries.card) := Nat.mul_le_mul_left _ hstep
          _ = _ := by ac_rfl

private def countedArgmax {A : Type*} (score : A → ℕ) (items : List A) :
    Option A × ℕ :=
  items.foldl (fun (best, calls) item =>
    (List.argAux (fun a b => score b < score a) best item,
      calls + if best.isSome then 2 else 0)) (none, 0)

private theorem countedArgmax_spec {A : Type*} (score : A → ℕ) (items : List A) :
    (countedArgmax score items).1 = items.argmax score ∧
    (countedArgmax score items).2 ≤ 2 * items.length := by
  let step (state : Option A × ℕ) (item : A) : Option A × ℕ :=
    (List.argAux (fun a b => score b < score a) state.1 item,
      state.2 + if state.1.isSome then 2 else 0)
  have spec (state : Option A × ℕ) :
      (items.foldl step state).1 = items.foldl
        (List.argAux (fun a b => score b < score a)) state.1 ∧
      (items.foldl step state).2 ≤ state.2 + 2 * items.length := by
    induction items generalizing state with
    | nil => simp
    | cons item rest ih =>
      obtain ⟨heq, hbound⟩ := ih (step state item)
      refine ⟨heq, ?_⟩
      simp only [List.foldl_cons, List.length_cons]
      have hstep : (step state item).2 ≤ state.2 + 2 := by
        dsimp [step]
        split <;> omega
      omega
  simpa only [countedArgmax, List.argmax, Nat.zero_add] using spec (none, 0)

/-- Run the greedy catalog with an explicit count of candidate–query containment tests.
Each score scans the current pool once. Removing the selected mask scans it once more. -/
def runGreedyMasksCounted {S : Type*} [DecidableEq S] (candidates : List (Finset S)) :
    ℕ → Finset (Finset S) → List (Finset S) × ℕ
  | 0, _ => ([], 0)
  | rounds + 1, queries =>
    let (best, calls) := countedArgmax (fun mask => (coveredQueries queries mask).card) candidates
    match best with
    | none => ([], calls * queries.card)
    | some mask =>
      let (masks, tests) := runGreedyMasksCounted candidates rounds (dropCovered queries mask)
      (mask :: masks, tests + (calls + 1) * queries.card)

theorem runGreedyMasksCounted_spec {S : Type*} [DecidableEq S]
    (candidates : List (Finset S)) (rounds : ℕ) (queries : Finset (Finset S)) :
    let result := runGreedyMasksCounted candidates rounds queries
    result.1 = runGreedyMasks candidates rounds queries ∧
    result.2 ≤ rounds * ((2 * candidates.length + 1) * queries.card) := by
  induction rounds generalizing queries with
  | zero => simp [runGreedyMasksCounted, runGreedyMasks]
  | succ rounds ih =>
    let score := fun mask => (coveredQueries queries mask).card
    obtain ⟨heq, hcost⟩ := countedArgmax_spec score candidates
    cases hresult : countedArgmax score candidates with
    | mk best calls =>
      have heq' : best = candidates.argmax score := by simpa only [hresult] using heq
      have hcalls : calls ≤ 2 * candidates.length := by simpa only [hresult] using hcost
      change ((runGreedyMasksCounted candidates (rounds+1) queries).1 = _ ∧ _)
      rw [runGreedyMasksCounted, runGreedyMasks,
        show countedArgmax (fun m => (coveredQueries queries m).card) candidates = _ from hresult,
        ← show best = candidates.argmax (fun m => (coveredQueries queries m).card) from heq']
      cases best with
      | none =>
        refine ⟨rfl, ?_⟩
        exact (Nat.mul_le_mul_right _ (by omega : calls ≤ 2 * candidates.length + 1)).trans
          (by
            simp only [Nat.add_mul, Nat.one_mul]
            exact Nat.le_add_left _ _)
      | some mask =>
        obtain ⟨hout, hwork⟩ := ih (dropCovered queries mask)
        have hcard : (dropCovered queries mask).card ≤ queries.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have hrec := hwork.trans (Nat.mul_le_mul_left rounds (Nat.mul_le_mul_left _ hcard))
        have hround := Nat.mul_le_mul_right queries.card (Nat.add_le_add_right hcalls 1)
        refine ⟨?_, ?_⟩
        · change mask :: (runGreedyMasksCounted candidates rounds (dropCovered queries mask)).1 =
            mask :: _
          rw [hout]
        · change (runGreedyMasksCounted candidates rounds (dropCovered queries mask)).2 +
            (calls + 1) * queries.card ≤ _
          simpa only [Nat.add_mul, Nat.one_mul] using Nat.add_le_add hrec hround

private theorem maskCandidates_toFinset {S : Type*} [DecidableEq S]
    (sites : List S) (hn : sites.Nodup) (q : ℕ) :
    (maskCandidates sites q).toFinset = sites.toFinset.powersetCard q := by
  ext query
  rw [List.mem_toFinset, mem_maskCandidates sites hn]

/-- Run the fixed-round construction for all queries on an ordered list of sites. -/
def runLocalMaskCatalog {S : Type*} [DecidableEq S] (sites : List S)
    (q d rounds : ℕ) : List (Finset S) :=
  runGreedyMasks (maskCandidates sites d) rounds (maskCandidates sites q).toFinset

theorem runLocalMaskCatalog_covers {S : Type*} [DecidableEq S] (sites : List S)
    (hn : sites.Nodup) (q d rounds : ℕ) (hd : d ≤ sites.length)
    (budget : (sites.length.choose d - q.choose d) ^ rounds * sites.length.choose q <
      (sites.length.choose d) ^ rounds) :
    let masks := runLocalMaskCatalog sites q d rounds
    masks.length = rounds ∧
      (∀ mask ∈ masks, mask ∈ sites.toFinset.powersetCard d) ∧
      (∀ query ∈ sites.toFinset.powersetCard q, ∃ mask ∈ masks, mask ⊆ query) := by
  let queries := sites.toFinset.powersetCard q
  have hcard := List.toFinset_card_of_nodup hn
  have hd' : d ≤ sites.toFinset.card := hcard.symm ▸ hd
  obtain ⟨hlen, hmasks, hbound⟩ := runGreedyMasks_bound sites.toFinset q d hd' rounds
    queries (fun _ hm => Finset.mem_powersetCard.mp hm) (maskCandidates sites d)
    (fun m => mem_maskCandidates sites hn d m)
  rw [hcard, show queries.card = sites.length.choose q by
    simp [queries, Finset.card_powersetCard, hcard]] at hbound
  simp only [runLocalMaskCatalog, maskCandidates_toFinset sites hn]
  refine ⟨hlen, hmasks, ?_⟩
  intro query hq
  by_contra hmiss
  have keep : ∀ (pool : Finset (Finset S)) (masks : List (Finset S)),
      query ∈ pool → (¬ ∃ mask ∈ masks, mask ⊆ query) →
      query ∈ remainingQueries pool masks := by
    intro pool masks
    induction masks generalizing pool with
    | nil => intro h _; exact h
    | cons mask rest ih =>
      intro hpool hnone
      apply ih
      · refine Finset.mem_sdiff.mpr ⟨hpool, ?_⟩
        intro hc
        exact hnone ⟨mask, List.mem_cons_self, (Finset.mem_filter.mp hc).2⟩
      · intro ⟨m, hm, hsub⟩
        exact hnone ⟨m, List.mem_cons_of_mem _ hm, hsub⟩
  have hpos := Finset.card_pos.mpr ⟨query, keep queries _ hq hmiss⟩
  have hmul := Nat.mul_le_mul_left ((sites.length.choose d) ^ rounds) (show 1 ≤ _ from hpos)
  rw [Nat.mul_one] at hmul
  exact (not_lt_of_ge (hmul.trans hbound)) budget

/-- Iterating the greedy step gives the full geometric bound on uncovered queries. -/
theorem greedy_mask_catalog {S : Type*} [DecidableEq S]
    (sites : Finset S) (q d : ℕ) (hd : d ≤ sites.card) (rounds : ℕ)
    (queries : Finset (Finset S))
    (valid : ∀ query ∈ queries, query ⊆ sites ∧ query.card = q) :
    ∃ masks : List (Finset S), masks.length = rounds ∧
      (∀ mask ∈ masks, mask ∈ sites.powersetCard d) ∧
      (sites.card.choose d) ^ rounds * (remainingQueries queries masks).card ≤
        (sites.card.choose d - q.choose d) ^ rounds * queries.card := by
  classical
  obtain ⟨hlen, hmem, hbound⟩ :=
    runGreedyMasks_bound sites q d hd rounds queries valid (sites.powersetCard d).toList
      (fun _ => Finset.mem_toList)
  exact ⟨_, hlen, hmem, hbound⟩

/-- A strict bound below one uncovered query certifies a complete catalog. -/
theorem greedy_mask_catalog_complete {S : Type*} [DecidableEq S]
    (sites : Finset S) (q d : ℕ) (hd : d ≤ sites.card) (rounds : ℕ)
    (queries : Finset (Finset S))
    (valid : ∀ query ∈ queries, query ⊆ sites ∧ query.card = q)
    (budget : (sites.card.choose d - q.choose d) ^ rounds * queries.card <
      (sites.card.choose d) ^ rounds) :
    ∃ masks : List (Finset S), masks.length = rounds ∧
      (∀ mask ∈ masks, mask ∈ sites.powersetCard d) ∧
      (∀ query ∈ queries, ∃ mask ∈ masks, mask ⊆ query) := by
  obtain ⟨masks, hlength, hmasks, hbound⟩ :=
    greedy_mask_catalog sites q d hd rounds queries valid
  have empty : remainingQueries queries masks = ∅ := by
    apply Finset.card_eq_zero.mp
    by_contra hne
    have hpos : 1 ≤ (remainingQueries queries masks).card := by omega
    have hmul := Nat.mul_le_mul_left ((sites.card.choose d) ^ rounds) hpos
    rw [Nat.mul_one] at hmul
    exact (not_lt_of_ge (hmul.trans hbound)) budget
  refine ⟨masks, hlength, hmasks, ?_⟩
  intro query hquery
  by_contra hmiss
  have stillPresent : ∀ (pool : Finset (Finset S)) (chosen : List (Finset S)),
      query ∈ pool → (¬ ∃ mask ∈ chosen, mask ⊆ query) →
      query ∈ remainingQueries pool chosen := by
    intro pool chosen
    induction chosen generalizing pool with
    | nil => intro h _; exact h
    | cons mask rest ih =>
      intro hpool hnone
      apply ih
      · refine Finset.mem_sdiff.mpr ⟨hpool, ?_⟩
        intro hcovered
        exact hnone ⟨mask, List.mem_cons_self, (Finset.mem_filter.mp hcovered).2⟩
      · intro ⟨m, hm, hsubset⟩
        exact hnone ⟨m, List.mem_cons_of_mem _ hm, hsubset⟩
  simpa [empty] using stillPresent queries masks hquery hmiss

private theorem mask_budget_of_log (M L Q r : ℕ)
    (hLM : L ≤ M) (hLnat : 0 < L)
    (hceil : (M : ℝ) / L * Real.log (Q + 1) ≤ (r : ℝ)) :
    (M - L) ^ r * Q < M ^ r := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast hLnat.trans_le hLM
  have hL : 0 < (L : ℝ) := by exact_mod_cast hLnat
  have hr : Real.log (Q + 1) ≤ (r : ℝ) * (L / M) := by
    have h := mul_le_mul_of_nonneg_right hceil (div_pos hL hM).le
    calc
      Real.log (Q + 1) = (M : ℝ) / L * Real.log (Q + 1) * (L / M) := by
        field_simp
      _ ≤ _ := h
  have hfrac : 0 ≤ (1 - (L : ℝ) / M) := by
    apply sub_nonneg.mpr
    exact (div_le_one hM).mpr (by exact_mod_cast hLM)
  have hpow : (1 - (L : ℝ) / M) ^ r ≤ Real.exp (-(Real.log (Q + 1))) := by
    calc
      _ ≤ (Real.exp (-(L : ℝ) / M)) ^ r := by
        apply pow_le_pow_left₀ hfrac
        have h := Real.add_one_le_exp (-(L : ℝ) / M)
        rw [neg_div] at h ⊢
        linarith
      _ ≤ _ := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        rw [neg_div, mul_neg]
        exact neg_le_neg hr
  have hratio : ((M - L : ℕ) : ℝ) / M = 1 - (L : ℝ) / M := by
    rw [Nat.cast_sub hLM, sub_div, div_self hM.ne']
  have hstrict : (((M - L : ℕ) : ℝ) / M) ^ r * (Q : ℝ) < 1 := by
    rw [hratio]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg Q))
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < (Q : ℝ) + 1),
      inv_mul_eq_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  rw [div_pow, div_mul_eq_mul_div, div_lt_one (pow_pos hM _)] at hstrict
  exact_mod_cast hstrict

/-- The covering ratio times a logarithm of the number of queries suffices. -/
theorem greedy_mask_catalog_log {S : Type*} [DecidableEq S]
    (sites : Finset S) (q d : ℕ) (hd : d ≤ q) (hq : q ≤ sites.card)
    (queries : Finset (Finset S))
    (valid : ∀ query ∈ queries, query ⊆ sites ∧ query.card = q) :
    ∃ masks : List (Finset S),
      masks.length = ⌈(sites.card.choose d : ℝ) / q.choose d *
        Real.log (queries.card + 1)⌉₊ ∧
      (∀ mask ∈ masks, mask ∈ sites.powersetCard d) ∧
      (∀ query ∈ queries, ∃ mask ∈ masks, mask ⊆ query) := by
  let M := sites.card.choose d
  let L := q.choose d
  let Q := queries.card
  let r := ⌈(M : ℝ) / L * Real.log (Q + 1)⌉₊
  refine greedy_mask_catalog_complete sites q d (hd.trans hq) r queries valid ?_
  exact mask_budget_of_log M L Q r (Nat.choose_le_choose d hq) (Nat.choose_pos hd)
    (Nat.le_ceil _)

/-- A local catalog can handle every query of the prescribed cardinality. -/
theorem full_mask_catalog_log {S : Type*} [DecidableEq S]
    (sites : Finset S) (q d : ℕ) (hd : d ≤ q) (hq : q ≤ sites.card) :
    ∃ masks : List (Finset S),
      masks.length = ⌈(sites.card.choose d : ℝ) / q.choose d *
        Real.log ((sites.card.choose q : ℕ) + 1)⌉₊ ∧
      (∀ mask ∈ masks, mask ∈ sites.powersetCard d) ∧
      (∀ query ⊆ sites, query.card = q → ∃ mask ∈ masks, mask ⊆ query) := by
  obtain ⟨masks, hlength, hmasks, hcover⟩ :=
    greedy_mask_catalog_log sites q d hd hq (sites.powersetCard q)
      (fun query h => Finset.mem_powersetCard.mp h)
  refine ⟨masks, ?_, hmasks, ?_⟩
  · simpa only [Finset.card_powersetCard] using hlength
  · intro query hsub hc
    exact hcover query (Finset.mem_powersetCard.mpr ⟨hsub, hc⟩)

/-- Adding the next shell multiplies the prefix ratio by the residual ratio. -/
theorem mask_ratio_step (n h a b : ℕ) (hab : a ≤ b) (hbh : b ≤ h) :
    ((n.choose a : ℝ) / h.choose a) *
      (((n - a).choose (b - a) : ℝ) / (h - a).choose (b - a)) =
      (n.choose b : ℝ) / h.choose b := by
  have ha : (h.choose a : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (hab.trans hbh)).ne'
  have hb : (h.choose b : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hbh).ne'
  have hr : ((h - a).choose (b - a) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.sub_le_sub_right hbh a)).ne'
  have hn' : (n.choose b : ℝ) * b.choose a =
      (n.choose a : ℝ) * (n - a).choose (b - a) := by
    exact_mod_cast Nat.choose_mul (n := n) hab
  have hh' : (h.choose b : ℝ) * b.choose a =
      (h.choose a : ℝ) * (h - a).choose (b - a) := by
    exact_mod_cast Nat.choose_mul (n := h) hab
  rw [div_mul_div_comm, ← hn', ← hh']
  have hc : (b.choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hab).ne'
  field_simp

private theorem log_query_count_bound (n q : ℕ) :
    Real.log ((n.choose q : ℝ) + 1) ≤ (n : ℝ) + 1 := by
  let Q : ℝ := n.choose q
  have hQ : Q + 1 ≤ (2 : ℝ) ^ (n+1) := by
    have hu : Q ≤ (2 : ℝ) ^ n := by dsimp [Q]; exact_mod_cast Nat.choose_le_two_pow n q
    have hv : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith
  have hlog : Real.log (Q + 1) ≤ (n : ℝ) + 1 := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (n+1)) := Real.log_le_log (by dsimp [Q]; positivity) hQ
      _ ≤ _ := by
        rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
        have ht : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        exact mul_le_of_le_one_right (by positivity) ht
  exact hlog

/-- A uniform polynomial factor bounds the one-level greedy overhead. -/
theorem full_mask_catalog_linear {S : Type*} [DecidableEq S]
    (sites : Finset S) (q d : ℕ) (hd : d ≤ q) (hq : q ≤ sites.card) :
    ∃ masks : List (Finset S),
      (masks.length : ℝ) ≤ (sites.card + 2) *
        ((sites.card.choose d : ℝ) / q.choose d) ∧
      (∀ mask ∈ masks, mask ∈ sites.powersetCard d) ∧
      (∀ query ⊆ sites, query.card = q → ∃ mask ∈ masks, mask ⊆ query) := by
  obtain ⟨masks, hlength, hmasks, hcover⟩ := full_mask_catalog_log sites q d hd hq
  refine ⟨masks, ?_, hmasks, hcover⟩
  let n := sites.card
  let R := (n.choose d : ℝ) / q.choose d
  let Q : ℝ := n.choose q
  have hR : 1 ≤ R := (le_div_iff₀ (by exact_mod_cast Nat.choose_pos hd)).mpr (by
    rw [one_mul]
    exact_mod_cast Nat.choose_le_choose d hq)
  have hlog : Real.log (Q + 1) ≤ (n : ℝ) + 1 := log_query_count_bound n q
  have hx : 0 ≤ R * Real.log (Q + 1) := mul_nonneg (by linarith)
    (Real.log_nonneg (by dsimp [Q]; linarith [Nat.cast_nonneg (α := ℝ) (n.choose q)]))
  change masks.length = ⌈R * Real.log (Q + 1)⌉₊ at hlength
  rw [hlength]
  calc
    _ ≤ R * Real.log (Q + 1) + 1 := (Nat.ceil_lt_add_one hx).le
    _ ≤ R * ((n : ℝ) + 1) + R := add_le_add
      (mul_le_mul_of_nonneg_left hlog (by linarith)) hR
    _ = _ := by ring

/-- An integer budget for the greedy catalog on a local block. -/
def localMaskRounds (n q d : ℕ) : ℕ :=
  n.choose d * (n + 1) / q.choose d + 1

theorem localMaskRounds_bounds (n q d : ℕ) (hd : d ≤ q) (hq : q ≤ n) :
    let r := localMaskRounds n q d
    (n.choose d - q.choose d) ^ r * n.choose q < (n.choose d) ^ r ∧
    (r : ℝ) ≤ (n + 2) * ((n.choose d : ℝ) / q.choose d) := by
  let M := n.choose d
  let L := q.choose d
  let X := M * (n + 1)
  let r := X / L + 1
  change (M - L) ^ r * n.choose q < M ^ r ∧
    (r : ℝ) ≤ (n + 2) * ((M : ℝ) / L)
  have hLM : L ≤ M := Nat.choose_le_choose d hq
  have hLn : 0 < L := Nat.choose_pos hd
  have hL : 0 < (L : ℝ) := by exact_mod_cast hLn
  have hMn : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hlow : X ≤ r * L := by
    have he := Nat.div_add_mod X L
    have hm := Nat.mod_lt X hLn
    dsimp [r]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (X / L) L]
    omega
  have hupp : (X / L) * L ≤ X := Nat.div_mul_le_self _ _
  have hlowR : (M : ℝ) * (n + 1) ≤ (r : ℝ) * L := by
    exact_mod_cast hlow
  have huppR : ((X / L : ℕ) : ℝ) * L ≤ (M : ℝ) * (n + 1) := by
    exact_mod_cast hupp
  have hLMR : (L : ℝ) ≤ M := by exact_mod_cast hLM
  constructor
  · apply mask_budget_of_log M L _ r hLM hLn
    calc
      _ ≤ ((M : ℝ) / L) * (n + 1) :=
        mul_le_mul_of_nonneg_left (log_query_count_bound n q) (div_nonneg hMn hL.le)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ hL).mpr hlowR
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hL).mpr
    dsimp only [r]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    nlinarith

/-- The local covering algorithm with its automatically chosen integer budget. -/
def buildLocalMaskCatalog {S : Type*} [DecidableEq S] (sites : List S)
    (q d : ℕ) : List (Finset S) :=
  runLocalMaskCatalog sites q d (localMaskRounds sites.length q d)

theorem buildLocalMaskCatalog_spec {S : Type*} [DecidableEq S] (sites : List S)
    (hn : sites.Nodup) (q d : ℕ) (hd : d ≤ q) (hq : q ≤ sites.length) :
    let masks := buildLocalMaskCatalog sites q d
    (masks.length : ℝ) ≤ (sites.length + 2) *
      ((sites.length.choose d : ℝ) / q.choose d) ∧
      (∀ mask ∈ masks, mask ∈ sites.toFinset.powersetCard d) ∧
      (∀ query ∈ sites.toFinset.powersetCard q, ∃ mask ∈ masks, mask ⊆ query) := by
  obtain ⟨hbudget, hsize⟩ := localMaskRounds_bounds sites.length q d hd hq
  obtain ⟨hlen, hmem, hcover⟩ := runLocalMaskCatalog_covers sites hn q d
    (localMaskRounds sites.length q d) (hd.trans hq) hbudget
  dsimp only [buildLocalMaskCatalog]
  exact ⟨by rw [hlen]; exact hsize, hmem, hcover⟩

theorem localMaskRounds_le (n q d : ℕ) :
    localMaskRounds n q d ≤ (n + 2) * 2 ^ n := by
  have hm := Nat.choose_le_two_pow n d
  have hd := Nat.div_le_self (n.choose d * (n + 1)) (q.choose d)
  have ht := Nat.mul_le_mul_right (n + 1) hm
  have hone : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  unfold localMaskRounds
  calc
    _ ≤ 2 ^ n * (n + 1) + 1 := Nat.add_le_add_right (hd.trans ht) 1
    _ ≤ 2 ^ n * (n + 1) + 2 ^ n := Nat.add_le_add_left hone _
    _ = _ := by ring

/-- The greedy scans on a block of length `n` use at most
`3 * (n + 2) * (2 ^ n) ^ 3` containment tests. -/
theorem buildLocalMaskCatalog_test_bound {S : Type*} [DecidableEq S]
    (sites : List S) (hn : sites.Nodup) (q d : ℕ) :
    let n := sites.length
    let result := runGreedyMasksCounted (maskCandidates sites d)
      (localMaskRounds n q d) (maskCandidates sites q).toFinset
    result.1 = buildLocalMaskCatalog sites q d ∧
    result.2 ≤ 3 * (n + 2) * (2 ^ n) ^ 3 := by
  let n := sites.length
  let queries := (maskCandidates sites q).toFinset
  let candidates := maskCandidates sites d
  have hq : queries.card ≤ 2 ^ n := by
    unfold queries
    rw [maskCandidates_toFinset sites hn, Finset.card_powersetCard]
    exact (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) (List.toFinset_card_le sites))
  have hm : candidates.length ≤ 2 ^ n := by
    simp only [candidates, maskCandidates, enumerateMaskSublists_eq, List.length_map, List.length_sublistsLen]
    exact Nat.choose_le_two_pow _ _
  have hcoef : 2 * candidates.length + 1 ≤ 3 * 2 ^ n := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    omega
  obtain ⟨hout, htests⟩ := runGreedyMasksCounted_spec candidates (localMaskRounds n q d) queries
  refine ⟨hout, htests.trans ?_⟩
  calc
    _ ≤ ((n + 2) * 2 ^ n) * ((3 * 2 ^ n) * 2 ^ n) :=
      Nat.mul_le_mul (localMaskRounds_le n q d) (Nat.mul_le_mul hcoef hq)
    _ = _ := by ring

/-- Bounds on children multiply into a bound on all histories at depth `depth`. -/
theorem nested_mask_path_bound
    (n h : ℕ) (sizes paths : ℕ → ℕ) (depth : ℕ)
    (hzero : sizes 0 = 0) (hroot : paths 0 ≤ 1)
    (hmono : Monotone sizes) (hsize : sizes depth ≤ h)
    (hstep : ∀ i < depth, (paths (i + 1) : ℝ) ≤ (paths i : ℝ) *
      (((n : ℝ) + 2) *
        (((n - sizes i).choose (sizes (i+1) - sizes i) : ℝ) /
          (h - sizes i).choose (sizes (i+1) - sizes i)))) :
    (paths depth : ℝ) ≤ ((n : ℝ) + 2) ^ depth *
      ((n.choose (sizes depth) : ℝ) / h.choose (sizes depth)) := by
  induction depth with
  | zero =>
    simpa [hzero] using (show (paths 0 : ℝ) ≤ 1 by exact_mod_cast hroot)
  | succ depth ih =>
    have hprev := ih ((hmono (Nat.le_succ depth)).trans hsize)
      (fun i hi => hstep i (hi.trans (Nat.lt_succ_self depth)))
    let ratio : ℝ := ((n - sizes depth).choose (sizes (depth+1) - sizes depth) : ℝ) /
      (h - sizes depth).choose (sizes (depth+1) - sizes depth)
    have hr : 0 ≤ ((n : ℝ) + 2) * ratio := by dsimp [ratio]; positivity
    have ht := mask_ratio_step n h (sizes depth) (sizes (depth + 1))
      (hmono (Nat.le_succ depth)) hsize
    change ((n.choose (sizes depth) : ℝ) / h.choose (sizes depth)) * ratio = _ at ht
    calc
      _ ≤ (paths depth : ℝ) * (((n : ℝ) + 2) * ratio) :=
        hstep depth (Nat.lt_succ_self depth)
      _ ≤ (((n : ℝ) + 2) ^ depth * ((n.choose (sizes depth) : ℝ) /
            h.choose (sizes depth))) * (((n : ℝ) + 2) * ratio) :=
        mul_le_mul_of_nonneg_right hprev hr
      _ = _ := by
        rw [pow_succ, ← ht]
        ring

/-- Extend a parent using the ordered list of remaining sites. -/
def buildMaskChildren {S : Type*} [DecidableEq S] (sites : List S) (parent : Finset S)
    (h b : ℕ) : List (Finset S) :=
  (buildLocalMaskCatalog (sites.filter (fun x => x ∉ parent))
    (h - parent.card) (b - parent.card)).map (fun shell => parent ∪ shell)

theorem buildMaskChildren_spec {S : Type*} [DecidableEq S]
    (sites : List S) (hn : sites.Nodup) (parent : Finset S) (h b : ℕ)
    (hp : parent ⊆ sites.toFinset)
    (hab : parent.card ≤ b) (hbh : b ≤ h) (hhn : h ≤ sites.toFinset.card) :
    let children := buildMaskChildren sites parent h b
    (children.length : ℝ) ≤ (sites.toFinset.card + 2) *
      (((sites.toFinset.card - parent.card).choose (b - parent.card) : ℝ) /
        (h - parent.card).choose (b - parent.card)) ∧
    (∀ child ∈ children, parent ⊆ child ∧ child ⊆ sites.toFinset ∧ child.card = b) ∧
    (∀ query ⊆ sites.toFinset, query.card = h → parent ⊆ query →
      ∃ child ∈ children, child ⊆ query) := by
  let rest := sites.filter (fun x => x ∉ parent)
  have hr : rest.Nodup := hn.filter _
  have heq : rest.toFinset = sites.toFinset \ parent := by
    ext x
    simp [rest]
  have hc : rest.length = sites.toFinset.card - parent.card := by
    rw [← List.toFinset_card_of_nodup hr, heq, Finset.card_sdiff_of_subset hp]
  obtain ⟨hlength, hshells, hcover⟩ := buildLocalMaskCatalog_spec rest hr
    (h - parent.card) (b - parent.card) (Nat.sub_le_sub_right hbh _) (by
      rw [hc]
      exact Nat.sub_le_sub_right hhn _)
  dsimp only [buildMaskChildren]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_map]
    rw [hc] at hlength
    refine hlength.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    gcongr
    exact Nat.sub_le ..
  · intro child hchild
    obtain ⟨shell, hs, rfl⟩ := List.mem_map.mp hchild
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp (by simpa only [heq] using hshells shell hs)
    refine ⟨Finset.subset_union_left, Finset.union_subset hp (hsub.trans Finset.sdiff_subset), ?_⟩
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_right hsub Finset.sdiff_disjoint.symm), hc]
    omega
  · intro query hquery hc hparent
    obtain ⟨shell, hs, hsub⟩ := hcover (query \ parent) (by
      rw [heq, Finset.mem_powersetCard, Finset.card_sdiff_of_subset hparent, hc]
      exact ⟨fun x hx => Finset.mem_sdiff.mpr
        ⟨hquery (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩, rfl⟩)
    exact ⟨parent ∪ shell, List.mem_map_of_mem hs,
      Finset.union_subset hparent (hsub.trans Finset.sdiff_subset)⟩

theorem mask_child_catalog {S : Type*} [DecidableEq S]
    (sites parent : Finset S) (h b : ℕ) (hp : parent ⊆ sites)
    (hab : parent.card ≤ b) (hbh : b ≤ h) (hhn : h ≤ sites.card) :
    ∃ children : List (Finset S),
      (children.length : ℝ) ≤ (sites.card + 2) *
        (((sites.card - parent.card).choose (b - parent.card) : ℝ) /
          (h - parent.card).choose (b - parent.card)) ∧
      (∀ child ∈ children, parent ⊆ child ∧ child ⊆ sites ∧ child.card = b) ∧
      (∀ query ⊆ sites, query.card = h → parent ⊆ query →
        ∃ child ∈ children, child ⊆ query) := by
  have hs : sites.toList.toFinset = sites := by ext x; simp
  refine ⟨buildMaskChildren sites.toList parent h b, ?_⟩
  have hspec := buildMaskChildren_spec sites.toList sites.nodup_toList parent h b
    (hs.symm ▸ hp) hab hbh (hs.symm ▸ hhn)
  simpa only [hs] using hspec

private theorem flatMap_length_bound {A B : Type*} (items : List A) (f : A → List B)
    (bound : ℝ) (hf : ∀ x ∈ items, ((f x).length : ℝ) ≤ bound) :
    ((items.flatMap f).length : ℝ) ≤ items.length * bound := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    have hx := hf x List.mem_cons_self
    have ht := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    linarith

/-- Enumerate all mask histories in the requested layer, retaining their ancestors. -/
def buildNestedMaskCatalog {S : Type*} [DecidableEq S]
    (sites : List S) (h : ℕ) (sizes : ℕ → ℕ) :
    ℕ → List (Finset S × List (Finset S))
  | 0 => [(∅, [])]
  | depth + 1 => (buildNestedMaskCatalog sites h sizes depth).flatMap fun parent =>
    (buildMaskChildren sites parent.1 h (sizes (depth + 1))).map
      (fun child => (child, parent.1 :: parent.2))

/-- Build a covering list of full histories. A history stores its current mask followed
by its ancestors, so separate branches remain separate in the count. -/
theorem buildNestedMaskCatalog_spec {S : Type*} [DecidableEq S]
    (orderedSites : List S) (hn : orderedSites.Nodup) (h : ℕ)
    (hh : h ≤ orderedSites.toFinset.card)
    (sizes : ℕ → ℕ) (hzero : sizes 0 = 0) (hmono : Monotone sizes)
    (depth : ℕ) (hsize : sizes depth ≤ h) :
    let sites := orderedSites.toFinset;
    let paths := buildNestedMaskCatalog orderedSites h sizes depth;
    (paths.length : ℝ) ≤ (sites.card + 2 : ℝ) ^ depth *
      ((sites.card.choose (sizes depth) : ℝ) / h.choose (sizes depth)) ∧
    (∀ path ∈ paths, path.1 ⊆ sites ∧ path.1.card = sizes depth ∧
      path.2.length = depth ∧
      (path.1 :: path.2).IsChain (fun child parent => parent ⊆ child)) ∧
    (∀ query ⊆ sites, query.card = h → ∃ path ∈ paths, path.1 ⊆ query) := by
  let sites := orderedSites.toFinset
  induction depth with
  | zero =>
    refine ⟨by simp [hzero, buildNestedMaskCatalog], ?_, ?_⟩
    · simp [hzero, buildNestedMaskCatalog]
    · intro query _ _
      exact ⟨(∅, []), by simp [buildNestedMaskCatalog], Finset.empty_subset _⟩
  | succ depth ih =>
    have had := hmono (Nat.le_succ depth)
    let paths := buildNestedMaskCatalog orderedSites h sizes depth;
    obtain ⟨hlength, hpaths, hcover⟩ := ih (had.trans hsize)
    let children (p : Finset S × List (Finset S)) :=
      buildMaskChildren orderedSites p.1 h (sizes (depth + 1))
    have hspec (p) (hp : p ∈ paths) :=
      buildMaskChildren_spec orderedSites hn p.1 h (sizes (depth + 1))
        (hpaths p hp).1 ((hpaths p hp).2.1 ▸ had) hsize hh
    let extend (p : Finset S × List (Finset S)) :=
      (children p).map (fun child => (child, p.1 :: p.2))
    have hnext : buildNestedMaskCatalog orderedSites h sizes (depth + 1) =
        paths.flatMap extend := rfl
    dsimp only
    rw [hnext]
    refine ⟨?_, ?_, ?_⟩
    · let ratio : ℝ := ((sites.card - sizes depth).choose
          (sizes (depth + 1) - sizes depth) : ℝ) /
        (h - sizes depth).choose (sizes (depth + 1) - sizes depth)
      have hcount := flatMap_length_bound paths extend
        ((sites.card + 2 : ℝ) * ratio) (fun p hp => by
          have ht := (hspec p hp).1
          rw [(hpaths p hp).2.1] at ht
          simpa only [extend, children, List.length_map] using ht)
      have ht := mask_ratio_step sites.card h (sizes depth) (sizes (depth + 1)) had hsize
      change ((sites.card.choose (sizes depth) : ℝ) / h.choose (sizes depth)) * ratio =
        _ at ht
      refine hcount.trans ((mul_le_mul_of_nonneg_right hlength
        (by dsimp [ratio]; positivity)).trans_eq ?_)
      rw [pow_succ, ← ht]
      ring
    · intro path hp
      obtain ⟨parent, hparent, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨child, hc, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hsub, hsites, hcard⟩ := (hspec parent hparent).2.1 child hc
      obtain ⟨_, _, hlength, hchain⟩ := hpaths parent hparent
      exact ⟨hsites, hcard, by simp [hlength], List.isChain_cons_cons.mpr ⟨hsub, hchain⟩⟩
    · intro query hquery hcard
      obtain ⟨parent, hp, hsub⟩ := hcover query hquery hcard
      obtain ⟨child, hc, hchild⟩ := (hspec parent hp).2.2 query hquery hcard hsub
      refine ⟨(child, parent.1 :: parent.2), List.mem_flatMap.mpr ⟨parent, hp, ?_⟩,
        hchild⟩
      exact List.mem_map_of_mem hc

private def localMaskStepCap (n : ℕ) : ℕ := 9 * (n + 2) * (2 ^ n) ^ 3

private def countedMaskChildren {S : Type*} [DecidableEq S] (sites : List S)
    (parent : Finset S) (h b : ℕ) : List (Finset S) × ℕ :=
  let rest := sites.filter (fun x => x ∉ parent)
  let q := h - parent.card
  let d := b - parent.card
  let (maskLists, maskSteps) := enumerateMaskSublistsCounted rest d
  let (queryLists, querySteps) := enumerateMaskSublistsCounted rest q
  let (shells, tests) := runGreedyMasksCounted (maskLists.map List.toFinset)
    (localMaskRounds rest.length q d) (queryLists.map List.toFinset).toFinset
  (shells.map (fun shell => parent ∪ shell), maskSteps + querySteps + tests)

private theorem countedMaskChildren_spec {S : Type*} [DecidableEq S] (sites : List S)
    (hn : sites.Nodup) (parent : Finset S) (h b : ℕ) :
    let result := countedMaskChildren sites parent h b
    result.1 = buildMaskChildren sites parent h b ∧
    result.2 ≤ localMaskStepCap sites.length := by
  let rest := sites.filter (fun x => x ∉ parent)
  let q := h - parent.card
  let d := b - parent.card
  have hrest : rest.length ≤ sites.length := List.length_filter_le ..
  obtain ⟨hm, hmc⟩ := enumerateMaskSublistsCounted_spec rest d
  obtain ⟨hq, hqc⟩ := enumerateMaskSublistsCounted_spec rest q
  obtain ⟨hout, hwork⟩ := buildLocalMaskCatalog_test_bound rest (hn.filter _) q d
  let result := runGreedyMasksCounted (maskCandidates rest d)
    (localMaskRounds rest.length q d) (maskCandidates rest q).toFinset
  have hactual : countedMaskChildren sites parent h b =
      (result.1.map (fun shell => parent ∪ shell),
        (enumerateMaskSublistsCounted rest d).2 +
        (enumerateMaskSublistsCounted rest q).2 + result.2) := by
    unfold countedMaskChildren
    dsimp only
    change (_, _) = _
    simp only [result, maskCandidates, enumerateMaskSublists_eq, ← hm, ← hq]
    rfl
  rw [hactual]
  refine ⟨congrArg (List.map (fun shell => parent ∪ shell)) hout, ?_⟩
  have hexp : 2 ^ rest.length ≤ 2 ^ sites.length :=
    Nat.pow_le_pow_right (by decide) hrest
  have hcubic : 2 ^ rest.length ≤ (2 ^ sites.length) ^ 3 :=
    hexp.trans (by
      have hh : 1 ≤ 2 ^ sites.length := Nat.one_le_pow _ _ (by decide)
      simpa only [pow_one] using Nat.pow_le_pow_right hh (by decide : 1 ≤ 3))
  have hsteps : 3 * (rest.length + 1) * 2 ^ rest.length ≤
      3 * (sites.length + 2) * (2 ^ sites.length) ^ 3 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hcubic
  have hscan : 3 * (rest.length + 2) * (2 ^ rest.length) ^ 3 ≤
      3 * (sites.length + 2) * (2 ^ sites.length) ^ 3 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left hexp _)
  refine (Nat.add_le_add (Nat.add_le_add (hmc.trans hsteps) (hqc.trans hsteps))
    (hwork.trans hscan)).trans_eq ?_
  unfold localMaskStepCap
  ring

private theorem sum_map_bound {A : Type*} (items : List A) (f : A → ℕ)
    (cap : ℕ) (hf : ∀ x ∈ items, f x ≤ cap) :
    (items.map f).sum ≤ items.length * cap := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.one_mul, add_comm] using Nat.add_le_add (hf x List.mem_cons_self)
        (ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)))

/-- Instrument the same nested construction, counting subset enumeration and containment tests at all parents. -/
def buildNestedMaskCatalogCounted {S : Type*} [DecidableEq S]
    (sites : List S) (h : ℕ) (sizes : ℕ → ℕ) :
    ℕ → List (Finset S × List (Finset S)) × ℕ
  | 0 => ([(∅, [])], 0)
  | depth + 1 =>
    let (parents, priorTests) := buildNestedMaskCatalogCounted sites h sizes depth
    let expanded := parents.map fun parent =>
      let (children, tests) := countedMaskChildren sites parent.1 h (sizes (depth + 1))
      (children.map (fun child => (child, parent.1 :: parent.2)), tests)
    (expanded.flatMap Prod.fst, priorTests + (expanded.map Prod.snd).sum)

private theorem nested_mask_layer_coarse {S : Type*} [DecidableEq S]
    (sites : List S) (hn : sites.Nodup) (h : ℕ) (hh : h ≤ sites.toFinset.card)
    (sizes : ℕ → ℕ) (hzero : sizes 0 = 0) (hmono : Monotone sizes)
    (depth : ℕ) (hsize : sizes depth ≤ h) :
    (buildNestedMaskCatalog sites h sizes depth).length ≤
      (sites.length + 2) ^ depth * 2 ^ sites.length := by
  have hp := (buildNestedMaskCatalog_spec sites hn h hh sizes hzero hmono depth hsize).1
  rw [List.toFinset_card_of_nodup hn] at hp
  have hden : (1 : ℝ) ≤ h.choose (sizes depth) := by
    exact_mod_cast Nat.choose_pos hsize
  have hnum : (sites.length.choose (sizes depth) : ℝ) ≤ (2 : ℝ) ^ sites.length := by
    exact_mod_cast Nat.choose_le_two_pow sites.length (sizes depth)
  have hratio : (sites.length.choose (sizes depth) : ℝ) / h.choose (sizes depth) ≤
      (2 : ℝ) ^ sites.length :=
    (div_le_self (Nat.cast_nonneg _) hden).trans hnum
  have hbound := hp.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
  exact_mod_cast hbound

/-- Across all nested levels, subset enumeration and containment tests cost a polynomial in the block length
times `2 ^ (4 * block length)` at every fixed depth. -/
theorem buildNestedMaskCatalogCounted_spec {S : Type*} [DecidableEq S]
    (sites : List S) (hn : sites.Nodup) (h : ℕ) (hh : h ≤ sites.toFinset.card)
    (sizes : ℕ → ℕ) (hzero : sizes 0 = 0) (hmono : Monotone sizes)
    (depth : ℕ) (hsize : sizes depth ≤ h) :
    let result := buildNestedMaskCatalogCounted sites h sizes depth
    result.1 = buildNestedMaskCatalog sites h sizes depth ∧
    result.2 ≤ depth * ((sites.length + 2) ^ depth * 2 ^ sites.length) *
      (9 * (sites.length + 2) * (2 ^ sites.length) ^ 3) := by
  induction depth with
  | zero => simp [buildNestedMaskCatalogCounted, buildNestedMaskCatalog]
  | succ depth ih =>
    have hprev := (hmono (Nat.le_succ depth)).trans hsize
    obtain ⟨heq, hwork⟩ := ih hprev
    let parents := buildNestedMaskCatalog sites h sizes depth
    let children (parent : Finset S × List (Finset S)) :=
      countedMaskChildren sites parent.1 h (sizes (depth + 1))
    have hl := nested_mask_layer_coarse sites hn h hh sizes hzero hmono depth hprev
    have hsum := sum_map_bound parents (fun parent => (children parent).2)
      (localMaskStepCap sites.length)
      (fun parent _ => (countedMaskChildren_spec sites hn parent.1 h (sizes (depth + 1))).2)
    dsimp only
    rw [buildNestedMaskCatalogCounted]
    simp only [List.map_map, List.flatMap_map, Function.comp_def]
    change _ = _ ∧ (buildNestedMaskCatalogCounted sites h sizes depth).2 + _ ≤ _
    rw [heq]
    refine ⟨?_, ?_⟩
    · simp only [buildNestedMaskCatalog, (countedMaskChildren_spec _ hn _ _ _).1]
    · let cap := localMaskStepCap sites.length
      let B := (sites.length + 2) ^ depth * 2 ^ sites.length
      let B' := (sites.length + 2) ^ (depth + 1) * 2 ^ sites.length
      have hBB : B ≤ B' := by
        apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      change (buildNestedMaskCatalogCounted sites h sizes depth).2 +
        (parents.map (fun parent => (children parent).2)).sum ≤ (depth + 1) * B' * cap
      change (buildNestedMaskCatalogCounted sites h sizes depth).2 ≤ depth * B * cap at hwork
      have htotal : (buildNestedMaskCatalogCounted sites h sizes depth).2 +
          (parents.map (fun parent => (children parent).2)).sum ≤
          depth * B * cap + B * cap :=
        Nat.add_le_add hwork (hsum.trans (Nat.mul_le_mul_right cap hl))
      calc
        _ ≤ (depth + 1) * B * cap := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
          exact htotal
        _ ≤ _ := Nat.mul_le_mul_right cap (Nat.mul_le_mul_left _ hBB)

/-- Retrieve the first compatible history from the stored layer. -/
def findMaskHistory {S : Type*} [DecidableEq S] (query : Finset S)
    (paths : List (Finset S × List (Finset S))) : Option (Finset S × List (Finset S)) :=
  paths.find? (fun path => decide (path.1 ⊆ query))

theorem findMaskHistory_spec {S : Type*} [DecidableEq S] (sites : List S)
    (hn : sites.Nodup) (h : ℕ) (hh : h ≤ sites.toFinset.card)
    (sizes : ℕ → ℕ) (hzero : sizes 0 = 0) (hmono : Monotone sizes)
    (depth : ℕ) (hsize : sizes depth ≤ h)
    (query : Finset S) (hq : query ⊆ sites.toFinset) (hcard : query.card = h) :
    let paths := buildNestedMaskCatalog sites h sizes depth
    ∃ path, findMaskHistory query paths = some path ∧ path ∈ paths ∧ path.1 ⊆ query := by
  let paths := buildNestedMaskCatalog sites h sizes depth
  obtain ⟨_, _, hcover⟩ := buildNestedMaskCatalog_spec sites hn h hh sizes hzero hmono depth hsize
  obtain ⟨witness, hw, hsub⟩ := hcover query hq hcard
  cases he : findMaskHistory query paths with
  | none =>
    have hn := List.find?_eq_none.mp he witness hw
    simp [hsub] at hn
  | some path =>
    exact ⟨path, he, List.mem_of_find?_eq_some he,
      of_decide_eq_true (List.find?_some (p := fun (p : Finset S × List (Finset S)) => decide (p.1 ⊆ query)) he)⟩

/-- The logarithm of the executable catalog size satisfies the entropy cost used
for a local block, with explicit finite-size overhead. -/
theorem nested_mask_catalog_entropy {S : Type*} [DecidableEq S]
    (sites : List S) (hn : sites.Nodup) (h : ℕ) (hh : h ≤ sites.toFinset.card)
    (sizes : ℕ → ℕ) (hzero : sizes 0 = 0) (hmono : Monotone sizes)
    (depth : ℕ) (hsize : sizes depth ≤ h) :
    Real.log ((buildNestedMaskCatalog sites h sizes depth).length : ℝ) ≤
      selectionEntropy sites.toFinset.card (sizes depth) - selectionEntropy h (sizes depth) +
        Real.log ((h : ℝ) + 1) + depth * Real.log ((sites.toFinset.card : ℝ) + 2) := by
  let n := sites.toFinset.card
  let paths := buildNestedMaskCatalog sites h sizes depth
  obtain ⟨hlen, _, hcover⟩ := buildNestedMaskCatalog_spec sites hn h hh sizes hzero hmono depth hsize
  have hnonempty : (sites.toFinset.powersetCard h).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hh
  obtain ⟨query, hq⟩ := hnonempty
  obtain ⟨path, hp, _⟩ := hcover query (Finset.mem_powersetCard.mp hq).1
    (Finset.mem_powersetCard.mp hq).2
  have hpos : 0 < (paths.length : ℝ) := by exact_mod_cast List.length_pos_of_mem hp
  have hmain := Real.log_le_log hpos hlen
  have hratio : 0 < (n.choose (sizes depth) : ℝ) / h.choose (sizes depth) := by
    apply div_pos
    · exact_mod_cast Nat.choose_pos (hsize.trans hh)
    · exact_mod_cast Nat.choose_pos hsize
  change Real.log (paths.length : ℝ) ≤ Real.log (((n : ℝ) + 2) ^ depth *
    ((n.choose (sizes depth) : ℝ) / h.choose (sizes depth))) at hmain
  rw [Real.log_mul (by positivity) hratio.ne', Real.log_pow] at hmain
  have hentropy := (log_choose_ratio_entropy n h (sizes depth) hsize hh).2
  change Real.log (paths.length : ℝ) ≤ selectionEntropy n (sizes depth) -
    selectionEntropy h (sizes depth) + Real.log ((h : ℝ) + 1) +
    depth * Real.log ((n : ℝ) + 2)
  linarith

/-- A block's index refers to a list position, preserving duplicate endpoints and histories. -/
abbrev BlockMaskIndex {I S : Type*} [DecidableEq S] (sites : I → List S)
    (h : I → ℕ) (sizes : I → ℕ → ℕ) (depth : ℕ) :=
  ∀ i, Fin (buildNestedMaskCatalog (sites i) (h i) (sizes i) depth).length

theorem block_mask_index_covers {I S : Type*} [DecidableEq S] (sites : I → List S)
    (h : I → ℕ) (sizes : I → ℕ → ℕ) (depth : ℕ)
    (hn : ∀ i, (sites i).Nodup) (hh : ∀ i, h i ≤ (sites i).toFinset.card)
    (hzero : ∀ i, sizes i 0 = 0) (hmono : ∀ i, Monotone (sizes i))
    (hsize : ∀ i, sizes i depth ≤ h i)
    (query : I → Finset S) (hq : ∀ i, query i ⊆ (sites i).toFinset)
    (hcard : ∀ i, (query i).card = h i) :
    ∃ index : BlockMaskIndex sites h sizes depth, ∀ i,
      let paths := buildNestedMaskCatalog (sites i) (h i) (sizes i) depth
      paths.findIdx? (fun path => decide (path.1 ⊆ query i)) = some (index i).val ∧
        (paths.get (index i)).1 ⊆ query i := by
  have pointwise (i : I) :
      let paths := buildNestedMaskCatalog (sites i) (h i) (sizes i) depth
      ∃ j : Fin paths.length,
        paths.findIdx? (fun path => decide (path.1 ⊆ query i)) = some j.val ∧
          (paths.get j).1 ⊆ query i := by
    let paths := buildNestedMaskCatalog (sites i) (h i) (sizes i) depth
    obtain ⟨_, _, cover⟩ := buildNestedMaskCatalog_spec (sites i) (hn i) (h i)
      (hh i) (sizes i) (hzero i) (hmono i) depth (hsize i)
    obtain ⟨path, hp, hsub⟩ := cover (query i) (hq i) (hcard i)
    let pred (p : Finset S × List (Finset S)) := decide (p.1 ⊆ query i)
    have hj := List.findIdx?_eq_some_of_exists (xs := paths) (p := pred)
      ⟨path, hp, decide_eq_true hsub⟩
    obtain ⟨hbound, htest, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    exact ⟨⟨paths.findIdx pred, hbound⟩, hj, of_decide_eq_true htest⟩
  choose index hindex using pointwise
  exact ⟨index, hindex⟩

/-- Product indexing adds the entropy costs and finite-size overheads across blocks. -/
theorem block_mask_index_entropy {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]
    (sites : I → List S) (h : I → ℕ) (sizes : I → ℕ → ℕ) (depth : ℕ)
    (hn : ∀ i, (sites i).Nodup) (hh : ∀ i, h i ≤ (sites i).toFinset.card)
    (hzero : ∀ i, sizes i 0 = 0) (hmono : ∀ i, Monotone (sizes i))
    (hsize : ∀ i, sizes i depth ≤ h i) :
    Real.log (Fintype.card (BlockMaskIndex sites h sizes depth)) ≤
      ∑ i, (selectionEntropy (sites i).toFinset.card (sizes i depth) -
        selectionEntropy (h i) (sizes i depth) + Real.log ((h i : ℝ) + 1) +
        depth * Real.log (((sites i).toFinset.card : ℝ) + 2)) := by
  classical
  let C := fun i : I => (buildNestedMaskCatalog (sites i) (h i) (sizes i) depth).length
  have hC (i : I) : 0 < C i := by
    have he : ((sites i).toFinset.powersetCard (h i)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_powersetCard]
      exact Nat.choose_pos (hh i)
    obtain ⟨query, hq⟩ := he
    obtain ⟨_, _, cover⟩ := buildNestedMaskCatalog_spec (sites i) (hn i) (h i) (hh i)
      (sizes i) (hzero i) (hmono i) depth (hsize i)
    obtain ⟨_, hm, _⟩ := cover query (Finset.mem_powersetCard.mp hq).1
      (Finset.mem_powersetCard.mp hq).2
    exact List.length_pos_of_mem hm
  have hprod : Fintype.card (BlockMaskIndex sites h sizes depth) = ∏ i, C i := by
    simp only [BlockMaskIndex, Fintype.card_pi, Fintype.card_fin, C]
  rw [hprod, Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hC i).ne')]
  exact Finset.sum_le_sum (fun i _ =>
    nested_mask_catalog_entropy (sites i) (hn i) (h i) (hh i)
      (sizes i) (hzero i) (hmono i) depth (hsize i))

end APSP.PriceCertificate

end

/-! ### merged from `GeometricParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

/-- Split a length into balanced parts, putting one extra site in each of
the first remainder parts. -/
def balancedPartSize (F N : ℕ) (part : Fin F) : ℕ :=
  N / F + if part.val < N % F then 1 else 0

theorem balancedPartSize_bounds (F N : ℕ) (part : Fin F) :
    N / F ≤ balancedPartSize F N part ∧ balancedPartSize F N part ≤ N / F + 1 := by
  unfold balancedPartSize
  split <;> omega

private theorem balancedPartIndex_lt {F N q : ℕ} (i : Fin F) :
    q*F+i.val < N ↔ q < balancedPartSize F N i := by
  have hN := Nat.div_add_mod' N F
  have hr := Nat.mod_lt N (Nat.zero_lt_of_lt i.isLt)
  rcases lt_trichotomy q (N/F) with hlt | rfl | hgt
  · have hstep := Nat.mul_le_mul_right F (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hstep
    exact iff_of_true (by omega) (hlt.trans_le (balancedPartSize_bounds F N i).1)
  · unfold balancedPartSize
    split <;> omega
  · have hstep := Nat.mul_le_mul_right F (Nat.succ_le_of_lt hgt)
    rw [Nat.succ_mul] at hstep
    exact iff_of_false (by omega) (not_lt_of_ge ((balancedPartSize_bounds F N i).2.trans hgt))

/-- Quotient and remainder give deterministic balanced block coordinates.
Both directions work for empty blocks and for fewer sites than parts. -/
def balancedPartsEquiv (F N : ℕ) [NeZero F] :
    Fin N ≃ Σ i : Fin F, Fin (balancedPartSize F N i) := by
  let e := Nat.divModEquiv F
  refine {
    toFun := fun x => ⟨(e x.val).2, ⟨(e x.val).1,
      (balancedPartIndex_lt (e x.val).2).mp (show e.symm (e x.val) < N by simp [x.isLt])⟩⟩
    invFun := fun y => ⟨e.symm (y.2.val,y.1), (balancedPartIndex_lt y.1).mpr y.2.isLt⟩
    left_inv := fun x => Fin.ext (e.symm_apply_apply x.val)
    right_inv := ?_ }
  intro y
  have hinj : Function.Injective (fun z : Σ i : Fin F, Fin (balancedPartSize F N i) => (z.2.val,z.1)) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ he
    have hi : i = i' := congrArg Prod.snd he
    subst i'
    have hj : j = j' := Fin.ext (congrArg Prod.fst he)
    subst j'
    rfl
  exact hinj (e.apply_symm_apply (y.2.val,y.1))

theorem balancedPartSize_sum (F N : ℕ) [NeZero F] :
    ∑ i : Fin F, balancedPartSize F N i = N := by
  have h := Fintype.card_congr (balancedPartsEquiv F N)
  simpa only [Fintype.card_fin, Fintype.card_sigma] using h.symm

theorem balancedPartSize_mono {F M N : ℕ} (h : M ≤ N) (i : Fin F) :
    balancedPartSize F M i ≤ balancedPartSize F N i := by
  by_contra! hbad
  have hi := (balancedPartIndex_lt (N := M) i).mpr hbad
  exact (not_lt_of_ge (le_refl _)) ((balancedPartIndex_lt (N := N) i).mp (hi.trans_le h))

theorem balancedPartSize_error (F N : ℕ) (i : Fin F) :
    |(balancedPartSize F N i : ℝ)-(N : ℝ)/F| ≤ 1 := by
  have hF : 0 < F := Nat.zero_lt_of_lt i.isLt
  have hF' : (0 : ℝ) < F := by exact_mod_cast hF
  have hr : ((N % F : ℕ) : ℝ) < F := by exact_mod_cast Nat.mod_lt N hF
  have he : (N : ℝ)/F = (↑(N/F : ℕ) : ℝ) + (↑(N % F : ℕ) : ℝ)/F := by
    have h : ((N/F : ℕ) : ℝ)*F+(↑(N % F : ℕ) : ℝ) = N := by exact_mod_cast Nat.div_add_mod' N F
    apply (div_eq_iff hF'.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hF'.ne', h]
  have hl : (0 : ℝ) ≤ (↑(N % F : ℕ) : ℝ)/F := by positivity
  have hu : (↑(N % F : ℕ) : ℝ)/F ≤ 1 := (div_le_one hF').mpr hr.le
  rw [he, abs_le]
  obtain ⟨lo,hi⟩ := balancedPartSize_bounds F N i
  have lo' : ((N/F : ℕ) : ℝ) ≤ balancedPartSize F N i := by exact_mod_cast lo
  have hi' : (balancedPartSize F N i : ℝ) ≤ ((N/F : ℕ) : ℝ)+1 := by exact_mod_cast hi
  constructor <;> linarith

/-- Joining the corresponding part across source regions adds at most one
site of rounding error per region. -/
theorem combinedPartSize_error {I : Type*} [Fintype I] (F : ℕ) (length : I → ℕ) (i : Fin F) :
    |(∑ region, (balancedPartSize F (length region) i : ℝ)) -
      (∑ region, (length region : ℝ))/F| ≤ Fintype.card I := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _region : I, (1 : ℝ) := Finset.sum_le_sum fun region _ => balancedPartSize_error F (length region) i
    _ = _ := by simp

/-- Assemble a locator from its independently chosen subsets in the parts. -/
def assemblePrivateSites (F N : ℕ) [NeZero F]
    (privateSites : ∀ i : Fin F, Finset (Fin (balancedPartSize F N i))) : Finset (Fin N) :=
  (Finset.univ.sigma privateSites).map (balancedPartsEquiv F N).symm.toEmbedding

theorem assemblePrivateSites_injective (F N : ℕ) [NeZero F] :
    Function.Injective (assemblePrivateSites F N) := by
  intro left right he
  funext i
  ext j
  have mem (sets : ∀ i : Fin F, Finset (Fin (balancedPartSize F N i))) :
      (balancedPartsEquiv F N).symm ⟨i,j⟩ ∈ assemblePrivateSites F N sets ↔ j ∈ sets i := by
    simp [assemblePrivateSites]
  rw [← mem left, he, mem right]

/-- Each independent selection of good sets gives a different locator. -/
noncomputable def goodLocatorBand (F N : ℕ) [NeZero F]
    (good : ∀ i : Fin F, Finset (Finset (Fin (balancedPartSize F N i)))) : Finset (Finset (Fin N)) :=
  Finset.univ.image (fun sets : ∀ i, (good i : Type) =>
    assemblePrivateSites F N (fun i => (sets i).val))

theorem goodLocatorBand_card (F N : ℕ) [NeZero F]
    (good : ∀ i : Fin F, Finset (Finset (Fin (balancedPartSize F N i)))) :
    (goodLocatorBand F N good).card = ∏ i, (good i).card := by
  have hinj : Function.Injective (fun sets : ∀ i, (good i : Type) =>
      assemblePrivateSites F N (fun i => (sets i).val)) := by
    intro left right he
    have hval := assemblePrivateSites_injective F N he
    exact funext fun i => Subtype.ext (congrFun hval i)
  unfold goodLocatorBand
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_pi]
  simp

theorem assemblePrivateSites_part_card (F N : ℕ) [NeZero F]
    (privateSites : ∀ i : Fin F, Finset (Fin (balancedPartSize F N i))) (i : Fin F) :
    ((assemblePrivateSites F N privateSites).filter fun x => (balancedPartsEquiv F N x).1 = i).card =
      (privateSites i).card := by
  classical
  let e := balancedPartsEquiv F N
  let inject : Fin (balancedPartSize F N i) ↪ Fin N :=
    ⟨fun j => e.symm ⟨i,j⟩, fun _ _ h => by
      have he := e.symm.injective h
      simpa using he⟩
  have hset : (assemblePrivateSites F N privateSites).filter (fun x => (e x).1 = i) =
      (privateSites i).map inject := by
    ext x
    simp only [Finset.mem_filter, assemblePrivateSites, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨⟨part,j⟩,hj,rfl⟩,hp⟩
      change (e (e.symm ⟨part,j⟩)).1 = i at hp
      simp only [Equiv.apply_symm_apply] at hp
      subst part
      exact ⟨j,hj,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨⟨i,j⟩,hj,rfl⟩,by change (e (e.symm ⟨i,j⟩)).1 = i; simp⟩
  change ((assemblePrivateSites F N privateSites).filter fun x => (e x).1 = i).card = _
  rw [hset, Finset.card_map]

/-- The total number of private sites in a joined part is the sum of the
private counts in the participating regions. -/
theorem combinedPrivateSites_part_card {I : Type*} [Fintype I]
    (F : ℕ) [NeZero F] (length : I → ℕ)
    (privateSites : ∀ r (i : Fin F), Finset (Fin (balancedPartSize F (length r) i))) (i : Fin F) :
    let locator := Finset.univ.sigma (fun r => assemblePrivateSites F (length r) (privateSites r))
    (locator.filter fun x => (balancedPartsEquiv F (length x.1) x.2).1 = i).card =
      ∑ r, (privateSites r i).card := by
  classical
  simp only [Finset.filter_sigma, Finset.card_sigma, assemblePrivateSites_part_card]

theorem fullPart_card (F N : ℕ) [NeZero F] (i : Fin F) :
    ((Finset.univ : Finset (Fin N)).filter fun x => (balancedPartsEquiv F N x).1 = i).card =
      balancedPartSize F N i := by
  have hfull : assemblePrivateSites F N (fun _ => Finset.univ) = Finset.univ := by
    ext x
    simp [assemblePrivateSites]
  simpa only [hfull, Finset.card_univ, Fintype.card_fin] using
    assemblePrivateSites_part_card F N (fun _ => Finset.univ) i

/-- Count each shell or private-site channel in a joined geometric part,
with a leading unit coordinate for the exact assignment quotas. -/
def geometricAssignmentCounts {I : Type*} [Fintype I] (F : ℕ) [NeZero F] (length : I → ℕ)
    {dim : ℕ} (sites : Fin dim → ∀ r, Finset (Fin (length r))) (i : Fin F) : Fin (dim+1) → ℚ :=
  Fin.cases 1 (fun j => ∑ r, (((sites j r).filter fun x =>
    (balancedPartsEquiv F (length r) x).1 = i).card : ℚ))

theorem geometricAssignmentCounts_unit {I : Type*} [Fintype I] (F : ℕ) [NeZero F] (length : I → ℕ)
    {dim : ℕ} (sites : Fin dim → ∀ r, Finset (Fin (length r))) (i : Fin F) :
    geometricAssignmentCounts F length sites i 0 = 1 := rfl

/-- Summing a channel over the geometric parts counts every site exactly once. -/
theorem geometricAssignmentCounts_sum {I : Type*} [Fintype I] (F : ℕ) [NeZero F]
    (length : I → ℕ) {dim : ℕ} (sites : Fin dim → ∀ r, Finset (Fin (length r))) (j : Fin dim) :
    (∑ i, geometricAssignmentCounts F length sites i j.succ) = ∑ r, ((sites j r).card : ℚ) := by
  change (∑ i, ∑ r, (((sites j r).filter fun x =>
    (balancedPartsEquiv F (length r) x).1 = i).card : ℚ)) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise
    (f := fun x => (balancedPartsEquiv F (length r) x).1)
    (s := sites j r) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

/-- The explicit count bound used by the finite assignment search. -/
theorem geometricAssignmentCounts_bound {I : Type*} [Fintype I] (F : ℕ) [NeZero F] (length : I → ℕ)
    {dim : ℕ} (sites : Fin dim → ∀ r, Finset (Fin (length r))) (i : Fin F) (j : Fin (dim+1)) :
    |geometricAssignmentCounts F length sites i j| ≤
      max 1 ((∑ r, (length r : ℚ))/F + Fintype.card I) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [geometricAssignmentCounts_unit, abs_one]
    exact le_max_left _ _
  · let count (r : I) := ((sites k r).filter fun x => (balancedPartsEquiv F (length r) x).1 = i).card
    have hlocal (r : I) : count r ≤ balancedPartSize F (length r) i := by
      rw [← fullPart_card F (length r) i]
      apply Finset.card_le_card
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    have hsum : (∑ r, (count r : ℚ)) ≤ ∑ r, (balancedPartSize F (length r) i : ℚ) :=
      Finset.sum_le_sum fun r _ => by exact_mod_cast hlocal r
    have hround : (∑ r, (balancedPartSize F (length r) i : ℚ)) ≤
        (∑ r, (length r : ℚ))/F + Fintype.card I := by
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      linarith only [(abs_le.mp (combinedPartSize_error F length i)).2]
    change |(∑ r, (count r : ℚ))| ≤ _
    rw [abs_of_nonneg (by positivity)]
    exact hsum.trans (hround.trans (le_max_right _ _))

/-- The balanced part counts, including the unit coordinate, can be passed
directly to the verified deterministic quota search. -/
theorem geometricAssignmentCounts_search {I : Type*} [Fintype I] (F H : ℕ) [NeZero F]
    (length : I → ℕ) {dim : ℕ} (sites : Fin dim → ∀ r, Finset (Fin (length r)))
    (weight : Fin H → ℚ) (quota : Fin H → ℕ)
    (hn : ∀ a, 0 ≤ weight a) (hm : ∑ a, weight a = 1)
    (hq : ∀ a, (quota a : ℚ) = (F : ℚ)*weight a) :
    ∃ assignment, chooseAssignment (geometricAssignmentCounts F length sites) weight quota
      (max 1 ((∑ r, (length r : ℚ))/F + Fintype.card I)) = some assignment := by
  exact chooseAssignment_exists _ weight quota _ hn hm hq 0
    (geometricAssignmentCounts_unit F length sites) (zero_le_one.trans (le_max_left _ _))
    (geometricAssignmentCounts_bound F length sites)

/-- Normalize geometric counts by the ambient length per part, while
retaining the unit coordinate used by the quota constraints. -/
def normalizedGeometricCounts {I : Type*} [Fintype I] (F N : ℕ) [NeZero F]
    (length : I → ℕ) {dim : ℕ} (sites : Fin dim → ∀ r, Finset (Fin (length r)))
    (f : Fin F) : Fin (dim+1) → ℚ :=
  Fin.cases 1 (fun d => (F : ℚ)/N * geometricAssignmentCounts F length sites f d.succ)

theorem normalizedGeometricCounts_bound {I : Type*} [Fintype I] (F N : ℕ) [NeZero F]
    (length : I → ℕ) (hlen : ∑ r, length r = N) (hFN : F ≤ N)
    {dim : ℕ} (sites : Fin dim → ∀ r, Finset (Fin (length r)))
    (f : Fin F) (d : Fin (dim+1)) :
    |normalizedGeometricCounts F N length sites f d| ≤ (1 + Fintype.card I : ℚ) := by
  have hF : (0 : ℚ) < F := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne F)
  have hN : (0 : ℚ) < N := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne F)).trans_le hFN
  have hratio : (F : ℚ)/N ≤ 1 := (div_le_iff₀ hN).mpr (by rw [one_mul]; exact_mod_cast hFN)
  refine Fin.cases ?_ (fun d => ?_) d
  · simp [normalizedGeometricCounts]
  · change |(F : ℚ)/N * geometricAssignmentCounts F length sites f d.succ| ≤ _
    have h := geometricAssignmentCounts_bound F length sites f d.succ
    have hlenQ : (∑ r, (length r : ℚ)) = N := by exact_mod_cast hlen
    rw [hlenQ, max_eq_right (by
      have hh : (1 : ℚ) ≤ (N : ℚ)/F := (le_div_iff₀ hF).mpr (by rw [one_mul]; exact_mod_cast hFN)
      linarith [show (0 : ℚ) ≤ Fintype.card I by positivity])] at h
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ F/N)]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [mul_add, show (F : ℚ)/N*((N : ℚ)/F) = 1 by field_simp]
    exact add_le_add le_rfl (mul_le_of_le_one_left (show (0 : ℚ) ≤ Fintype.card I by positivity) hratio)

theorem normalizedGeometricCounts_mean {I : Type*} [Fintype I] (F N : ℕ) [NeZero F]
    (length : I → ℕ) (hN : 0 < N)
    {dim : ℕ} (sites : Fin dim → ∀ r, Finset (Fin (length r))) (d : Fin dim) :
    meanPartCounts (normalizedGeometricCounts F N length sites) d.succ =
      (∑ r, ((sites d r).card : ℝ))/N := by
  have hF : (F : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne F
  have hs : (∑ f, (geometricAssignmentCounts F length sites f d.succ : ℝ)) =
      ∑ r, ((sites d r).card : ℝ) := by exact_mod_cast geometricAssignmentCounts_sum F length sites d
  simp only [meanPartCounts, normalizedGeometricCounts, Fin.cases_succ, Rat.cast_mul, Rat.cast_div,
    Rat.cast_natCast, ← Finset.mul_sum, hs]
  field_simp

/-- For the actual balanced geometric parts, accepted price data supplies
a fixed part count and a successful integral assignment with the stated
error allowance. The shell feasibility conditions are on physical totals. -/
theorem geometricPriceAssignment {I : Type*} [Fintype I]
    (g : PriceTreeReplay.Geometry) (tree : PriceTreeReplay.ReplayTree)
    (accepted : PriceTreeReplay.checkDecoded g tree = true) (hbudgets : g.budgets.length = 3)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (nonnegative : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
    (hv : 0 ≤ g.v) (hv' : g.v ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    let H := Fintype.card (PriceTreeReplay.MenuAction g tree)
    let decode := (Fintype.equivFin (PriceTreeReplay.MenuAction g tree)).symm
    ∃ F : ℕ, ∃ hF : 0 < F, ∀ (N : ℕ), F ≤ N →
      ∀ (length : I → ℕ), (∑ r, length r) = N →
      ∀ (sites : Fin g.sizes.length → ∀ r, Finset (Fin (length r))),
      (fun d => (∑ r, ((sites d r).card : ℝ))/N) ∈
        cappedProfiles (fun i : Fin g.sizes.length => (g.sizes.get i : ℝ)) (g.v : ℝ) →
      letI : NeZero F := ⟨hF.ne'⟩
      let counts := normalizedGeometricCounts F N length sites
      ∃ (quota : Fin H → ℕ) (assign : Fin F → Fin H),
        (∑ a, quota a = F) ∧
        chooseAssignment counts (fun a => (quota a : ℚ)/F) quota (1+Fintype.card I) = some assign ∧
        ∀ i, (∑ a, (quota a : ℝ)/F * PriceTreeReplay.actionBudgetExcess g
          (List.ofFn (fun d => actionPartCounts counts quota assign a d.succ)) (decode a).action i) ≤ ε := by
  dsimp only
  let project (p : Fin (g.sizes.length+1) → ℝ) (d : Fin g.sizes.length) := p d.succ
  have hproject : Continuous project := continuous_pi fun d => continuous_apply d.succ
  obtain ⟨F, hF, policy⟩ := PriceTreeReplay.checkDecoded_bounded_assignment g tree accepted
    hbudgets hc hxi hs nonnegative hv hv' (0 : Fin (g.sizes.length+1)) (1+Fintype.card I)
    (by positivity) project hproject ε hε
  refine ⟨F, hF, ?_⟩
  intro N hFN length hlen sites hprofile
  let _ : NeZero F := ⟨hF.ne'⟩
  apply policy _ (fun _ => rfl) (normalizedGeometricCounts_bound F N length hlen hFN sites)
  have he : project (meanPartCounts (normalizedGeometricCounts F N length sites)) =
      fun d => (∑ r, ((sites d r).card : ℝ))/N :=
    funext (normalizedGeometricCounts_mean F N length (hF.trans_le hFN) sites)
  rw [he]
  exact hprofile

set_option maxHeartbeats 1000000 in
/-- Rounded physical counts can use the accepted price policy once
their dimension is large enough to absorb the finite shell errors. -/
theorem roundedGeometricPriceAssignment {I : Type*} [Fintype I]
    (g : PriceTreeReplay.Geometry) (tree : PriceTreeReplay.ReplayTree)
    (accepted : PriceTreeReplay.checkDecoded g tree = true) (hbudgets : g.budgets.length = 3)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (nonnegative : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
    (hv : 0 ≤ g.v) (hv' : g.v ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    let H := Fintype.card (PriceTreeReplay.MenuAction g tree)
    let decode := (Fintype.equivFin (PriceTreeReplay.MenuAction g tree)).symm
    ∃ F N₀ : ℕ, ∃ hF : 0 < F, ∀ (N : ℕ), F ≤ N → N₀ ≤ N →
      ∀ (length : I → ℕ), (∑ r, length r) = N →
      ∀ (sites : Fin g.sizes.length → ∀ r, Finset (Fin (length r))),
      (∀ d, (∑ r, ((sites d r).card : ℝ))/N ≤ (g.sizes.get d : ℝ)+1/N) →
      |(g.v : ℝ) - ∑ d, (∑ r, ((sites d r).card : ℝ))/N| ≤ 1/N →
      letI : NeZero F := ⟨hF.ne'⟩
      let counts := normalizedGeometricCounts F N length sites
      ∃ (quota : Fin H → ℕ) (assign : Fin F → Fin H),
        (∑ a, quota a = F) ∧
        chooseAssignment counts (fun a => (quota a : ℚ)/F) quota (1+Fintype.card I) = some assign ∧
        ∀ i, (∑ a, (quota a : ℝ)/F * PriceTreeReplay.actionBudgetExcess g
          (List.ofFn (fun d => actionPartCounts counts quota assign a d.succ)) (decode a).action i) ≤ ε := by
  dsimp only
  let project (p : Fin (g.sizes.length+1) → ℝ) (d : Fin g.sizes.length) := p d.succ
  let B : ℚ := 1+Fintype.card I
  let box : Set (Fin (g.sizes.length+1) → ℝ) := Set.Icc (fun _ => -(B : ℝ)) (fun _ => (B : ℝ))
  have hb : (1 : ℝ) ≤ (B : ℝ) := by
    rw [← Rat.cast_one]
    exact Rat.cast_le.mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))
  obtain ⟨F, hF, ρ, hρ, policy⟩ := PriceTreeReplay.checkDecoded_nearby_assignment g tree accepted
    hbudgets hc hxi hs nonnegative hv hv' (0 : Fin (g.sizes.length+1)) B
    (by positivity) box isCompact_Icc project (continuous_pi fun d => continuous_apply d.succ) ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((1+2*(g.sizes.length : ℝ))/ρ)
  refine ⟨F, N₀, hF, ?_⟩
  intro N hFN hN₀N length hlen sites hcap hmass
  let _ : NeZero F := ⟨hF.ne'⟩
  let counts := normalizedGeometricCounts F N length sites
  let profile (d : Fin g.sizes.length) := (∑ r, ((sites d r).card : ℝ))/N
  let sizes (d : Fin g.sizes.length) := (g.sizes.get d : ℝ)
  have hsizeSum : ∑ d, sizes d = 1 := by
    unfold sizes
    rw [← Rat.cast_sum, ← List.sum_ofFn, List.ofFn_get, hs, Rat.cast_one]
  have hsize (d) : 0 ≤ sizes d := by exact Rat.cast_nonneg.mpr (nonnegative d)
  have hsizeOne (d) : sizes d ≤ 1 := hsizeSum ▸
    Finset.single_le_sum (fun u _ => hsize u) (Finset.mem_univ d)
  have hn0 (d) : 0 ≤ profile d :=
    div_nonneg (Finset.sum_nonneg (fun r _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hmassCap : (g.v : ℝ) ≤ ∑ d, sizes d := by
    rw [hsizeSum, ← Rat.cast_one]
    exact Rat.cast_le.mpr hv'
  obtain ⟨z, hz, hrepair⟩ := cappedProfiles_repair sizes profile (g.v : ℝ) hsize
    hn0 (Rat.cast_nonneg.mpr hv) hmassCap
  have hp (d) : max 0 (profile d-sizes d) ≤ 1/N :=
    max_le (by positivity) (by have h := hcap d; change profile d ≤ sizes d+1/N at h; linarith)
  have hsum : (∑ d, max 0 (profile d-sizes d)) ≤ (g.sizes.length : ℝ)*(1/N) := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin g.sizes.length))) (fun d _ => hp d)
  have hN : (0 : ℝ) < N := by exact_mod_cast hF.trans_le hFN
  have herr : (1+2*(g.sizes.length : ℝ))/N < ρ := by
    have hNReal : (N₀ : ℝ) ≤ N := by exact_mod_cast hN₀N
    apply (div_lt_iff₀ hN).mpr
    linarith only [(div_lt_iff₀ hρ).mp (hN₀.trans_le hNReal)]
  have hdist : (∑ d, |z d-profile d|) < ρ := by
    change |(g.v : ℝ) - ∑ d, profile d| ≤ 1/N at hmass
    calc
      _ ≤ |(g.v : ℝ) - ∑ d, profile d| + 2 * ∑ d, max 0 (profile d-sizes d) := hrepair
      _ ≤ 1/N + 2*((g.sizes.length : ℝ)*(1/N)) :=
        add_le_add hmass (mul_le_mul_of_nonneg_left hsum (by norm_num))
      _ = (1+2*(g.sizes.length : ℝ))/N := by ring
      _ < ρ := herr
  let ideal : Fin (g.sizes.length+1) → ℝ := Fin.cases (meanPartCounts counts 0) z
  have hbcounts := normalizedGeometricCounts_bound F N length hlen hFN sites
  have hbmean := meanPartCounts_mem_box hF counts B hbcounts
  have hideal : ideal ∈ box := by
    constructor <;> intro d <;> refine Fin.cases ?_ (fun j => ?_) d
    · exact hbmean.1 0
    · exact (neg_nonpos.mpr (zero_le_one.trans hb)).trans (hz.1.1 j)
    · exact hbmean.2 0
    · exact ((hz.1.2 j).trans (hsizeOne j)).trans hb
  have hnear (d) : |meanPartCounts counts d-ideal d| < ρ := by
    refine Fin.cases ?_ (fun j => ?_) d
    · simpa [ideal] using hρ
    · change |meanPartCounts counts j.succ-z j| < ρ
      rw [normalizedGeometricCounts_mean F N length (hF.trans_le hFN) sites, abs_sub_comm]
      exact (Finset.single_le_sum (fun d _ => abs_nonneg (z d-profile d)) (Finset.mem_univ j)).trans_lt hdist
  exact policy counts (fun _ => rfl) hbcounts hbmean ideal hideal hnear hz
    (fun quota assign hok a => actionPartCounts_mem_box hF counts quota B hbcounts assign hok a)

/-- The physical shell channels are the fibers of the shell index
on resolved sites, so summing over them counts the resolved sites once. -/
def geometricShellChannels {I : Type*} (length : I → ℕ) {dim : ℕ}
    (resolved : ∀ r, Finset (Fin (length r))) (shell : ∀ r, Fin (length r) → Fin dim) :
    Fin dim → ∀ r, Finset (Fin (length r)) :=
  fun d r => (resolved r).filter (fun x => shell r x = d)

theorem geometricShellChannels_sum {I : Type*} [Fintype I]
    (length : I → ℕ) {dim : ℕ}
    (resolved : ∀ r, Finset (Fin (length r))) (shell : ∀ r, Fin (length r) → Fin dim) :
    (∑ d, ∑ r, (geometricShellChannels length resolved shell d r).card) = ∑ r, (resolved r).card := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  exact (Finset.card_eq_sum_card_fiberwise
    (f := shell r) (s := resolved r) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

set_option maxHeartbeats 1000000 in
/-- The geometric policy applies directly to floor-rounded prefix shells
and an exact floor-rounded resolution count. -/
theorem floorRoundedGeometricPriceAssignment {I : Type*} [Fintype I]
    (g : PriceTreeReplay.Geometry) (tree : PriceTreeReplay.ReplayTree)
    (accepted : PriceTreeReplay.checkDecoded g tree = true) (hbudgets : g.budgets.length = 3)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (nonnegative : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
    (hv : 0 ≤ g.v) (hv' : g.v ≤ 1) (ε : ℝ) (hε : 0 < ε)
    (left right : Fin g.sizes.length → ℝ) (hwidth : ∀ d, right d-left d = (g.sizes.get d : ℝ)) :
    let H := Fintype.card (PriceTreeReplay.MenuAction g tree)
    let decode := (Fintype.equivFin (PriceTreeReplay.MenuAction g tree)).symm
    ∃ F N₀ : ℕ, ∃ hF : 0 < F, ∀ (N : ℕ), F ≤ N → N₀ ≤ N →
      ∀ (length : I → ℕ), (∑ r, length r) = N →
      ∀ (resolved : ∀ r, Finset (Fin (length r)))
        (shell : ∀ r, Fin (length r) → Fin g.sizes.length),
      (∀ d, ((∑ r, (geometricShellChannels length resolved shell d r).card : ℕ) : ℤ) ≤
        ⌊(N : ℝ)*right d⌋ - ⌊(N : ℝ)*left d⌋) →
      ((∑ r, (resolved r).card : ℕ) : ℤ) = ⌊(N : ℝ)*(g.v : ℝ)⌋ →
      letI : NeZero F := ⟨hF.ne'⟩
      let counts := normalizedGeometricCounts F N length (geometricShellChannels length resolved shell)
      ∃ (quota : Fin H → ℕ) (assign : Fin F → Fin H),
        (∑ a, quota a = F) ∧
        chooseAssignment counts (fun a => (quota a : ℚ)/F) quota (1+Fintype.card I) = some assign ∧
        ∀ i, (∑ a, (quota a : ℝ)/F * PriceTreeReplay.actionBudgetExcess g
          (List.ofFn (fun d => actionPartCounts counts quota assign a d.succ)) (decode a).action i) ≤ ε := by
  obtain ⟨F, N₀, hF, policy⟩ := roundedGeometricPriceAssignment (I := I) g tree
    accepted hbudgets hc hxi hs nonnegative hv hv' ε hε
  refine ⟨F, N₀, hF, ?_⟩
  intro N hFN hN₀N length hlen resolved shell hcap hmass
  have hN : (0 : ℝ) < N := by exact_mod_cast hF.trans_le hFN
  apply policy N hFN hN₀N length hlen (geometricShellChannels length resolved shell)
  · intro d
    have h : (∑ r, ((geometricShellChannels length resolved shell d r).card : ℝ)) ≤
      (⌊(N : ℝ)*right d⌋ : ℝ)-(⌊(N : ℝ)*left d⌋ : ℝ) := by exact_mod_cast hcap d
    rw [← hwidth d, div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
    linarith only [h, Int.floor_le ((N : ℝ)*right d), Int.lt_floor_add_one ((N : ℝ)*left d)]
  · have htotal : (∑ d, ∑ r, ((geometricShellChannels length resolved shell d r).card : ℝ)) =
        (⌊(N : ℝ)*(g.v : ℝ)⌋ : ℝ) := by
      exact_mod_cast ((congrArg (fun m : ℕ => (m : ℤ))
        (geometricShellChannels_sum length resolved shell)).trans hmass)
    rw [← Finset.sum_div, htotal, abs_le]
    constructor
    · have h := Int.floor_le ((N : ℝ)*(g.v : ℝ))
      have hh : (⌊(N : ℝ)*(g.v : ℝ)⌋ : ℝ)/N ≤ (g.v : ℝ) := (div_le_iff₀ hN).mpr (by
        simpa only [mul_comm] using h)
      linarith only [hh, show (0 : ℝ) ≤ 1/N by positivity]
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN]
      linarith only [Int.lt_floor_add_one ((N : ℝ)*(g.v : ℝ))]

end APSP.PriceCertificate

end

/-! ### merged from `FrontierH2_MixCost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Mixture sub-skeleton, layer 1: the cost formula, split into its counts

`ActionReplay.replayActionCosts` is the closed cost formula that the kernel-checked price
certificate controls (through `PriceTreeReplay.actionBudgetExcess`). Its building blocks
(`tableCost`, `readShellCost`, `omega`, ...) are `private` in `ActionReplay`. This file restates
them as public definitions with identical bodies. `mixCosts_eq` and `actionBudgetExcess_eq`
prove that the restatement agrees, by `rfl`.

`mixRates` names the three *counts* inside the three costs. They are what the combinatorics
must realize:

| field   | meaning (log on the `D = 2^H` scale, per unit of private mass)            | formula                              |
|---------|----------------------------------------------------------------------------|--------------------------------------|
| `table` | marginal-table volume relative to the bank, plus replication: `R+A`        | `B(c,d)-B(1,d)-B(c,1-v)-2(v-x)+B(c-d,p)` `+ B(p,w)-C` |
| `route` | routed owner groups per query: `Q`                                         | `Σ_i B(s_i,r_i+u_i(s_i-r_i)) - C + 2x` |
| `group` | keys per owner group: `z`                                                  | `B(c-1+x+w,w)`                       |
| `W`     | tile rank exponent `Ω(a,1,k)+ξ`                                            |                                      |

The costs are then `[table+(W-k-1)z, route+(W-k-a)z, k z]` (`mixCosts_rates`, by `rfl`).

Numerical check (scratch `mix/counts.py`): the explicit finite counts of the local
construction in `FrontierH2_MixLocal` (catalog ratio, outside words, copies, group size, route
list), divided by `H`, converge to `table`, `group` and `route` at every witness leaf. The
error is `1.6e-6, 9e-5, 5e-5, 5e-6` for `R`, `A`, `z`, `Q` at `H = 2·10^6`.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate

noncomputable section

/-- `ActionReplay.omega`: Uznański's curve value of the shape `(a,1,k)`. -/
def mixOmega (a k : ℚ) : ℚ :=
  let large := max a (max 1 k)
  let small := min a (min 1 k)
  let middle := a+1+k-large-small
  large+middle+(max 0 ((large+middle)*small-large*middle))^2/(4*large*middle*small)

def mixDot (a b : List ℚ) : ℚ := ((a.zip b).map fun (x,y) => x*y).sum

def mixProfileDot (shells : List (ℚ × ℚ)) (a : ℚ × ℚ → ℚ) (profile : List ℝ) : ℝ :=
  (shells.zipWith (fun shell r => (a shell : ℝ) * r) profile).sum

def mixMaskDot (mask : List ℚ) (profile : List ℝ) : ℝ :=
  (mask.zipWith (fun (m : ℚ) r => (m : ℝ)*r) profile).sum

def mixAffinePrivateSum (sizes : List ℚ) (profile values : List ℝ) : ℝ :=
  (sizes.zipWith (fun (n : ℚ) x => (n : ℝ)*x) values).sum -
    (profile.zipWith (· * ·) values).sum

/-- Relative marginal-table volume `R` (prefix histories, outside words, lost labels). -/
def mixTableCost (c v d : ℚ) (x : ℝ) : ℝ :=
  binomialEntropy c d - binomialEntropy 1 d - binomialEntropy c (1-(v : ℝ)) -
    2*((v : ℝ)-x) + binomialEntropy ((c : ℝ)-d) (1-(d : ℝ)-x)

/-- Routed owners contributed by one shell. -/
def mixReadShellCost (n u mask : ℚ) (r : ℝ) : ℝ :=
  (mask : ℝ) * (binomialEntropy (n : ℝ) (r + (u : ℝ) * ((n : ℝ) - r)) -
    ((n : ℝ) - r) * binomialEntropy 1 (u : ℝ) + 2*r)

def mixShellCost : (ℚ × ℚ) × (ℚ × ℚ) → ℝ → ℝ
  | ((n, _),(u,m)), r => mixReadShellCost n u m r

/-- The counts inside the three costs of one action at one profile. -/
structure MixRates where
  table : ℝ
  route : ℝ
  group : ℝ
  W : ℚ

/-- The counts of an action, with exactly the `let`s of `replayActionCosts`. -/
def mixRates (sizes reference : List ℚ) (c v : ℚ) (depth : ℕ)
    (owners : List ℚ) (a k xi : ℚ) (profile : List ℝ) : MixRates :=
  let u := List.replicate depth 0 ++ owners
  let mask : List ℚ := List.replicate depth 0 ++ List.replicate owners.length 1
  let rates := mask.zip u
  let d := (sizes.take depth).sum
  let P := mixAffinePrivateSum sizes profile (rates.map fun p => (p.1 : ℝ))
  let U := mixAffinePrivateSum sizes profile (rates.map fun p => (p.2 : ℝ))
  let H := mixAffinePrivateSum sizes profile (rates.map fun p => binomialEntropy 1 p.2)
  let x := mixProfileDot rates Prod.fst profile
  let w := (mixDot sizes u : ℝ) - mixProfileDot rates Prod.snd profile
  let Z := binomialEntropy ((c : ℝ)-1+x+w) w
  let shells := (sizes.zip reference).zip (u.zip mask)
  ⟨mixTableCost c v d (mixMaskDot mask profile) + (binomialEntropy P U-H),
    (shells.zipWith mixShellCost profile).sum, Z, mixOmega a k + xi⟩

/-- The three costs from the counts. -/
def mixCosts (sizes reference : List ℚ) (c v : ℚ) (depth : ℕ)
    (owners : List ℚ) (a k xi : ℚ) (profile : List ℝ) : List ℝ :=
  let r := mixRates sizes reference c v depth owners a k xi profile
  [r.table + ((r.W-k-1 : ℚ) : ℝ)*r.group, r.route + ((r.W-k-a : ℚ) : ℝ)*r.group, (k : ℝ)*r.group]

/-- (proved) The restatement is the replay formula. -/
theorem mixCosts_eq (sizes reference : List ℚ) (c v : ℚ) (depth : ℕ)
    (owners : List ℚ) (a k xi : ℚ) (profile : List ℝ) :
    ActionReplay.replayActionCosts sizes reference c v depth owners a k xi profile =
      mixCosts sizes reference c v depth owners a k xi profile := rfl

/-- The counts of a menu action at a profile, for a replay geometry. -/
def actionRates (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)
    (profile : List ℝ) : MixRates :=
  mixRates g.sizes g.sizes g.c g.v act.depth act.owners act.a act.k g.xi profile

/-- The budget excess of the certificate, restated. -/
def mixExcess (budgets : List ℚ) (costs : List ℝ) (i : Fin 3) : ℝ :=
  ((costs.zip budgets).map fun (cost,budget) => cost-((1*budget : ℚ) : ℝ))[i.val]?.getD 0

/-- (proved) `actionBudgetExcess` is `mixExcess` of `mixCosts`. -/
theorem actionBudgetExcess_eq (g : PriceTreeReplay.Geometry) (profile : List ℝ)
    (act : PriceTreeReplay.Action) (i : Fin 3) :
    PriceTreeReplay.actionBudgetExcess g profile act i =
      mixExcess g.budgets (mixCosts g.sizes g.sizes g.c g.v act.depth act.owners act.a act.k
        g.xi profile) i := rfl

/-- (proved) With three budgets, the excess is cost minus budget, coordinate by coordinate. -/
theorem mixExcess_three (b₀ b₁ b₂ : ℚ) (c₀ c₁ c₂ : ℝ) :
    mixExcess [b₀,b₁,b₂] [c₀,c₁,c₂] 0 = c₀-b₀ ∧ mixExcess [b₀,b₁,b₂] [c₀,c₁,c₂] 1 = c₁-b₁ ∧
      mixExcess [b₀,b₁,b₂] [c₀,c₁,c₂] 2 = c₂-b₂ := by
  simp [mixExcess]

/-! ## The concrete certificate data

The composition theorem is stated for any accepted geometry whose budgets are the saved
budgets of the high stage; `GeneratedReflection.Main` supplies `concrete_price_check` for
`geometry` / `node_root`, whose budgets are these (`v = 501554029466289/6250000000000000`
is `8024864471460624/10^17` in lowest terms, the reference `59827039/20000000` is
`299135195/10^8`). -/

/-- The budget list of the saved high stage. -/
def savedMixBudgets : List ℚ :=
  PriceTreeReplay.replayBudgets (4460277595135337/10^17) (10107/1000)
    (8024864471460624/10^17) (299135195/10^8) savedBudgetDecrease

end
end APSPResearch.Mix

#print axioms APSPResearch.Mix.mixCosts_eq
#print axioms APSPResearch.Mix.actionBudgetExcess_eq
#print axioms APSPResearch.Mix.mixExcess_three

end

/-! ### merged from `SelectorDescendantGainMonotone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open APSP.PriceCertificate.PriceTreeReplay
open Set

private theorem realPrimeGain_hasDerivAt_shape {c v : ℝ}
    (hc : 1 < c) (hv : 0 ≤ v) :
    HasDerivAt (fun t => realPrimeGain t v)
      ((Real.log (c-1+v)-Real.log (c-1))/Real.log 2) c := by
  have h1 : 0 < c-1 := by linarith
  have h2 : 0 < c-1+v := by linarith
  have hSub := (hasDerivAt_id c).sub_const 1
  have hAdd := hSub.add_const v
  have hA := (Real.hasDerivAt_mul_log h2.ne').comp c hAdd
  have hB := (Real.hasDerivAt_mul_log h1.ne').comp c hSub
  have h := ((((hA.sub hB).add_const ((1-v)*Real.log (1-v))).sub_const
    (v*(2*Real.log 2))).div_const (Real.log 2))
  convert h using 1 <;> first | rfl | ring

private theorem realPrimeGain_hasDerivAt_fraction {c v : ℝ}
    (hc : 1 < c) (hv : 0 ≤ v) (hv' : v < 1) :
    HasDerivAt (realPrimeGain c)
      ((Real.log (c-1+v)-Real.log (1-v)-2*Real.log 2)/Real.log 2) v := by
  have h1 : 0 < 1-v := by linarith
  have h2 : 0 < c-1+v := by linarith
  have hAdd := (hasDerivAt_id v).const_add (c-1)
  have hSub := (hasDerivAt_id v).const_sub 1
  have hA := (Real.hasDerivAt_mul_log h2.ne').comp v hAdd
  have hB := (Real.hasDerivAt_mul_log h1.ne').comp v hSub
  have hConst := (hasDerivAt_id v).mul_const (2*Real.log 2)
  have h := ((((hA.sub_const ((c-1)*Real.log (c-1))).add hB).sub hConst).div_const (Real.log 2))
  convert h using 1 <;> first | rfl | ring

/-- The normalized descendant gain increases with the shape parameter.
The entropy parameter need only be nonnegative for this direction. -/
theorem realPrimeGain_monotone_shape {v : ℝ} (hv : 0 ≤ v) :
    MonotoneOn (fun c => realPrimeGain c v) (Ioi 1) := by
  have hf (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) :=
    realPrimeGain_hasDerivAt_shape (c := x) hx hv
  apply monotoneOn_of_deriv_nonneg (convex_Ioi (1 : ℝ))
  · intro x hx
    exact (hf x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 1 < x := interior_subset hx
    rw [(hf x hx').deriv]
    exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith)))
      (Real.log_nonneg (by norm_num))

/-- At shape at least five, increasing the selected fraction cannot
decrease the normalized descendant gain. -/
theorem realPrimeGain_monotone_fraction {c : ℝ} (hc : 5 ≤ c) :
    MonotoneOn (realPrimeGain c) (Ico 0 1) := by
  have hc' : 1 < c := by linarith
  have hf (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :=
    realPrimeGain_hasDerivAt_fraction hc' hx.1 hx.2
  apply monotoneOn_of_deriv_nonneg (convex_Ico (0 : ℝ) 1)
  · intro x hx
    exact (hf x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Ico (0 : ℝ) 1 := interior_subset hx
    have hBound : Real.log (4 : ℝ) ≤ Real.log (c-1+x) :=
      Real.log_le_log (by norm_num) (by linarith only [hc,hx'.1])
    have hLog4 : Real.log (4 : ℝ) = 2*Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.log_pow]
      norm_num
    have hLog1 : Real.log (1-x) ≤ 0 := Real.log_nonpos (by linarith only [hx'.2])
      (by linarith only [hx'.1])
    rw [(hf x hx').deriv]
    exact div_nonneg (by linarith) (Real.log_nonneg (by norm_num))

/-- In particular, rounding up either of the parameters in their
certified domain preserves the gain. -/
theorem realPrimeGain_le_of_shape_and_fraction {c c' v v' : ℝ}
    (hc : 5 ≤ c) (hcc : c ≤ c') (hv : 0 ≤ v) (hvv : v ≤ v') (hv' : v' < 1) :
    realPrimeGain c v ≤ realPrimeGain c' v' := by
  have hc0 : 1 < c := by linarith
  exact (realPrimeGain_monotone_shape hv (show c ∈ Ioi (1 : ℝ) from hc0)
    (show c' ∈ Ioi (1 : ℝ) from hc0.trans_le hcc) hcc).trans
    (realPrimeGain_monotone_fraction (hc.trans hcc) ⟨hv,hvv.trans_lt hv'⟩ ⟨hv.trans hvv,hv'⟩ hvv)

/-- On a compact domain containing the saved shape and fraction, flooring
the fraction loses at most eight times the flooring error. -/
theorem realPrimeGain_fraction_rounding_loss {c v v' : ℝ}
    (hc : 1 < c) (hc' : c ≤ 20) (hv : 0 ≤ v) (hvv : v ≤ v') (hv' : v' ≤ 9/10) :
    realPrimeGain c v' ≤ realPrimeGain c v + 8*(v'-v) := by
  let f (x : ℝ) := 8*x-realPrimeGain c x
  have hf (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (9/10)) :
      HasDerivAt f (8-((Real.log (c-1+x)-Real.log (1-x)-2*Real.log 2)/Real.log 2)) x := by
    have hlt : x < 1 := hx.2.trans_lt (by norm_num)
    have h := ((hasDerivAt_id x).const_mul 8).sub
      (realPrimeGain_hasDerivAt_fraction hc hx.1 hlt)
    convert h using 1 <;> first | rfl | ring
  have hm : MonotoneOn f (Icc (0 : ℝ) (9/10)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx
      exact (hf x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Icc (0 : ℝ) (9/10) := interior_subset hx
      have hLogA : Real.log (c-1+x) ≤ 5*Real.log 2 := calc
        _ ≤ Real.log (32 : ℝ) := Real.log_le_log (by linarith only [hc,hx'.1])
          (by linarith only [hc',hx'.2])
        _ = _ := by
          rw [show (32 : ℝ) = (2 : ℝ)^5 by norm_num,Real.log_pow]
          norm_num
      have hLogB : -(4*Real.log 2) ≤ Real.log (1-x) := calc
        _ = Real.log (1/16 : ℝ) := by
          rw [one_div,Real.log_inv,show (16 : ℝ) = (2 : ℝ)^4 by norm_num,Real.log_pow]
          norm_num
        _ ≤ _ := Real.log_le_log (by norm_num) (by linarith only [hx'.2])
      have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hUpper : (Real.log (c-1+x)-Real.log (1-x)-2*Real.log 2)/Real.log 2 ≤ 8 :=
        (div_le_iff₀ hLog2).2 (by linarith only [hLogA,hLogB,hLog2])
      rw [(hf x hx').deriv]
      exact sub_nonneg.mpr hUpper
  have he := hm (show v ∈ Icc (0 : ℝ) (9/10) from ⟨hv,hvv.trans hv'⟩)
    (show v' ∈ Icc (0 : ℝ) (9/10) from ⟨hv.trans hvv,hv'⟩) hvv
  unfold f at he
  linarith only [he]

end APSPResearch

end

/-! ### merged from `FrontierOmegaLite` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! `omega_lite`: `omega` after discarding every hypothesis that is not a plain ℕ/ℤ
(in)equality free of "state-like" variables, so that `omega` is not slowed by huge contexts. -/

open Lean Elab Tactic Meta

namespace OmegaLite

def isNumTy (e : Expr) : Bool := e.isConstOf ``Nat || e.isConstOf ``Int

partial def keepHyp (bad : Array FVarId) (ty : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars ty)
  if ty.isAppOf ``And && ty.getAppNumArgs == 2 then
    return !(ty.hasAnyFVar (fun f => bad.contains f)) &&
      ((← keepHyp bad ty.appFn!.appArg!) || (← keepHyp bad ty.appArg!))
  let okHead :=
    (ty.isAppOf ``LE.le || ty.isAppOf ``LT.lt || ty.isAppOf ``GE.ge || ty.isAppOf ``GT.gt ||
      ty.isAppOf ``Eq || ty.isAppOf ``Ne) && ty.getAppNumArgs ≥ 3 && isNumTy ty.getAppArgs[0]!
  if !okHead then return false
  return !(ty.hasAnyFVar (fun f => bad.contains f))

elab "omega_lite" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let lctx ← getLCtx
    let mut bad : Array FVarId := #[]
    for d in lctx do
      if d.isImplementationDetail then continue
      let ty ← whnfR (← instantiateMVars d.type)
      if (ty.getAppFn.constName?.map (·.toString.endsWith "State")).getD false || ty.isAppOf ``Set then bad := bad.push d.fvarId
    let mut toClear : Array FVarId := #[]
    for d in lctx do
      if d.isImplementationDetail then continue
      if !(← isProp d.type) then continue
      if !(← keepHyp bad d.type) then toClear := toClear.push d.fvarId
    let mut g' := g
    for f in toClear.reverse do
      g' ← g'.tryClear f
    replaceMainGoal [g']
  evalTactic (← `(tactic| omega))

elab "pos_lite" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut g' := g
    let mut ds : Array LocalDecl := #[]
    for d in (← getLCtx) do
      ds := ds.push d
    for d in ds.reverse do
      if d.isImplementationDetail then continue
      if ← isProp d.type then g' ← g'.tryClear d.fvarId
    replaceMainGoal [g']
  evalTactic (← `(tactic| positivity))

def isNumTy' (e : Expr) : Bool :=
  e.isConstOf ``Nat || e.isConstOf ``Int || e.isConstOf ``Real || e.isConstOf ``Rat

def keepNl (bad : Array FVarId) (ty : Expr) : MetaM Bool := do
  let ty ← whnfR (← instantiateMVars ty)
  let okHead :=
    (ty.isAppOf ``LE.le || ty.isAppOf ``LT.lt || ty.isAppOf ``GE.ge || ty.isAppOf ``GT.gt ||
      ty.isAppOf ``Eq) && ty.getAppNumArgs ≥ 3 && isNumTy' ty.getAppArgs[0]!
  if !okHead then return false
  if ty.approxDepth.toNat > 14 then return false
  return !(ty.hasAnyFVar (fun f => bad.contains f))

elab "prune_ctx" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut ds : Array LocalDecl := #[]
    for d in (← getLCtx) do
      ds := ds.push d
    let mut bad : Array FVarId := #[]
    for d in ds do
      if d.isImplementationDetail then continue
      let ty ← whnfR (← instantiateMVars d.type)
      if (ty.getAppFn.constName?.map (·.toString.endsWith "State")).getD false || ty.isAppOf ``Set then bad := bad.push d.fvarId
    let mut g' := g
    for d in ds.reverse do
      if d.isImplementationDetail then continue
      if !(← isProp d.type) then continue
      if !(← keepNl bad d.type) then g' ← g'.tryClear d.fvarId
    replaceMainGoal [g']

macro "nl_lite" : tactic => `(tactic| first | (prune_ctx; nlinarith) | nlinarith)
macro "nl_lite" " [" ts:term,* "]" : tactic =>
  `(tactic| first | (prune_ctx; nlinarith [$ts,*]) | nlinarith [$ts,*])

end OmegaLite

end

/-! ### merged from `FrontierH2_Q3_OwnersSelMcostArith` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3nsel_cost`: abstract arithmetic of the non-record terms and of the record sum
-/

namespace APSPResearch
namespace Frontier

noncomputable section

/-- The sort, `T`-term and constant of `h2Q3NSelWork` (abstract). -/
theorem h2q3nsc_other (R S F T nmax m : ℕ) (hR : 1 ≤ R) (hFS : F ≤ S) (hmS : m ≤ S)
    (hnmax : nmax+2 ≤ 11*(S+1)) (hT : (T : ℝ) ≤ (24*((m : ℝ)+1))^F) :
    (((R+1)*(Nat.log 2 R+1)*(F+1)*(S+1)*(nmax+2)+T*(S+F+1)+1 : ℕ) : ℝ) ≤
      (23+2*24^F)*((R : ℝ)*(((S : ℝ)+1)^(F+3)*((Nat.log 2 R : ℝ)+1))) := by
  have hY1 : (1 : ℝ) ≤ (S : ℝ)+1 := by
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    linarith
  set Y : ℝ := (S : ℝ)+1 with hY
  set Lg : ℝ := (Nat.log 2 R : ℝ)+1 with hLg
  have hLg1 : 1 ≤ Lg := by
    have : (0 : ℝ) ≤ Nat.log 2 R := Nat.cast_nonneg _
    linarith
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRL : 1 ≤ (R : ℝ)*Lg := by nlinarith
  have hY0 : 0 ≤ Y := by linarith
  have hFY : (F : ℝ)+1 ≤ Y := by
    rw [hY]; have : (F : ℝ) ≤ S := by exact_mod_cast hFS
    linarith
  have hmY : (m : ℝ)+1 ≤ Y := by
    rw [hY]; have : (m : ℝ) ≤ S := by exact_mod_cast hmS
    linarith
  have hnY : (nmax : ℝ)+2 ≤ 11*Y := by
    rw [hY]; have : (nmax : ℝ)+2 ≤ 11*((S : ℝ)+1) := by exact_mod_cast hnmax
    linarith
  -- the sort term
  have hsort : (((R+1)*(Nat.log 2 R+1)*(F+1)*(S+1)*(nmax+2) : ℕ) : ℝ) ≤ 22*((R : ℝ)*(Y^3*Lg)) := by
    push_cast
    have e1 : ((R : ℝ)+1) ≤ 2*R := by linarith
    have e2 : (S : ℝ)+1 = Y := hY.symm
    rw [e2]
    have e3 : ((nmax : ℝ)+2) ≤ 11*Y := hnY
    have h1 : ((R : ℝ)+1)*Lg ≤ (2*R)*Lg := mul_le_mul_of_nonneg_right e1 (by linarith)
    have h2 : ((R : ℝ)+1)*Lg*((F : ℝ)+1) ≤ (2*R)*Lg*Y :=
      mul_le_mul h1 hFY (by linarith) (by positivity)
    have h3 : ((R : ℝ)+1)*Lg*((F : ℝ)+1)*Y ≤ (2*R)*Lg*Y*Y :=
      mul_le_mul_of_nonneg_right h2 hY0
    have h4 : ((R : ℝ)+1)*Lg*((F : ℝ)+1)*Y*((nmax : ℝ)+2) ≤ (2*R)*Lg*Y*Y*(11*Y) :=
      mul_le_mul h3 e3 (by linarith) (by positivity)
    calc _ = ((R : ℝ)+1)*Lg*((F : ℝ)+1)*Y*((nmax : ℝ)+2) := rfl
      _ ≤ (2*R)*Lg*Y*Y*(11*Y) := h4
      _ = 22*((R : ℝ)*(Y^3*Lg)) := by ring
  -- the T term
  have hTt : (((T*(S+F+1)+1 : ℕ)) : ℝ) ≤ (2*24^F+1)*((R : ℝ)*(Y^(F+3)*Lg)) := by
    push_cast
    have hSF : (S : ℝ)+F+1 ≤ 2*Y := by
      rw [hY]; have : (F : ℝ) ≤ S := by exact_mod_cast hFS
      linarith
    have hT' : (T : ℝ) ≤ 24^F*Y^F := by
      have : 24*((m : ℝ)+1) ≤ 24*Y := by linarith
      calc (T : ℝ) ≤ (24*((m : ℝ)+1))^F := hT
        _ ≤ (24*Y)^F := pow_le_pow_left₀ (by positivity) this _
        _ = 24^F*Y^F := mul_pow _ _ _
    have h1 : (T : ℝ)*((S : ℝ)+F+1) ≤ (24^F*Y^F)*(2*Y) :=
      mul_le_mul hT' hSF (by positivity) (by positivity)
    have hYF : Y^(F+1) ≤ Y^(F+3) := pow_le_pow_right₀ hY1 (by omega)
    have h2 : (1 : ℝ) ≤ Y^(F+1) := one_le_pow₀ hY1
    have e : (24^F*Y^F)*(2*Y) = 2*24^F*Y^(F+1) := by ring
    have h5 : (2*24^F+1)*Y^(F+1) ≤ (2*24^F+1)*(Y^(F+3)*(R*Lg)) := by
      have : Y^(F+1) ≤ Y^(F+3)*(R*Lg) := by
        calc Y^(F+1) ≤ Y^(F+3) := hYF
          _ = Y^(F+3)*1 := (mul_one _).symm
          _ ≤ Y^(F+3)*(R*Lg) := mul_le_mul_of_nonneg_left hRL (by positivity)
      exact mul_le_mul_of_nonneg_left this (by positivity)
    calc (T : ℝ)*((S : ℝ)+F+1)+1 ≤ 2*24^F*Y^(F+1)+Y^(F+1) := by linarith
      _ = (2*24^F+1)*Y^(F+1) := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  have hsum : (((R+1)*(Nat.log 2 R+1)*(F+1)*(S+1)*(nmax+2)+T*(S+F+1)+1 : ℕ) : ℝ) =
      (((R+1)*(Nat.log 2 R+1)*(F+1)*(S+1)*(nmax+2) : ℕ) : ℝ)+(((T*(S+F+1)+1 : ℕ)) : ℝ) := by
    push_cast; ring
  rw [hsum]
  have hYY : Y^3 ≤ Y^(F+3) := pow_le_pow_right₀ hY1 (by omega)
  have h22 : 22*((R : ℝ)*(Y^3*Lg)) ≤ 22*((R : ℝ)*(Y^(F+3)*Lg)) := by
    have : (R : ℝ)*(Y^3*Lg) ≤ (R : ℝ)*(Y^(F+3)*Lg) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYY (by linarith)) (by linarith)
    linarith
  have : (23+2*24^F : ℝ)*((R : ℝ)*(Y^(F+3)*Lg)) =
      22*((R : ℝ)*(Y^(F+3)*Lg))+(2*24^F+1)*((R : ℝ)*(Y^(F+3)*Lg)) := by ring
  rw [this]
  linarith

/-- The record sum, abstract. -/
theorem h2q3nsc_body {ng G : ℕ} (rows keys : Fin ng → ℕ) (Rg Kg : Fin G → ℕ) (gs : Fin ng → Fin G)
    (hinj : Function.Injective gs) (hk : ∀ s, keys s = Kg (gs s)) (hr : ∀ s, rows s ≤ Rg (gs s))
    (hpos : ∀ s, 1 ≤ keys s) (Ctx Scan : ℕ) :
    ∑ s, rows s*(Ctx+keys s*Scan+1) ≤ (Ctx+Scan+1)*∑ g, Rg g*Kg g := by
  have h1 : ∀ s, rows s*(Ctx+keys s*Scan+1) ≤ (Rg (gs s)*Kg (gs s))*(Ctx+Scan+1) := by
    intro s
    have hk1 := hpos s
    have h2 : Ctx+keys s*Scan+1 ≤ keys s*(Ctx+Scan+1) := by
      have a1 : Ctx ≤ keys s*Ctx := Nat.le_mul_of_pos_left _ hk1
      have a2 : 1 ≤ keys s*1 := by omega
      nlinarith
    calc rows s*(Ctx+keys s*Scan+1) ≤ Rg (gs s)*(keys s*(Ctx+Scan+1)) :=
          Nat.mul_le_mul (hr s) h2
      _ = (Rg (gs s)*Kg (gs s))*(Ctx+Scan+1) := by rw [hk s]; ring
  calc ∑ s, rows s*(Ctx+keys s*Scan+1) ≤ ∑ s, (Rg (gs s)*Kg (gs s))*(Ctx+Scan+1) :=
        Finset.sum_le_sum fun s _ => h1 s
    _ = (Ctx+Scan+1)*∑ s, Rg (gs s)*Kg (gs s) := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ (Ctx+Scan+1)*∑ g, Rg g*Kg g := by
        refine Nat.mul_le_mul_left _ ?_
        rw [← Finset.sum_image (f := fun g => Rg g*Kg g) (fun a _ b _ h => hinj h)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem h2q3nsc_zA (Z A B1 Y Dm R : ℝ) (hB1 : 0 ≤ B1) (hA0 : 0 ≤ A) (hZ : Z ≤ B1*Y^6*Dm)
    (hR : A*Dm*Y^6 ≤ R) : Z*A ≤ B1*R := by
  refine le_trans (mul_le_mul_of_nonneg_right hZ hA0) ?_
  have : B1*Y^6*Dm*A = B1*(A*Dm*Y^6) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hR hB1

theorem h2q3nsc_fin (O ZA B1 B2 Kr Ka E K : ℝ) (hE : 0 ≤ E) (hO : O ≤ B2*(Ka*(E+1)))
    (hZA : ZA ≤ B1*(Kr*(E+1))) (hK : B1*Kr+B2*Ka ≤ K) : O+ZA ≤ K*(E+1) := by
  have h5 : (B1*Kr+B2*Ka)*(E+1) ≤ K*(E+1) := mul_le_mul_of_nonneg_right hK (by linarith)
  nlinarith [hO, hZA, h5]


end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTilesSort` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Counting-sort facts of the compact scatter (pure list lemmas)

For a stream `F`, the compact cell `cellF F k = #{z' < F k} + #{k' < k, F k' = F k}`; the sorted
stream (`mergeSort`) has `F k` at cell `cellF F k`; cells are injective and `< |F|`.
-/

namespace APSPResearch
namespace Frontier

def h2q3csCell (F : List ℕ) (k : ℕ) : ℕ :=
  let z := F.getD k 0
  (F.filter fun z' => z' < z).length+((F.take k).filter fun z' => z' = z).length

def h2q3csSort (F : List ℕ) : List ℕ := F.mergeSort fun a b => decide (a ≤ b)

theorem h2q3cs_sorted (F : List ℕ) : (h2q3csSort F).Pairwise (· ≤ ·) := by
  have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (by intro a b c; simpa using Nat.le_trans) (by intro a b; simpa using Nat.le_total a b) F
  unfold h2q3csSort; simpa using this

theorem h2q3cs_perm (F : List ℕ) : (h2q3csSort F).Perm F := List.mergeSort_perm _ _

theorem h2q3cs_length (F : List ℕ) : (h2q3csSort F).length = F.length := (h2q3cs_perm F).length_eq


theorem h2q3cs_count_le (S : List ℕ) (hS : S.Pairwise (· ≤ ·)) (P : ℕ → Bool)
    (hP : ∀ a b, a ≤ b → P a = false → P b = false) (c : ℕ) (hc : c < S.length)
    (h : P S[c] = false) : S.countP P ≤ c := by
  rw [← List.take_append_drop c S, List.countP_append]
  have h1 : (S.drop c).countP P = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hle : S[c] ≤ (S.drop c)[i] := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · have := List.pairwise_iff_getElem.mp hS c (c+i) hc (by simp at hi; omega) (by omega)
        simpa using this
    simpa using hP _ _ hle h
  have h2 : (S.take c).countP P ≤ c := by
    refine List.countP_le_length.trans ?_
    simp
  omega

theorem h2q3cs_count_gt (S : List ℕ) (hS : S.Pairwise (· ≤ ·)) (P : ℕ → Bool)
    (hP : ∀ a b, a ≤ b → P b = true → P a = true) (c : ℕ) (hc : c < S.length)
    (h : P S[c] = true) : c+1 ≤ S.countP P := by
  have h1 : (S.take (c+1)).countP P = c+1 := by
    rw [List.countP_eq_length.mpr]
    · simp; omega
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      simp only [List.getElem_take]
      have hi' : i < c+1 := by simp at hi; omega
      rcases Nat.lt_or_ge i c with hlt | hge
      · have := List.pairwise_iff_getElem.mp hS i c (by omega) hc hlt
        exact hP _ _ this h
      · have : i = c := by omega
        subst this; exact h
  calc c+1 = (S.take (c+1)).countP P := h1.symm
    _ ≤ S.countP P := by
      conv_rhs => rw [← List.take_append_drop (c+1) S]
      rw [List.countP_append]; omega


theorem h2q3cs_cell_eq (F : List ℕ) (k : ℕ) :
    h2q3csCell F k = F.countP (fun z' => decide (z' < F.getD k 0)) +
      (F.take k).countP (fun z' => decide (z' = F.getD k 0)) := by
  unfold h2q3csCell
  simp [List.countP_eq_length_filter]

theorem h2q3cs_le_split (F : List ℕ) (z : ℕ) :
    F.countP (fun a => decide (a ≤ z)) =
      F.countP (fun a => decide (a < z)) + F.countP (fun a => decide (a = z)) := by
  induction F with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, ih]
    rcases lt_trichotomy a z with h | h | h
    · simp [h, h.le, h.ne]; omega
    · simp [h]; omega
    · have h1 : ¬ a ≤ z := by omega
      have h2 : ¬ a < z := by omega
      have h3 : a ≠ z := by omega
      simp [h1, h2, h3]

theorem h2q3cs_cell_range (F : List ℕ) (k : ℕ) (hk : k < F.length) :
    F.countP (fun a => decide (a < F[k])) ≤ h2q3csCell F k ∧
    h2q3csCell F k < F.countP (fun a => decide (a ≤ F[k])) ∧
    ∃ hc : h2q3csCell F k < (h2q3csSort F).length, (h2q3csSort F)[h2q3csCell F k] = F[k] := by
  have hz : F.getD k 0 = F[k] := by simp [hk]
  have hsp := h2q3cs_le_split F F[k]
  have he : (F.take k).countP (fun a => decide (a = F[k])) <
      F.countP (fun a => decide (a = F[k])) := by
    have e := congrArg (List.countP (fun a => decide (a = F[k]))) (List.take_append_drop k F)
    rw [List.countP_append] at e
    have : 0 < (F.drop k).countP (fun a => decide (a = F[k])) := by
      rw [List.countP_pos_iff]
      exact ⟨F[k], by simp [List.mem_drop_iff_getElem]; exact ⟨0, by simpa using hk, by simp⟩, by simp⟩
    omega
  have hcell := h2q3cs_cell_eq F k
  rw [hz] at hcell
  have hr1 : F.countP (fun a => decide (a < F[k])) ≤ h2q3csCell F k := by omega
  have hr2 : h2q3csCell F k < F.countP (fun a => decide (a ≤ F[k])) := by omega
  have hlen : F.countP (fun a => decide (a ≤ F[k])) ≤ F.length := List.countP_le_length
  have hc : h2q3csCell F k < (h2q3csSort F).length := by rw [h2q3cs_length]; omega
  refine ⟨hr1, hr2, hc, ?_⟩
  have hS := h2q3cs_sorted F
  have hperm := h2q3cs_perm F
  have h1 : (h2q3csSort F)[h2q3csCell F k] ≤ F[k] := by
    by_contra hlt
    have := h2q3cs_count_le _ hS (fun a => decide (a ≤ F[k]))
      (by intro a b hab ha; simp at ha ⊢; omega) _ hc (by simpa using hlt)
    rw [hperm.countP_eq] at this
    omega
  have h2 : F[k] ≤ (h2q3csSort F)[h2q3csCell F k] := by
    by_contra hlt
    have := h2q3cs_count_gt _ hS (fun a => decide (a < F[k]))
      (by intro a b hab hb; simp at hb ⊢; omega) _ hc (by simpa using hlt)
    rw [hperm.countP_eq] at this
    omega
  omega

theorem h2q3cs_cell_inj (F : List ℕ) (k k' : ℕ) (hk : k < F.length) (hk' : k' < F.length)
    (hlt : k < k') : h2q3csCell F k ≠ h2q3csCell F k' := by
  obtain ⟨a1, a2, -⟩ := h2q3cs_cell_range F k hk
  obtain ⟨b1, b2, -⟩ := h2q3cs_cell_range F k' hk'
  have hcell := h2q3cs_cell_eq F k
  have hcell' := h2q3cs_cell_eq F k'
  have hz : F.getD k 0 = F[k] := by simp [hk]
  have hz' : F.getD k' 0 = F[k'] := by simp [hk']
  rw [hz] at hcell; rw [hz'] at hcell'
  rcases lt_trichotomy F[k] F[k'] with h | h | h
  · have : F.countP (fun a => decide (a ≤ F[k])) ≤ F.countP (fun a => decide (a < F[k'])) :=
      List.countP_mono_left (by intro a _ ha; simp at ha ⊢; omega)
    omega
  · have hsub : (F.take (k+1)).countP (fun a => decide (a = F[k'])) ≤
        (F.take k').countP (fun a => decide (a = F[k'])) := by
      have : F.take (k+1) = (F.take k').take (k+1) := by
        rw [List.take_take]; congr 1; omega
      rw [this]; exact (List.take_sublist _ _).countP_le
    have hk1 : (F.take (k+1)).countP (fun a => decide (a = F[k'])) =
        (F.take k).countP (fun a => decide (a = F[k'])) + 1 := by
      rw [List.take_add_one, List.countP_append]; simp [hk, h]
    rw [← h] at hsub hk1
    rw [← h] at hcell'
    omega
  · have : F.countP (fun a => decide (a ≤ F[k'])) ≤ F.countP (fun a => decide (a < F[k])) :=
      List.countP_mono_left (by intro a _ ha; simp at ha ⊢; omega)
    omega


/-! ## Streams of a list of groups -/

/-- Stream position offset of `a` in `l` (keys strictly increasing). -/
def h2q3csOff {α : Type*} (l : List α) (key len : α → ℕ) (a : α) : ℕ :=
  ((l.filter fun b => key b < key a).map len).sum

theorem h2q3cs_off_cons_self {α : Type*} (b : α) (l' : List α) (key len : α → ℕ)
    (hl : ∀ c ∈ l', key b < key c) : h2q3csOff (b :: l') key len b = 0 := by
  unfold h2q3csOff
  rw [List.filter_cons]
  have h2 : (l'.filter fun c => key c < key b) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc; have := hl c hc; simp; omega
  simp [h2]

theorem h2q3cs_off_cons {α : Type*} (b a : α) (l' : List α) (key len : α → ℕ)
    (hl : key b < key a) :
    h2q3csOff (b :: l') key len a = len b + h2q3csOff l' key len a := by
  unfold h2q3csOff
  rw [List.filter_cons]
  simp [hl]

theorem h2q3cs_off_get {α β : Type*} (l : List α) (key len : α → ℕ) (g : α → List β)
    (hg : ∀ a, (g a).length = len a) (hl : l.Pairwise fun a b => key a < key b) (a : α) (ha : a ∈ l)
    (t : ℕ) (ht : t < len a) :
    (l.flatMap g)[h2q3csOff l key len a + t]? = (g a)[t]? := by
  induction l with
  | nil => simp at ha
  | cons b l' ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [h2q3cs_off_cons_self _ _ _ _ hl.1]
      have : t < (g a).length := by rw [hg]; exact ht
      simp [List.getElem?_append_left this]
    · rw [h2q3cs_off_cons _ _ _ _ _ (hl.1 a ha'), List.flatMap_cons,
        show len b + h2q3csOff l' key len a + t = (g b).length + (h2q3csOff l' key len a + t) by
          rw [hg]; omega,
        List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact ih hl.2 ha'

theorem h2q3cs_off_lt {α : Type*} (l : List α) (key len : α → ℕ)
    (hl : l.Pairwise fun a b => key a < key b) (a a' : α) (ha : a ∈ l) (ha' : a' ∈ l)
    (hlt : key a < key a') : h2q3csOff l key len a + len a ≤ h2q3csOff l key len a' := by
  induction l with
  | nil => simp at ha
  | cons b l' ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp ha with rfl | ha1
    · rcases List.mem_cons.mp ha' with rfl | ha2
      · omega
      · rw [h2q3cs_off_cons_self _ _ _ _ hl.1, h2q3cs_off_cons _ _ _ _ _ hlt]
        omega
    · rcases List.mem_cons.mp ha' with rfl | ha2
      · have := hl.1 a ha1; omega
      · rw [h2q3cs_off_cons _ _ _ _ _ (hl.1 a ha1), h2q3cs_off_cons _ _ _ _ _ (hl.1 a' ha2)]
        have := ih hl.2 ha1 ha2
        omega


theorem h2q3cs_idx_map {α : Type*} (l : List α) (P : α → Bool) :
    ((List.range l.length).filter fun t => (l[t]?.map P).getD false).map (fun t => l[t]?) =
      (l.filter P).map some := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
      List.map_append]
    have h1 : ((List.range l.length).filter fun t => ((l ++ [a])[t]?.map P).getD false) =
        ((List.range l.length).filter fun t => (l[t]?.map P).getD false) := by
      refine List.filter_congr fun t ht => ?_
      have : t < l.length := List.mem_range.mp ht
      rw [List.getElem?_append_left this]
    rw [h1, List.map_congr_left (g := fun t => l[t]?)]
    · rw [ih, List.filter_append]
      by_cases hp : P a = true <;> simp [hp]
    · intro t ht
      have : t < l.length := by
        have := (List.mem_filter.mp ht).1; exact List.mem_range.mp this
      simp [List.getElem?_append_left this]

end Frontier
end APSPResearch

end

/-! ### merged from `SelectorLowCyclicScanRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Count one cyclic window in an unpadded raw axis. Every slot wraps
at most once because both the starting position and width fit. -/
def selectorLowCyclicCountBody : Stmt :=
  .for 6 (v 2)
    (.ite (v 3 +' v 6 <' v 1)
      (.set 7 (v 3 +' v 6)) (.set 7 (v 3 +' v 6 -' v 1)) ;;
      .ite (M (v 0 +' v 7) =' v 4) (.set 5 (v 5 +' k 1)) .skip ;;
      .set 7 (k 0)) ;;
  .set 0 (v 5)

def selectorLowCyclicCountTime (width : ℕ) : ℕ := 90*width+30

def selectorLowCyclicPrefixCount (len start width : ℕ) (word : ℕ → ℕ) (symbol : ℕ) : ℕ :=
  ((Finset.range width).filter (fun j => word ((start+j)%len) = symbol)).card

theorem selectorLowCyclicPrefixCount_succ (len start j : ℕ) (word : ℕ → ℕ) (symbol : ℕ) :
    selectorLowCyclicPrefixCount len start (j+1) word symbol =
      selectorLowCyclicPrefixCount len start j word symbol+
        if word ((start+j)%len) = symbol then 1 else 0 := by
  simp only [selectorLowCyclicPrefixCount,Finset.card_filter,Finset.sum_range_succ]

theorem selectorLowCyclicCount_meets {lim : Limits} {P : Program}
    {d entry ptr len width start symbol : ℕ} {μ : ℕ → ℤ}
    (word : ℕ → ℕ)
    (he : P[entry]? = some selectorLowCyclicCountBody)
    (hRead : ∀ j < len, μ (ptr+j) = (word j : ℤ))
    (hFit : ∀ j < len, (word j : ℤ) ≤ lim.word)
    (hStart : start < len) (hWidth : width ≤ len) (hPtr : ptr+len ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hLen : (2*(len : ℤ)) ≤ lim.word)
    (_hSymbol : (symbol : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [ptr,len,width,start,symbol] μ (selectorLowCyclicCountTime width)
      (fun ret out => ret = (selectorLowCyclicPrefixCount len start width word symbol : ℤ) ∧ out = μ) := by
  let count := fun j => selectorLowCyclicPrefixCount len start j word symbol
  let state := fun j cursor => State.mk (frame [ptr,len,width,start,symbol,count j,j,cursor]) μ
  apply Meets.of_body he
  unfold selectorLowCyclicCountBody selectorLowCyclicCountTime
  refine Ends.next (90*width+20)
    (Ends.for (fun j σ => σ = state j 0) width 80
      ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · change (⟨Function.update (frame [ptr,len,width,start,symbol]) 6 0, μ⟩ : State) = state 0 0
    congr 1
    funext i
    have hframe := frame_append_zeros [↑ptr,↑len,↑width,↑start,↑symbol] 3
    rw [Function.update_apply]
    by_cases hi : i = 6
    · subst i; rfl
    · simpa [state,count,selectorLowCyclicPrefixCount,hi] using congrFun hframe.symm i
  · rintro j σ hj _ rfl
    let cursor := (start+j)%len
    have hCursor : cursor < len := Nat.mod_lt _ (by omega)
    have hRead' := hRead cursor hCursor
    have hVal := hFit cursor hCursor
    have hCount : count j ≤ j := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hAddr : ((ptr : ℤ)+(cursor : ℤ)).toNat = ptr+cursor := by omega
    refine Ends.pieceThen
      (show Ends lim P d
        (.ite (v 3 +' v 6 <' v 1) (.set 7 (v 3 +' v 6)) (.set 7 (v 3 +' v 6 -' v 1)))
        (state j 0) 27 (fun σ => σ = state j cursor) from
        Ends.iteLast ?_ ?_ (by light_side [state]) (by light_time)) ?_
    · intro h
      have hs : start+j < len := by
        simpa [state,Cond.Holds,Expr.val,frame,Nat.cast_add,← Nat.cast_lt (α := ℤ)] using h
      have hEq : cursor = start+j := Nat.mod_eq_of_lt hs
      refine Ends.setTo (cursor : ℤ) ?_ (by light_side [state,hEq]) (by light_time)
      simp [state,setLocal]
    · intro h
      have hs : len ≤ start+j := by
        have hz : (len : ℤ) ≤ (start : ℤ)+j := by
          simpa [state,Cond.Holds,Expr.val,frame] using h
        exact_mod_cast hz
      have hEq : cursor = start+j-len := by
        dsimp [cursor]
        rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (by omega)]
      have hEqZ : (cursor : ℤ) = (start : ℤ)+j-len := by omega
      refine Ends.setTo (cursor : ℤ) ?_ (by light_side [state,hEqZ]) (by light_time)
      simp [state,setLocal]
    · rintro _ rfl
      refine Ends.pieceThen
        (show Ends lim P d
          (.ite (M (v 0 +' v 7) =' v 4) (.set 5 (v 5 +' k 1)) .skip)
          (state j cursor) 30 (fun σ =>
          σ = ⟨frame [ptr,len,width,start,symbol,count (j+1),j,cursor],μ⟩) from
          Ends.iteLast ?_ ?_ (by light_side [state,hAddr,hRead']) (by light_time)) ?_
      · intro h
        have hEq : word cursor = symbol := by
          simpa [state,Cond.Holds,Expr.val,frame,hAddr,hRead'] using h
        refine Ends.setTo ((count j : ℤ)+1) ?_ (by light_side [state]) (by light_time)
        change word ((start+j)%len) = symbol at hEq
        simp [setLocal,count,selectorLowCyclicPrefixCount_succ,hEq]
      · intro h
        have hEq : word cursor ≠ symbol := by
          simpa [state,Cond.Holds,Expr.val,frame,hAddr,hRead'] using h
        change word ((start+j)%len) ≠ symbol at hEq
        exact Ends.skip (by simp [state,count,selectorLowCyclicPrefixCount_succ,hEq])
      · rintro _ rfl
        exact Ends.setTo 0
          (by simp [state,setLocal,update_frame_setLocal]) (by light_side) (by light_time)
  · rintro _ _ rfl
    have hc : count width ≤ width := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    exact Ends.setTo (count width) ⟨rfl,rfl⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · light_time

end APSPResearch

end

-- ported by pkg/scripts/port.py

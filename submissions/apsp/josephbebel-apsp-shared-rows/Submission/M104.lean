module

public import Submission.M101
public import Submission.M105
public import Submission.M108
public import Submission.M13
public import Submission.M205
public import Submission.M208
public import Submission.M25
public import Submission.M26
public meta import Submission.M3
public import Submission.M37
public import Submission.M39
public import Submission.M57
public import Submission.M72
public meta import Submission.M8
public import Submission.M88
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/GeodesicExtensionUltrapower.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

-- Third-party code: copied from OpenAI's SpectralBooks/OAI Lean library (OAI/LinearAlgebra/SpectralBooks/GeodesicExtension.lean),
-- Apache-2.0 (see OAISpec/LICENSE). Only change: `import OAI.X` -> `import OAISpec.X`.

section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-! # A complete geodesic extension of a spectral space with exact midpoints

Constant sequences preserve every finite placement price in the metric ultrapower.
Choosing midpoints coordinatewise gives exact midpoints in that complete space.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
section

open Filter Topology HyperbolicObstruction MetricLimit

universe u
variable {X : Type u} [MetricSpace X]

private theorem metricLimit_has_midpoints (U : Ultrafilter ℕ) (o : X)
    (hm : ∀ a b : X, ∃ m, IsWireMidpoint a b m) :
    ∀ a b : Space (U := U) (X := fun _ ↦ X) (o := fun _ ↦ o), ∃ m, IsWireMidpoint a b m := by
  intro a b
  obtain ⟨a, rfl⟩ := SeparationQuotient.surjective_mk a
  obtain ⟨b, rfl⟩ := SeparationQuotient.surjective_mk b
  choose v hv using fun n ↦ hm (a.val n) (b.val n)
  obtain ⟨R, hR⟩ := a.bound
  obtain ⟨D, hD⟩ := bounded_dist a b
  let m : Bounded U (fun _ ↦ X) (fun _ ↦ o) := ⟨v, R + D / 2, fun n ↦ by
    have ht := dist_triangle o (a.val n) (v n)
    rw [(hv n).1] at ht
    linarith [hR n, (hD n).2]⟩
  refine ⟨point m, ?_, ?_⟩
  · apply tendsto_nhds_unique (tendsto_point_dist a m)
    apply ((tendsto_point_dist a b).div_const 2).congr'
    exact Eventually.of_forall fun n ↦ (hv n).1.symm
  · apply tendsto_nhds_unique (tendsto_point_dist b m)
    apply ((tendsto_point_dist a b).div_const 2).congr'
    exact Eventually.of_forall fun n ↦ (hv n).2.symm

/-- A complete geodesic spectral space containing a price-preserving isometric copy
of a pointed spectral space with exact midpoints. -/
theorem exists_complete_geodesic_price_extension {K : Type*} [Field K]
    (P : SpectralPlacementPrices K X) (o : X) (hmid : ∀ a b : X, ∃ m, IsWireMidpoint a b m) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding P Q) ∧ CompleteSpace Y ∧ IsGeodesic Y := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let Y := Space (U := U) (X := fun _ ↦ X) (o := fun _ ↦ o)
  let c (x : X) : Bounded U (fun _ ↦ X) (fun _ ↦ o) := ⟨fun _ ↦ x, dist o x, fun _ ↦ le_rfl⟩
  let Q : SpectralPlacementPrices K Y := SpectralPlacementPrices.metricLimit U (fun _ ↦ P)
  let f : PriceEmbedding P Q := {
    map := point ∘ c
    isometry := Isometry.of_dist_eq fun x y ↦ tendsto_nhds_unique
      (tendsto_point_dist (c x) (c y)) tendsto_const_nhds
    price := fun T p ↦ tendsto_nhds_unique
      (SpectralPlacementPrices.metricLimit_price_tendsto U (fun _ ↦ P) T (c ∘ p)) tendsto_const_nhds }
  let : CompleteSpace Y := completeSpace_metricLimit (Ultrafilter.of_le atTop)
  choose mid h using metricLimit_has_midpoints U o hmid
  refine ⟨Y, inferInstance, Q, ⟨f⟩, inferInstance, isGeodesic_of_exactMidpoints mid ?_⟩
  exact fun a b ↦ ⟨(h a b).1, (dist_comm _ _).trans (h a b).2⟩

end

end

end SpectralBooks
end LinearAlgebra
end OAI

end
end

section

@[expose] public section


/-! # Complete geodesic extensions of finite spectral configurations

Finite one-party interpolation suffices to realize every finite spectral price
in a complete geodesic space over the same ground field. The embedding
preserves the prices of all tensors, including placements with repeated sites.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section

section

open HyperbolicObstruction SiteTensor

variable {K : Type*} [Field K]

/-- Pass from finite one-point interpolation to a complete geodesic spectral
space preserving every old placement price. -/
theorem HasFiniteMidpointExtensions.complete_geodesic_extension
    (h : HasFiniteMidpointExtensions K) (A : FinitePriceSpace K) (o : A.carrier) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y),
      Nonempty (PriceEmbedding A.prices Q) ∧ CompleteSpace Y ∧ IsGeodesic Y := by
  obtain ⟨T, ⟨f⟩⟩ := h.tower A
  obtain ⟨X, _, P, ⟨g⟩, hm⟩ := T.exists_midpoint_union (f.map o)
  obtain ⟨Y, met, Q, ⟨j⟩, complete, geodesic⟩ :=
    exists_complete_geodesic_price_extension P (g.map (f.map o)) hm
  exact ⟨Y, met, Q, ⟨(f.trans g).trans j⟩, complete, geodesic⟩

/-- A single complete geodesic space realizes all the finite placed values
at the prescribed scaled normalized spectral point. -/
theorem HasFiniteMidpointExtensions.realize_point (h : HasFiniteMidpointExtensions K)
    {J : Type} [Fintype J] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y) (p : J → Y),
      CompleteSpace Y ∧ IsGeodesic Y ∧
      (∀ a b, dist (p a) (p b) = rawWireDistance φ c a b) ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (v : I → J),
        Q.price T (p ∘ v) = rawLogPrice φ c (T.group v) := by
  obtain ⟨X, met, P, q, hq, hd, hp⟩ := exists_metric_price_realization φ c hc
  let A : FinitePriceSpace K := ⟨X, met, Finite.of_surjective q hq, P⟩
  obtain ⟨Y, metY, Q, ⟨f⟩, hy, hgeo⟩ := h.complete_geodesic_extension A (q (Classical.arbitrary J))
  exact ⟨Y, metY, Q, f.map ∘ q, hy, hgeo, fun a b ↦ (f.isometry.dist_eq _ _).trans (hd a b),
    fun T v ↦ (f.price T (q ∘ v)).trans (hp T v)⟩


/-- Every finite normalized point, at any nonnegative scale, has a complete
geodesic metric realization. The same placement computes all raw tensor
prices and all wire distances. -/
theorem SpectralPlacementPrices.realize_finite_point_geodesic
    {J : Type} [Fintype J] [Nonempty J]
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} J K → _ → Prop)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y) (p : J → Y),
      CompleteSpace Y ∧ IsGeodesic Y ∧
      (∀ a b, dist (p a) (p b) = rawWireDistance φ c a b) ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (v : I → J),
        Q.price T (p ∘ v) = rawLogPrice φ c (T.group v) :=
  exists_finite_midpoint_extension.realize_point φ c hc

end

end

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


/-!
# The OAI realization of a complex spectral point, and the price axioms (ModZb)

`zbReal f hf`: OAI `realize_finite_point_geodesic` at `zbPoint f hf` (scale 1) gives a complete
geodesic spectral space `Y` over `ℂ` with three sites `p`, where every three-site raw tensor has
price `log₂ f(Ψ T)`. It is CAT(0) by OAI `catZero`. With `h := Q.diagonal`, all fields of
`PriceAxioms` except `copos` follow from OAI lemmas (`zb_*` below).
-/

namespace APSPResearch
namespace Modular

open Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open OAI.HyperbolicObstruction

/-- OAI's whole-segment CAT(0) gives the midpoint form. -/
theorem zb_isCAT0_of_catZero {Y : Type} [MetricSpace Y] (h : CATZero Y) : IsCAT0 Y := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨γ, ⟨h0, h1, hd⟩, hcn⟩ := h x y
  have hI0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hIh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨γ (1 / 2), ?_, ?_, fun z => ?_⟩
  · have := hd 0 hI0 (1 / 2) hIh
    rw [h0] at this
    rw [this]; norm_num [abs_of_neg]; ring
  · have := hd (1 / 2) hIh 1 hI1
    rw [h1] at this
    rw [this]; norm_num [abs_of_neg]; ring
  · have := hcn z (1 / 2) hIh
    linarith

/-- The realized space of a complex spectral point. -/
structure ZbReal (f : FiniteTensorClass ℂ →+* ℝ) where
  Y : Type
  met : MetricSpace Y
  Q : SpectralPlacementPrices ℂ Y
  p : Fin 3 → Y
  complete : CompleteSpace Y
  geo : IsGeodesic Y
  price : ∀ T : Raw.{0} (Fin 3) ℂ, Q.price T p = Real.logb 2 (f (zbPsi (ofRaw T)))

attribute [instance] ZbReal.met ZbReal.complete

theorem zbReal_exists (f : FiniteTensorClass ℂ →+* ℝ) (hf : Monotone f) : Nonempty (ZbReal f) := by
  obtain ⟨Y, met, Q, p, hc, hg, -, hp⟩ :=
    SpectralPlacementPrices.realize_finite_point_geodesic (zbPoint f hf) 1 zero_le_one
  refine ⟨⟨Y, met, Q, p, hc, hg, fun T => ?_⟩⟩
  have h := hp T id
  have he : ofRaw (T.group id) = ofRaw T := ofRaw_eq_iff.mpr (Raw.group_id_equivalent T)
  rw [Function.comp_id] at h
  rw [h, rawLogPrice, he, one_mul, zbPoint_val]

namespace ZbReal

variable {f : FiniteTensorClass ℂ →+* ℝ} (R : ZbReal f)

theorem catZero : CATZero R.Y := R.Q.catZero R.geo

instance isCAT0 : IsCAT0 R.Y := zb_isCAT0_of_catZero R.catZero

/-- The price function of the placement. -/
noncomputable def h : Finset R.Y → ℝ := R.Q.diagonal

theorem h_single (x : R.Y) : R.h {x} = 0 := R.Q.diagonal_singleton x

theorem h_pair (x y : R.Y) : R.h {x, y} = dist x y := R.Q.diagonal_pair x y

theorem h_triple (x y z : R.Y) : R.h {x, y, z} ≤ (dist x y + dist y z + dist x z) / 2 := by
  have := R.Q.diagonal_triangle_le_half_perimeter x y z
  rw [dist_comm z x] at this
  exact this

theorem h_mono (S T : Finset R.Y) (hST : S ⊆ T) : R.h S ≤ R.h T := R.Q.diagonal_mono hST

theorem h_submod (S T : Finset R.Y) (hST : (S ∩ T).Nonempty) :
    R.h (S ∪ T) + R.h (S ∩ T) ≤ R.h S + R.h T := by
  have := R.Q.intersectingSubmodular hST
  exact this

theorem h_convex (k : ℕ) (x y z : Fin k → R.Y) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : ∀ i, dist (x i) (z i) = t * dist (x i) (y i) ∧
      dist (z i) (y i) = (1 - t) * dist (x i) (y i)) :
    R.h (Finset.univ.image z) ≤ (1 - t) * R.h (Finset.univ.image x) +
      t * R.h (Finset.univ.image y) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [h]
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have H := R.Q.price_binaryDiagonal_le_of_fraction (rawDiagonalJointConvexity ℂ) x z y t
    ⟨ht0, ht1⟩ (fun i => by rw [dist_comm]; exact (hz i).1) (fun i => (hz i).2)
  simp only [SpectralPlacementPrices.price_binaryDiagonal_eq] at H
  exact H

/-- Distinct sites have the binary diagonal price of the three legs. -/
theorem h_sites : R.h {R.p 0, R.p 1, R.p 2} = 1 := by
  have himg : ({R.p 0, R.p 1, R.p 2} : Finset R.Y) = Finset.univ.image R.p := by
    ext y; simp [Fin.exists_fin_succ]; tauto
  rw [h, himg, ← SpectralPlacementPrices.price_binaryDiagonal_eq, R.price,
    ofRaw_diagonal_fin_eq_natCast, map_natCast, map_natCast]
  norm_num

end ZbReal

end Modular
end APSPResearch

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


/-!
# Generic price tools for the spectral link (ModZb)

* `zb_point_of_map`: at any (possibly colliding, not all equal) finite placement, one normalized
  spectral point and one scale compute all placed prices (`normalized_group` +
  `groupSpectralPoint`).
* `zb_contract_restricts`: contracting the new leg, then re-adding it trivially, is a restriction.
* `zb_mask_price`: the binary partial diagonal on `S` costs `Q.diagonal (S.image x)`.
-/

namespace APSPResearch
namespace Modular

open Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

theorem zb_point_of_map {K : Type} [Field K] {Y : Type} [MetricSpace Y]
    (Q : SpectralPlacementPrices K Y) {I : Type} [Fintype I] [Nonempty I] (x : I → Y)
    (hx : ∃ i j, x i ≠ x j) :
    ∃ ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop), ∃ c : ℝ, 0 ≤ c ∧
      ∀ T : Raw.{0} I K, Q.price T x = rawLogPrice ψ c T := by
  let S : Finset Y := Finset.univ.image x
  let ι : I → S := fun i => ⟨x i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hι : Function.Surjective ι := by
    rintro ⟨z, hz⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨i, rfl⟩
  obtain ⟨i, j, hij⟩ := hx
  have : Nontrivial S := ⟨⟨ι i, ι j, fun h => hij (congrArg Subtype.val h)⟩⟩
  have : Nonempty S := ⟨ι i⟩
  let y : S ↪ Y := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨φ, hpos, hφ⟩ := Q.normalized_group y
  refine ⟨groupSpectralPoint ι hι φ, Q.price (Raw.diagonal S K (Fin 2)) y, hpos.le, fun T => ?_⟩
  by_cases hT : T.coeff = 0
  · rw [Q.zero_tensor T hT, rawLogPrice_zero _ _ T hT]
  · have hyx : (y : S → Y) ∘ ι = x := rfl
    rw [← hyx, hφ ι T hT]
    rfl

/-- Contract the new leg by `ξ` and pad it back trivially: a restriction of the original. -/
theorem zb_contract_restricts {K : Type} [Field K] {I : Type} [Fintype I]
    (V : Raw.{0} (Option I) K) (ξ : V.Leg none → K) :
    (V.contractNew ξ).embedOld.Restricts V := by
  let M : ∀ j, (V.contractNew ξ).embedOld.Leg j → V.Leg j → K := fun j =>
    match j with
    | none => fun _ b => ξ b
    | some _ => fun u v => if u = v then 1 else 0
  refine ⟨M, fun x => ?_⟩
  obtain ⟨x', hx'⟩ : ∃ x' : ∀ i, V.Leg (some i), x' = fun i => x (some i) := ⟨_, rfl⟩
  have hL : (V.contractNew ξ).embedOld.coeff x =
      ∑ b, ξ b * V.coeff (Equiv.piOptionEquivProd.symm (b, x')) := by rw [hx']; rfl
  rw [hL]
  refine Eq.trans ?_ (Eq.trans (Fintype.sum_equiv (Equiv.piOptionEquivProd (β := V.Leg)).symm
    (fun t => V.coeff (Equiv.piOptionEquivProd.symm t) *
      ∏ j, M j (x j) (Equiv.piOptionEquivProd.symm t j)) _ (fun _ => rfl))
      (by congr; exact Subsingleton.elim _ _))
  refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single x']
  · rw [Fintype.prod_option]
    have h1 : ∀ i, M (some i) (x (some i)) (Equiv.piOptionEquivProd.symm (b, x') (some i)) = 1 := by
      intro i
      simp [M, Equiv.piOptionEquivProd, hx']
    simp only [h1, Finset.prod_const_one, mul_one]
    simp [M, Equiv.piOptionEquivProd]
    ring
  · intro a _ ha
    rw [Fintype.prod_option]
    obtain ⟨i, hi⟩ : ∃ i, x' i ≠ a i := by
      by_contra! h; exact ha (funext fun i => (h i).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · ring
    · subst hx'
      simp [M, Equiv.piOptionEquivProd]
      exact hi
  · simp

/-- The price of a placed binary partial diagonal. -/
theorem zb_mask_price {K : Type} [Field K] {Y : Type} [MetricSpace Y]
    (Q : SpectralPlacementPrices K Y) {I : Type} [Fintype I] [Nonempty I] (x : I → Y)
    (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop)) (c : ℝ)
    (hψ : ∀ T : Raw.{0} I K, Q.price T x = rawLogPrice ψ c T) (S : Finset I) (hS : S.Nonempty) :
    rawLogPrice ψ c (Raw.maskDiagonal K S (Fin 2)) = Q.diagonal (S.image x) := by
  have : Nonempty S := hS.to_subtype
  let σ : S ↪ I := Function.Embedding.subtype _
  have hσ : ∀ i, i ∈ S ↔ ∃ j, σ j = i := fun i =>
    ⟨fun h => ⟨⟨i, h⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
  have he := Raw.ofRaw_group_diagonal_eq_mask σ S hσ (K := K) (Fin 2)
  have h1 : rawLogPrice ψ c (Raw.maskDiagonal K S (Fin 2)) =
      rawLogPrice ψ c ((Raw.diagonal S K (Fin 2)).group σ) := by
    unfold rawLogPrice; rw [he]
  rw [h1, ← hψ, ← Q.group, SpectralPlacementPrices.price_binaryDiagonal_eq]
  congr 1
  ext y; simp [σ]

end Modular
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


/-!
# The uncontracted sharing tensor as a product of six partial diagonals (ModZb)

Sites `some 0, some 1, some 2, none` are `A, B, C, U`. `zbV d` is the product of the six
binary-label-free partial diagonals `D_{d_g}(S_g)`; contracting its `U` leg by `φ` gives a tensor
`zbT3 d φ` whose lean-apsp class dominates `shareClassC d φ`.
-/

namespace APSPResearch
namespace Modular

open Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

abbrev ZbSite := Option (Fin 3)

def zbSBC : Finset ZbSite := {some 1, some 2}
def zbSAB : Finset ZbSite := {some 0, some 1}
def zbSAC : Finset ZbSite := {some 0, some 2}
def zbSACU : Finset ZbSite := {some 0, some 2, none}
def zbSABU : Finset ZbSite := {some 0, some 1, none}
def zbSCU : Finset ZbSite := {some 2, none}

noncomputable abbrev zbM (S : Finset ZbSite) (n : ℕ) : Raw.{0} ZbSite ℂ :=
  Raw.maskDiagonal ℂ S (Fin n)

/-- The six-group sharing tensor on `A, B, C, U`. -/
noncomputable def zbV (d : ShareDims) : Raw.{0} ZbSite ℂ :=
  (((((zbM zbSBC d.BC).mul (zbM zbSAB d.AB)).mul (zbM zbSAC d.AC)).mul
    (zbM zbSACU d.ACU)).mul (zbM zbSABU d.ABU)).mul (zbM zbSCU d.CU)

/-- A point of the six mask legs at one site, from the six labels. -/
def zbEnc (j : ZbSite) {d : ShareDims} (bc : Fin d.BC) (ab : Fin d.AB) (ac : Fin d.AC)
    (acu : Fin d.ACU) (abu : Fin d.ABU) (cu : Fin d.CU) : (zbV d).Leg j :=
  (((((fun _ => bc, fun _ => ab), fun _ => ac), fun _ => acu), fun _ => abu), fun _ => cu)

theorem zbM_coeff_const (S : Finset ZbSite) {n : ℕ} {i₀ : ZbSite} (hi₀ : i₀ ∈ S)
    (g : ZbSite → Fin n) :
    (zbM S n).coeff (fun i _ => g i) = if ∀ i ∈ S, g i = g i₀ then 1 else 0 := by
  rw [Raw.maskDiagonal_coeff_at S hi₀]
  by_cases h : ∀ i ∈ S, g i = g i₀
  · rw [if_pos (fun i hi => h i hi), if_pos h]
  · rw [if_neg (fun h' => h fun i hi => h' i hi), if_neg h]

/-- The coefficient of `zbV` at six-label points given site by site. -/
theorem zbV_coeff (d : ShareDims) (bc : ZbSite → Fin d.BC) (ab : ZbSite → Fin d.AB)
    (ac : ZbSite → Fin d.AC) (acu : ZbSite → Fin d.ACU) (abu : ZbSite → Fin d.ABU)
    (cu : ZbSite → Fin d.CU) :
    (zbV d).coeff (fun j => zbEnc j (bc j) (ab j) (ac j) (acu j) (abu j) (cu j)) =
      if bc (some 2) = bc (some 1) ∧ ab (some 1) = ab (some 0) ∧ ac (some 2) = ac (some 0) ∧
        (acu (some 2) = acu (some 0) ∧ acu none = acu (some 0)) ∧
        (abu (some 1) = abu (some 0) ∧ abu none = abu (some 0)) ∧ cu none = cu (some 2)
      then 1 else 0 := by
  change (zbM zbSBC d.BC).coeff (fun i _ => bc i) * (zbM zbSAB d.AB).coeff (fun i _ => ab i) *
    (zbM zbSAC d.AC).coeff (fun i _ => ac i) * (zbM zbSACU d.ACU).coeff (fun i _ => acu i) *
    (zbM zbSABU d.ABU).coeff (fun i _ => abu i) * (zbM zbSCU d.CU).coeff (fun i _ => cu i) = _
  rw [zbM_coeff_const zbSBC (i₀ := some 1) (by decide), zbM_coeff_const zbSAB (i₀ := some 0) (by decide),
    zbM_coeff_const zbSAC (i₀ := some 0) (by decide),
    zbM_coeff_const zbSACU (i₀ := some 0) (by decide),
    zbM_coeff_const zbSABU (i₀ := some 0) (by decide),
    zbM_coeff_const zbSCU (i₀ := some 2) (by decide)]
  simp only [zbSBC, zbSAB, zbSAC, zbSACU, zbSABU, zbSCU, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq, true_and]
  split_ifs <;> simp_all

section Contract
variable (d : ShareDims) (φ : d.LegU → ℚ) (hBC : 0 < d.BC) (hAB : 0 < d.AB) (hAC : 0 < d.AC)
  (hACU : 0 < d.ACU) (hABU : 0 < d.ABU) (hCU : 0 < d.CU)

/-- The `U`-leg encoding. -/
def zbEncU (u : d.LegU) : (zbV d).Leg none :=
  zbEnc none ⟨0, hBC⟩ ⟨0, hAB⟩ ⟨0, hAC⟩ u.1 u.2.1 u.2.2

/-- The functional `φ` on the `U` leg of `zbV`. -/
noncomputable def zbXi : (zbV d).Leg none → ℂ :=
  fun w => ∑ u : d.LegU, if w = zbEncU d hBC hAB hAC u then ((φ u : ℚ) : ℂ) else 0

/-- The contracted three-site tensor. -/
noncomputable def zbT3 : Raw.{0} (Fin 3) ℂ := (zbV d).contractNew (zbXi d φ hBC hAB hAC)

def zbEncA (a : d.LegA) : (zbV d).Leg (some 0) :=
  zbEnc (some 0) ⟨0, hBC⟩ a.1 a.2.1 a.2.2.1 a.2.2.2 ⟨0, hCU⟩
def zbEncB (b : d.LegB) : (zbV d).Leg (some 1) :=
  zbEnc (some 1) b.1 b.2.1 ⟨0, hAC⟩ ⟨0, hACU⟩ b.2.2 ⟨0, hCU⟩
def zbEncC (c : d.LegC) : (zbV d).Leg (some 2) :=
  zbEnc (some 2) c.1 ⟨0, hAB⟩ c.2.1 c.2.2.1 ⟨0, hABU⟩ c.2.2.2

theorem zbT3_coeff (a : d.LegA) (b : d.LegB) (c : d.LegC) :
    (zbT3 d φ hBC hAB hAC).coeff (zbPt (L := fun i => (zbV d).Leg (some i))
      (zbEncA d hBC hCU a) (zbEncB d hAC hACU hCU b) (zbEncC d hAB hABU c)) =
      ((shareTensor d φ a b c : ℚ) : ℂ) := by
  let bcF : ZbSite → Fin d.BC := fun j => match j with
    | some ⟨1, _⟩ => b.1 | some ⟨2, _⟩ => c.1 | _ => ⟨0, hBC⟩
  let abF : ZbSite → Fin d.AB := fun j => match j with
    | some ⟨0, _⟩ => a.1 | some ⟨1, _⟩ => b.2.1 | _ => ⟨0, hAB⟩
  let acF : ZbSite → Fin d.AC := fun j => match j with
    | some ⟨0, _⟩ => a.2.1 | some ⟨2, _⟩ => c.2.1 | _ => ⟨0, hAC⟩
  let acuF : d.LegU → ZbSite → Fin d.ACU := fun u j => match j with
    | some ⟨0, _⟩ => a.2.2.1 | some ⟨2, _⟩ => c.2.2.1 | some _ => ⟨0, hACU⟩ | none => u.1
  let abuF : d.LegU → ZbSite → Fin d.ABU := fun u j => match j with
    | some ⟨0, _⟩ => a.2.2.2 | some ⟨1, _⟩ => b.2.2 | some _ => ⟨0, hABU⟩ | none => u.2.1
  let cuF : d.LegU → ZbSite → Fin d.CU := fun u j => match j with
    | some ⟨2, _⟩ => c.2.2.2 | some _ => ⟨0, hCU⟩ | none => u.2.2
  have hpt : ∀ u : d.LegU, Equiv.piOptionEquivProd.symm (zbEncU d hBC hAB hAC u,
      zbPt (L := fun i => (zbV d).Leg (some i)) (zbEncA d hBC hCU a) (zbEncB d hAC hACU hCU b)
        (zbEncC d hAB hABU c)) =
      fun j => zbEnc j (bcF j) (abF j) (acF j) (acuF u j) (abuF u j) (cuF u j) := by
    intro u
    funext j
    match j with
    | none => rfl
    | some ⟨0, _⟩ => rfl
    | some ⟨1, _⟩ => rfl
    | some ⟨2, _⟩ => rfl
  change ∑ w, zbXi d φ hBC hAB hAC w * (zbV d).coeff (Equiv.piOptionEquivProd.symm (w,
    zbPt (L := fun i => (zbV d).Leg (some i)) (zbEncA d hBC hCU a) (zbEncB d hAC hACU hCU b)
        (zbEncC d hAB hABU c))) = _
  simp only [zbXi, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [hpt, zbV_coeff]
  have e1 : bcF (some 2) = c.1 := rfl
  have e2 : bcF (some 1) = b.1 := rfl
  have e3 : abF (some 1) = b.2.1 := rfl
  have e4 : abF (some 0) = a.1 := rfl
  have e5 : acF (some 2) = c.2.1 := rfl
  have e6 : acF (some 0) = a.2.1 := rfl
  have e7 : ∀ u, acuF u (some 2) = c.2.2.1 := fun _ => rfl
  have e8 : ∀ u, acuF u (some 0) = a.2.2.1 := fun _ => rfl
  have e9 : ∀ u, acuF u none = u.1 := fun _ => rfl
  have e10 : ∀ u, abuF u (some 1) = b.2.2 := fun _ => rfl
  have e11 : ∀ u, abuF u (some 0) = a.2.2.2 := fun _ => rfl
  have e12 : ∀ u, abuF u none = u.2.1 := fun _ => rfl
  have e13 : ∀ u, cuF u none = u.2.2 := fun _ => rfl
  have e14 : ∀ u, cuF u (some 2) = c.2.2.2 := fun _ => rfl
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
  clear_value bcF abF acF acuF abuF cuF
  unfold shareTensor
  rw [Finset.sum_eq_single (a.2.2.1, a.2.2.2, c.2.2.2)]
  · by_cases hs : a.1 = b.2.1 ∧ a.2.1 = c.2.1 ∧ b.1 = c.1 ∧ a.2.2.1 = c.2.2.1 ∧ a.2.2.2 = b.2.2
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hs
      simp [h1, h2, h3, h4, h5]
    · rw [ite_eq_right_iff.mpr, ite_eq_right_iff.mpr] <;> [skip; (intro h; exact absurd h hs); skip]
      · simp
      · intro h
        exact absurd ⟨h.2.1.symm, h.2.2.1.symm, h.1.symm, h.2.2.2.1.1.symm, h.2.2.2.2.1.1.symm⟩ hs
  · intro u _ hu
    rw [ite_eq_right_iff.mpr, mul_zero]
    intro h
    exact (hu (Prod.ext h.2.2.2.1.2 (Prod.ext h.2.2.2.2.1.2 h.2.2.2.2.2))).elim
  · simp

end Contract

end Modular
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


/-!
# The spectral link field of `ZhouPlacement` (ModZb)

`ZbReal.bound`: at the realized space, for every auxiliary site `U` and functional `φ`,
`f (shareClassC d φ) ≤ ∏_g d_g ^ h(S_g)`. Chain: `shareClassC ≤ Ψ(zbT3)`; `log₂ f Ψ(zbT3)` is the
price of `zbT3` at `A,B,C`, which equals the price of its trivial padding at `A,B,C,U`
(one spectral point `ψ` on `Option (Fin 3)`), which is at most the price of the uncontracted
`zbV` (a restriction), which is the sum of the six partial-diagonal prices `h(S_g)·log₂ d_g`.
-/

namespace APSPResearch
namespace Modular

open Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

theorem zb_mul_ne_zero {I K : Type} [Fintype I] [Field K] {X Y : Raw.{0} I K}
    (hX : X.coeff ≠ 0) (hY : Y.coeff ≠ 0) : (X.mul Y).coeff ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hX
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hY
  intro h
  have := congrFun h (fun i => (x i, y i))
  exact mul_ne_zero hx hy this

theorem zb_shareClassC_le (d : ShareDims) (φ : d.LegU → ℚ) (hBC : 0 < d.BC) (hAB : 0 < d.AB)
    (hAC : 0 < d.AC) (hACU : 0 < d.ACU) (hABU : 0 < d.ABU) (hCU : 0 < d.CU) :
    shareClassC d φ ≤ zbPsi (ofRaw (zbT3 d φ hBC hAB hAC)) := by
  rw [zbPsi_ofRaw]
  apply (FiniteTensorClass.mk_le_mk _ _).2
  change FiniteTensorRestriction (zbTri (zbT3 d φ hBC hAB hAC)).coeff
    (fun a b c => ((shareTensor d φ a b c : ℚ) : ℂ))
  have h := finiteTensor_restrict_reindex_scale (zbTri (zbT3 d φ hBC hAB hAC)).coeff
    (zbEncA d hBC hCU) (zbEncB d hAC hACU hCU) (zbEncC d hAB hABU) (fun _ => (1 : ℂ))
    (fun _ => 1) (fun _ => 1)
  convert h using 1
  funext a b c
  rw [mul_one, mul_one, mul_one]
  exact (zbT3_coeff d φ hBC hAB hAC hACU hABU hCU a b c).symm

theorem zbM_ne_zero (S : Finset ZbSite) (n : ℕ) (hS : S.Nonempty) (hn : 0 < n) :
    (zbM S n).coeff ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Raw.maskDiagonal_ne_zero S hS (Fin n)

theorem zbS_nonempty : zbSBC.Nonempty ∧ zbSAB.Nonempty ∧ zbSAC.Nonempty ∧ zbSACU.Nonempty ∧
    zbSABU.Nonempty ∧ zbSCU.Nonempty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Finset.insert_nonempty _ _

/-- Price of the six-group product at one spectral point. -/
theorem zbV_price (d : ShareDims) (hBC : 0 < d.BC) (hAB : 0 < d.AB) (hAC : 0 < d.AC)
    (hACU : 0 < d.ACU) (hABU : 0 < d.ABU) (hCU : 0 < d.CU)
    (ψ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} ZbSite ℂ → _ → Prop)) (c : ℝ) :
    rawLogPrice ψ c (zbV d) =
      maskDiagonalPrice ψ c zbSBC * Real.logb 2 d.BC +
      maskDiagonalPrice ψ c zbSAB * Real.logb 2 d.AB +
      maskDiagonalPrice ψ c zbSAC * Real.logb 2 d.AC +
      maskDiagonalPrice ψ c zbSACU * Real.logb 2 d.ACU +
      maskDiagonalPrice ψ c zbSABU * Real.logb 2 d.ABU +
      maskDiagonalPrice ψ c zbSCU * Real.logb 2 d.CU := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := zbS_nonempty
  have m1 := zbM_ne_zero _ _ n1 hBC
  have m2 := zbM_ne_zero _ _ n2 hAB
  have m3 := zbM_ne_zero _ _ n3 hAC
  have m4 := zbM_ne_zero _ _ n4 hACU
  have m5 := zbM_ne_zero _ _ n5 hABU
  have m6 := zbM_ne_zero _ _ n6 hCU
  have p12 := zb_mul_ne_zero m1 m2
  have p13 := zb_mul_ne_zero p12 m3
  have p14 := zb_mul_ne_zero p13 m4
  have p15 := zb_mul_ne_zero p14 m5
  unfold zbV
  rw [rawLogPrice_mul ψ c _ _ p15 m6, rawLogPrice_mul ψ c _ _ p14 m5,
    rawLogPrice_mul ψ c _ _ p13 m4, rawLogPrice_mul ψ c _ _ p12 m3,
    rawLogPrice_mul ψ c _ _ m1 m2]
  simp only [zbM]
  rw [rawLogPrice_maskDiagonal ψ c _ n1 hBC, rawLogPrice_maskDiagonal ψ c _ n2 hAB,
    rawLogPrice_maskDiagonal ψ c _ n3 hAC, rawLogPrice_maskDiagonal ψ c _ n4 hACU,
    rawLogPrice_maskDiagonal ψ c _ n5 hABU, rawLogPrice_maskDiagonal ψ c _ n6 hCU]

theorem zb_rpow_eq (n : ℕ) (hn : 0 < n) (h : ℝ) :
    (n : ℝ) ^ h = (2 : ℝ) ^ (h * Real.logb 2 n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hn']
  rw [← Real.rpow_mul (by norm_num), mul_comm]

namespace ZbReal

variable {f : FiniteTensorClass ℂ →+* ℝ} (R : ZbReal f)

theorem sites_not_all_eq : ∃ i j : ZbSite, (fun o : ZbSite => o.elim (R.p 0) R.p) i ≠
    (fun o : ZbSite => o.elim (R.p 0) R.p) j := by
  by_contra! hall
  have h1 : R.p 1 = R.p 0 := hall (some 1) (some 0)
  have h2 : R.p 2 = R.p 0 := hall (some 2) (some 0)
  have := R.h_sites
  rw [h1, h2, Finset.insert_eq_of_mem (by simp), Finset.insert_eq_of_mem (by simp), R.h_single] at this
  norm_num at this

/-- **The spectral link** at the realized placement. -/
theorem bound (hf : Monotone f) (U : R.Y) (d : ShareDims) (φ : d.LegU → ℚ)
    (hBC : 1 ≤ d.BC) (hAB : 1 ≤ d.AB) (hAC : 1 ≤ d.AC) (hACU : 1 ≤ d.ACU) (hABU : 1 ≤ d.ABU)
    (hCU : 1 ≤ d.CU) :
    f (shareClassC d φ) ≤
      (d.BC : ℝ) ^ R.h {R.p 1, R.p 2} * (d.AB : ℝ) ^ R.h {R.p 0, R.p 1} *
        (d.AC : ℝ) ^ R.h {R.p 0, R.p 2} * (d.ACU : ℝ) ^ R.h {R.p 0, R.p 2, U} *
        (d.ABU : ℝ) ^ R.h {R.p 0, R.p 1, U} * (d.CU : ℝ) ^ R.h {R.p 2, U} := by
  let x4 : ZbSite → R.Y := fun o => o.elim U R.p
  have hx : ∃ i j, x4 i ≠ x4 j := by
    obtain ⟨i, j, hij⟩ := R.sites_not_all_eq
    by_contra! hall
    apply hij
    have hs : ∀ k : Fin 3, x4 (some k) = R.p k := fun _ => rfl
    have key : ∀ k : Fin 3, R.p k = R.p 0 := fun k => by rw [← hs, ← hs]; exact hall _ _
    rcases i with _ | i <;> rcases j with _ | j <;> simp [key]
  obtain ⟨ψ, c, hc, hψ⟩ := zb_point_of_map R.Q x4 hx
  let T3 := zbT3 d φ hBC hAB hAC
  have hmask : ∀ S : Finset ZbSite, S.Nonempty →
      maskDiagonalPrice ψ c S = R.h (S.image x4) := fun S hS =>
    zb_mask_price R.Q x4 ψ c hψ S hS
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := zbS_nonempty
  have i1 : zbSBC.image x4 = {R.p 1, R.p 2} := by simp [zbSBC, x4]
  have i2 : zbSAB.image x4 = {R.p 0, R.p 1} := by simp [zbSAB, x4]
  have i3 : zbSAC.image x4 = {R.p 0, R.p 2} := by simp [zbSAC, x4]
  have i4 : zbSACU.image x4 = {R.p 0, R.p 2, U} := by simp [zbSACU, x4]
  have i5 : zbSABU.image x4 = {R.p 0, R.p 1, U} := by simp [zbSABU, x4]
  have i6 : zbSCU.image x4 = {R.p 2, U} := by simp [zbSCU, x4]
  have hlog : Real.logb 2 (f (zbPsi (ofRaw T3))) ≤
      R.h {R.p 1, R.p 2} * Real.logb 2 d.BC + R.h {R.p 0, R.p 1} * Real.logb 2 d.AB +
      R.h {R.p 0, R.p 2} * Real.logb 2 d.AC + R.h {R.p 0, R.p 2, U} * Real.logb 2 d.ACU +
      R.h {R.p 0, R.p 1, U} * Real.logb 2 d.ABU + R.h {R.p 2, U} * Real.logb 2 d.CU := by
    rw [← R.price T3]
    rw [show R.Q.price T3 R.p = R.Q.price T3 (x4 ∘ some) from rfl, R.Q.group, hψ]
    have he : rawLogPrice ψ c (T3.group some) = rawLogPrice ψ c T3.embedOld := by
      unfold rawLogPrice; rw [ofRaw_embedOld_eq_group_some]
    rw [he]
    refine (rawLogPrice_mono ψ hc (zb_contract_restricts _ _)).trans (le_of_eq ?_)
    rw [zbV_price d hBC hAB hAC hACU hABU hCU ψ c, hmask _ n1, hmask _ n2, hmask _ n3,
      hmask _ n4, hmask _ n5, hmask _ n6, i1, i2, i3, i4, i5, i6]
  have hle : f (shareClassC d φ) ≤ f (zbPsi (ofRaw T3)) :=
    hf (zb_shareClassC_le d φ hBC hAB hAC hACU hABU hCU)
  have hRHS : (d.BC : ℝ) ^ R.h {R.p 1, R.p 2} * (d.AB : ℝ) ^ R.h {R.p 0, R.p 1} *
        (d.AC : ℝ) ^ R.h {R.p 0, R.p 2} * (d.ACU : ℝ) ^ R.h {R.p 0, R.p 2, U} *
        (d.ABU : ℝ) ^ R.h {R.p 0, R.p 1, U} * (d.CU : ℝ) ^ R.h {R.p 2, U} =
      (2 : ℝ) ^ (R.h {R.p 1, R.p 2} * Real.logb 2 d.BC + R.h {R.p 0, R.p 1} * Real.logb 2 d.AB +
      R.h {R.p 0, R.p 2} * Real.logb 2 d.AC + R.h {R.p 0, R.p 2, U} * Real.logb 2 d.ACU +
      R.h {R.p 0, R.p 1, U} * Real.logb 2 d.ABU + R.h {R.p 2, U} * Real.logb 2 d.CU) := by
    rw [zb_rpow_eq _ hBC, zb_rpow_eq _ hAB, zb_rpow_eq _ hAC, zb_rpow_eq _ hACU,
      zb_rpow_eq _ hABU, zb_rpow_eq _ hCU]
    simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [hRHS]
  have hF0 := zb_f_nonneg f hf (zbPsi (ofRaw T3))
  rcases hF0.eq_or_lt with hF | hF
  · rw [← hF] at hle
    exact hle.trans (Real.rpow_nonneg (by norm_num) _)
  · refine hle.trans ?_
    calc f (zbPsi (ofRaw T3)) = (2 : ℝ) ^ Real.logb 2 (f (zbPsi (ofRaw T3))) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hF).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog

end ZbReal

end Modular
end APSPResearch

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


/-!
# Copositivity at the three sites (ModZb)

At the three realized sites, `4(π_Aπ_B d_AB + π_Aπ_C d_AC + π_Bπ_C d_BC) ≤ (π_A+π_B+π_C)²`.
This is the Uznański curve `convolutionCharacter_selector_curve` (RectangularCurve) applied to
the character of `f` with its legs permuted so that the weights increase along the legs,
plus the identity `curve(a₀a₁, a₀a₂, a₁a₂) ≤ (a₀+a₁+a₂)²/4` for `a₀ ≥ a₁ ≥ a₂ > 0`.
-/

namespace APSPResearch
namespace Modular

open Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

theorem zb_curve_le (a₀ a₁ a₂ : ℝ) (h01 : a₁ ≤ a₀) (h12 : a₂ ≤ a₁) (h2 : 0 < a₂) :
    rectangularCurve (a₀ * a₁) (a₀ * a₂) (a₁ * a₂) ≤ (a₀ + a₁ + a₂) ^ 2 / 4 := by
  have h1 : 0 < a₁ := h2.trans_le h12
  have h0 : 0 < a₀ := h1.trans_le h01
  unfold rectangularCurve
  have hkey : (a₀ * a₁ + a₀ * a₂) * (a₁ * a₂) - a₀ * a₁ * (a₀ * a₂) =
      a₀ * a₁ * a₂ * (a₁ + a₂ - a₀) := by ring
  rw [hkey]
  have hpos : 0 < 4 * (a₀ * a₁) * (a₀ * a₂) * (a₁ * a₂) := by positivity
  rcases le_total (a₀ * a₁ * a₂ * (a₁ + a₂ - a₀)) 0 with hn | hp
  · rw [max_eq_left hn]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
    nlinarith [sq_nonneg (a₀ - a₁ - a₂)]
  · rw [max_eq_right hp]
    have : (a₀ * a₁ * a₂ * (a₁ + a₂ - a₀)) ^ 2 / (4 * (a₀ * a₁) * (a₀ * a₂) * (a₁ * a₂)) =
        (a₁ + a₂ - a₀) ^ 2 / 4 := by
      field_simp
    rw [this]
    nlinarith

/-- The three pair tensors (sites `{B,C}`, `{A,C}`, `{A,B}`). -/
def zbP23 : Unit → Fin 2 → Fin 2 → ℂ := fun _ y z => if y = z then 1 else 0
def zbP13 : Fin 2 → Unit → Fin 2 → ℂ := fun x _ z => if x = z then 1 else 0
def zbP12 : Fin 2 → Fin 2 → Unit → ℂ := fun x y _ => if x = y then 1 else 0

/-- A mask leg at a site in the mask is the label. -/
def zbInEquiv {S : Finset (Fin 3)} {k : Fin 3} (hk : k ∈ S) : MaskLeg S (Fin 2) k ≃ Fin 2 where
  toFun g := g hk
  invFun a := fun _ => a
  left_inv _ := rfl
  right_inv _ := rfl

/-- A mask leg off the mask is trivial. -/
def zbOutEquiv {S : Finset (Fin 3)} {k : Fin 3} (hk : k ∉ S) : MaskLeg S (Fin 2) k ≃ Unit where
  toFun _ := ()
  invFun _ := fun h => absurd h hk
  left_inv _ := funext fun h => absurd h hk
  right_inv _ := rfl

theorem zb_mask_coeff_pair {S : Finset (Fin 3)} {i j : Fin 3} (hS : S = {i, j}) (x : ∀ k, MaskLeg S (Fin 2) k)
    (hi : i ∈ S) (hj : j ∈ S) :
    (Raw.maskDiagonal ℂ S (Fin 2)).coeff x = if x i hi = x j hj then 1 else 0 := by
  rw [Raw.maskDiagonal_coeff_at S hi]
  subst hS
  by_cases h : x i hi = x j hj
  · rw [if_pos (fun k hk => ?_), if_pos h]
    rcases Finset.mem_insert.1 hk with rfl | hk'
    · rfl
    · rw [Finset.mem_singleton] at hk'; subst hk'; exact h.symm
  · rw [if_neg (fun h' => h (h' j hj).symm), if_neg h]

theorem zb_class_P23 :
    zbPsi (ofRaw (Raw.maskDiagonal ℂ ({1, 2} : Finset (Fin 3)) (Fin 2))) =
      (FiniteTensor.ofCoefficients zbP23).toClass := by
  rw [zbPsi_ofRaw]
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex _ (FiniteTensor.ofCoefficients zbP23)
    (zbOutEquiv (S := {1, 2}) (k := 0) (by decide)) (zbInEquiv (S := {1, 2}) (k := 1) (by decide))
    (zbInEquiv (S := {1, 2}) (k := 2) (by decide))
  intro x y z
  change (Raw.maskDiagonal ℂ ({1, 2} : Finset (Fin 3)) (Fin 2)).coeff (zbPt x y z) =
    zbP23 () (y (by decide)) (z (by decide))
  refine (zb_mask_coeff_pair (S := {1, 2}) rfl (zbPt (L := MaskLeg ({1, 2} : Finset (Fin 3)) (Fin 2)) x y z)
    (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))
    (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))).trans ?_
  unfold zbP23
  split_ifs <;> first | rfl | (exfalso; rename_i a b; exact b a) | (exfalso; rename_i a b; exact a b)

theorem zb_class_P13 :
    zbPsi (ofRaw (Raw.maskDiagonal ℂ ({0, 2} : Finset (Fin 3)) (Fin 2))) =
      (FiniteTensor.ofCoefficients zbP13).toClass := by
  rw [zbPsi_ofRaw]
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex _ (FiniteTensor.ofCoefficients zbP13)
    (zbInEquiv (S := {0, 2}) (k := 0) (by decide)) (zbOutEquiv (S := {0, 2}) (k := 1) (by decide))
    (zbInEquiv (S := {0, 2}) (k := 2) (by decide))
  intro x y z
  change (Raw.maskDiagonal ℂ ({0, 2} : Finset (Fin 3)) (Fin 2)).coeff (zbPt x y z) =
    zbP13 (x (by decide)) () (z (by decide))
  refine (zb_mask_coeff_pair (S := {0, 2}) rfl (zbPt (L := MaskLeg ({0, 2} : Finset (Fin 3)) (Fin 2)) x y z)
    (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))
    (by decide : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))).trans ?_
  unfold zbP13
  split_ifs <;> first | rfl | (exfalso; rename_i a b; exact b a) | (exfalso; rename_i a b; exact a b)

theorem zb_class_P12 :
    zbPsi (ofRaw (Raw.maskDiagonal ℂ ({0, 1} : Finset (Fin 3)) (Fin 2))) =
      (FiniteTensor.ofCoefficients zbP12).toClass := by
  rw [zbPsi_ofRaw]
  apply FiniteTensor.toClass_eq
  apply FiniteTensor.mutualRestriction_of_reindex _ (FiniteTensor.ofCoefficients zbP12)
    (zbInEquiv (S := {0, 1}) (k := 0) (by decide)) (zbInEquiv (S := {0, 1}) (k := 1) (by decide))
    (zbOutEquiv (S := {0, 1}) (k := 2) (by decide))
  intro x y z
  change (Raw.maskDiagonal ℂ ({0, 1} : Finset (Fin 3)) (Fin 2)).coeff (zbPt x y z) =
    zbP12 (x (by decide)) (y (by decide)) ()
  refine (zb_mask_coeff_pair (S := {0, 1}) rfl (zbPt (L := MaskLeg ({0, 1} : Finset (Fin 3)) (Fin 2)) x y z)
    (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))
    (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))).trans ?_
  unfold zbP12
  split_ifs <;> first | rfl | (exfalso; rename_i a b; exact b a) | (exfalso; rename_i a b; exact a b)

section Values
variable (f : FiniteTensorClass ℂ →+* ℝ) (hf : Monotone f)

theorem zbv_a (hf : Monotone f) : (FiniteTensorCharacter.ofSemiringHom f hf).value
    (fun a b c => finiteDotTensor ℂ 2 a b c) = f (FiniteTensor.ofCoefficients zbP23).toClass := rfl
theorem zbv_b (hf : Monotone f) : (FiniteTensorCharacter.ofSemiringHom f hf).value
    (fun a b c => finiteDotTensor ℂ 2 b a c) = f (FiniteTensor.ofCoefficients zbP13).toClass := rfl
theorem zbv_c (hf : Monotone f) : (FiniteTensorCharacter.ofSemiringHom f hf).value
    (fun a b c => finiteDotTensor ℂ 2 c a b) = f (FiniteTensor.ofCoefficients zbP12).toClass := rfl

theorem zbv_a' (hf : Monotone f) : (FiniteTensorCharacter.ofSemiringHom f hf).value
    (fun a b c => finiteDotTensor ℂ 2 a c b) = f (FiniteTensor.ofCoefficients zbP23).toClass := by
  show f _ = f _
  congr 1
  apply FiniteTensor.toClass_eq
  exact FiniteTensor.mutualRestriction_of_reindex (FiniteTensor.ofCoefficients (fun a b c => finiteDotTensor ℂ 2 a c b))
    (FiniteTensor.ofCoefficients zbP23) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (by
    intro x y z
    change finiteDotTensor ℂ 2 x z y = zbP23 x y z
    unfold finiteDotTensor zbP23
    split_ifs <;> first | rfl | (exfalso; rename_i h1 h2; first | (subst h1; exact h2 rfl) | (subst h2; exact h1 rfl)))
theorem zbv_b' (hf : Monotone f) : (FiniteTensorCharacter.ofSemiringHom f hf).value
    (fun a b c => finiteDotTensor ℂ 2 b c a) = f (FiniteTensor.ofCoefficients zbP13).toClass := by
  show f _ = f _
  congr 1
  apply FiniteTensor.toClass_eq
  exact FiniteTensor.mutualRestriction_of_reindex (FiniteTensor.ofCoefficients (fun a b c => finiteDotTensor ℂ 2 b c a))
    (FiniteTensor.ofCoefficients zbP13) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (by
    intro x y z
    change finiteDotTensor ℂ 2 y z x = zbP13 x y z
    unfold finiteDotTensor zbP13
    split_ifs <;> first | rfl | (exfalso; rename_i h1 h2; first | (subst h1; exact h2 rfl) | (subst h2; exact h1 rfl)))
theorem zbv_c' (hf : Monotone f) : (FiniteTensorCharacter.ofSemiringHom f hf).value
    (fun a b c => finiteDotTensor ℂ 2 c b a) = f (FiniteTensor.ofCoefficients zbP12).toClass := by
  show f _ = f _
  congr 1
  apply FiniteTensor.toClass_eq
  exact FiniteTensor.mutualRestriction_of_reindex (FiniteTensor.ofCoefficients (fun a b c => finiteDotTensor ℂ 2 c b a))
    (FiniteTensor.ofCoefficients zbP12) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (by
    intro x y z
    change finiteDotTensor ℂ 2 z y x = zbP12 x y z
    unfold finiteDotTensor zbP12
    split_ifs <;> first | rfl | (exfalso; rename_i h1 h2; first | (subst h1; exact h2 rfl) | (subst h2; exact h1 rfl)))

theorem zbv_a0 (hf : Monotone f) : (FiniteTensorCharacter.ofSemiringHom f hf).value
    (finiteDotTensor ℂ 2) = f (FiniteTensor.ofCoefficients zbP23).toClass := rfl

end Values

namespace ZbReal

variable {f : FiniteTensorClass ℂ →+* ℝ} (R : ZbReal f) (hf : Monotone f)
include hf

theorem pair_dist (S : Finset (Fin 3)) (i j : Fin 3) (hS : S = {i, j}) :
    dist (R.p i) (R.p j) = Real.logb 2 (f (zbPsi (ofRaw (Raw.maskDiagonal ℂ S (Fin 2))))) := by
  rw [← R.h_pair]
  have hψ : ∀ T : Raw.{0} (Fin 3) ℂ, R.Q.price T R.p = rawLogPrice (zbPoint f hf) 1 T := by
    intro T; rw [R.price, rawLogPrice, one_mul, zbPoint_val]
  have := zb_mask_price R.Q R.p (zbPoint f hf) 1 hψ S (by rw [hS]; exact Finset.insert_nonempty _ _)
  rw [rawLogPrice, one_mul, zbPoint_val] at this
  rw [this]
  unfold h
  subst hS
  simp

theorem dist_BC : dist (R.p 1) (R.p 2) =
    Real.logb 2 (f (FiniteTensor.ofCoefficients zbP23).toClass) := by
  rw [R.pair_dist hf {1, 2} 1 2 rfl, zb_class_P23]

theorem dist_AC : dist (R.p 0) (R.p 2) =
    Real.logb 2 (f (FiniteTensor.ofCoefficients zbP13).toClass) := by
  rw [R.pair_dist hf {0, 2} 0 2 rfl, zb_class_P13]

theorem dist_AB : dist (R.p 0) (R.p 1) =
    Real.logb 2 (f (FiniteTensor.ofCoefficients zbP12).toClass) := by
  rw [R.pair_dist hf {0, 1} 0 1 rfl, zb_class_P12]

end ZbReal

/-- One ordering of the weights. -/
theorem zb_copos_case (u₁ u₂ u₃ dp dq dr : ℝ) (h0 : 0 ≤ u₁) (h12 : u₁ ≤ u₂) (h23 : u₂ ≤ u₃)
    (hp1 : dp ≤ 1) (hp0 : 0 ≤ dp)
    (C : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x * dp + y * dq + z * dr ≤ rectangularCurve x y z) :
    4 * (u₂ * u₃ * dp + u₁ * u₃ * dq + u₁ * u₂ * dr) ≤ (u₁ + u₂ + u₃) ^ 2 := by
  rcases h0.eq_or_lt with h | h
  · subst h
    have : u₂ * u₃ * dp ≤ u₂ * u₃ := by
      have : 0 ≤ u₂ * u₃ := mul_nonneg h12 (h12.trans h23)
      nlinarith
    nlinarith [sq_nonneg (u₂ - u₃)]
  · have hc := C (u₂ * u₃) (u₁ * u₃) (u₁ * u₂) (mul_pos h (h.trans_le h12))
      (mul_le_mul_of_nonneg_left h23 h.le) (mul_le_mul_of_nonneg_right h12 (by linarith))
    have hk := zb_curve_le u₃ u₂ u₁ h23 h12 h
    rw [show u₃ * u₂ = u₂ * u₃ by ring, show u₃ * u₁ = u₁ * u₃ by ring,
      show u₂ * u₁ = u₁ * u₂ by ring] at hk
    nlinarith

namespace ZbReal

variable {f : FiniteTensorClass ℂ →+* ℝ} (R : ZbReal f)

theorem dist_le_one (i j : Fin 3) : dist (R.p i) (R.p j) ≤ 1 := by
  rw [← R.h_pair, ← R.h_sites]
  apply R.h_mono
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
  rcases hy with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp

/-- **Copositivity at the three sites.** -/
theorem copos (hf : Monotone f) (π : Fin 3 → ℝ) (hπ : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1) :
    2 * ∑ i, ∑ j, π i * π j * dist (![R.p 0, R.p 1, R.p 2] i) (![R.p 0, R.p 1, R.p 2] j) ≤
      R.h {R.p 0, R.p 1, R.p 2} := by
  rw [R.h_sites]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dist_self, mul_zero, add_zero, zero_add] at hs ⊢
  rw [dist_comm (R.p 1) (R.p 0), dist_comm (R.p 2) (R.p 0), dist_comm (R.p 2) (R.p 1)]
  set a := dist (R.p 0) (R.p 2) with ha
  set b := dist (R.p 0) (R.p 1) with hb
  set c := dist (R.p 1) (R.p 2) with hc
  have ha1 := R.dist_le_one 0 2
  have hb1 := R.dist_le_one 0 1
  have hc1 := R.dist_le_one 1 2
  have ha0 : 0 ≤ a := dist_nonneg
  have hb0 : 0 ≤ b := dist_nonneg
  have hc0 : 0 ≤ c := dist_nonneg
  have hu := FiniteTensorCharacter.ofSemiringHom_normalized f hf
  have ea : a = Real.logb 2 (f (FiniteTensor.ofCoefficients zbP13).toClass) := R.dist_AC hf
  have eb : b = Real.logb 2 (f (FiniteTensor.ofCoefficients zbP12).toClass) := R.dist_AB hf
  have ec : c = Real.logb 2 (f (FiniteTensor.ofCoefficients zbP23).toClass) := R.dist_BC hf
  have C1 : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x * c + y * a + z * b ≤ rectangularCurve x y z := by
    intro x y z hz hzy hyx; rw [ea, eb, ec]
    have hh := convolutionCharacter_selector_curve (FiniteTensorCharacter.ofSemiringHom f hf) hu x y z hz hzy hyx
    simp only [FiniteTensorCharacter.swapFirst, FiniteTensorCharacter.swapLast, zbv_a, zbv_b,
      zbv_c, zbv_a', zbv_b', zbv_c', zbv_a0] at hh
    simp only [Real.logb]; linarith
  have C2 : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x * a + y * c + z * b ≤ rectangularCurve x y z := by
    intro x y z hz hzy hyx; rw [ea, eb, ec]
    have hh := convolutionCharacter_selector_curve (FiniteTensorCharacter.ofSemiringHom f hf).swapFirst hu x y z hz hzy hyx
    simp only [FiniteTensorCharacter.swapFirst, FiniteTensorCharacter.swapLast, zbv_a, zbv_b,
      zbv_c, zbv_a', zbv_b', zbv_c', zbv_a0] at hh
    simp only [Real.logb]; linarith
  have C3 : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x * c + y * b + z * a ≤ rectangularCurve x y z := by
    intro x y z hz hzy hyx; rw [ea, eb, ec]
    have hh := convolutionCharacter_selector_curve (FiniteTensorCharacter.ofSemiringHom f hf).swapLast hu x y z hz hzy hyx
    simp only [FiniteTensorCharacter.swapFirst, FiniteTensorCharacter.swapLast, zbv_a, zbv_b,
      zbv_c, zbv_a', zbv_b', zbv_c', zbv_a0] at hh
    simp only [Real.logb]; linarith
  have C4 : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x * a + y * b + z * c ≤ rectangularCurve x y z := by
    intro x y z hz hzy hyx; rw [ea, eb, ec]
    have hh := convolutionCharacter_selector_curve (FiniteTensorCharacter.ofSemiringHom f hf).swapFirst.swapLast hu x y z hz hzy hyx
    simp only [FiniteTensorCharacter.swapFirst, FiniteTensorCharacter.swapLast, zbv_a, zbv_b,
      zbv_c, zbv_a', zbv_b', zbv_c', zbv_a0] at hh
    simp only [Real.logb]; linarith
  have C5 : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x * b + y * c + z * a ≤ rectangularCurve x y z := by
    intro x y z hz hzy hyx; rw [ea, eb, ec]
    have hh := convolutionCharacter_selector_curve (FiniteTensorCharacter.ofSemiringHom f hf).swapLast.swapFirst hu x y z hz hzy hyx
    simp only [FiniteTensorCharacter.swapFirst, FiniteTensorCharacter.swapLast, zbv_a, zbv_b,
      zbv_c, zbv_a', zbv_b', zbv_c', zbv_a0] at hh
    simp only [Real.logb]; linarith
  have C6 : ∀ x y z : ℝ, 0 < z → z ≤ y → y ≤ x → x * b + y * a + z * c ≤ rectangularCurve x y z := by
    intro x y z hz hzy hyx; rw [ea, eb, ec]
    have hh := convolutionCharacter_selector_curve (FiniteTensorCharacter.ofSemiringHom f hf).swapFirst.swapLast.swapFirst hu x y z hz hzy hyx
    simp only [FiniteTensorCharacter.swapFirst, FiniteTensorCharacter.swapLast, zbv_a, zbv_b,
      zbv_c, zbv_a', zbv_b', zbv_c', zbv_a0] at hh
    simp only [Real.logb]; linarith
  have h0 := hπ 0
  have h1 := hπ 1
  have h2 := hπ 2
  have key : 4 * (π 0 * π 1 * b + π 0 * π 2 * a + π 1 * π 2 * c) ≤ (π 0 + π 1 + π 2) ^ 2 := by
    rcases le_total (π 0) (π 1) with h01 | h01 <;> rcases le_total (π 1) (π 2) with h12 | h12 <;>
      rcases le_total (π 0) (π 2) with h02 | h02
    · have := zb_copos_case (π 0) (π 1) (π 2) c a b h0 h01 h12 hc1 hc0 C1; nlinarith
    · have := zb_copos_case (π 0) (π 1) (π 2) c a b h0 h01 h12 hc1 hc0 C1; nlinarith
    · have := zb_copos_case (π 0) (π 2) (π 1) c b a h0 h02 h12 hc1 hc0 C3; nlinarith
    · have := zb_copos_case (π 2) (π 0) (π 1) b c a h2 h02 h01 hb1 hb0 C5; nlinarith
    · have := zb_copos_case (π 1) (π 0) (π 2) a c b h1 h01 h02 ha1 ha0 C2; nlinarith
    · have := zb_copos_case (π 1) (π 2) (π 0) a b c h1 h12 h02 ha1 ha0 C4; nlinarith
    · have := zb_copos_case (π 2) (π 1) (π 0) b a c h2 h12 h01 hb1 hb0 C6; nlinarith
    · have := zb_copos_case (π 2) (π 1) (π 0) b a c h2 h12 h01 hb1 hb0 C6; nlinarith
  rw [hs] at key
  nlinarith

end ZbReal

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# R2b: the Zhou realization (ModZb)

`zhou_realization_done`: every monotone ring homomorphism `f` on complex tensor classes has a
Zhou placement. The placement is OpenAI's geodesic realization (`realize_finite_point_geodesic`)
of the spectral point `zbPoint f hf` (ModZbPsi/ModZbReal), with `A, B, C` the three realized
sites, `h` the diagonal price, copositivity from the Uznański curve (ModZbCopos) and the spectral
link from the six-group mask product (ModZbShare/ModZbLink).

**ModZb status (2026-12-14).**
- Proved, axiom-clean: `zhou_realization_done` here and `modCat0_barycenter_done` (ModZbBary).
  Every step down to it is
  proved (ModZbParts, ModZbVar, ModZbFirstVar, ModZbChord, ModZbSector).
-/

namespace APSPResearch
namespace Modular

theorem zhou_realization_done : stub_pi% @zhou_realization.stmt := by
  intro f hf
  obtain ⟨R⟩ := zbReal_exists f hf
  exact ⟨{
    X := R.Y
    A := R.p 0
    B := R.p 1
    C := R.p 2
    h := R.h
    axioms := ⟨R.h_single, R.h_pair, R.h_triple, R.h_mono, R.h_submod, R.h_convex,
      R.copos hf, R.h_sites⟩
    bound := fun U d φ => R.bound hf U d φ
    Q := R.Q
    hQ := fun _ => rfl }⟩

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# W21 CapSound2 (part 5): one spectral point (ModSr2CapSound2Point)

**Real certificate of one point** (actual units; `s, e, t` the upper sides of the open-simplex
point `z`, `G = e t₀t₁t₂`, `H_* = t₁H`, `P_* = Z − aH_*` with `𝒰(H_*, P_*) = 0`):

* `Sr2CapPathReal … x` — a sign `ε`, `u(v) = u₀ + λv`, the interval `[v₋, v₊] ∋ 0` with the
  vertex tests at `x`, positivity of `u` and `N(v)` on it, and at every `v` of it a leaf
  certificate `Sr2CapLeafReal`;
* `Sr2CapLeafReal … v` — bound (4) (`f s₁² ≤ G(R − F/u)`, `F = C·[U − γT + b₂(A + vZ_*)]_+ + γhv`),
  the angular data (5), and for both signs coefficients `W` with the corner predicate (7) and a
  dual exclusion at the tilt `θ` with `T*(v) = C·[A + vZ_* + θT]_+ − θhv`.

`sr2CS2_point`: a point with `Sr2CapPtReal` has a share placement with price `≤ a.price` (in every
Zhou placement with these sides) — the cap analog of `sr_contact_cell_exists`.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2CS2Point

/-- `H_* = t₁ H`. -/
noncomputable def sr2CS2_H (t : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => t 1 * srHvec i

/-- `a = 𝒰(H_*, Z)/𝒰(H_*, H_*)`. -/
noncomputable def sr2CS2_a (s t : Fin 3 → ℝ) (e : ℝ) : ℝ :=
  srUForm s t e (sr2CS2_H t) srZ / srUForm s t e (sr2CS2_H t) (sr2CS2_H t)

/-- `P_* = Z − a H_*`. -/
noncomputable def sr2CS2_P (s t : Fin 3 → ℝ) (e : ℝ) : Fin 3 → ℝ :=
  fun i => srZ i - sr2CS2_a s t e * sr2CS2_H t i

/-- Scaled first masses `B = β(m)/b*`. -/
noncomputable def sr2CS2_B (t m : Fin 3 → ℝ) (bs : ℝ) : Fin 3 → ℝ := fun i => srBeta t m i / bs

/-- `h_i = β_i(H_*)/B_i`. -/
noncomputable def sr2CS2_hv (t m : Fin 3 → ℝ) (bs : ℝ) : Fin 3 → ℝ :=
  fun i => srBeta t (sr2CS2_H t) i / sr2CS2_B t m bs i

/-- `p_i = ε β_i(P_*)/B_i`. -/
noncomputable def sr2CS2_pv (s t m : Fin 3 → ℝ) (e bs ε : ℝ) : Fin 3 → ℝ :=
  fun i => ε * srBeta t (sr2CS2_P s t e) i / sr2CS2_B t m bs i

/-- `N(v) = B + ε u(v) β(P_*) + v β(H_*)` (scaled second masses). -/
noncomputable def sr2CS2_N (s t m : Fin 3 → ℝ) (e bs ε u0 lam v : ℝ) : Fin 3 → ℝ :=
  fun i => sr2CS2_B t m bs i + ε * (u0 + lam * v) * srBeta t (sr2CS2_P s t e) i +
    v * srBeta t (sr2CS2_H t) i

/-- `G = e t₀ t₁ t₂`. -/
noncomputable def sr2CS2_G (t : Fin 3 → ℝ) (e : ℝ) : ℝ := e * t 0 * t 1 * t 2

/-- `h = 𝒰(H_*, H_*)/G`. -/
noncomputable def sr2CS2_h (s t : Fin 3 → ℝ) (e : ℝ) : ℝ :=
  srUForm s t e (sr2CS2_H t) (sr2CS2_H t) / sr2CS2_G t e

/-- `R = 𝒰(P_*, P_*)/G`. -/
noncomputable def sr2CS2_R (s t : Fin 3 → ℝ) (e : ℝ) : ℝ :=
  srUForm s t e (sr2CS2_P s t e) (sr2CS2_P s t e) / sr2CS2_G t e

def Sr2CapLeafReal (s t m x : Fin 3 → ℝ) (e bs Cr ε u0 lam v : ℝ) : Prop :=
  ∃ (γ b2 f c U α d0 : ℝ), 0 ≤ b2 ∧ (∀ i, γ * sr2CS2_hv t m bs i - sr2CS2_pv s t m e bs ε i ≤ b2) ∧
    0 < f ∧
    f * s 1 ^ 2 ≤ sr2CS2_G t e * (sr2CS2_R s t e -
      (Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs ε) x - γ * sr2Dot (sr2CS2_hv t m bs) x +
        b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) +
        γ * sr2CS2_h s t e * v) / (u0 + lam * v)) ∧
    s 1 < 2 * sr2CS2_m s ∧ 0 < c ∧ c ≤ Real.sqrt f * sr2CS2_b s f ∧
    1 / (sr2CS2_b s f * sr2CS2_I s) ≤ U ∧ 0 ≤ α ∧ α ≤ sr2CS2_I s ^ 2 / 6 ∧
    ∀ plus : Bool, ∃ (W : Fin 3 → ℝ) (θ : ℝ), (∀ a, W a < 1) ∧
      Sr2CornerReal (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) ((s 0 - s 2) / s 1)
        c U α d0 plus ∧
      (∀ a, 0 < sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a) ∧
      Sr2CS2Excl W (sr2CS2_N s t m e bs ε u0 lam v)
        (fun a => sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a)
        (Cr * max 0 (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x) +
          θ * sr2Dot (sr2CS2_hv t m bs) x) - θ * sr2CS2_h s t e * v)


/-- The sides of the open-simplex point `z`. -/
noncomputable def sr2CS2_s (z₀ z₁ z₂ : ℝ) : Fin 3 → ℝ :=
  ![fs z₀ z₁ z₂ z₀, fs z₀ z₁ z₂ z₁, fs z₀ z₁ z₂ z₂]

noncomputable def sr2CS2_e (z₀ z₁ z₂ : ℝ) : ℝ :=
  sr2CS2_s z₀ z₁ z₂ 0 + sr2CS2_s z₀ z₁ z₂ 1 + sr2CS2_s z₀ z₁ z₂ 2 - 2

noncomputable def sr2CS2_t (z₀ z₁ z₂ : ℝ) : Fin 3 → ℝ :=
  fun k => 2 * sr2CS2_s z₀ z₁ z₂ k - sr2CS2_e z₀ z₁ z₂


theorem sr2CS2_pos_of_beta (t n : Fin 3 → ℝ) (ht0 : ∀ k, 0 < t k)
    (hb : ∀ i, 0 < srBeta t n i) : ∀ k, 0 < n k := by
  intro k
  fin_cases k
  · show 0 < n 0
    rw [← srBeta_add_pair t n (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
      (ht0 0).ne']
    exact mul_pos (ht0 0) (add_pos (hb 1) (hb 2))
  · show 0 < n 1
    rw [← srBeta_add_pair t n (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
      (ht0 1).ne']
    exact mul_pos (ht0 1) (add_pos (hb 0) (hb 2))
  · show 0 < n 2
    rw [← srBeta_add_pair t n (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
      (ht0 2).ne']
    exact mul_pos (ht0 2) (add_pos (hb 0) (hb 1))

theorem sr2CS2_mul_le_max {Λ C y : ℝ} (h0 : 0 ≤ Λ) (hC : Λ ≤ C) : Λ * y ≤ C * max 0 y := by
  rcases le_total 0 y with hy | hy
  · rw [max_eq_right hy]; exact mul_le_mul_of_nonneg_right hC hy
  · rw [max_eq_left hy]; nlinarith


end Sr2CS2Point

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# W21 cap item 2: boosted / radial groups, definitions (ModSr2CapBoostDefs)

A radial sector group has a **guide** path (step `U₀`, slope 0, angular bound `f ≤ Z²`, no credit)
and a **main** path whose leaves use the boosted angular bound `f'` and subtract the radial credit
`cr` from the dual cost. Real (actual-unit) certificates:

* `Sr2BstAng … v f cr` — angular data (5) for the bound `f` and, for both signs, corner
  coefficients (7) and a dual exclusion with cost `T*(v) − cr`;
* `Sr2BstPath … ε u₀ λ Leaf` — the path frame of `Sr2CapPathReal` (vertex tests, `u > 0`,
  `N > 0` on `[v₋, v₊]`) with a generic leaf predicate;
* `Sr2BstOrdLeaf` — an ordinary leaf: bound (4) with `f > 0`, and (`f > 1` or `Sr2BstAng … f 0`);
* `Sr2BstGuideLeaf` — `f ≤ Z²` and (`f > 1` or `Sr2BstAng … f 0`);
* `Sr2CapPathOrdReal`, `Sr2CapPathBoostReal` — the two kinds of path certificates;
* `Sr2CapPtMix` — `Sr2CapPtReal` where every loss direction `x` has an ordinary path
  certificate **or** a boosted one.
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2BstDefs

/-- `A + vZ_* = Σx + u₀U + v(T + λU)` at the loss direction `x`. -/
noncomputable def sr2Bst_AZ (s t m x : Fin 3 → ℝ) (e bs ε u0 lam v : ℝ) : ℝ :=
  x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
    v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)

noncomputable def sr2Bst_Tst (s t m x : Fin 3 → ℝ) (e bs Cr ε u0 lam v θ : ℝ) : ℝ :=
  Cr * max 0 (sr2Bst_AZ s t m x e bs ε u0 lam v + θ * sr2Dot (sr2CS2_hv t m bs) x) -
    θ * sr2CS2_h s t e * v

def Sr2BstAng (s t m x : Fin 3 → ℝ) (e bs Cr ε u0 lam v f cr : ℝ) : Prop :=
  ∃ (k : Bool) (c U α d0 : ℝ), 0 ≤ f ∧ s 1 < 2 * sr2CS2_m s ∧ 0 < c ∧
    c ≤ Real.sqrt f * sr2CS2_bp k s f ∧
    1 / (sr2CS2_bp k s f * sr2CS2_I s) ≤ U ∧ 0 ≤ α ∧ α ≤ sr2CS2_Ip k s ^ 2 / 6 ∧
    ∀ plus : Bool, ∃ (W : Fin 3 → ℝ) (θ : ℝ), (∀ a, W a < 1) ∧
      Sr2CornerRealK k (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) ((s 0 - s 2) / s 1)
        c U α d0 plus ∧
      (∀ a, 0 < sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a) ∧
      Sr2CS2Excl W (sr2CS2_N s t m e bs ε u0 lam v)
        (fun a => sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a)
        (sr2Bst_Tst s t m x e bs Cr ε u0 lam v θ - cr)

def Sr2BstPath (s t m x : Fin 3 → ℝ) (e bs Cr ε u0 lam : ℝ) (Leaf : ℝ → Prop) : Prop :=
  ∃ (vlo vhi M r : ℝ), vlo ≤ 0 ∧ 0 ≤ vhi ∧ 0 ≤ M ∧ 0 ≤ r ∧
    (∀ i, sr2CS2_hv t m bs i ≤ M) ∧ (∀ i, -sr2CS2_hv t m bs i ≤ r) ∧
    sr2CS2_h s t e * vlo + Cr * (-sr2Dot (sr2CS2_hv t m bs) x +
      M * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vlo * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) ≤ 0 ∧
    0 ≤ sr2CS2_h s t e * vhi - Cr * (sr2Dot (sr2CS2_hv t m bs) x +
      r * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vhi * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) ∧
    ∀ v ∈ Icc vlo vhi, 0 < u0 + lam * v ∧ (∀ i, 0 < sr2CS2_N s t m e bs ε u0 lam v i) ∧ Leaf v

/-- An ordinary leaf: bound (4) with `f > 0`, then `f > 1` (`leaf1`) or the angular/dual test. -/
def Sr2BstOrdLeaf (s t m x : Fin 3 → ℝ) (e bs Cr ε u0 lam v : ℝ) : Prop :=
  ∃ (γ b2 f : ℝ), 0 ≤ b2 ∧ (∀ i, γ * sr2CS2_hv t m bs i - sr2CS2_pv s t m e bs ε i ≤ b2) ∧
    0 < f ∧
    f * s 1 ^ 2 ≤ sr2CS2_G t e * (sr2CS2_R s t e -
      (Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs ε) x - γ * sr2Dot (sr2CS2_hv t m bs) x +
        b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) +
        γ * sr2CS2_h s t e * v) / (u0 + lam * v)) ∧
    (1 < f ∨ Sr2BstAng s t m x e bs Cr ε u0 lam v f 0)

def Sr2BstGuideLeaf (s t m x : Fin 3 → ℝ) (e bs Cr ε U0 Z v : ℝ) : Prop :=
  ∃ f : ℝ, f ≤ Z ^ 2 ∧ (1 < f ∨ Sr2BstAng s t m x e bs Cr ε U0 0 v f 0)

def Sr2BstMainLeaf (s t m x : Fin 3 → ℝ) (e bs Cr ε u0 lam U0 Z v : ℝ) : Prop :=
  ∃ (γ b2 f f' cr : ℝ), 0 ≤ b2 ∧ (∀ i, γ * sr2CS2_hv t m bs i - sr2CS2_pv s t m e bs ε i ≤ b2) ∧
    0 < f ∧
    f * s 1 ^ 2 ≤ sr2CS2_G t e * (sr2CS2_R s t e -
      (Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs ε) x - γ * sr2Dot (sr2CS2_hv t m bs) x +
        b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) +
        γ * sr2CS2_h s t e * v) / (u0 + lam * v)) ∧
    (∀ z r a tt r0 : ℝ, 0 < z → z ≤ 1 → 0 < r → r ≤ (u0 + lam * v) * z →
      sr2CS2_G t e / s 1 ^ 2 * a = z * r →
      sr2CS2_G t e / s 1 ^ 2 * tt = ((u0 + lam * v) * z - r) * r →
      U0 * z - sr2CS2_G t e / s 1 ^ 2 * tt / r ≤ r0 → r0 ≤ U0 * Z →
      (u0 + lam * v) * f / (sr2CS2_G t e / s 1 ^ 2) + b2 * tt ≤ a → f' ≤ z ^ 2 ∧ cr ≤ tt) ∧
    (1 < f' ∨ Sr2BstAng s t m x e bs Cr ε u0 lam v f' cr)

/-- **The ordinary path certificate** at a loss direction `x` (with `leaf1` leaves). -/
def Sr2CapPathOrdReal (s t m x : Fin 3 → ℝ) (e bs Cr : ℝ) : Prop :=
  ∃ (ε u0 lam : ℝ), (ε = 1 ∨ ε = -1) ∧
    Sr2BstPath s t m x e bs Cr ε u0 lam (Sr2BstOrdLeaf s t m x e bs Cr ε u0 lam)

/-- **The boosted path certificate** at a loss direction `x`: a guide path (step `U₀ > 0`,
slope 0, limit `Z > 0`) and a main path, with the same sign `ε`. -/
def Sr2CapPathBoostReal (s t m x : Fin 3 → ℝ) (e bs Cr : ℝ) : Prop :=
  ∃ (ε u0 lam U0 Z : ℝ), (ε = 1 ∨ ε = -1) ∧ 0 < U0 ∧ 0 < Z ∧
    Sr2BstPath s t m x e bs Cr ε U0 0 (Sr2BstGuideLeaf s t m x e bs Cr ε U0 Z) ∧
    Sr2BstPath s t m x e bs Cr ε u0 lam (Sr2BstMainLeaf s t m x e bs Cr ε u0 lam U0 Z)

/-- **The mixed real certificate of one spectral point**: as `Sr2CapPtReal`, but each loss
direction has an ordinary (`Sr2CapPathOrdReal`) or a boosted (`Sr2CapPathBoostReal`) path. -/
def Sr2CapPtMix (a : IncAxes) (z₀ z₁ z₂ : ℝ) : Prop :=
  0 ≤ fJ z₀ z₁ z₂ a ∧
  ∃ (μ m : Fin 3 → ℝ) (bs Cr : ℝ), (∀ i, 0 < μ i) ∧ μ 0 + μ 1 + μ 2 = 1 ∧ (∀ i, 0 < m i) ∧
    m 0 + m 1 + m 2 = 1 ∧ (∀ i, 0 < srBeta (sr2CS2_t z₀ z₁ z₂) m i) ∧ 0 < bs ∧ 0 ≤ Cr ∧
    0 < sr2CS2_h (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) ∧
    (∀ i, srBeta (sr2CS2_t z₀ z₁ z₂) m i < 2 * srBeta (sr2CS2_t z₀ z₁ z₂) μ i) ∧
    srV (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) μ -
        (fJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂) ^ 2 /
          ((a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2) +
        srUForm (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂)
          (fun i => μ i - m i) (fun i => μ i - m i) ≤
      Cr * sr2CS2_G (sr2CS2_t z₀ z₁ z₂) (sr2CS2_e z₀ z₁ z₂) * bs ^ 2 ∧
    ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i, (2 * srBeta (sr2CS2_t z₀ z₁ z₂) μ i / srBeta (sr2CS2_t z₀ z₁ z₂) m i - 1) * x i = 1 →
      Sr2CapPathOrdReal (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) m x (sr2CS2_e z₀ z₁ z₂) bs Cr ∨
      Sr2CapPathBoostReal (sr2CS2_s z₀ z₁ z₂) (sr2CS2_t z₀ z₁ z₂) m x (sr2CS2_e z₀ z₁ z₂) bs Cr




end Sr2BstDefs

end Modular
end APSPResearch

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


/-!
# W21 cap final (part 5): path certificates are antitone in `C` (ModSr2CapFinalMono)

One point `z` collects path certificates from groups at different node boxes, each with its own
upper bound `Cr_box` of the ordinary slack. `Sr2CapPtMix` needs a single `Cr`. All conditions are
affine in `Cr` with the right sign at `Cr = 0` (`h·v₋ ≤ 0 ≤ h·v₊`), or monotone through
`Cr·max 0 (·)`, so a certificate at `Cr` holds at every `Cr' ∈ [0, Cr]`.

* `sr2CFM_excl`: `Sr2CS2Excl … T → T' ≤ T → Sr2CS2Excl … T'`.
* `sr2CFM_ang`, `sr2CFM_ordLeaf`, `sr2CFM_guideLeaf`, `sr2CFM_mainLeaf`, `sr2CFM_path`.
* `sr2CFM_pathOrd`, `sr2CFM_pathBoost`: the two path certificates (`0 ≤ h`, `0 ≤ G`).
-/

namespace APSPResearch
namespace Modular

open Classical Set

section Sr2CFMono

variable {s t m x : Fin 3 → ℝ} {e bs Cr Cr' : ℝ}

theorem sr2CFM_excl {W N w : Fin 3 → ℝ} {T T' : ℝ} (h : Sr2CS2Excl W N w T) (hT : T' ≤ T) :
    Sr2CS2Excl W N w T' := by
  rcases h with h | h
  · exact Or.inl fun y hy hr hc => h y hy hr (hc.trans hT)
  · exact Or.inr fun y hy hr hc => h y hy hr (hc.trans hT)

theorem sr2CFM_maxmul {X : ℝ} (h0 : 0 ≤ Cr') (h1 : Cr' ≤ Cr) : Cr' * max 0 X ≤ Cr * max 0 X :=
  mul_le_mul_of_nonneg_right h1 (le_max_left _ _)

theorem sr2CFM_ang {ε u0 lam v f cr : ℝ} (h0 : 0 ≤ Cr') (h1 : Cr' ≤ Cr)
    (h : Sr2BstAng s t m x e bs Cr ε u0 lam v f cr) : Sr2BstAng s t m x e bs Cr' ε u0 lam v f cr := by
  obtain ⟨k, c, U, α, d0, hf, hm, hc, hcb, hU, hα0, hα, hpl⟩ := h
  refine ⟨k, c, U, α, d0, hf, hm, hc, hcb, hU, hα0, hα, fun plus => ?_⟩
  obtain ⟨W, θ, hW, hcor, hpos, hex⟩ := hpl plus
  refine ⟨W, θ, hW, hcor, hpos, sr2CFM_excl hex ?_⟩
  simp only [sr2Bst_Tst]
  linarith [sr2CFM_maxmul (X := sr2Bst_AZ s t m x e bs ε u0 lam v +
    θ * sr2Dot (sr2CS2_hv t m bs) x) h0 h1]

/-- The bound (4) is monotone in `Cr` (`u > 0`, `G ≥ 0`). -/
theorem sr2CFM_bound4 {f R G u X Y : ℝ} (hG : 0 ≤ G) (hu : 0 < u) (h0 : 0 ≤ Cr') (h1 : Cr' ≤ Cr)
    (h : f ≤ G * (R - (Cr * max 0 X + Y) / u)) : f ≤ G * (R - (Cr' * max 0 X + Y) / u) := by
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hG)
  have : (Cr' * max 0 X + Y) / u ≤ (Cr * max 0 X + Y) / u :=
    div_le_div_of_nonneg_right (by linarith [sr2CFM_maxmul (X := X) h0 h1]) hu.le
  linarith

theorem sr2CFM_ordLeaf {ε u0 lam v : ℝ} (hG : 0 ≤ sr2CS2_G t e) (hu : 0 < u0 + lam * v)
    (h0 : 0 ≤ Cr') (h1 : Cr' ≤ Cr) (h : Sr2BstOrdLeaf s t m x e bs Cr ε u0 lam v) :
    Sr2BstOrdLeaf s t m x e bs Cr' ε u0 lam v := by
  obtain ⟨γ, b2, f, hb2, hb2i, hf, hb4, halt⟩ := h
  refine ⟨γ, b2, f, hb2, hb2i, hf, sr2CFM_bound4 hG hu h0 h1 hb4, ?_⟩
  rcases halt with h | h
  · exact Or.inl h
  · exact Or.inr (sr2CFM_ang h0 h1 h)

theorem sr2CFM_guideLeaf {ε U0 Z v : ℝ} (h0 : 0 ≤ Cr') (h1 : Cr' ≤ Cr)
    (h : Sr2BstGuideLeaf s t m x e bs Cr ε U0 Z v) : Sr2BstGuideLeaf s t m x e bs Cr' ε U0 Z v := by
  obtain ⟨f, hf, halt⟩ := h
  refine ⟨f, hf, ?_⟩
  rcases halt with h | h
  · exact Or.inl h
  · exact Or.inr (sr2CFM_ang h0 h1 h)

theorem sr2CFM_mainLeaf {ε u0 lam U0 Z v : ℝ} (hG : 0 ≤ sr2CS2_G t e) (hu : 0 < u0 + lam * v)
    (h0 : 0 ≤ Cr') (h1 : Cr' ≤ Cr) (h : Sr2BstMainLeaf s t m x e bs Cr ε u0 lam U0 Z v) :
    Sr2BstMainLeaf s t m x e bs Cr' ε u0 lam U0 Z v := by
  obtain ⟨γ, b2, f, f', cr, hb2, hb2i, hf, hb4, himp, halt⟩ := h
  refine ⟨γ, b2, f, f', cr, hb2, hb2i, hf, sr2CFM_bound4 hG hu h0 h1 hb4, himp, ?_⟩
  rcases halt with h | h
  · exact Or.inl h
  · exact Or.inr (sr2CFM_ang h0 h1 h)

/-- An affine condition `a + C·q ≤ 0` with `a ≤ 0` holds at every `C' ∈ [0, C]`. -/
private theorem sr2CFM_aff {a q : ℝ} (ha : a ≤ 0) (h : a + Cr * q ≤ 0) (h0 : 0 ≤ Cr')
    (h1 : Cr' ≤ Cr) : a + Cr' * q ≤ 0 := by
  rcases le_total 0 q with hq | hq
  · nlinarith
  · nlinarith

/-- The path frame is antitone in `Cr` (`h ≥ 0`), with any leaf transfer valid where `u > 0`. -/
theorem sr2CFM_path {ε u0 lam : ℝ} {Leaf Leaf' : ℝ → Prop} (hh : 0 ≤ sr2CS2_h s t e)
    (h0 : 0 ≤ Cr') (h1 : Cr' ≤ Cr) (hL : ∀ v, 0 < u0 + lam * v → Leaf v → Leaf' v)
    (h : Sr2BstPath s t m x e bs Cr ε u0 lam Leaf) : Sr2BstPath s t m x e bs Cr' ε u0 lam Leaf' := by
  obtain ⟨vlo, vhi, M, r, hlo, hhi, hM, hr, hMi, hri, hvlo, hvhi, hv⟩ := h
  refine ⟨vlo, vhi, M, r, hlo, hhi, hM, hr, hMi, hri, ?_, ?_, fun v hvI => ?_⟩
  · exact sr2CFM_aff (mul_nonpos_of_nonneg_of_nonpos hh hlo) hvlo h0 h1
  · have := sr2CFM_aff (a := -(sr2CS2_h s t e * vhi)) (q := sr2Dot (sr2CS2_hv t m bs) x +
      r * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vhi * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)))
      (by nlinarith) (by linarith) h0 h1
    linarith
  · obtain ⟨hu, hN, hl⟩ := hv v hvI
    exact ⟨hu, hN, hL v hu hl⟩

theorem sr2CFM_pathOrd (hh : 0 ≤ sr2CS2_h s t e) (hG : 0 ≤ sr2CS2_G t e) (h0 : 0 ≤ Cr')
    (h1 : Cr' ≤ Cr) (h : Sr2CapPathOrdReal s t m x e bs Cr) :
    Sr2CapPathOrdReal s t m x e bs Cr' := by
  obtain ⟨ε, u0, lam, hε, hp⟩ := h
  exact ⟨ε, u0, lam, hε, sr2CFM_path hh h0 h1 (fun v hu hl => sr2CFM_ordLeaf hG hu h0 h1 hl) hp⟩

theorem sr2CFM_pathBoost (hh : 0 ≤ sr2CS2_h s t e) (hG : 0 ≤ sr2CS2_G t e) (h0 : 0 ≤ Cr')
    (h1 : Cr' ≤ Cr) (h : Sr2CapPathBoostReal s t m x e bs Cr) :
    Sr2CapPathBoostReal s t m x e bs Cr' := by
  obtain ⟨ε, u0, lam, U0, Z, hε, hU0, hZ, hg, hmn⟩ := h
  exact ⟨ε, u0, lam, U0, Z, hε, hU0, hZ,
    sr2CFM_path hh h0 h1 (fun v _ hl => sr2CFM_guideLeaf h0 h1 hl) hg,
    sr2CFM_path hh h0 h1 (fun v hu hl => sr2CFM_mainLeaf hG hu h0 h1 hl) hmn⟩

end Sr2CFMono

end Modular
end APSPResearch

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


/-!
# W21 cap composition, item 1 (part 2): ordinary leaves (ModSr2CapRealLeaf)

For a main path `p` of a plain sector group (`mkPath … none = some p`) whose box reals are
enclosed as recorded by `Sr2CRCtx` (actual units: `B = β(m)/b_*`, `hd = β(H_*)`, `pd = β(P_*)`,
`C` a point of value `Cr ≥ 0`, `h, R`, `L = G/s₁²`, box sides `s/s₁, t/s₁, e/s₁, X`), and a hull
point `x` of the real vertices:

* `sr2CR_hor`: `horizontal` gives bound (4) in the form of `Sr2BstOrdLeaf`;
* `sr2CR_sign`: one passing `corners` + `dual` call gives `W`, `θ` with (7), `w > 0` and the
  exclusion `Sr2CS2Excl` at cost `T*(v) − 0` (`sr2Bst_Tst`);
* `sr2CR_interval`: `checkInterval p none lo hi tr d = true` gives `Sr2BstOrdLeaf` at every
  `v ∈ [vlo, vhi] ⊆ [left, right]` (`leaf1`: `f > 1`; `leaf4`: the angular/dual data).
-/

namespace APSPResearch
namespace Modular

open Classical SrIval Sr2Cap Set

section Sr2CRLeaf

/-- The real data of a main path (see the module doc). -/
structure Sr2CRCtx (p : Path) (pts : List V3) (s t m : Fin 3 → ℝ) (e bs Cr u0 lam : ℝ)
    (xs : List (Fin 3 → ℝ)) (clip : Bool) : Prop where
  hmk : mkPath p.box pts p.sign p.step p.slope none clip = some p
  hu0 : p.step.mem u0
  hlam : p.slope.mem lam
  hB : sr2DSmem p.box.B (sr2CS2_B t m bs)
  hhd : sr2DSmem p.box.hd (fun i => srBeta t (sr2CS2_H t) i)
  hpd : sr2DSmem p.box.pd (fun i => srBeta t (sr2CS2_P s t e) i)
  hCpt : p.box.C.lo = p.box.C.hi
  hCr : p.box.C.loVal = Cr
  hCr0 : 0 ≤ Cr
  hh : p.box.h.mem (sr2CS2_h s t e)
  hR : p.box.R.mem (sr2CS2_R s t e)
  hL : p.box.L.mem (sr2CS2_G t e / s 1 ^ 2)
  hs : sr2DSmem p.box.s (fun a => s a / s 1)
  ht : sr2DSmem p.box.t (fun a => t a / s 1)
  he : p.box.e.mem (e / s 1)
  hX : p.box.X.mem ((s 0 - s 2) / s 1)
  hs0 : ∀ i, 0 < s i
  he0 : 0 < e
  hes : ∀ i, e < s i
  hte : ∀ i, t i = 2 * s i - e
  hxs : sr2IvPts pts xs

variable {p : Path} {pts : List V3} {s t m : Fin 3 → ℝ} {e bs Cr u0 lam : ℝ}
  {xs : List (Fin 3 → ℝ)} {clip : Bool}

theorem Sr2CRCtx.H (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) :
    sr2DSmem p.H (sr2CS2_hv t m bs) :=
  (sr2IvB_mkPath_HP c.hmk _ _ _ c.hB c.hhd c.hpd u0 c.hu0).1

theorem Sr2CRCtx.P (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) :
    sr2DSmem p.P (sr2CS2_pv s t m e bs p.sign) :=
  (sr2IvB_mkPath_HP c.hmk _ _ _ c.hB c.hhd c.hpd u0 c.hu0).2.1

theorem Sr2CRCtx.base (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) :
    sr2DSmem p.base (fun i => sr2CS2_B t m bs i + (p.sign : ℝ) * u0 * srBeta t (sr2CS2_P s t e) i) :=
  (sr2IvB_mkPath_HP c.hmk _ _ _ c.hB c.hhd c.hpd u0 c.hu0).2.2.2

theorem Sr2CRCtx.C (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) : p.box.C.mem Cr := by
  rw [← c.hCr]; exact sr2IvB_mem_loVal c.hCpt

theorem Sr2CRCtx.verts (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) :
    p.verts = pts.map (sr2IvVert p.H p.P p.step p.slope) :=
  (sr2IvB_mkPath_basic c.hmk).2.2.2.2.2.2.1

theorem sr2CR_N_eq (s t m : Fin 3 → ℝ) (e bs : ℝ) (sg : ℤ) (u0 lam v : ℝ) :
    sr2CS2_N s t m e bs (sg : ℝ) u0 lam v =
      sr2IvA_N (fun i => sr2CS2_B t m bs i + (sg : ℝ) * u0 * srBeta t (sr2CS2_P s t e) i)
        (fun i => srBeta t (sr2CS2_H t) i) (fun i => srBeta t (sr2CS2_P s t e) i) sg lam v := by
  funext i; simp only [sr2CS2_N, sr2IvA_N]; ring

/-- Positivity of `u` and `N` on `[left, right]`. -/
theorem Sr2CRCtx.pos (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) (v : ℝ)
    (hv0 : p.left.loVal ≤ v) (hv1 : v ≤ p.right.loVal) :
    0 < u0 + lam * v ∧ ∀ i, 0 < sr2CS2_N s t m e bs (p.sign : ℝ) u0 lam v i := by
  obtain ⟨h1, h2⟩ := sr2IvB_mkPath_pos c.hmk _ _ _ c.hB c.hhd c.hpd u0 lam c.hu0 c.hlam v hv0 hv1
  refine ⟨by linarith [mul_comm v lam], fun i => ?_⟩
  rw [sr2CR_N_eq]; exact h2 i

/-! ## Lists and `foldr max 0` -/

theorem sr2CR_foldr_ge : ∀ (l : List ℝ) (a : ℝ), a ∈ l → a ≤ l.foldr max 0
  | [], _, h => by simp at h
  | b :: l, a, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (sr2CR_foldr_ge l a h).trans (le_max_right _ _)

theorem sr2CR_foldr_nonneg : ∀ (l : List ℝ), 0 ≤ l.foldr max 0
  | [] => le_rfl
  | b :: l => by simp only [List.foldr_cons]; exact (sr2CR_foldr_nonneg l).trans (le_max_right _ _)

/-- The cost of `Sr2BstAng` is below the checker's `T*` (the vertex maximum). -/
theorem sr2CR_Tst_le {s t m x : Fin 3 → ℝ} {e bs Cr ε u0 lam v θ : ℝ} (hC0 : 0 ≤ Cr)
    {xs : List (Fin 3 → ℝ)} (hx : sr2IvHull xs x) :
    sr2Bst_Tst s t m x e bs Cr ε u0 lam v θ - 0 ≤
      sr2Tstar Cr θ (sr2CS2_h s t e) 0
        (xs.map (sr2IvB_vr (sr2CS2_hv t m bs) (sr2CS2_pv s t m e bs ε) u0 lam)) v := by
  set H := sr2CS2_hv t m bs
  set P := sr2CS2_pv s t m e bs ε
  set M := ((xs.map (sr2IvB_vr H P u0 lam)).map fun x => x.1 + v * x.2.1 + θ * x.2.2).foldr max 0
  set c : Fin 3 → ℝ := fun i => 1 + u0 * P i + v * (H i + lam * P i) + θ * H i
  have hlin : ∀ y : Fin 3 → ℝ, sr2Bst_AZ s t m y e bs ε u0 lam v + θ * sr2Dot H y = sr2Dot c y := by
    intro y; simp only [sr2Bst_AZ, sr2Dot, c, H, P]; ring
  have hvy : ∀ y ∈ xs, sr2Dot c y ≤ M := by
    intro y hy
    refine le_of_eq_of_le ?_ (sr2CR_foldr_ge _ _ (List.mem_map.mpr
      ⟨sr2IvB_vr H P u0 lam y, List.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩))
    simp only [sr2IvB_vr, sr2IvA, sr2IvZ, sr2Dot, c]; ring
  have hxM : sr2Dot c x ≤ M := hx c M hvy
  have hM0 : 0 ≤ M := sr2CR_foldr_nonneg _
  have hmax : max 0 (sr2Bst_AZ s t m x e bs ε u0 lam v + θ * sr2Dot H x) ≤ M := by
    rw [hlin]; exact max_le hM0 hxM
  have := mul_le_mul_of_nonneg_left hmax hC0
  simp only [sr2Tstar, sr2Bst_Tst]
  change Cr * max 0 (sr2Bst_AZ s t m x e bs ε u0 lam v + θ * sr2Dot H x) -
    θ * sr2CS2_h s t e * v - 0 ≤ Cr * M - θ * sr2CS2_h s t e * v - 0
  linarith

/-! ## Bound (4) -/

/-- **`horizontal`** in the form of `Sr2BstOrdLeaf`. -/
theorem sr2CR_hor (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) {x : Fin 3 → ℝ}
    (hx : sr2IvHull xs x) {lo hi f : SrIval} {gam : ℤ}
    (h : p.horizontal [lo, hi] (ofQ gam unitZ) = some f) {w1 w2 v : ℝ} (hw1 : lo.mem w1)
    (hw2 : hi.mem w2) (hv1 : w1 ≤ v) (hv2 : v ≤ w2) :
    ∃ b2 : ℝ, 0 ≤ b2 ∧
      (∀ i, (gam : ℝ) / unitZ * sr2CS2_hv t m bs i - sr2CS2_pv s t m e bs p.sign i ≤ b2) ∧
      f.loVal * s 1 ^ 2 ≤ sr2CS2_G t e * (sr2CS2_R s t e -
        (Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs p.sign) x -
          (gam : ℝ) / unitZ * sr2Dot (sr2CS2_hv t m bs) x +
          b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs p.sign) x +
            v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs p.sign) x))) +
          (gam : ℝ) / unitZ * sr2CS2_h s t e * v) / (u0 + lam * v)) := by
  have hb := sr2IvB_mkPath_basic c.hmk
  have hγ := sr2IvA_theta_mem gam
  have hs1 := c.hs0 1
  have hG : 0 < sr2CS2_G t e := by
    have ht0 : ∀ i, 0 < t i := fun i => by rw [c.hte i]; linarith [c.hes i, c.hs0 i]
    simp only [sr2CS2_G]; have := c.he0; have := ht0 0; have := ht0 1; have := ht0 2; positivity
  obtain ⟨hb0, hbi, -, hfle⟩ := sr2IvB_horizontal hb.2.2.2.2.1 h c.verts _ _ c.H c.P u0 lam
    ((gam : ℝ) / unitZ) Cr _ _ _ c.hu0 c.hlam hγ c.hCpt c.hCr0 c.hCr.ge c.hh c.hR c.hL
    (by positivity) xs c.hxs w1 w2 hw1 hw2 v hv1 hv2 x hx
  refine ⟨_, hb0, hbi, ?_⟩
  simp only [sr2IvA, sr2IvZ] at hfle
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hfle
  linarith

/-! ## Angular data -/

/-! ## `angles` with the `sum_clip` flag -/

/-- **Soundness of `angles`** for a path built with `setAnglesK k` (box units `s 1 = 1`), in the
shape of `sr2CS2_m`, `sr2CS2_I`, `sr2CS2_Ip k`, `sr2CS2_bp k`. -/
theorem sr2CR_anglesK {k : Bool} {p : Path} {f c ratio : SrIval}
    (hsa : setAnglesK k p.box = some (p.factor, p.lowerB, p.alpha))
    (h : p.angles f = some (c, ratio)) (s : Fin 3 → ℝ) (hs0 : p.box.s0.mem (s 0))
    (hs2 : p.box.s2.mem (s 2)) (hs1 : s 1 = 1) :
    s 1 < 2 * sr2CS2_m s ∧ 0 < f.loVal ∧ f.loVal ≤ 1 ∧ c.lo = c.hi ∧
    c.loVal ≤ Real.sqrt f.loVal * sr2CS2_bp k s f.loVal ∧ ratio.lo = ratio.hi ∧
    1 / (sr2CS2_bp k s f.loVal * sr2CS2_I s) ≤ ratio.loVal ∧ 1 ≤ ratio.loVal ∧
    p.alpha.lo = p.alpha.hi ∧ 0 ≤ p.alpha.loVal ∧ p.alpha.loVal ≤ sr2CS2_Ip k s ^ 2 / 6 := by
  cases k with
  | false => exact sr2IvB_angles hsa h s hs0 hs2 hs1
  | true =>
    change setAnglesClip p.box = some (p.factor, p.lowerB, p.alpha) at hsa
    have hmd : sr2CS2_m s = min (s 0) (s 2) - 724 / 1000 := by
      simp only [sr2CS2_m, hs1, mul_one]
    obtain ⟨hm2, hI0, hI1, hfpt, hfI, hSg1, hapt, ha0, haI, hlbpt, hlbI⟩ :=
      sr2IvB_setAnglesClip hsa (s 0) (s 2) hs0 hs2 (sr2CS2_m s) hmd.ge
    have eI : sr2CS2_I s = Real.sqrt (1 - 1 / (4 * sr2CS2_m s ^ 2)) := by
      simp only [sr2CS2_I, hs1, one_pow]
    have eIp : sr2CS2_Ip true s = Real.sqrt (1 - 1 / (s 0 + s 2 - 724 / 1000) ^ 2) := by
      simp only [sr2CS2_Ip, sr2CS2_Is, hs1, one_pow, mul_one]
    have hIp0 : 0 < Real.sqrt (1 - 1 / (s 0 + s 2 - 724 / 1000) ^ 2) := by
      apply Real.sqrt_pos.mpr
      rw [sub_pos, div_lt_one (by positivity)]
      nlinarith
    have hIp1 : Real.sqrt (1 - 1 / (s 0 + s 2 - 724 / 1000) ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      have : 0 ≤ 1 / (s 0 + s 2 - 724 / 1000) ^ 2 := by positivity
      linarith
    obtain ⟨hfv0, hfv1, hcpt, hcb, hrpt, hUb, hU1⟩ :=
      sr2IvB_angles_core h _ _ hI0 hI1 hIp0 hIp1 hlbpt hlbI hfpt hfI
    have hbp : sr2CS2_bp true s f.loVal =
        2 * Real.sqrt (1 - 1 / (s 0 + s 2 - 724 / 1000) ^ 2) / Real.pi * (1 + f.loVal / 6) := by
      simp only [sr2CS2_bp, eIp]
    rw [hbp, eI, eIp]
    exact ⟨by rw [hs1]; linarith, hfv0, hfv1, hcpt, hcb, hrpt, hUb, hU1, hapt, ha0, haI⟩


/-- The box-unit angular facts of `angles` give those of `Sr2BstAng` (scale invariance). -/
theorem sr2CR_ang_scale (k : Bool) (s : Fin 3 → ℝ) (hs1 : 0 < s 1) (f c U α : ℝ)
    (h1 : (fun a => s a / s 1) 1 < 2 * sr2CS2_m (fun a => s a / s 1))
    (h2 : c ≤ Real.sqrt f * sr2CS2_bp k (fun a => s a / s 1) f)
    (h3 : 1 / (sr2CS2_bp k (fun a => s a / s 1) f * sr2CS2_I (fun a => s a / s 1)) ≤ U)
    (h4 : α ≤ sr2CS2_Ip k (fun a => s a / s 1) ^ 2 / 6) :
    s 1 < 2 * sr2CS2_m s ∧ c ≤ Real.sqrt f * sr2CS2_bp k s f ∧
      1 / (sr2CS2_bp k s f * sr2CS2_I s) ≤ U ∧ α ≤ sr2CS2_Ip k s ^ 2 / 6 := by
  rw [sr2CR_m_scale s hs1] at h1
  simp only [div_self hs1.ne'] at h1
  have h1' : s 1 < 2 * sr2CS2_m s := by
    rw [mul_div_assoc', lt_div_iff₀ hs1] at h1
    linarith
  have hm : 0 < sr2CS2_m s := by linarith
  rw [sr2CR_bp_scale k s f hs1 hm] at h2 h3
  rw [sr2CR_I_scale s hs1 hm] at h3
  rw [sr2CR_Ip_scale k s hs1 hm] at h4
  exact ⟨h1', h2, h3, h4⟩

/-- One sign: a passing `corners` and `dual` call. -/
theorem sr2CR_sign (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) {x : Fin 3 → ℝ}
    (hx : sr2IvHull xs x) {lo hi cI UI : SrIval} {thr : ℤ} {plus : Bool} {WI : V3} {sp : Spec}
    (hcor : corners p.box cI UI (ofQ thr 1000) plus p.alpha = some WI)
    (hdu : dual p (ofI 0) lo hi WI sp = true)
    (hcpt : cI.lo = cI.hi) (hU1 : 1 ≤ UI.loVal) (hUpt : UI.lo = UI.hi)
    (hapt : p.alpha.lo = p.alpha.hi) (ha0 : 0 ≤ p.alpha.loVal)
    {vlo vhi : ℝ} (hlo : lo.mem vlo) (hhi : hi.mem vhi) (hl : p.left.loVal ≤ vlo)
    (hr : vhi ≤ p.right.loVal) {v : ℝ} (hv0 : vlo ≤ v) (hv1 : v ≤ vhi) :
    ∃ (W : Fin 3 → ℝ) (θ : ℝ), (∀ a, W a < 1) ∧
      Sr2CornerRealK clip (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) ((s 0 - s 2) / s 1)
        cI.loVal UI.loVal p.alpha.loVal ((thr : ℝ) / 1000) plus ∧
      (∀ a, 0 < sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a) ∧
      Sr2CS2Excl W (sr2CS2_N s t m e bs p.sign u0 lam v)
        (fun a => sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a)
        (sr2Bst_Tst s t m x e bs Cr p.sign u0 lam v θ - 0) := by
  have hs1 := c.hs0 1
  have hc : cI.mem cI.loVal := sr2IvB_mem_loVal hcpt
  have hc0 : 0 < cI.loVal := sr2IvB_corners_c_pos hcor _ hc
  have hd : (ofQ thr 1000).mem ((thr : ℝ) / 1000) := by
    have := sr2IvA_mem_ofQ (a := thr) (b := 1000) (by norm_num); push_cast at this; exact this
  obtain ⟨W, hWm, hW1, hcorner⟩ := sr2IvA_cornersK clip hcor (s := fun a => s a / s 1)
    (t := fun a => t a / s 1) c.hs c.ht c.he c.hX
    (fun i => by rw [c.hte i]; ring)
    (fun i => div_lt_div_of_pos_right (c.hes i) hs1) (div_self hs1.ne') hc hcpt hc0
    (sr2IvB_mem_loVal hUpt) hU1 (sr2IvB_mem_loVal hapt) ha0 hd
  have hwpos := sr2IvA_dual_wpos hdu c.hB c.hhd
  have hcr : (ofI 0).mem (0 : ℝ) := by
    have := sr2IvA_mem_ofI 0; push_cast at this; exact this
  have hvs := sr2IvB_mkPath_verts c.hmk _ _ c.H c.P u0 lam c.hu0 c.hlam xs c.hxs
  obtain ⟨-, hNl⟩ := c.pos vlo hl (hv0.trans (hv1.trans hr))
  obtain ⟨-, hNh⟩ := c.pos vhi ((hl.trans hv0).trans hv1) hr
  rw [sr2CR_N_eq] at hNl hNh
  have hTs := fun θ => sr2CR_Tst_le (s := s) (t := t) (m := m) (e := e) (bs := bs)
    (ε := (p.sign : ℝ)) (u0 := u0) (lam := lam) (v := v) (θ := θ) c.hCr0 hx
  refine ⟨W, (sp.theta : ℝ) / unitZ, hW1, hcorner, hwpos, ?_⟩
  rw [sr2CR_N_eq]
  cases sp with
  | direct th v0 v1 v2 =>
    left
    intro y hy hMy hwy
    exact sr2IvA_dual_direct hdu hWm c.hB c.hhd c.hpd c.base c.hlam c.C c.hCr0 c.hh hcr hvs hlo
      hhi hNl hNh hv0 hv1 hy hMy (hwy.trans (hTs _))
  | inter th u0' u1 u2 w0 w1 w2 =>
    right
    intro y hy hMy hNy
    exact sr2IvA_dual_inter hdu hWm c.hB c.hhd c.hpd c.base c.hlam c.C c.hCr0 c.hh hcr hvs hlo
      hhi hv0 hv1 hy hMy (hNy.trans (hTs _))

/-! ## The interval trace -/

/-- The split point of a `cut` node lies between the two ends (CERTOPT SPLIT_SPEC): only
`lo.hi ≤ hi.lo` and `k ≤ 1024` are used. -/
theorem sr2CR_cutPt_mem {lo hi : SrIval} {vlo vhi : ℝ} (k : ℕ) (hlo : lo.mem vlo)
    (hhi : hi.mem vhi) (h : lo.hi ≤ hi.lo) (hk : k < 1024) :
    ∃ vm, (cutPt lo hi k).mem vm ∧ vlo ≤ vm ∧ vm ≤ vhi := by
  have key : lo.hi ≤ lo.hi + (hi.lo - lo.hi) * (k : ℤ) / 1024 ∧
      lo.hi + (hi.lo - lo.hi) * (k : ℤ) / 1024 ≤ hi.lo := by
    have hn : 0 ≤ (hi.lo - lo.hi) * (k : ℤ) := mul_nonneg (by omega) (by positivity)
    have hn1 : (hi.lo - lo.hi) * (k : ℤ) ≤ (hi.lo - lo.hi) * 1024 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hk.le) (by omega)
    generalize (hi.lo - lo.hi) * (k : ℤ) = n at hn hn1 ⊢
    omega
  obtain ⟨k1, k2⟩ := key
  refine ⟨((lo.hi + (hi.lo - lo.hi) * (k : ℤ) / 1024 : ℤ) : ℝ) / srTick, sr2IvA_mem_pt _, ?_, ?_⟩
  · rw [le_div_iff₀ sr2IvA_T]
    have : ((lo.hi : ℤ) : ℝ) ≤ ((lo.hi + (hi.lo - lo.hi) * (k : ℤ) / 1024 : ℤ) : ℝ) := by
      exact_mod_cast k1
    linarith [hlo.2]
  · rw [div_le_iff₀ sr2IvA_T]
    have : ((lo.hi + (hi.lo - lo.hi) * (k : ℤ) / 1024 : ℤ) : ℝ) ≤ ((hi.lo : ℤ) : ℝ) := by
      exact_mod_cast k2
    linarith [hhi.1]


/-- **An ordinary interval trace** (Python `interval`, `guide = None`): every `v` of
`[vlo, vhi] ⊆ [left, right]` has an ordinary leaf certificate. -/
theorem sr2CR_interval (c : Sr2CRCtx p pts s t m e bs Cr u0 lam xs clip) {x : Fin 3 → ℝ}
    (hx : sr2IvHull xs x) :
    ∀ (tr : Trace) (lo hi : SrIval) (depth : ℕ) (vlo vhi : ℝ),
      checkInterval p none lo hi tr depth = true → lo.mem vlo → hi.mem vhi → vlo ≤ vhi →
      p.left.loVal ≤ vlo → vhi ≤ p.right.loVal → ∀ v, vlo ≤ v → v ≤ vhi →
      Sr2BstOrdLeaf s t m x e bs Cr p.sign u0 lam v := by
  intro tr
  induction tr with
  | split l r ihl ihr =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    have h1 := h.2.1
    have h2 := h.2.2
    have hmid : (divN (add lo hi) 2).mem ((vlo + vhi) / 2) := by
      have := sr2IvA_mem_divN (b := 2) (by norm_num) (mem_add hlo hhi); push_cast at this
      exact this
    rcases le_total v ((vlo + vhi) / 2) with hv | hv
    · exact ihl lo _ _ vlo _ h1 hlo hmid (by linarith) hl (by linarith) v hv0 hv
    · exact ihr _ hi _ _ vhi h2 hmid hhi (by linarith) (by linarith) hr v hv hv1
  | cut k l r ihl ihr =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, ⟨⟨-, hk⟩, hlh⟩, h1, h2⟩ := h
    obtain ⟨vm, hm, hm0, hm1⟩ := sr2CR_cutPt_mem k hlo hhi hlh hk
    rcases le_total v vm with hv | hv
    · exact ihl lo _ _ vlo _ h1 hlo hm hm0 hl (by linarith) v hv0 hv
    · exact ihr _ hi _ _ vhi h2 hm hhi hm1 (by linarith) hr v hv hv1
  | leaf1 gam =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    replace h := h.2
    cases hf : p.horizontal [lo, hi] (ofQ gam unitZ) with
    | none => simp [hf] at h
    | some f =>
      simp only [hf, Option.map_some, decide_eq_true_eq] at h
      obtain ⟨b2, hb0, hbi, hbd⟩ := sr2CR_hor c hx hf hlo hhi hv0 hv1
      have h1 : 1 < f.loVal := by
        rw [loVal, one_lt_div srTick_real_pos]; exact_mod_cast h
      exact ⟨_, b2, f.loVal, hb0, hbi, by linarith, hbd, Or.inl h1⟩
  | leaf4 gam thr sm sp =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    replace h := h.2
    cases hf : p.horizontal [lo, hi] (ofQ gam unitZ) with
    | none => simp [hf] at h
    | some f =>
      simp only [hf, Option.map_some] at h
      obtain ⟨b2, hb0, hbi, hbd⟩ := sr2CR_hor c hx hf hlo hhi hv0 hv1
      unfold leafOK at h
      cases hang : p.angles f with
      | none => simp [hang] at h
      | some cr =>
        obtain ⟨cI, UI⟩ := cr
        simp only [hang, Bool.and_eq_true, decide_eq_true_eq] at h
        have hm := h.2.1
        have hp := h.2.2
        have hs1 := c.hs0 1
        have hsa := (sr2IvB_mkPath_basic c.hmk).2.2.2.2.2.1
        obtain ⟨a1, hf0, -, hcpt, a2, hUpt, a3, hU1, hapt, ha0, a4⟩ :=
          sr2CR_anglesK hsa hang (fun a => s a / s 1) c.hs.1 c.hs.2.2 (div_self hs1.ne')
        obtain ⟨b1, b2', b3, b4⟩ := sr2CR_ang_scale clip s hs1 f.loVal cI.loVal UI.loVal
          p.alpha.loVal a1 a2 a3 a4
        have hc0 : ∀ {pl : Bool} {WI : V3},
            corners p.box cI UI (ofQ thr 1000) pl p.alpha = some WI → 0 < cI.loVal :=
          fun hcor => sr2IvB_corners_c_pos hcor _ (sr2IvB_mem_loVal hcpt)
        cases hcm : corners p.box cI UI (ofQ thr 1000) false p.alpha with
        | none => simp [hcm] at hm
        | some Wm =>
        cases hcp : corners p.box cI UI (ofQ thr 1000) true p.alpha with
        | none => simp [hcp] at hp
        | some Wp =>
        simp only [hcm] at hm
        simp only [hcp] at hp
        refine ⟨_, b2, f.loVal, hb0, hbi, hf0, hbd, Or.inr ⟨clip, cI.loVal, UI.loVal, p.alpha.loVal,
          (thr : ℝ) / 1000, hf0.le, b1, hc0 hcm, b2', b3, ha0, b4, fun plus => ?_⟩⟩
        cases plus with
        | false => exact sr2CR_sign c hx hcm hm hcpt hU1 hUpt hapt ha0 hlo hhi hl hr hv0 hv1
        | true => exact sr2CR_sign c hx hcp hp hcpt hU1 hUpt hapt ha0 hlo hhi hl hr hv0 hv1

end Sr2CRLeaf

end Modular
end APSPResearch

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W21 cap composition, item 1: box → real for ordinary groups (ModSr2CapReal)

At a point `z` (`z_i > 0`, `s, t, e` its upper
sides, `τ = sr2GI_tau τ₀ τ₁ τ₂`), with `μ = sr2CR_mu`, `b_* = sr2CR_bs`, `m = sr2CR_m z τ du dv`,
`ω = sr2CR_om z τ du dv` (ModSr2CapRealBase):

* `sr2CR_path_core` / `sr2CR_path`: a **plain** sector group certified by `checkGroup` at a box
  enclosing `z` gives, for every `x` with `ω·x` in the hull of the group's region, the ordinary
  path certificate `Sr2CapPathOrdReal s t m x e b_* Cr` with `Cr = sr2CR_Cr box du dv`
  (`leaf1` leaves give `f > 1`, `leaf4` leaves the angular/dual data);
* `sr2CR_head`: at a box enclosing `z` whose `tangent` passes, every field of
  `Sr2CapPtMix a z` except the loss directions, for every `Cr ≥ max(0, C_true)`;
* `sr2CR_ptMix`: the head plus a path certificate for every `x ≥ 0` with `ω·x = 1` gives
  `Sr2CapPtMix a z`;
* `sr2CR_boxReal`: `boxAt gs C = some B` gives `BoxSem` and `Sr2GIBoxReal` at `z = C.zpt u`.
-/

namespace APSPResearch
namespace Modular

open Classical SrIval Sr2Cap Set

section Sr2CRMain

/-- `boxAt` at a cone gives `BoxSem` and the real box at `z = C.zpt u`. -/
theorem sr2CR_boxReal {ax : Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List FT)} {bs : List (List ℕ)}
    (hwf : groupsWF gs = true) (hgs : gs = attachB (formGroups ax τ0 τ1 τ2) bs)
    (hok : formsOK ax τ0 τ1 τ2 = true) (a : IncAxes) (hax : Sr2GIAxes ax a)
    (C : Cone3) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1)
    (hz2 : 0 < C.zpt u 2) {B : Box} (hB : boxAt gs C = some B) :
    BoxSem gs C u B ∧
      Sr2GIBoxReal B (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u)) (sr2GI_e (C.zpt u))
        (sr2GI_tau τ0 τ1 τ2) a := by
  have hu0 : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [Cone3.zpt, Ck.zr, hc.1, hc.2.1, hc.2.2] at hz0
  have hS := boxAt_sound gs C B (groupsWF_ok gs hwf) hB u hu hu0
  exact ⟨hS, sr2GI_box hwf hgs C u hz0 hz1 hz2 hS a hax (sr2GI_tau_pos hok)
    (sr2GI_g_pos hok hax)⟩

/-- `e < s_i` at every positive point. -/
theorem sr2CR_e_lt {z : ℕ → ℝ} (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) (i : Fin 3) :
    sr2GI_e z < sr2GI_s z i := by
  have h := sr_simplex_facts (z 0) (z 1) (z 2) hz0 hz1 hz2
  have h0 := (h.2 0).2.1; have h1 := (h.2 1).2.1; have h2 := (h.2 2).2.1
  have e : sr2GI_e z = sr2GI_s z 0 + sr2GI_s z 1 + sr2GI_s z 2 - 2 := rfl
  change sr2GI_s z 0 < 1 at h0; change sr2GI_s z 1 < 1 at h1; change sr2GI_s z 2 < 1 at h2
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- `0 < Cr` (the tangent's `C`) at a box with positive `C, R, h`. -/
theorem sr2CR_Cr_pos {B : Box} (hCpt : B.C.lo = B.C.hi) (hC : 0 < B.C.lo) {R hh : ℝ}
    (hR : B.R.mem R) (hR0 : 0 < B.R.lo) (hhh : B.h.mem hh) (hh0 : 0 < B.h.lo) (du dv : ℤ) :
    0 < sr2CR_Cr B du dv := by
  have h1 := sr2CR_Cr_ge B du dv hCpt _ R hh le_rfl hR hhh
  have h2 : 0 < B.C.loVal := div_pos (by exact_mod_cast hC) srTick_real_pos
  have h3 := sr2GI_mem_pos hR hR0
  have h4 := sr2GI_mem_pos hhh hh0
  have h5 : 0 ≤ ((du : ℝ) / 1000) ^ 2 * R := by positivity
  have h6 : 0 ≤ ((dv : ℝ) / 1000) ^ 2 * hh := by positivity
  linarith

/-- **A plain sector group gives ordinary path certificates** (abstract point `z`, real box). -/
theorem sr2CR_path_core {B : Box} {z : ℕ → ℝ} {τ : Fin 3 → ℝ} {a : IncAxes}
    (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) (hτ : ∀ k, 0 < τ k)
    (hR : Sr2GIBoxReal B (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) τ a)
    (hCpt : B.C.lo = B.C.hi) (hCpos : 0 < B.C.lo) (hhpos : 0 < B.h.lo) (hRpos : 0 < B.R.lo)
    (hS1 : B.s1.lo = srTick ∧ B.s1.hi = srTick)
    (st : Settings) (hcuts : 2 ≤ st.cuts.length) (side a' b' un : ℕ) (hside : side = 0 ∨ side = 1)
    (tr : Trace) (hchk : checkGroup st B side a' b' un (.plain tr) = true)
    (x : Fin 3 → ℝ)
    (hx : sr2IvHull (sr2IvRegion st.cuts (1 - 2 * (side : ℤ)) a' b')
      (fun i => sr2CR_om z τ st.du st.dv i * x i)) :
    Sr2CapPathOrdReal (sr2GI_s z) (sr2GI_t z) (sr2CR_m z τ st.du st.dv) x (sr2GI_e z)
      (sr2CR_bs z τ) (sr2CR_Cr B st.du st.dv) := by
  set s := sr2GI_s z with hsdef
  set t := sr2GI_t z with htdef
  set e := sr2GI_e z with hedef
  set m := sr2CR_m z τ st.du st.dv with hmdef
  set bs := sr2CR_bs z τ with hbsdef
  set Cr := sr2CR_Cr B st.du st.dv with hCrdef
  set om := sr2CR_om z τ st.du st.dv with homdef
  have A := sr2GI_at z hz0 hz1 hz2
  have hs0 : ∀ i, 0 < s i := A.s_pos
  have hs1 := hs0 1
  simp only [checkGroup] at hchk
  generalize hsg : (1 - 2 * (side : ℤ)) = sg at hchk hx
  cases htan : tangent B st.du st.dv (region st.cuts sg a' b') with
  | none => simp [htan] at hchk
  | some bp =>
  obtain ⟨sbox, pts⟩ := bp
  simp only [htan] at hchk
  generalize hsl : (if side = 0 then st.slope0 else st.slope1) = sl at hchk
  cases hmk : mkPath sbox pts sg (ofQ (un : ℤ) 1000) (ofQ sl 1000) none st.sumClip with
  | none => simp [hmk] at hchk
  | some p =>
  simp only [hmk] at hchk
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, hBm, hmpos,
    -, hompos, hCpt', hCval, hpts⟩ := sr2CR_tan hz0 hz1 hz2 hτ hR htan
  obtain ⟨hpb, hps, hpst, hpsl, hpaux, -, -, hlpt, hrpt, hl0, hr0⟩ := sr2IvB_mkPath_basic hmk
  set xs := (sr2IvRegion st.cuts sg a' b').map fun y i => y i / om i with hxsdef
  have hxs : sr2IvPts pts xs := hpts _ (sr2IvB_region st.cuts sg a' b' hcuts)
  have hxh : sr2IvHull xs x := by
    have h := sr2IvHull_scale hx om
    have e : (fun i => om i * x i / om i) = x := funext fun i => by
      rw [mul_div_cancel_left₀ _ (hompos i).ne']
    rw [e] at h; exact h
  have hu0 := sr2IvB_mem_ofQ (a := (un : ℤ)) (b := 1000) (by norm_num)
  have hlam := sr2IvB_mem_ofQ (a := sl) (b := 1000) (by norm_num)
  have hRm := hR.R
  have hhm := hR.h
  have hCr0 : 0 < Cr := sr2CR_Cr_pos hCpt hCpos hRm hRpos hhm hhpos _ _
  have hs1m : B.s1.mem (s 1 / s 1) := by
    rw [div_self hs1.ne']
    simp only [mem, hS1.1, hS1.2, one_mul, le_refl, and_self]
  have c : Sr2CRCtx p pts s t m e bs Cr ((un : ℤ) / (1000 : ℤ) : ℝ) ((sl : ℝ) / (1000 : ℤ))
      xs st.sumClip := by
    refine
      { hmk := by rw [hpb, hps, hpst, hpsl]; exact hmk
        hu0 := by rw [hpst]; exact hu0
        hlam := by rw [hpsl]; exact hlam
        hB := by rw [hpb]; exact hBm
        hhd := by
          rw [hpb]; show sr2DSmem ⟨sbox.hd0, sbox.hd1, sbox.hd2⟩ _
          rw [e11, e12, e13]; exact ⟨hR.hd0, hR.hd1, hR.hd2⟩
        hpd := by
          rw [hpb]; show sr2DSmem ⟨sbox.pd0, sbox.pd1, sbox.pd2⟩ _
          rw [e14, e15, e16]; exact ⟨hR.pd0, hR.pd1, hR.pd2⟩
        hCpt := by rw [hpb]; exact hCpt'
        hCr := by rw [hpb]; exact hCval
        hCr0 := hCr0.le
        hh := by rw [hpb, e8]; exact hR.h
        hR := by rw [hpb, e9]; exact hR.R
        hL := by rw [hpb, e10]; exact hR.L
        hs := by
          rw [hpb]; show sr2DSmem ⟨sbox.s0, sbox.s1, sbox.s2⟩ _
          rw [e0, e1, e2]; exact ⟨hR.s0, hs1m, hR.s2⟩
        ht := by
          rw [hpb]; show sr2DSmem ⟨sbox.t0, sbox.t1, sbox.t2⟩ _
          rw [e3, e4, e5]; exact ⟨hR.t0, hR.t1, hR.t2⟩
        he := by rw [hpb, e6]; exact hR.eE
        hX := by rw [hpb, e7]; exact hR.X
        hs0 := hs0
        he0 := A.e_pos
        hes := sr2CR_e_lt hz0 hz1 hz2
        hte := fun i => rfl
        hxs := hxs }
  have hH := c.H
  have hP := c.P
  have hlm : p.left.mem p.left.loVal := sr2IvB_mem_loVal hlpt
  have hrm : p.right.mem p.right.loVal := sr2IvB_mem_loVal hrpt
  obtain ⟨hM0, hMi, hvm⟩ := sr2IvB_mkPath_vminus c.hmk _ _ hH hP _ _ Cr _ c.hu0 c.hlam c.C c.hh xs hxs
  obtain ⟨hr0', hri, hvp⟩ := sr2IvB_mkPath_vplus c.hmk _ _ hH hP _ _ Cr _ c.hu0 c.hlam c.C c.hh xs hxs
  refine ⟨(p.sign : ℝ), _, _, ?_, p.left.loVal, p.right.loVal, _, _, hl0, hr0, hM0, hr0', hMi, hri,
    hvm x hxh, hvp x hxh, fun v hv => ?_⟩
  · rw [hps, ← hsg]
    rcases hside with rfl | rfl
    · left; norm_num
    · right; norm_num
  · obtain ⟨hu, hN⟩ := c.pos v hv.1 hv.2
    exact ⟨hu, hN, sr2CR_interval c hxh tr p.left p.right 0 _ _ hchk hlm hrm (hl0.trans hr0)
      le_rfl le_rfl v hv.1 hv.2⟩

/-- `fJ/δ = J` at the contact-era sides. -/
theorem sr2CR_J_eq (a : IncAxes) {z : ℕ → ℝ} (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) :
    fJ (z 0) (z 1) (z 2) a / fDelta (z 0) (z 1) (z 2) = sr2GI_J a (sr2GI_s z) := by
  have hΔ := zb_fDelta_pos (z 0) (z 1) (z 2) hz0 hz1 hz2
  simp only [sr2GI_J, sr2GI_s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  unfold fJ; simp only [fs]; field_simp

/-- **Assembly of the mixed point certificate** at a box enclosing `z` whose `tangent` passes:
any `Cr ≥ max(0, C_true)` and a path certificate for every loss direction give
`Sr2CapPtMix a z`. -/
theorem sr2CR_ptMix {ax : Axes} {τ0 τ1 τ2 : ℤ} (hok : formsOK ax τ0 τ1 τ2 = true) {a : IncAxes}
    (hax : Sr2GIAxes ax a) {z : ℕ → ℝ} (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2)
    {B : Box} (hR : Sr2GIBoxReal B (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_tau τ0 τ1 τ2) a)
    (hhpos : 0 < B.h.lo) {du dv : ℤ} {pts : List V3} {box' : Box} {pts' : List V3}
    (htan : tangent B du dv pts = some (box', pts')) {Cr : ℝ}
    (hCt : sr2CR_Ct a z (sr2GI_tau τ0 τ1 τ2) du dv ≤ Cr) (hCr0 : 0 ≤ Cr)
    (hpath : ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i, sr2CR_om z (sr2GI_tau τ0 τ1 τ2) du dv i * x i = 1 →
      Sr2CapPathOrdReal (sr2GI_s z) (sr2GI_t z) (sr2CR_m z (sr2GI_tau τ0 τ1 τ2) du dv) x
          (sr2GI_e z) (sr2CR_bs z (sr2GI_tau τ0 τ1 τ2)) Cr ∨
        Sr2CapPathBoostReal (sr2GI_s z) (sr2GI_t z) (sr2CR_m z (sr2GI_tau τ0 τ1 τ2) du dv) x
          (sr2GI_e z) (sr2CR_bs z (sr2GI_tau τ0 τ1 τ2)) Cr) :
    Sr2CapPtMix a (z 0) (z 1) (z 2) := by
  set τ := sr2GI_tau τ0 τ1 τ2 with hτdef
  have hτ : ∀ k, 0 < τ k := sr2GI_tau_pos hok
  have A := sr2GI_at z hz0 hz1 hz2
  have ht0 : ∀ k, 0 < sr2GI_t z k := A.t_pos
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmβ, hm2, -, -, -, -⟩ :=
    sr2CR_tan hz0 hz1 hz2 hτ hR htan
  have hΔ := zb_fDelta_pos (z 0) (z 1) (z 2) hz0 hz1 hz2
  have hJ : 0 ≤ sr2GI_J a (sr2GI_s z) := sr2GI_J_nonneg hok hax z hz0 hz1 hz2
  have hJeq := sr2CR_J_eq a hz0 hz1 hz2
  have hfJ : 0 ≤ fJ (z 0) (z 1) (z 2) a := by
    have : fJ (z 0) (z 1) (z 2) a = sr2GI_J a (sr2GI_s z) * fDelta (z 0) (z 1) (z 2) := by
      rw [← hJeq]; field_simp
    rw [this]; positivity
  have hbs := sr2CR_bs_pos hz0 hz1 hz2 hτ
  have hG : 0 < sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2 := by
    have := A.e_pos; have := ht0 0; have := ht0 1; have := ht0 2; positivity
  have hQ : sr2GI_Q a (sr2CR_mu z τ) = (a.t : ℝ) ^ 2 / sr2CR_mu z τ 0 +
      (a.q : ℝ) ^ 2 / sr2CR_mu z τ 1 + (a.p : ℝ) ^ 2 / sr2CR_mu z τ 2 := by
    simp [sr2GI_Q, sr2GI_g]
  have hC : srV (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2CR_mu z τ) -
      (fJ (z 0) (z 1) (z 2) a / fDelta (z 0) (z 1) (z 2)) ^ 2 /
        ((a.t : ℝ) ^ 2 / sr2CR_mu z τ 0 + (a.q : ℝ) ^ 2 / sr2CR_mu z τ 1 +
          (a.p : ℝ) ^ 2 / sr2CR_mu z τ 2) +
      srUForm (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (fun i => sr2CR_mu z τ i - sr2CR_m z τ du dv i)
        (fun i => sr2CR_mu z τ i - sr2CR_m z τ du dv i) ≤
      Cr * (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2) * sr2CR_bs z τ ^ 2 := by
    rw [hJeq, ← hQ]
    have h := hCt
    unfold sr2CR_Ct at h
    rw [div_le_iff₀ (by positivity)] at h
    have e1 : sr2GI_Q a (sr2GI_mu (sr2GI_t z) τ) = sr2GI_Q a (sr2CR_mu z τ) := rfl
    rw [e1] at h
    have e2 : Cr * (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2 * sr2CR_bs z τ ^ 2) =
        Cr * (sr2GI_e z * sr2GI_t z 0 * sr2GI_t z 1 * sr2GI_t z 2) * sr2CR_bs z τ ^ 2 := by ring
    linarith
  have hh : 0 < sr2CS2_h (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) := sr2GI_mem_pos hR.h hhpos
  exact ⟨hfJ, sr2CR_mu z τ, sr2CR_m z τ du dv, sr2CR_bs z τ, Cr, sr2CR_mu_pos hz0 hz1 hz2 hτ,
    sr2CR_mu_sum hz0 hz1 hz2 hτ, sr2CS2_pos_of_beta _ _ ht0 hmβ, sr2CR_m_sum hz0 hz1 hz2 hτ du dv,
    hmβ, hbs, hCr0, hh, hm2, hC, hpath⟩

end Sr2CRMain

/-! ## Node-level forms (`boxAt` at a cone, `z = C.zpt u`) -/

section Node

variable {ax : Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List FT)} {bs : List (List ℕ)}

/-- **A plain sector group at a node** gives ordinary path certificates at `z = C.zpt u`. -/
theorem sr2CR_path (hwf : groupsWF gs = true) (hgs : gs = attachB (formGroups ax τ0 τ1 τ2) bs)
    (hok : formsOK ax τ0 τ1 τ2 = true) (a : IncAxes) (hax : Sr2GIAxes ax a)
    (C : Cone3) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1)
    (hz2 : 0 < C.zpt u 2) {B : Box} (hB : boxAt gs C = some B)
    (st : Settings) (hcuts : 2 ≤ st.cuts.length) (side a' b' un : ℕ) (hside : side = 0 ∨ side = 1)
    (tr : Trace) (hchk : checkGroup st B side a' b' un (.plain tr) = true)
    (x : Fin 3 → ℝ)
    (hx : sr2IvHull (sr2IvRegion st.cuts (1 - 2 * (side : ℤ)) a' b')
      (fun i => sr2CR_om (C.zpt u) (sr2GI_tau τ0 τ1 τ2) st.du st.dv i * x i)) :
    Sr2CapPathOrdReal (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
      (sr2CR_m (C.zpt u) (sr2GI_tau τ0 τ1 τ2) st.du st.dv) x (sr2GI_e (C.zpt u))
      (sr2CR_bs (C.zpt u) (sr2GI_tau τ0 τ1 τ2)) (sr2CR_Cr B st.du st.dv) := by
  obtain ⟨hS, hR⟩ := sr2CR_boxReal hwf hgs hok a hax C u hu hz0 hz1 hz2 hB
  exact sr2CR_path_core hz0 hz1 hz2 (sr2GI_tau_pos hok) hR hS.C_pt hS.pos.1 hS.pos.2.2.2.1
    hS.pos.2.2.2.2.1 hS.S_pt st hcuts side a' b' un hside tr hchk x hx

/-- At a node: `C_true ≤ Cr = sr2CR_Cr B du dv` and `0 < Cr`. -/
theorem sr2CR_Cr_box (hwf : groupsWF gs = true) (hgs : gs = attachB (formGroups ax τ0 τ1 τ2) bs)
    (hok : formsOK ax τ0 τ1 τ2 = true) (a : IncAxes) (hax : Sr2GIAxes ax a)
    (C : Cone3) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1)
    (hz2 : 0 < C.zpt u 2) {B : Box} (hB : boxAt gs C = some B) (du dv : ℤ) :
    sr2CR_Ct a (C.zpt u) (sr2GI_tau τ0 τ1 τ2) du dv ≤ sr2CR_Cr B du dv ∧
      0 < sr2CR_Cr B du dv := by
  obtain ⟨hS, hR⟩ := sr2CR_boxReal hwf hgs hok a hax C u hu hz0 hz1 hz2 hB
  exact ⟨sr2CR_Ct_le hz0 hz1 hz2 (sr2GI_tau_pos hok) hR hS.C_pt du dv,
    sr2CR_Cr_pos hS.C_pt hS.pos.1 hR.R hS.pos.2.2.2.2.1 hR.h hS.pos.2.2.2.1 du dv⟩

/-- **The mixed point certificate at a node** whose box passes `tangent` (for any `pts`). -/
theorem sr2CR_ptMix_box (hwf : groupsWF gs = true)
    (hgs : gs = attachB (formGroups ax τ0 τ1 τ2) bs)
    (hok : formsOK ax τ0 τ1 τ2 = true) (a : IncAxes) (hax : Sr2GIAxes ax a)
    (C : Cone3) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1)
    (hz2 : 0 < C.zpt u 2) {B : Box} (hB : boxAt gs C = some B) {du dv : ℤ} {pts : List V3}
    {box' : Box} {pts' : List V3} (htan : tangent B du dv pts = some (box', pts')) {Cr : ℝ}
    (hCt : sr2CR_Ct a (C.zpt u) (sr2GI_tau τ0 τ1 τ2) du dv ≤ Cr) (hCr0 : 0 ≤ Cr)
    (hpath : ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) →
      ∑ i, sr2CR_om (C.zpt u) (sr2GI_tau τ0 τ1 τ2) du dv i * x i = 1 →
      Sr2CapPathOrdReal (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
          (sr2CR_m (C.zpt u) (sr2GI_tau τ0 τ1 τ2) du dv) x
          (sr2GI_e (C.zpt u)) (sr2CR_bs (C.zpt u) (sr2GI_tau τ0 τ1 τ2)) Cr ∨
        Sr2CapPathBoostReal (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
          (sr2CR_m (C.zpt u) (sr2GI_tau τ0 τ1 τ2) du dv) x
          (sr2GI_e (C.zpt u)) (sr2CR_bs (C.zpt u) (sr2GI_tau τ0 τ1 τ2)) Cr) :
    Sr2CapPtMix a (C.zpt u 0) (C.zpt u 1) (C.zpt u 2) := by
  obtain ⟨hS, hR⟩ := sr2CR_boxReal hwf hgs hok a hax C u hu hz0 hz1 hz2 hB
  exact sr2CR_ptMix hok hax hz0 hz1 hz2 hR hS.pos.2.2.2.1 htan hCt hCr0 hpath

end Node

end Modular
end APSPResearch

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


/-!
# W21 cap item 2: boosted groups, generic lemmas (ModSr2CapBoostLemmas)

* `sr2Bst_pair_lip`: in a Euclidean cone, `x ↦ ⟨c, x⟩` is `1`-Lipschitz for a unit `c`
  (Busemann argument along the ray of `c`, with an explicit ray parameter).
* `sr2Bst_cone`: the radial split at `p0` and both signs of `z`, ending in `sr2CS2_cone`
  (the cone part of `sr2CS2_point`, as a standalone lemma).
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2BstLemmas

/-- **Unit pairings are `1`-Lipschitz** in a Euclidean cone. -/
theorem sr2Bst_pair_lip {Y : Type*} [MetricSpace Y] (T : ConeData Y) (c x y : Y)
    (hc : T.normSq c = 1) : T.pairing c x - T.pairing c y ≤ dist x y := by
  by_contra hcon
  push Not at hcon
  set δ := T.pairing c x - T.pairing c y - dist x y with hδ
  have hδ0 : 0 < δ := by linarith
  set a := dist T.vertex x
  set b := dist T.vertex y
  set d := dist x y
  have ha0 : 0 ≤ a := dist_nonneg
  have hd0 : 0 ≤ d := dist_nonneg
  set lam := (a ^ 2 + 2 * d * a + d ^ 2 + 1) / (2 * δ) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlamδ : 2 * lam * δ = a ^ 2 + 2 * d * a + d ^ 2 + 1 := by
    rw [hlam]; field_simp
  -- distances from the ray point `λc`
  have hD : ∀ w : Y, dist (T.scale lam c) w ^ 2 =
      lam ^ 2 + dist T.vertex w ^ 2 - 2 * lam * T.pairing c w := by
    intro w
    have h := T.dist_sq (T.scale lam c) w
    rw [T.normSq_scale hlam0, hc, T.pairing_scale_left hlam0] at h
    rw [h]; unfold ConeData.normSq; ring
  have hDx := hD x
  have hDy := hD y
  have hvx : dist (T.scale lam c) x ≤ lam + a := by
    have h1 := dist_triangle (T.scale lam c) T.vertex x
    have h2 : dist (T.scale lam c) T.vertex = lam := by
      have h := T.normSq_scale hlam0 c
      rw [hc, mul_one] at h
      unfold ConeData.normSq at h
      rw [dist_comm]
      exact (pow_left_inj₀ dist_nonneg hlam0 (by norm_num : (2 : ℕ) ≠ 0)).mp h
    linarith
  have htri : dist (T.scale lam c) y ≤ dist (T.scale lam c) x + d := dist_triangle _ _ _
  have hsq : dist (T.scale lam c) y ^ 2 ≤ (dist (T.scale lam c) x + d) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg htri 2
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  have hm : d * dist (T.scale lam c) x ≤ d * (lam + a) := mul_le_mul_of_nonneg_left hvx hd0
  nlinarith

/-- **`|z| ≤ s₁`**: the horizontal coordinate at a barycenter `p0 ≠ o`. -/
theorem sr2Bst_zabs {Y : Type*} [MetricSpace Y] (T : ConeData Y) (p0 w0 w2 : Y)
    (hnp0 : 0 < dist T.vertex p0) :
    |(T.pairing p0 w2 - T.pairing p0 w0) / dist T.vertex p0| ≤ dist w0 w2 := by
  set np := dist T.vertex p0
  have hk : (0 : ℝ) ≤ 1 / np := by positivity
  set Q := T.scale (1 / np) p0
  have hQ : T.normSq Q = 1 := by
    rw [T.normSq_scale hk]; show (1 / np) ^ 2 * np ^ 2 = 1; field_simp
  have hQw : ∀ w, T.pairing Q w = T.pairing p0 w / np := fun w => by
    rw [T.pairing_scale_left hk]; ring
  have e : (T.pairing p0 w2 - T.pairing p0 w0) / np = T.pairing Q w2 - T.pairing Q w0 := by
    rw [hQw, hQw]; ring
  rw [e, abs_le]
  constructor
  · have := sr2Bst_pair_lip T Q w0 w2 hQ; linarith
  · have := sr2Bst_pair_lip T Q w2 w0 hQ; rw [dist_comm] at this; linarith

/-- **Bound (4), first half, retaining `t`**: with `∑K ≤ Λ(A + vZ*) − t`, the lower bound of
`sr2Bound4_Q` improves by `b₂ t`. -/
theorem sr2Bst_bound4Q (p hvec x K : Fin 3 → ℝ) (u R h v γ b2 Λ C A Z Q tt : ℝ)
    (hK : ∀ i, 0 ≤ K i) (hKs : K 0 + K 1 + K 2 ≤ Λ * (A + v * Z) - tt) (hΛ0 : 0 ≤ Λ)
    (hΛC : Λ ≤ C) (hb2 : 0 ≤ b2) (hb2i : ∀ i, γ * hvec i - p i ≤ b2)
    (hzero : sr2Dot hvec (fun i => Λ * x i) - sr2Dot hvec K = h * v)
    (hQ : Q = u * R - (sr2Dot p (fun i => Λ * x i) - sr2Dot p K)) :
    u * R - (C * max 0 (sr2Dot p x - γ * sr2Dot hvec x + b2 * (A + v * Z)) + γ * h * v) +
      b2 * tt ≤ Q := by
  set w := sr2Dot p x - γ * sr2Dot hvec x + b2 * (A + v * Z)
  have hpK : -(b2 * (K 0 + K 1 + K 2)) ≤ sr2Dot p K - γ * sr2Dot hvec K := by
    simp only [sr2Dot]
    have h0 := mul_le_mul_of_nonneg_right (hb2i 0) (hK 0)
    have h1 := mul_le_mul_of_nonneg_right (hb2i 1) (hK 1)
    have h2 := mul_le_mul_of_nonneg_right (hb2i 2) (hK 2)
    linarith
  have hLp : sr2Dot p (fun i => Λ * x i) = Λ * sr2Dot p x := by simp [sr2Dot]; ring
  have hLh : sr2Dot hvec (fun i => Λ * x i) = Λ * sr2Dot hvec x := by simp [sr2Dot]; ring
  have hΛw : Λ * w ≤ C * max 0 w := sr2CS2_mul_le_max hΛ0 hΛC
  rw [hLh] at hzero
  rw [hQ, hLp]
  have hz2 : γ * (Λ * sr2Dot hvec x) - γ * sr2Dot hvec K = γ * (h * v) := by
    rw [← hzero]; ring
  have hw : Λ * w = Λ * sr2Dot p x - γ * (Λ * sr2Dot hvec x) + b2 * (Λ * (A + v * Z)) := by
    simp only [w]; ring
  have hb := mul_le_mul_of_nonneg_left hKs hb2
  have : γ * h * v = γ * (h * v) := by ring
  have : b2 * (Λ * (A + v * Z) - tt) = b2 * (Λ * (A + v * Z)) - b2 * tt := by ring
  linarith

set_option maxHeartbeats 4000000 in
/-- **The second cone** (the end of `sr2CS2_point`): at a barycenter `p0 ≠ o` with vanishing
`H` projection and nonzero horizontal coordinate `zz`, the radial split and `sr2CS2_cone`
(for either sign of `zz`) give `False`. -/
theorem sr2Bst_cone {X : Type} [MetricSpace X] (hX : CATZero X) (O : X)
    (H1 : SpectralPlacementPrices ℂ (TangentCone hX O)) (v : Fin 3 → TangentCone hX O)
    (hdiag1 : H1.diagonal {v 0, v 1, v 2} ≤ 1)
    (p0 : TangentCone hX O) (n : Fin 3 → ℝ) (hn0 : ∀ a, 0 < n a) (hn1 : n 0 + n 1 + n 2 = 1)
    (hmin : ∀ y : TangentCone hX O,
      ∑ a, n a * dist p0 (v a) ^ 2 ≤ ∑ a, n a * dist y (v a) ^ 2)
    (hnp0 : 0 < dist (TangentCone.coneData hX O).vertex p0)
    (hH0' : (TangentCone.coneData hX O).pairing p0 (v 0) -
      2 * (TangentCone.coneData hX O).pairing p0 (v 1) +
      (TangentCone.coneData hX O).pairing p0 (v 2) = 0)
    (zz : ℝ) (hzz : zz = ((TangentCone.coneData hX O).pairing p0 (v 2) -
      (TangentCone.coneData hX O).pairing p0 (v 0)) / dist (TangentCone.coneData hX O).vertex p0)
    (hz0 : zz ≠ 0)
    (s t : Fin 3 → ℝ) (e : ℝ) (he : e = s 0 + s 1 + s 2 - 2) (he0 : 0 < e)
    (hs0 : ∀ a, 0 < s a) (hs1 : ∀ a, s a ≤ 1) (ht : ∀ a, t a = 2 * s a - e)
    (ht0 : ∀ a, 0 < t a) (hN0 : ∀ a, 0 < srBeta t n a)
    (hd_le_s : dist (v 1) (v 2) ≤ s 0 ∧ dist (v 0) (v 2) ≤ s 1 ∧ dist (v 0) (v 1) ≤ s 2)
    (bs : ℝ) (hbs : 0 < bs) (n2 : ℝ → Fin 3 → ℝ) (Tst : ℝ → ℝ)
    (hn2 : ∀ θ, (∀ a, 0 < srBeta t (n2 θ) a) →
      (∀ a, 0 < n2 θ a) ∧ n2 θ 0 + n2 θ 1 + n2 θ 2 = 1 ∧
      ∑ k, srBeta t (n2 θ) k * sr2CS2_level_Y (TangentCone.catZero hX O) v p0 s t n e k ≤
        (e * t 0 * t 1 * t 2) * bs ^ 2 * Tst θ)
    (k : Bool) (c U α d0 f : ℝ) (hf : 0 ≤ f) (hfz : f * s 1 ^ 2 ≤ zz ^ 2)
    (hm : s 1 < 2 * sr2CS2_m s)
    (hc : 0 < c) (hcb : c ≤ Real.sqrt f * sr2CS2_bp k s f)
    (hU : 1 / (sr2CS2_bp k s f * sr2CS2_I s) ≤ U) (hα0 : 0 ≤ α) (hα : α ≤ sr2CS2_Ip k s ^ 2 / 6)
    (hsgn : ∀ plus : Bool, ∃ (W : Fin 3 → ℝ) (θ : ℝ), (∀ a, W a < 1) ∧
      Sr2CornerRealK k (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) ((s 0 - s 2) / s 1)
        c U α d0 plus ∧
      (∀ a, 0 < srBeta t (n2 θ) a) ∧
      Sr2CS2Excl W (fun i => srBeta t n i / bs) (fun i => srBeta t (n2 θ) i / bs) (Tst θ)) :
    False := by
  set hY1 := TangentCone.catZero hX O with hY1def
  obtain ⟨up, um, hop, hu1, hpar, hpair⟩ := sr2CS2_split hX O v p0 hnp0
  set T1 := TangentCone.coneData hX O with hT1def
  set np0 := dist T1.vertex p0 with hnp0def
  have hcoord : (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 0)) -
      (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 1)) = -zz / 2 ∧
      (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 2)) -
      (TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v 1)) = zz / 2 := by
    rw [hpair 0, hpair 1, hpair 2, hzz]
    have hn : np0 ≠ 0 := hnp0.ne'
    constructor
    · field_simp; linarith
    · field_simp; linarith
  have hd'_le : dist (TangentCone.log hY1 p0 (v 1)) (TangentCone.log hY1 p0 (v 2)) ≤ s 0 ∧
      dist (TangentCone.log hY1 p0 (v 0)) (TangentCone.log hY1 p0 (v 2)) ≤ s 1 ∧
      dist (TangentCone.log hY1 p0 (v 0)) (TangentCone.log hY1 p0 (v 1)) ≤ s 2 :=
    ⟨(TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.1,
     (TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.2.1,
     (TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.2.2⟩
  rcases lt_or_gt_of_ne hz0 with hzn | hzp
  · have hpm : ∀ k, (TangentCone.coneData hY1 p0).pairing um (TangentCone.log hY1 p0 (v k)) =
        -(TangentCone.coneData hY1 p0).pairing up (TangentCone.log hY1 p0 (v k)) :=
      fun k => by have := hpar k; unfold ConeData.Parallel at this; linarith
    exact sr2CS2_cone hY1 H1 v hdiag1 p0 n hn0 hn1 hmin um up hop.symm
      (by rw [← hop.1]; exact hu1) (fun k => (hpar k).symm) (-zz) (by linarith)
      (by rw [hpm 0, hpm 1, hpm 2]; constructor <;> linarith [hcoord.1, hcoord.2])
      s t e he he0 hs0 hs1 ht ht0 hN0 hd'_le bs hbs n2 Tst hn2 k ((s 0 - s 2) / s 1) c U α d0 f
      rfl hf (by rw [neg_sq]; exact hfz) hm hc hcb hU hα0 hα hsgn
  · exact sr2CS2_cone hY1 H1 v hdiag1 p0 n hn0 hn1 hmin up um hop hu1 hpar zz hzp hcoord
      s t e he he0 hs0 hs1 ht ht0 hN0 hd'_le bs hbs n2 Tst hn2 k ((s 0 - s 2) / s 1) c U α d0 f
      rfl hf hfz hm hc hcb hU hα0 hα hsgn

end Sr2BstLemmas

end Modular
end APSPResearch

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W21 cap item 2: the balancing zero of one path (ModSr2CapBoostZero)

`sr2Bst_zero` is the middle part of `sr2CS2_point` as a standalone lemma: in the first tangent
cone `T_O X` (sites `v`, first masses `m`, loss direction `x` with `Λx = L`), a path frame
(sign `ε`, `u(v) = u₀ + λv`, vertex tests at `v₋ ≤ 0 ≤ v₊`, `u > 0` and `N > 0` on `[v₋, v₊]`)
has a zero `vs` of the perpendicular projection. At the barycenter `p0` of the masses
`n = m + b*(ε u(vs) P* + vs H*)` it returns the identities used afterwards, with the radial
term **retained**: `ΣK = Λ(A + vs Z*) + P_m/(G b*²)` (not only `≤`).
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2BstZero

/-- The second-center masses `n(w) = m + b*(ε u(w) P* + w H*)`. -/
noncomputable def sr2Bst_n (s t m : Fin 3 → ℝ) (e bs ε u0 lam w : ℝ) : Fin 3 → ℝ :=
  fun k => m k + bs * (ε * (u0 + lam * w) * sr2CS2_P s t e k + w * sr2CS2_H t k)

/-- The scaled second loss vector `K_k = β_k(m) Y'_k/(G b*²)` at the barycenter `p0`. -/
noncomputable def sr2Bst_Kc {X : Type} [MetricSpace X] (hX : CATZero X) (O : X)
    (v : Fin 3 → TangentCone hX O) (p0 : TangentCone hX O) (s t m : Fin 3 → ℝ)
    (e bs ε u0 lam w : ℝ) : Fin 3 → ℝ :=
  fun k => srBeta t m k *
    sr2CS2_level_Y (TangentCone.catZero hX O) v p0 s t (sr2Bst_n s t m e bs ε u0 lam w) e k /
      (sr2CS2_G t e * bs ^ 2)

/-- The first divided loss vector `Y` at the first center. -/
noncomputable def sr2Bst_Y1 {X : Type} [MetricSpace X] (hX : CATZero X) (O : X)
    (v : Fin 3 → TangentCone hX O) (s t m r : Fin 3 → ℝ) (e : ℝ) : Fin 3 → ℝ :=
  srDivLoss t m (zbD m r ![dist (v 1) (v 2), dist (v 0) (v 2), dist (v 0) (v 1)])
    (fun k => s k ^ 2 - ![dist (v 1) (v 2), dist (v 0) (v 2), dist (v 0) (v 1)] k ^ 2) e

theorem sr2Bst_beta_n (s t m : Fin 3 → ℝ) (e bs ε u0 lam w : ℝ) (hbs : 0 < bs)
    (ht0 : ∀ k, 0 < t k) (k : Fin 3) :
    srBeta t (sr2Bst_n s t m e bs ε u0 lam w) k = bs * sr2CS2_N s t m e bs ε u0 lam w k := by
  have := hbs.ne'; have := (ht0 0).ne'; have := (ht0 1).ne'; have := (ht0 2).ne'
  simp only [sr2CS2_N, sr2CS2_B, srBeta, sr2Bst_n]; field_simp; ring

set_option maxHeartbeats 16000000 in
theorem sr2Bst_zero {X : Type} [MetricSpace X] (hX : CATZero X) (O : X)
    (H1 : SpectralPlacementPrices ℂ (TangentCone hX O)) (v : Fin 3 → TangentCone hX O)
    (hdiag1 : H1.diagonal {v 0, v 1, v 2} ≤ 1)
    (s t : Fin 3 → ℝ) (e : ℝ) (he : e = s 0 + s 1 + s 2 - 2) (he0 : 0 < e)
    (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k ≤ 1) (ht : ∀ k, t k = 2 * s k - e)
    (ht0 : ∀ k, 0 < t k)
    (r : Fin 3 → ℝ) (hr : ∀ k, (TangentCone.coneData hX O).normSq (v k) = r k ^ 2)
    (hd_le_s : dist (v 1) (v 2) ≤ s 0 ∧ dist (v 0) (v 2) ≤ s 1 ∧ dist (v 0) (v 1) ≤ s 2)
    (m : Fin 3 → ℝ) (hm1 : m 0 + m 1 + m 2 = 1) (hB0 : ∀ k, 0 < srBeta t m k)
    (hPm : ∀ p : TangentCone hX O, ∑ k, m k * (TangentCone.coneData hX O).pairing p (v k) ≤ 0)
    (bs Cr Λ : ℝ) (hbs : 0 < bs) (hΛ0 : 0 ≤ Λ) (hΛC : Λ ≤ Cr) (hh0 : 0 < sr2CS2_h s t e)
    (hUHP : srUForm s t e (sr2CS2_H t) (sr2CS2_P s t e) = 0)
    (hHs_sum : sr2CS2_H t 0 + sr2CS2_H t 1 + sr2CS2_H t 2 = 0)
    (hPs_sum : sr2CS2_P s t e 0 + sr2CS2_P s t e 1 + sr2CS2_P s t e 2 = 0)
    (x : Fin 3 → ℝ)
    (hxL : ∀ i, Λ * x i = srBeta t m i * sr2Bst_Y1 hX O v s t m r e i / (sr2CS2_G t e * bs ^ 2))
    (ε u0 lam vlo vhi M rr : ℝ) (hε : ε = 1 ∨ ε = -1) (hvlo : vlo ≤ 0) (hvhi : 0 ≤ vhi)
    (hM0 : 0 ≤ M) (hrr0 : 0 ≤ rr)
    (hM : ∀ i, sr2CS2_hv t m bs i ≤ M) (hrr : ∀ i, -sr2CS2_hv t m bs i ≤ rr)
    (htlo : sr2CS2_h s t e * vlo + Cr * (-sr2Dot (sr2CS2_hv t m bs) x +
      M * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vlo * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) ≤ 0)
    (hthi : 0 ≤ sr2CS2_h s t e * vhi - Cr * (sr2Dot (sr2CS2_hv t m bs) x +
      rr * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vhi * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))))
    (hIcc : ∀ w ∈ Icc vlo vhi, 0 < u0 + lam * w ∧
      ∀ i, 0 < sr2CS2_N s t m e bs ε u0 lam w i) :
    ∃ vs ∈ Icc vlo vhi, ∃ p0 : TangentCone hX O,
      (∀ k, 0 < sr2Bst_n s t m e bs ε u0 lam vs k) ∧
      sr2Bst_n s t m e bs ε u0 lam vs 0 + sr2Bst_n s t m e bs ε u0 lam vs 1 +
        sr2Bst_n s t m e bs ε u0 lam vs 2 = 1 ∧
      (∀ y : TangentCone hX O, ∑ k, sr2Bst_n s t m e bs ε u0 lam vs k * dist p0 (v k) ^ 2 ≤
        ∑ k, sr2Bst_n s t m e bs ε u0 lam vs k * dist y (v k) ^ 2) ∧
      (TangentCone.coneData hX O).pairing p0 (v 0) -
        2 * (TangentCone.coneData hX O).pairing p0 (v 1) +
        (TangentCone.coneData hX O).pairing p0 (v 2) = 0 ∧
      dist (TangentCone.coneData hX O).vertex p0 ^ 2 =
        ∑ k, m k * (TangentCone.coneData hX O).pairing p0 (v k) +
        bs * (ε * (u0 + lam * vs) *
          ∑ k, sr2CS2_P s t e k * (TangentCone.coneData hX O).pairing p0 (v k)) ∧
      ε * (∑ k, sr2CS2_P s t e k * (TangentCone.coneData hX O).pairing p0 (v k)) /
          (sr2CS2_G t e * bs) =
        (u0 + lam * vs) * sr2CS2_R s t e - (sr2Dot (sr2CS2_pv s t m e bs ε) (fun i => Λ * x i) -
          sr2Dot (sr2CS2_pv s t m e bs ε) (sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs)) ∧
      sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) -
          sr2Dot (sr2CS2_hv t m bs) (sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs) =
        sr2CS2_h s t e * vs ∧
      (∀ k, 0 ≤ sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs k) ∧
      sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs 0 + sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs 1 +
        sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs 2 =
        Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) +
        (∑ k, m k * (TangentCone.coneData hX O).pairing p0 (v k)) /
          (sr2CS2_G t e * bs ^ 2) := by
  set hY1 := TangentCone.catZero hX O with hY1def
  set T1 := TangentCone.coneData hX O with hT1def
  set G := sr2CS2_G t e with hGdef
  have hG : 0 < G := by
    simp only [hGdef, sr2CS2_G]
    exact mul_pos (mul_pos (mul_pos he0 (ht0 0)) (ht0 1)) (ht0 2)
  have hGb : 0 < G * bs ^ 2 := by positivity
  set d : Fin 3 → ℝ := ![dist (v 1) (v 2), dist (v 0) (v 2), dist (v 0) (v 1)] with hddef
  obtain ⟨Y1, hY1eq⟩ : ∃ Y1 : Fin 3 → ℝ,
      Y1 = fun k => srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e k := ⟨_, rfl⟩
  have hxL' : ∀ i, Λ * x i = srBeta t m i * Y1 i / (G * bs ^ 2) := fun i => by
    rw [hxL i, hY1eq]; rfl
  clear hxL
  let n_fam : ℝ → Fin 3 → ℝ := fun val => sr2Bst_n s t m e bs ε u0 lam val
  have hn_sum : ∀ val, n_fam val 0 + n_fam val 1 + n_fam val 2 = 1 := fun val => by
    simp only [n_fam, sr2Bst_n]
    linear_combination hm1 + bs * ε * (u0 + lam * val) * hPs_sum + bs * val * hHs_sum
  have hβn : ∀ val k, srBeta t (n_fam val) k = bs * sr2CS2_N s t m e bs ε u0 lam val k :=
    fun val k => sr2Bst_beta_n s t m e bs ε u0 lam val hbs ht0 k
  have hNb : ∀ val ∈ Icc vlo vhi, ∀ k, 0 < srBeta t (n_fam val) k := fun val hv k => by
    rw [hβn]; exact mul_pos hbs ((hIcc val hv).2 k)
  have hn_pos : ∀ val ∈ Icc vlo vhi, ∀ k, 0 < n_fam val k := fun val hv =>
    sr2CS2_pos_of_beta t _ ht0 (hNb val hv)
  let p0_fam : ℝ → TangentCone hX O := fun val =>
    if hv : val ∈ Icc vlo vhi then
      (sr_cat0_barycenter hY1 (by norm_num) v (n_fam val) (hn_pos val hv)).choose
    else T1.vertex
  have hp0_min : ∀ val ∈ Icc vlo vhi, ∀ y : TangentCone hX O,
      ∑ k, n_fam val k * dist (p0_fam val) (v k) ^ 2 ≤ ∑ k, n_fam val k * dist y (v k) ^ 2 := by
    intro val hv y
    simp only [p0_fam, dite_cond_eq_true (eq_true hv)]
    exact (sr_cat0_barycenter hY1 (by norm_num) v (n_fam val) (hn_pos val hv)).choose_spec.1 y
  have hp0_cont : ContinuousOn p0_fam (Icc vlo vhi) :=
    sr_barycenter_continuousOn hY1 v n_fam p0_fam (Icc vlo vhi)
      (fun k => by simp only [n_fam, sr2Bst_n]; fun_prop)
      (fun val hv k => (hn_pos val hv k).le)
      (fun val _ => by simpa [Fin.sum_univ_three] using hn_sum val) hp0_min
  let P_vec : ℝ → Fin 3 → ℝ := fun val k => T1.pairing (p0_fam val) (v k)
  let PH : ℝ → ℝ := fun val => ∑ k, sr2CS2_H t k * P_vec val k
  let PP : ℝ → ℝ := fun val => ∑ k, sr2CS2_P s t e k * P_vec val k
  let Pm : ℝ → ℝ := fun val => ∑ k, m k * P_vec val k
  let nsq : ℝ → ℝ := fun val => T1.normSq (p0_fam val)
  let d'_fam : ℝ → Fin 3 → ℝ := fun val =>
    ![dist (TangentCone.log hY1 (p0_fam val) (v 1)) (TangentCone.log hY1 (p0_fam val) (v 2)),
      dist (TangentCone.log hY1 (p0_fam val) (v 0)) (TangentCone.log hY1 (p0_fam val) (v 2)),
      dist (TangentCone.log hY1 (p0_fam val) (v 0)) (TangentCone.log hY1 (p0_fam val) (v 1))]
  let Y2 : ℝ → Fin 3 → ℝ := fun val => sr2CS2_level_Y hY1 v (p0_fam val) s t (n_fam val) e
  let Kc : ℝ → Fin 3 → ℝ := fun val k => srBeta t m k * Y2 val k / (G * bs ^ 2)
  have hPH_cont : ContinuousOn PH (Icc vlo vhi) := by
    refine continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ?_
    unfold P_vec ConeData.pairing ConeData.normSq
    exact ((((continuous_dist.comp_continuousOn (continuousOn_const.prodMk hp0_cont)).pow 2).add
      continuousOn_const).sub ((continuous_dist.comp_continuousOn
        (hp0_cont.prodMk continuousOn_const)).pow 2)).div_const 2
  have hhr' : ∀ val k, dist (p0_fam val) (v k) ^ 2 = r k ^ 2 - 2 * P_vec val k + nsq val :=
    fun val k => by
      have h := T1.dist_sq (p0_fam val) (v k)
      have hn : T1.normSq (v k) = r k ^ 2 := hr k
      rw [hn] at h; dsimp only [P_vec, nsq]; linarith
  have hPn_eq : ∀ val ∈ Icc vlo vhi, nsq val =
      Pm val + bs * (ε * (u0 + lam * val) * PP val + val * PH val) := fun val hv => by
    have hrad := sr_radial_stationarity T1 v (n_fam val)
      (by simpa [Fin.sum_univ_three] using hn_sum val) (p0_fam val) (hp0_min val hv)
    have hcomm : ∑ k, n_fam val k * T1.pairing (v k) (p0_fam val) =
        ∑ k, n_fam val k * P_vec val k :=
      Finset.sum_congr rfl fun k _ => by rw [T1.pairing_comm]
    have hsplit : ∑ k, n_fam val k * P_vec val k =
        Pm val + bs * (ε * (u0 + lam * val) * PP val + val * PH val) := by
      simp only [n_fam, sr2Bst_n, Pm, PP, PH, Fin.sum_univ_three]; ring
    linarith
  have hY2nn : ∀ val ∈ Icc vlo vhi, ∀ k, 0 ≤ Y2 val k := fun val hv k => by
    have hnn := sr_barycenter_divLoss_nonneg hY1 H1 v hdiag1 (p0_fam val) (n_fam val)
      (hn_pos val hv) (hn_sum val) (hp0_min val hv) s t e he he0 hs0 hs1 ht ht0
      (hNb val hv) ⟨(TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.1,
        (TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.2.1,
        (TangentCone.dist_log_le hY1 _ _ _).trans hd_le_s.2.2⟩
    exact hnn.2.2 k
  have hKc0 : ∀ val ∈ Icc vlo vhi, ∀ k, 0 ≤ Kc val k := fun val hv k =>
    div_nonneg (mul_nonneg (hB0 k).le (hY2nn val hv k)) hGb.le
  have hKeq : ∀ val ∈ Icc vlo vhi,
      ∑ k, srBeta t m k * Y2 val k = ∑ k, srBeta t (n_fam val) k * Y1 k + Pm val := by
    intro val hv
    have hPn_v : ∑ k, n_fam val k * P_vec val k = nsq val := by
      have := hPn_eq val hv
      simp only [n_fam, sr2Bst_n, Pm, PP, PH, Fin.sum_univ_three] at this ⊢; linarith
    have := sr_secondBary_sumK_eq s t m (n_fam val) r (fun a => dist (p0_fam val) (v a)) d
      (d'_fam val) e (P_vec val) (nsq val) he (ht 0) (ht 1) (ht 2) (ht0 0).ne' (ht0 1).ne'
      (ht0 2).ne' hm1 (hn_sum val) (hhr' val) hPn_v
    have h2 : ∑ k, srBeta t m k * Y2 val k - ∑ k, srBeta t (n_fam val) k * Y1 k = Pm val := by
      rw [hY1eq]; exact this
    linarith
  have hKcs : ∀ val ∈ Icc vlo vhi, Kc val 0 + Kc val 1 + Kc val 2 =
      Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        val * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) +
        Pm val / (G * bs ^ 2) := by
    intro val hv
    have hL : ∑ k, srBeta t m k * Y2 val k / (G * bs ^ 2) = Kc val 0 + Kc val 1 + Kc val 2 := by
      rw [Fin.sum_univ_three]
    have hR : (∑ k, srBeta t (n_fam val) k * Y1 k) / (G * bs ^ 2) =
        Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          val * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) := by
      have e1 : Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          val * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) =
          ∑ k, (1 + (u0 + lam * val) * sr2CS2_pv s t m e bs ε k + val * sr2CS2_hv t m bs k) *
            (Λ * x k) := by
        simp only [sr2Dot, Fin.sum_univ_three]; ring
      rw [e1]; simp only [hxL', Finset.sum_div, hβn]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := (hB0 k).ne'; have := hbs.ne'; have := hG.ne'
      simp only [sr2CS2_N, sr2CS2_pv, sr2CS2_hv, sr2CS2_B]; field_simp
    rw [← hL, ← hR, ← Finset.sum_div, hKeq val hv, add_div]
  -- identities for `P_{H*}` and `P_{P*}`
  have hPq : ∀ val (q : Fin 3 → ℝ), q 0 + q 1 + q 2 = 0 →
      ∑ k, q k * P_vec val k = bs * (ε * (u0 + lam * val) * srUForm s t e q (sr2CS2_P s t e) +
        val * srUForm s t e q (sr2CS2_H t)) - ∑ k, srBeta t q k * (Y1 k - Y2 val k) := by
    intro val q hq
    have hpq := sr_secondBary_Pq s t m (n_fam val) r (fun a => dist (p0_fam val) (v a)) d
      (d'_fam val) q e (P_vec val) (nsq val) he (ht 0) (ht 1) (ht 2) (ht0 0).ne' (ht0 1).ne'
      (ht0 2).ne' hm1 (hn_sum val) hq (hhr' val)
    have hδ : srUForm s t e q (fun i => n_fam val i - m i) =
        bs * (ε * (u0 + lam * val) * srUForm s t e q (sr2CS2_P s t e) +
          val * srUForm s t e q (sr2CS2_H t)) := by
      simp only [srUForm, n_fam, sr2Bst_n, Fin.sum_univ_three]; ring
    rw [hY1eq, ← hδ]; exact hpq
  have hUPH : srUForm s t e (sr2CS2_P s t e) (sr2CS2_H t) = 0 := by
    rw [srUForm_symm]; exact hUHP
  have hPH : ∀ val, PH val / (G * bs) = sr2CS2_h s t e * val -
      (sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) - sr2Dot (sr2CS2_hv t m bs) (Kc val)) := by
    intro val
    have h1 := hPq val (sr2CS2_H t) hHs_sum
    simp only [PH] at h1 ⊢
    rw [h1, hUHP]
    have := (hB0 0).ne'; have := (hB0 1).ne'; have := (hB0 2).ne'; have := hbs.ne'
    have := hG.ne'
    simp only [sr2Dot, hxL', Kc, sr2CS2_hv, sr2CS2_B, sr2CS2_h, Fin.sum_univ_three, ← hGdef]
    field_simp; ring
  have hPP : ∀ val, ε * PP val / (G * bs) = (u0 + lam * val) * sr2CS2_R s t e -
      (sr2Dot (sr2CS2_pv s t m e bs ε) (fun i => Λ * x i) -
        sr2Dot (sr2CS2_pv s t m e bs ε) (Kc val)) := by
    intro val
    have h1 := hPq val (sr2CS2_P s t e) hPs_sum
    simp only [PP] at h1 ⊢
    rw [h1, hUPH]
    have := (hB0 0).ne'; have := (hB0 1).ne'; have := (hB0 2).ne'; have := hbs.ne'
    have := hG.ne'
    simp only [sr2Dot, hxL', Kc, sr2CS2_pv, sr2CS2_B, sr2CS2_R, Fin.sum_univ_three, ← hGdef]
    rcases hε with rfl | rfl <;> (field_simp; ring)
  -- the zero
  have hKs_le : ∀ val ∈ Icc vlo vhi, Kc val 0 + Kc val 1 + Kc val 2 ≤
      Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        val * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) := by
    intro val hv
    rw [hKcs val hv]
    have : Pm val / (G * bs ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hPm _) hGb.le
    linarith
  have hφc : ContinuousOn (fun val => sr2CS2_h s t e * val -
      (sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) - sr2Dot (sr2CS2_hv t m bs) (Kc val)))
      (Icc vlo vhi) :=
    (hPH_cont.div_const (G * bs)).congr fun val _ => (hPH val).symm
  obtain ⟨vs, hvs, hφ0⟩ := sr2Perp_zero (by linarith) hφc
    (sr2Perp_minus _ x _ _ vlo Λ Cr M _ _ hh0.le hvlo (hKc0 vlo ⟨le_rfl, by linarith⟩)
      (hKs_le vlo ⟨le_rfl, by linarith⟩) hM0 hM hΛ0 hΛC htlo)
    (sr2Perp_plus _ x _ _ vhi Λ Cr rr _ _ hh0.le hvhi (hKc0 vhi ⟨by linarith, le_rfl⟩)
      (hKs_le vhi ⟨by linarith, le_rfl⟩) hrr0 hrr hΛ0 hΛC hthi)
  have hPH0 : PH vs = 0 := by
    have h := hPH vs; rw [hφ0] at h
    rcases div_eq_zero_iff.mp h with h | h
    · exact h
    · exact absurd h (by positivity)
  have hH0' : P_vec vs 0 - 2 * P_vec vs 1 + P_vec vs 2 = 0 := by
    have h := hPH0
    simp only [PH, sr2CS2_H, srHvec, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    have ht1 := (ht0 1).ne'
    have : t 1 * (P_vec vs 0 - 2 * P_vec vs 1 + P_vec vs 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' ht1
    · exact h'
  have hKfun : sr2Bst_Kc hX O v (p0_fam vs) s t m e bs ε u0 lam vs = Kc vs := rfl
  refine ⟨vs, hvs, p0_fam vs, hn_pos vs hvs, hn_sum vs, hp0_min vs hvs, hH0', ?_, ?_, ?_,
    ?_, ?_⟩
  · have h := hPn_eq vs hvs
    rw [hPH0, mul_zero, add_zero] at h
    exact h
  · rw [hKfun]; exact hPP vs
  · rw [hKfun]; have h := hPH vs; rw [hφ0] at h; linarith
  · rw [hKfun]; exact hKc0 vs hvs
  · rw [hKfun]; exact hKcs vs hvs

end Sr2BstZero

end Modular
end APSPResearch

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W21 cap item 2: closing one leaf (ModSr2CapBoostFinish)

* `sr2Bst_finish`: with a credit `cr` already subtracted from `ΣK` and the leaf alternative
  `f > 1` or `Sr2BstAng … f cr`, a bound `f s₁² ≤ zz²` at `p0 ≠ o` is contradictory
  (`f > 1` against `|zz| ≤ s₁`; otherwise `sr2Bst_cone`).
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2BstFinish

/-- At a zero (`P₀ − 2P₁ + P₂ = 0`), `P_{P*} = P₂ − P₀` and `P_{H*} = 0`. -/
theorem sr2Bst_PP_eq (s t P : Fin 3 → ℝ) (e : ℝ) (hH0' : P 0 - 2 * P 1 + P 2 = 0) :
    ∑ k, sr2CS2_P s t e k * P k = P 2 - P 0 ∧ ∑ k, sr2CS2_H t k * P k = 0 := by
  constructor
  · simp only [sr2CS2_P, sr2CS2_H, srZ, srHvec, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (sr2CS2_a s t e * t 1 / 2) * hH0'
  · simp only [sr2CS2_H, srHvec, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (-(t 1) / 2) * hH0'

set_option maxHeartbeats 4000000 in
/-- **Bound (4) at a zero**, retaining the radial term. Scalars: `P k = ⟨p0, v_k⟩`, `np = |p0|`. -/
theorem sr2Bst_four (s t m x K P : Fin 3 → ℝ) (e bs Cr Λ ε u0 lam vs np γ b2 f : ℝ)
    (he0 : 0 < e) (hs1 : 0 < s 1) (ht0 : ∀ k, 0 < t k) (hbs : 0 < bs) (hε : ε = 1 ∨ ε = -1)
    (hu : 0 < u0 + lam * vs) (hΛ0 : 0 ≤ Λ) (hΛC : Λ ≤ Cr) (hnp : 0 ≤ np)
    (hP0 : np = 0 → ∀ k, P k = 0)
    (hPm : ∑ k, m k * P k ≤ 0)
    (hnsq : np ^ 2 = ∑ k, m k * P k + bs * (ε * (u0 + lam * vs) * ∑ k, sr2CS2_P s t e k * P k))
    (hH0' : P 0 - 2 * P 1 + P 2 = 0)
    (hPP : ε * (∑ k, sr2CS2_P s t e k * P k) / (sr2CS2_G t e * bs) =
        (u0 + lam * vs) * sr2CS2_R s t e - (sr2Dot (sr2CS2_pv s t m e bs ε) (fun i => Λ * x i) -
          sr2Dot (sr2CS2_pv s t m e bs ε) K))
    (hzero : sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) - sr2Dot (sr2CS2_hv t m bs) K =
        sr2CS2_h s t e * vs)
    (hK0 : ∀ k, 0 ≤ K k)
    (hKs : K 0 + K 1 + K 2 = Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) +
        (∑ k, m k * P k) / (sr2CS2_G t e * bs ^ 2))
    (hb2 : 0 ≤ b2) (hb2i : ∀ i, γ * sr2CS2_hv t m bs i - sr2CS2_pv s t m e bs ε i ≤ b2)
    (hf0 : 0 < f)
    (hfdef : f * s 1 ^ 2 ≤ sr2CS2_G t e * (sr2CS2_R s t e -
      (Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs ε) x - γ * sr2Dot (sr2CS2_hv t m bs) x +
        b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) +
        γ * sr2CS2_h s t e * vs) / (u0 + lam * vs))) :
    0 < np ∧ f * s 1 ^ 2 ≤ ((P 2 - P 0) / np) ^ 2 ∧
      (u0 + lam * vs) * f / (sr2CS2_G t e / s 1 ^ 2) +
        b2 * (-(∑ k, m k * P k) / (sr2CS2_G t e * bs ^ 2)) ≤
      ε * (∑ k, sr2CS2_P s t e k * P k) / (sr2CS2_G t e * bs) := by
  set G := sr2CS2_G t e with hGdef
  have hG : 0 < G := by
    simp only [hGdef, sr2CS2_G]
    exact mul_pos (mul_pos (mul_pos he0 (ht0 0)) (ht0 1)) (ht0 2)
  set u := u0 + lam * vs with hud
  set Pm := ∑ k, m k * P k with hPmd
  set PP := ∑ k, sr2CS2_P s t e k * P k with hPPd
  set tt := -Pm / (G * bs ^ 2) with httd
  have htt0 : 0 ≤ tt := div_nonneg (by linarith) (by positivity)
  set Fv := Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs ε) x - γ * sr2Dot (sr2CS2_hv t m bs) x +
      b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
        vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x))) +
      γ * sr2CS2_h s t e * vs with hFv
  have hKs' : K 0 + K 1 + K 2 ≤ Λ * ((x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x) +
      vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) - tt := by
    rw [hKs, httd, neg_div]; linarith
  have hQ := sr2Bst_bound4Q (sr2CS2_pv s t m e bs ε) (sr2CS2_hv t m bs) x K u
    (sr2CS2_R s t e) (sr2CS2_h s t e) vs γ b2 Λ Cr _ _ (ε * PP / (G * bs)) tt hK0 hKs' hΛ0 hΛC
    hb2 hb2i hzero hPP
  -- `f/D ≤ R − F/u`
  have hfD : u * f / (G / s 1 ^ 2) ≤ u * sr2CS2_R s t e - Fv := by
    have h1 : f / (G / s 1 ^ 2) ≤ sr2CS2_R s t e - Fv / u := by
      rw [div_le_iff₀ (by positivity)]
      have : G / s 1 ^ 2 * (sr2CS2_R s t e - Fv / u) = G * (sr2CS2_R s t e - Fv / u) / s 1 ^ 2 := by
        ring
      rw [mul_comm, this, le_div_iff₀ (by positivity)]; linarith
    have h2 : u * (sr2CS2_R s t e - Fv / u) = u * sr2CS2_R s t e - Fv := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hu.le
    rw [h2] at h3
    calc u * f / (G / s 1 ^ 2) = u * (f / (G / s 1 ^ 2)) := by ring
      _ ≤ _ := h3
  have hRF : 0 < u * sr2CS2_R s t e - Fv := by
    have : 0 < u * f / (G / s 1 ^ 2) := by positivity
    linarith
  have hbt : 0 ≤ b2 * tt := mul_nonneg hb2 htt0
  have hbasic : u * f / (G / s 1 ^ 2) + b2 * tt ≤ ε * PP / (G * bs) := by linarith
  have hnp0 : 0 < np := by
    rcases lt_or_eq_of_le hnp with h | h
    · exact h
    · exfalso
      have hP := hP0 h.symm
      have : PP = 0 := by simp [hPPd, hP]
      rw [this, mul_zero, zero_div] at hQ
      linarith
  have hP : np ^ 2 ≤ bs * (ε * u * PP) := by
    have : bs * (ε * u * PP) = bs * (ε * u * PP) := rfl
    have h := hnsq
    nlinarith [hPm]
  have hfb := sr2Bound4_z (pp := PP) (Pn2 := np ^ 2) (R := sr2CS2_R s t e) (F := Fv) (by positivity)
    hbs hu hG hs1 hε hP (by linarith)
    (by
      have : G / s 1 ^ 2 * (sr2CS2_R s t e - Fv / u) = G * (sr2CS2_R s t e - Fv / u) / s 1 ^ 2 := by
        ring
      rw [this, le_div_iff₀ (by positivity)]; linarith)
    hf0
  have hP_eq : PP = P 2 - P 0 := (sr2Bst_PP_eq s t P e hH0').1
  refine ⟨hnp0, ?_, hbasic⟩
  rw [← hP_eq, div_pow, le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hfb
  linarith

set_option maxHeartbeats 8000000 in
/-- **Closing a leaf**: `f > 1` or the angular/dual test (cost `T* − cr`) at a zero with
`ΣK ≤ Λ(A + vZ*) − cr` and `f s₁² ≤ zz²`. -/
theorem sr2Bst_finish {X : Type} [MetricSpace X] (hX : CATZero X) (O : X)
    (H1 : SpectralPlacementPrices ℂ (TangentCone hX O)) (v : Fin 3 → TangentCone hX O)
    (hdiag1 : H1.diagonal {v 0, v 1, v 2} ≤ 1)
    (s t : Fin 3 → ℝ) (e : ℝ) (he : e = s 0 + s 1 + s 2 - 2) (he0 : 0 < e)
    (hs0 : ∀ k, 0 < s k) (hs1 : ∀ k, s k ≤ 1) (ht : ∀ k, t k = 2 * s k - e)
    (ht0 : ∀ k, 0 < t k)
    (hd_le_s : dist (v 1) (v 2) ≤ s 0 ∧ dist (v 0) (v 2) ≤ s 1 ∧ dist (v 0) (v 1) ≤ s 2)
    (m : Fin 3 → ℝ) (hm1 : m 0 + m 1 + m 2 = 1) (hB0 : ∀ k, 0 < srBeta t m k)
    (bs Cr Λ : ℝ) (hbs : 0 < bs) (hΛ0 : 0 ≤ Λ) (hΛC : Λ ≤ Cr)
    (hHs_sum : sr2CS2_H t 0 + sr2CS2_H t 1 + sr2CS2_H t 2 = 0)
    (x : Fin 3 → ℝ) (ε u0 lam vs : ℝ)
    (hN : ∀ i, 0 < sr2CS2_N s t m e bs ε u0 lam vs i)
    (p0 : TangentCone hX O)
    (hn0 : ∀ k, 0 < sr2Bst_n s t m e bs ε u0 lam vs k)
    (hn1 : sr2Bst_n s t m e bs ε u0 lam vs 0 + sr2Bst_n s t m e bs ε u0 lam vs 1 +
        sr2Bst_n s t m e bs ε u0 lam vs 2 = 1)
    (hmin : ∀ y : TangentCone hX O, ∑ k, sr2Bst_n s t m e bs ε u0 lam vs k * dist p0 (v k) ^ 2 ≤
        ∑ k, sr2Bst_n s t m e bs ε u0 lam vs k * dist y (v k) ^ 2)
    (hH0' : (TangentCone.coneData hX O).pairing p0 (v 0) -
        2 * (TangentCone.coneData hX O).pairing p0 (v 1) +
        (TangentCone.coneData hX O).pairing p0 (v 2) = 0)
    (hzero : sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) -
          sr2Dot (sr2CS2_hv t m bs) (sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs) =
        sr2CS2_h s t e * vs)
    (cr : ℝ)
    (hKs : sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs 0 +
        sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs 1 +
        sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs 2 ≤
        Λ * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
          vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x)) - cr)
    (hnp0 : 0 < dist (TangentCone.coneData hX O).vertex p0)
    (f : ℝ) (hfz : f * s 1 ^ 2 ≤ (((TangentCone.coneData hX O).pairing p0 (v 2) -
        (TangentCone.coneData hX O).pairing p0 (v 0)) /
          dist (TangentCone.coneData hX O).vertex p0) ^ 2)
    (hleaf : 1 < f ∨ Sr2BstAng s t m x e bs Cr ε u0 lam vs f cr) : False := by
  set hY1 := TangentCone.catZero hX O with hY1def
  set T1 := TangentCone.coneData hX O with hT1def
  set zz := (T1.pairing p0 (v 2) - T1.pairing p0 (v 0)) / dist T1.vertex p0 with hzzdef
  set n := sr2Bst_n s t m e bs ε u0 lam vs with hndef
  set K := sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs with hKdef
  set G := sr2CS2_G t e with hGdef
  have hG : 0 < G := by
    simp only [hGdef, sr2CS2_G]
    exact mul_pos (mul_pos (mul_pos he0 (ht0 0)) (ht0 1)) (ht0 2)
  have hGb : 0 < G * bs ^ 2 := by positivity
  have hzabs : |zz| ≤ s 1 := (sr2Bst_zabs T1 p0 (v 0) (v 2) hnp0).trans hd_le_s.2.1
  have hzsq : zz ^ 2 ≤ s 1 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hzabs 2
  have hs1p := hs0 1
  rcases hleaf with h1f | hang
  · have : 1 * s 1 ^ 2 < f * s 1 ^ 2 := mul_lt_mul_of_pos_right h1f (by positivity)
    linarith
  obtain ⟨k, c, U, α, d0, hf, hm, hc, hcb, hU, hα0, hα, hsgn⟩ := hang
  have hf0 : 0 < f := by
    rcases lt_or_eq_of_le hf with h | h
    · exact h
    · exfalso; rw [← h, Real.sqrt_zero, zero_mul] at hcb; linarith
  have hz0 : zz ≠ 0 := by
    intro h0; rw [h0] at hfz
    have : 0 < f * s 1 ^ 2 := by positivity
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  have hβn : ∀ k, srBeta t n k = bs * sr2CS2_N s t m e bs ε u0 lam vs k :=
    fun k => sr2Bst_beta_n s t m e bs ε u0 lam vs hbs ht0 k
  have hNb : ∀ k, 0 < srBeta t n k := fun k => by rw [hβn]; exact mul_pos hbs (hN k)
  let n2 : ℝ → Fin 3 → ℝ := fun θ k => m k + bs * θ * sr2CS2_H t k
  have hβn2 : ∀ θ k, srBeta t (n2 θ) k =
      bs * (sr2CS2_B t m bs k + θ * srBeta t (sr2CS2_H t) k) := by
    intro θ k
    have := hbs.ne'; have := (ht0 0).ne'; have := (ht0 1).ne'; have := (ht0 2).ne'
    simp only [sr2CS2_B, srBeta, n2]; field_simp; ring
  let Tst : ℝ → ℝ := fun θ => sr2Bst_Tst s t m x e bs Cr ε u0 lam vs θ - cr
  have hn2 : ∀ θ, (∀ a, 0 < srBeta t (n2 θ) a) →
      (∀ a, 0 < n2 θ a) ∧ n2 θ 0 + n2 θ 1 + n2 θ 2 = 1 ∧
      ∑ k, srBeta t (n2 θ) k * sr2CS2_level_Y hY1 v p0 s t n e k ≤
        (e * t 0 * t 1 * t 2) * bs ^ 2 * Tst θ := by
    intro θ hβ
    refine ⟨sr2CS2_pos_of_beta t _ ht0 hβ, by
      simp only [n2]; linear_combination hm1 + bs * θ * hHs_sum, ?_⟩
    have hGe : e * t 0 * t 1 * t 2 = G := rfl
    rw [hGe]
    have hid : ∑ k, srBeta t (n2 θ) k * sr2CS2_level_Y hY1 v p0 s t n e k =
        G * bs ^ 2 * (K 0 + K 1 + K 2 + θ * sr2Dot (sr2CS2_hv t m bs) K) := by
      have := (hB0 0).ne'; have := (hB0 1).ne'; have := (hB0 2).ne'; have := hbs.ne'
      have := hG.ne'
      simp only [hβn2, hKdef, sr2Bst_Kc, sr2Dot, sr2CS2_hv, sr2CS2_B, Fin.sum_univ_three, ← hGdef,
        ← hndef]
      field_simp; ring
    rw [hid]
    refine mul_le_mul_of_nonneg_left ?_ hGb.le
    have hz' : sr2Dot (sr2CS2_hv t m bs) K =
        Λ * sr2Dot (sr2CS2_hv t m bs) x - sr2CS2_h s t e * vs := by
      have : sr2Dot (sr2CS2_hv t m bs) (fun i => Λ * x i) = Λ * sr2Dot (sr2CS2_hv t m bs) x := by
        simp only [sr2Dot]; ring
      linarith
    rw [hz']
    have hmx := sr2CS2_mul_le_max (y := x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs ε) x +
            vs * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs ε) x) +
            θ * sr2Dot (sr2CS2_hv t m bs) x) hΛ0 hΛC
    simp only [Tst, sr2Bst_Tst, sr2Bst_AZ]
    linarith
  have hsgn' : ∀ plus : Bool, ∃ (W : Fin 3 → ℝ) (θ : ℝ), (∀ a, W a < 1) ∧
      Sr2CornerRealK k (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) ((s 0 - s 2) / s 1)
        c U α d0 plus ∧
      (∀ a, 0 < srBeta t (n2 θ) a) ∧
      Sr2CS2Excl W (fun i => srBeta t n i / bs) (fun i => srBeta t (n2 θ) i / bs) (Tst θ) := by
    intro plus
    obtain ⟨W, θ, hW1, hcor, hpos, hex⟩ := hsgn plus
    refine ⟨W, θ, hW1, hcor, fun k => by rw [hβn2]; exact mul_pos hbs (hpos k), ?_⟩
    have e1 : (fun i => srBeta t n i / bs) = sr2CS2_N s t m e bs ε u0 lam vs :=
      funext fun i => by rw [hβn]; field_simp
    have e2 : (fun i => srBeta t (n2 θ) i / bs) =
        fun a => sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a :=
      funext fun i => by rw [hβn2]; field_simp
    rw [e1, e2]; exact hex
  exact sr2Bst_cone hX O H1 v hdiag1 p0 n hn0 hn1 hmin hnp0 hH0' zz rfl hz0 s t e he he0 hs0 hs1
    ht ht0 hNb hd_le_s bs hbs n2 Tst hn2 k c U α d0 f hf hfz hm hc hcb hU hα0 hα hsgn'

end Sr2BstFinish

end Modular
end APSPResearch

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W21 cap item 2: one spectral point with ordinary and boosted paths (ModSr2CapBoostPoint)

`sr2Bst_point`: a point with the mixed real certificate `Sr2CapPtMix a z` (ModSr2CapBoostDefs)
has a share placement with price `≤ a.price`, in every Zhou placement with these sides.

Proof: the first level (barycenter, identity (2), `Λ ≤ C`, the loss direction `x`) is that of
`sr2CS2_point`. Then:
* ordinary path: `sr2Bst_zero`, `sr2Bst_four`, `sr2Bst_finish` (credit 0);
* boosted path: the guide zero `v₀` with barycenter `P₀` gives `|P₀| ≤ s₁ b* U₀ Z` (else
  `sr2Bst_finish` with `f ≤ Z²`, plus stationarity); at the main zero, (9) is `sr2Rad_eq9`,
  the left half of (10) is `sr2Rad_support` + `sr2Rad_support_scaled` against `P₀`, and the
  leaf's boosted implication gives `f' ≤ z²` and `cr ≤ t`; then `sr2Bst_finish` with `f'`, `cr`.
* ModSr2CapBoostDefs: the leaf/path predicates; `Sr2CapPtMix` (each loss direction gives
  Ord ∨ Boost); `sr2Bst_mix_of_real`.
* ModSr2CapBoostLemmas/Zero/Finish: the cone, zero, (4) and finish steps.
* ModSr2CapBoostPoint: `sr2Bst_point : Sr2CapPtMix a z → ∃ U, sharePrice … ≤ a.price`.
* ModSr2CapBoostBox: box → real for radial guide/main interval traces (`sr2Bst_guideInterval`,
  `sr2Bst_mainInterval`, using `sr2IvB_boosted`).
* ModSr2CapBoostReal: `sr2Bst_path_core` and `sr2Bst_radial` (the body of CapFinal's
  `Sr2CFRadialOK`, in the same argument order).
Pitfalls: `set hY1 := TangentCone.catZero hX O` before obtaining the split. `Path.boosted` needs
specialized simp sets (`simp [Path.boosted]` exceeds max steps).
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks

section Sr2BstPoint

set_option maxHeartbeats 40000000 in
theorem sr2Bst_point (a : IncAxes) (F : ZbAxesFacts a)
    {fr : FiniteTensorClass ℂ →+* ℝ} (Z : ZhouPlacement fr)
    (z₀ z₁ z₂ : ℝ) (hz₀ : 0 < z₀) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂)
    (f₁ : dist Z.A Z.B = fs z₀ z₁ z₂ z₁) (f₂ : dist Z.A Z.C = fs z₀ z₁ z₂ z₂)
    (f₀ : dist Z.B Z.C ≤ fs z₀ z₁ z₂ z₀)
    (hcell : Sr2CapPtMix a z₀ z₁ z₂) :
    ∃ U : Z.X, sharePrice Z.h Z.A Z.B Z.C U a ≤ a.price := by
  by_contra hno
  push Not at hno
  have hsf : 0 < sr2CS2_e z₀ z₁ z₂ ∧ ∀ k, 0 < sr2CS2_s z₀ z₁ z₂ k ∧ sr2CS2_s z₀ z₁ z₂ k < 1 ∧
      0 < sr2CS2_t z₀ z₁ z₂ k := sr_simplex_facts z₀ z₁ z₂ hz₀ hz₁ hz₂
  obtain ⟨hJ, μ, m, bs, Cr, hμ0, hμ1, hm0, hm1, hB0, hbs, hCr, hh0, hω, hCdef, hpath⟩ := hcell
  have hs0' : sr2CS2_s z₀ z₁ z₂ 0 = fs z₀ z₁ z₂ z₀ := rfl
  have hs1' : sr2CS2_s z₀ z₁ z₂ 1 = fs z₀ z₁ z₂ z₁ := rfl
  have hs2' : sr2CS2_s z₀ z₁ z₂ 2 = fs z₀ z₁ z₂ z₂ := rfl
  set s := sr2CS2_s z₀ z₁ z₂ with hsdef
  set e := sr2CS2_e z₀ z₁ z₂ with hedef
  set t := sr2CS2_t z₀ z₁ z₂ with htdef
  have he : e = s 0 + s 1 + s 2 - 2 := rfl
  have ht : ∀ k, t k = 2 * s k - e := fun _ => rfl
  have he0 : 0 < e := hsf.1
  have hs0 : ∀ k, 0 < s k := fun k => (hsf.2 k).1
  have hs1 : ∀ k, s k ≤ 1 := fun k => (hsf.2 k).2.1.le
  have ht0 : ∀ k, 0 < t k := fun k => (hsf.2 k).2.2
  have hΔ : 0 < fDelta z₀ z₁ z₂ := zb_fDelta_pos z₀ z₁ z₂ hz₀ hz₁ hz₂
  set G := sr2CS2_G t e with hGdef
  have hG : 0 < G := by
    simp only [hGdef, sr2CS2_G]
    exact mul_pos (mul_pos (mul_pos he0 (ht0 0)) (ht0 1)) (ht0 2)
  have hGb : 0 < G * bs ^ 2 := by positivity
  have hUHH : 0 < srUForm s t e (sr2CS2_H t) (sr2CS2_H t) := by
    have h := hh0; simp only [sr2CS2_h] at h; rw [← hGdef] at h
    exact (div_pos_iff_of_pos_right hG).mp h
  have hUHP : srUForm s t e (sr2CS2_H t) (sr2CS2_P s t e) = 0 := by
    have h1 : srUForm s t e (sr2CS2_H t) (sr2CS2_P s t e) =
        srUForm s t e (sr2CS2_H t) srZ - sr2CS2_a s t e * srUForm s t e (sr2CS2_H t) (sr2CS2_H t) := by
      simp only [sr2CS2_P, srUForm, Fin.sum_univ_three]; ring
    rw [h1, sr2CS2_a, div_mul_cancel₀ _ hUHH.ne']; ring
  have hUPH : srUForm s t e (sr2CS2_P s t e) (sr2CS2_H t) = 0 := by
    rw [srUForm_symm]; exact hUHP
  have hHs_sum : sr2CS2_H t 0 + sr2CS2_H t 1 + sr2CS2_H t 2 = 0 := by
    simp only [sr2CS2_H]; linear_combination t 1 * srHvec_sum
  have hPs_sum : sr2CS2_P s t e 0 + sr2CS2_P s t e 1 + sr2CS2_P s t e 2 = 0 := by
    simp only [sr2CS2_P]; linear_combination srZ_sum - sr2CS2_a s t e * hHs_sum
  -- 1. First barycenter `O` and identity (2).
  have hX := zb_catZero Z.X
  obtain ⟨O, hO_min, _⟩ := modCat0_barycenter_done (X := Z.X) (k := 3) (zbSites Z) m hm0 (by norm_num)
  set hY1 := TangentCone.catZero hX O with hY1def
  set T1 := TangentCone.coneData hX O
  set v : Fin 3 → TangentCone hX O := fun k => TangentCone.log hX O (zbSites Z k)
  obtain ⟨H1, hH1⟩ := zt_logPrices Z.Q hX O
  have hs_eq : ({zbSites Z 0, zbSites Z 1, zbSites Z 2} : Finset Z.X) = {Z.A, Z.B, Z.C} := by
    ext x; simp only [zbSites, Finset.mem_insert, Finset.mem_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; tauto
  have hdiagZ : Z.Q.diagonal {zbSites Z 0, zbSites Z 1, zbSites Z 2} ≤ 1 := by
    rw [hs_eq, ← Z.hQ]; exact Z.axioms.norm.le
  have hdiag1 : H1.diagonal {v 0, v 1, v 2} ≤ 1 := by
    have h1 := hH1 (zbSites Z); rw [zt_image_fin3, zt_image_fin3] at h1; exact h1.trans hdiagZ
  set r : Fin 3 → ℝ := fun k => dist O (zbSites Z k)
  set d : Fin 3 → ℝ := ![dist (v 1) (v 2), dist (v 0) (v 2), dist (v 0) (v 1)]
  have hd_le_s : dist (v 1) (v 2) ≤ s 0 ∧ dist (v 0) (v 2) ≤ s 1 ∧ dist (v 0) (v 1) ≤ s 2 := by
    refine ⟨(TangentCone.dist_log_le hX O _ _).trans ?_,
            (TangentCone.dist_log_le hX O _ _).trans ?_,
            (TangentCone.dist_log_le hX O _ _).trans ?_⟩
    · rw [hs0']; simp only [zbSites, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; rw [dist_comm]; exact f₀
    · rw [hs1']; simp only [zbSites, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; exact f₁.le
    · rw [hs2']; simp only [zbSites, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons]; exact f₂.le
  have hY_nonneg := sr_barycenter_divLoss_nonneg hX Z.Q (zbSites Z) hdiagZ O m hm0 hm1 hO_min s t e
    rfl he0 hs0 hs1 ht ht0 hB0 hd_le_s
  obtain ⟨Y1, hY1eq⟩ : ∃ Y1 : Fin 3 → ℝ,
      Y1 = fun k => srDivLoss t m (zbD m r d) (fun k => s k ^ 2 - d k ^ 2) e k := ⟨_, rfl⟩
  have hY1nn : ∀ k, 0 ≤ Y1 k := fun k => by rw [hY1eq]; exact hY_nonneg.2.2 k
  have heq2 : ∑ i : Fin 3, μ i * r i ^ 2 = srV s t e μ +
      srUForm s t e (fun i => μ i - m i) (fun i => μ i - m i) -
      ∑ k : Fin 3, (2 * srBeta t μ k - srBeta t m k) * Y1 k := by
    rw [hY1eq]
    exact sr2CS2_eq2 s t μ m r d e he (ht 0) (ht 1) (ht 2) (ht0 0).ne' (ht0 1).ne' (ht0 2).ne'
      hμ1 hm1
  have hJ_eq : fJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂ =
      a.price - (s 0 + ((a.w : ℝ) - a.p) * s 1 + ((a.l : ℝ) - a.q) * s 2) := by
    rw [hs0', hs1', hs2']; unfold fJ; simp only [fs]; field_simp [hΔ.ne']
  have hlin : fJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂ <
      (a.t : ℝ) * r 0 + (a.q : ℝ) * r 1 + (a.p : ℝ) * r 2 := by
    have hsp := zb_share_at_O Z.axioms a F O; have hlt := hno O
    have hr0 : r 0 = dist O Z.A := rfl
    have hr1 : r 1 = dist O Z.C := rfl
    have hr2 : r 2 = dist O Z.B := rfl
    rw [hJ_eq, hr0, hr1, hr2, hs1', hs2', ← f₁, ← f₂]; linarith
  have hcs : ((a.t : ℝ) * r 0 + (a.q : ℝ) * r 1 + (a.p : ℝ) * r 2) ^ 2 ≤
      ((a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2) *
        (μ 0 * r 0 ^ 2 + μ 1 * r 1 ^ 2 + μ 2 * r 2 ^ 2) := by
    have hdiff : ((a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2) *
          (μ 0 * r 0 ^ 2 + μ 1 * r 1 ^ 2 + μ 2 * r 2 ^ 2) -
          ((a.t : ℝ) * r 0 + (a.q : ℝ) * r 1 + (a.p : ℝ) * r 2) ^ 2 =
        ((a.t : ℝ) * r 1 * μ 1 - (a.q : ℝ) * r 0 * μ 0) ^ 2 / (μ 0 * μ 1) +
        ((a.t : ℝ) * r 2 * μ 2 - (a.p : ℝ) * r 0 * μ 0) ^ 2 / (μ 0 * μ 2) +
        ((a.q : ℝ) * r 2 * μ 2 - (a.p : ℝ) * r 1 * μ 1) ^ 2 / (μ 1 * μ 2) := by
      field_simp [(hμ0 0).ne', (hμ0 1).ne', (hμ0 2).ne']; ring
    have : 0 ≤ ((a.t : ℝ) * r 1 * μ 1 - (a.q : ℝ) * r 0 * μ 0) ^ 2 / (μ 0 * μ 1) +
        ((a.t : ℝ) * r 2 * μ 2 - (a.p : ℝ) * r 0 * μ 0) ^ 2 / (μ 0 * μ 2) +
        ((a.q : ℝ) * r 2 * μ 2 - (a.p : ℝ) * r 1 * μ 1) ^ 2 / (μ 1 * μ 2) := by
      have := mul_pos (hμ0 0) (hμ0 1); have := mul_pos (hμ0 0) (hμ0 2)
      have := mul_pos (hμ0 1) (hμ0 2); positivity
    linarith
  have hden_pos : 0 < (a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2 := by
    have hp_pos : (0 : ℝ) < a.p := by
      simp only [IncAxes.p]; push_cast; linarith [F.d_pos, F.d_lt_m]
    linarith [div_nonneg (sq_nonneg (a.t : ℝ)) (hμ0 0).le, div_nonneg (sq_nonneg (a.q : ℝ)) (hμ0 1).le,
      div_pos (sq_pos_of_pos hp_pos) (hμ0 2)]
  have hJsq : (fJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂) ^ 2 /
      ((a.t : ℝ) ^ 2 / μ 0 + (a.q : ℝ) ^ 2 / μ 1 + (a.p : ℝ) ^ 2 / μ 2) ≤
      ∑ i : Fin 3, μ i * r i ^ 2 := by
    have hsq_lt : (fJ z₀ z₁ z₂ a / fDelta z₀ z₁ z₂) ^ 2 <
        ((a.t : ℝ) * r 0 + (a.q : ℝ) * r 1 + (a.p : ℝ) * r 2) ^ 2 := by
      nlinarith [div_nonneg hJ hΔ.le]
    rw [div_le_iff₀ hden_pos, Fin.sum_univ_three]; linarith
  -- `Λ = ω·L ≤ C`
  set Lc : Fin 3 → ℝ := fun k => srBeta t m k * Y1 k / (G * bs ^ 2) with hLcdef
  have hLc0 : ∀ k, 0 ≤ Lc k := fun k => div_nonneg (mul_nonneg (hB0 k).le (hY1nn k)) hGb.le
  have hωp : ∀ k, 0 < 2 * srBeta t μ k / srBeta t m k - 1 := fun k => by
    rw [sub_pos, one_lt_div (hB0 k)]; exact hω k
  set Λ := ∑ k, (2 * srBeta t μ k / srBeta t m k - 1) * Lc k with hΛdef
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun k _ => mul_nonneg (hωp k).le (hLc0 k)
  have hΛ_eq : Λ * (G * bs ^ 2) =
      ∑ k : Fin 3, (2 * srBeta t μ k - srBeta t m k) * Y1 k := by
    have hb0 := (hB0 0).ne'; have hb1 := (hB0 1).ne'; have hb2 := (hB0 2).ne'
    simp only [hΛdef, hLcdef, Fin.sum_univ_three]
    field_simp
  have hΛC : Λ ≤ Cr := by
    have h1 : Λ * (G * bs ^ 2) ≤ Cr * (G * bs ^ 2) := by
      rw [hΛ_eq]; linarith
    exact le_of_mul_le_mul_right h1 hGb
  -- the loss direction `x`
  obtain ⟨x, hx0, hxω, hxL⟩ : ∃ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) ∧
      ∑ i, (2 * srBeta t μ i / srBeta t m i - 1) * x i = 1 ∧ ∀ i, Λ * x i = Lc i := by
    by_cases hΛp : 0 < Λ
    · refine ⟨fun i => Lc i / Λ, fun i => div_nonneg (hLc0 i) hΛp.le, ?_,
        fun i => by field_simp⟩
      have : ∑ i, (2 * srBeta t μ i / srBeta t m i - 1) * (Lc i / Λ) = Λ / Λ := by
        rw [hΛdef, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; exact div_self hΛp.ne'
    · have hΛz : Λ = 0 := le_antisymm (not_lt.mp hΛp) hΛ0
      have hsum := hΛz; rw [hΛdef, Fin.sum_univ_three] at hsum
      have t0 := mul_nonneg (hωp 0).le (hLc0 0); have t1 := mul_nonneg (hωp 1).le (hLc0 1)
      have t2 := mul_nonneg (hωp 2).le (hLc0 2)
      have hL : ∀ i, Lc i = 0 := by
        intro i
        have hi : (2 * srBeta t μ i / srBeta t m i - 1) * Lc i = 0 := by
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
        rcases mul_eq_zero.mp hi with h | h
        · exact absurd h (hωp i).ne'
        · exact h
      refine ⟨fun i => if i = 0 then 1 / (2 * srBeta t μ 0 / srBeta t m 0 - 1) else 0,
        fun i => ?_, ?_, fun i => by rw [hL i, hΛz, zero_mul]⟩
      · dsimp only
        split_ifs
        · exact (one_div_pos.mpr (hωp 0)).le
        · exact le_rfl
      · dsimp only
        rw [Fin.sum_univ_three, if_pos rfl, if_neg (show (1 : Fin 3) ≠ 0 by decide),
          if_neg (show (2 : Fin 3) ≠ 0 by decide), mul_zero, mul_zero, add_zero, add_zero]
        exact mul_one_div_cancel (hωp 0).ne'
  -- 2. Common data for the paths.
  have hxL' : ∀ i, Λ * x i =
      srBeta t m i * sr2Bst_Y1 hX O v s t m r e i / (sr2CS2_G t e * bs ^ 2) := by
    intro i; rw [hxL i]; simp only [hLcdef, hY1eq]; rfl
  have hr : ∀ k, T1.normSq (v k) = r k ^ 2 := fun k =>
    TangentCone.normSq_log (h := hX) (o := O) (zbSites Z k)
  have hPm : ∀ p : TangentCone hX O, ∑ k, m k * T1.pairing p (v k) ≤ 0 := fun p =>
    zb_wpairing_cone hX O (zbSites Z) m (fun k => (hm0 k).le) hO_min p
  have hP0 : ∀ p : TangentCone hX O, dist T1.vertex p = 0 → ∀ k, T1.pairing p (v k) = 0 :=
    fun p h k => by rw [← dist_eq_zero.mp h]; exact T1.pairing_vertex _
  have hs1p : 0 < s 1 := hs0 1
  rcases hpath x hx0 hxω with hord | hbst
  · -- ordinary path
    obtain ⟨ε, u0, lam, hε, vlo, vhi, M, rr, hvlo, hvhi, hM0, hrr0, hM, hrr, htlo, hthi, hIcc⟩ :=
      hord
    obtain ⟨vs, hvs, p0, hn0, hn1, hmin, hH0', hnsq, hPP, hzero, hKc0, hKcs⟩ :=
      sr2Bst_zero hX O H1 v hdiag1 s t e he he0 hs0 hs1 ht ht0 r hr hd_le_s m hm1 hB0 hPm bs Cr Λ
        hbs hΛ0 hΛC hh0 hUHP hHs_sum hPs_sum x hxL' ε u0 lam vlo vhi M rr hε hvlo hvhi hM0 hrr0
        hM hrr htlo hthi (fun w hw => ⟨(hIcc w hw).1, (hIcc w hw).2.1⟩)
    obtain ⟨hu, hN, γ, b2, f, hb2, hb2i, hf0, hfdef, hleaf⟩ := hIcc vs hvs
    obtain ⟨hnp0, hfz, -⟩ := sr2Bst_four s t m x (sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs)
      (fun k => T1.pairing p0 (v k)) e bs Cr Λ ε u0 lam vs (dist T1.vertex p0) γ b2 f he0 hs1p
      ht0 hbs hε hu hΛ0 hΛC dist_nonneg (hP0 p0) (hPm p0) hnsq hH0' hPP hzero hKc0 hKcs hb2 hb2i
      hf0 hfdef
    refine sr2Bst_finish hX O H1 v hdiag1 s t e he he0 hs0 hs1 ht ht0 hd_le_s m hm1 hB0 bs Cr Λ
      hbs hΛ0 hΛC hHs_sum x ε u0 lam vs hN p0 hn0 hn1 hmin hH0' hzero 0 ?_ hnp0 f hfz hleaf
    rw [hKcs]
    have := div_nonpos_of_nonpos_of_nonneg (hPm p0) hGb.le
    linarith
  · -- boosted path: the guide first
    obtain ⟨ε, u0, lam, U0, Zl, hε, hU0, hZl, hguide, hmain⟩ := hbst
    obtain ⟨glo, ghi, gM, grr, hglo, hghi, hgM0, hgrr0, hgM, hgrr, hgtlo, hgthi, hgIcc⟩ := hguide
    obtain ⟨v0, hv0, pg, hgn0, hgn1, hgmin, hgH0', hgnsq, -, hgzero, -, hgKcs⟩ :=
      sr2Bst_zero hX O H1 v hdiag1 s t e he he0 hs0 hs1 ht ht0 r hr hd_le_s m hm1 hB0 hPm bs Cr Λ
        hbs hΛ0 hΛC hh0 hUHP hHs_sum hPs_sum x hxL' ε U0 0 glo ghi gM grr hε hglo hghi hgM0
        hgrr0 hgM hgrr hgtlo hgthi (fun w hw => ⟨(hgIcc w hw).1, (hgIcc w hw).2.1⟩)
    obtain ⟨-, hgN, fg, hfgZ, hgleaf⟩ := hgIcc v0 hv0
    have hr0 : dist T1.vertex pg ≤ s 1 * bs * U0 * Zl := by
      rcases lt_or_eq_of_le (dist_nonneg : 0 ≤ dist T1.vertex pg) with hpos | h0
      · set npg := dist T1.vertex pg with hnpg
        set zg := (T1.pairing pg (v 2) - T1.pairing pg (v 0)) / npg with hzg
        have hzlt : |zg| < Zl * s 1 := by
          by_contra hge
          push Not at hge
          refine sr2Bst_finish hX O H1 v hdiag1 s t e he he0 hs0 hs1 ht ht0 hd_le_s m hm1 hB0 bs
            Cr Λ hbs hΛ0 hΛC hHs_sum x ε U0 0 v0 hgN pg hgn0 hgn1 hgmin hgH0' hgzero 0 ?_ hpos fg
            ?_ hgleaf
          · rw [hgKcs]
            have := div_nonpos_of_nonpos_of_nonneg (hPm pg) hGb.le
            linarith
          · have h1 : (Zl * s 1) ^ 2 ≤ zg ^ 2 := by
              rw [← sq_abs zg]; exact pow_le_pow_left₀ (by positivity) hge 2
            have h2 : fg * s 1 ^ 2 ≤ Zl ^ 2 * s 1 ^ 2 :=
              mul_le_mul_of_nonneg_right hfgZ (by positivity)
            have h3 : (Zl * s 1) ^ 2 = Zl ^ 2 * s 1 ^ 2 := by ring
            linarith
        have hPPg := (sr2Bst_PP_eq s t (fun k => T1.pairing pg (v k)) e hgH0').1
        have hPPz : ∑ k, sr2CS2_P s t e k * T1.pairing pg (v k) = zg * npg := by
          rw [hPPg, hzg]; field_simp
        have hεz : ε * zg ≤ |zg| := by
          rcases hε with rfl | rfl
          · rw [one_mul]; exact le_abs_self zg
          · rw [neg_one_mul]; exact neg_le_abs zg
        have hst : npg ^ 2 ≤ bs * U0 * (ε * zg) * npg := by
          have h := hgnsq
          rw [hPPz] at h
          have hm := hPm pg
          have e1 : bs * (ε * (U0 + 0 * v0) * (zg * npg)) = bs * U0 * (ε * zg) * npg := by ring
          rw [e1] at h
          linarith
        have h2 : bs * U0 * (ε * zg) * npg ≤ bs * U0 * (Zl * s 1) * npg := by
          have : ε * zg ≤ Zl * s 1 := hεz.trans hzlt.le
          have hb : 0 ≤ bs * U0 := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hb) hpos.le
        have h3 : npg * npg ≤ (s 1 * bs * U0 * Zl) * npg := by
          have : npg ^ 2 = npg * npg := by ring
          have : bs * U0 * (Zl * s 1) * npg = (s 1 * bs * U0 * Zl) * npg := by ring
          linarith
        exact le_of_mul_le_mul_right h3 hpos
      · rw [← h0]; positivity
    -- the main path
    obtain ⟨vlo, vhi, M, rr, hvlo, hvhi, hM0, hrr0, hM, hrr, htlo, hthi, hIcc⟩ := hmain
    obtain ⟨vs, hvs, p0, hn0, hn1, hmin, hH0', hnsq, hPP, hzero, hKc0, hKcs⟩ :=
      sr2Bst_zero hX O H1 v hdiag1 s t e he he0 hs0 hs1 ht ht0 r hr hd_le_s m hm1 hB0 hPm bs Cr Λ
        hbs hΛ0 hΛC hh0 hUHP hHs_sum hPs_sum x hxL' ε u0 lam vlo vhi M rr hε hvlo hvhi hM0 hrr0
        hM hrr htlo hthi (fun w hw => ⟨(hIcc w hw).1, (hIcc w hw).2.1⟩)
    obtain ⟨hu, hN, γ, b2, f, f', cr, hb2, hb2i, hf0, hfdef, himp, hleaf⟩ := hIcc vs hvs
    obtain ⟨hnp0, -, hbasic⟩ := sr2Bst_four s t m x (sr2Bst_Kc hX O v p0 s t m e bs ε u0 lam vs)
      (fun k => T1.pairing p0 (v k)) e bs Cr Λ ε u0 lam vs (dist T1.vertex p0) γ b2 f he0 hs1p
      ht0 hbs hε hu hΛ0 hΛC dist_nonneg (hP0 p0) (hPm p0) hnsq hH0' hPP hzero hKc0 hKcs hb2 hb2i
      hf0 hfdef
    set np0 := dist T1.vertex p0 with hnp0def
    set npg := dist T1.vertex pg with hnpgdef
    set Pm := ∑ k, m k * T1.pairing p0 (v k) with hPmdef
    set PP := ∑ k, sr2CS2_P s t e k * T1.pairing p0 (v k) with hPPdef
    set u := u0 + lam * vs with hudef
    obtain ⟨hPPe, hPHe⟩ := sr2Bst_PP_eq s t (fun k => T1.pairing p0 (v k)) e hH0'
    -- (9)
    have h9 := sr2Rad_eq9 G bs (s 1) np0 Pm (ε * PP) 0 u vs hG hbs hs1p hnp0 rfl
      (by rw [hnsq]; ring) (hPm p0)
    dsimp only at h9
    obtain ⟨h9a, h9t, -, hruz⟩ := h9
    -- `0 < z ≤ 1`
    set w := (T1.pairing p0 (v 2) - T1.pairing p0 (v 0)) / np0 with hwdef
    have hwabs : |w| ≤ s 1 := (sr2Bst_zabs T1 p0 (v 0) (v 2) hnp0).trans hd_le_s.2.1
    have hPPe' : PP = T1.pairing p0 (v 2) - T1.pairing p0 (v 0) := hPPe
    have hzw : ε * PP / (s 1 * np0) * s 1 = ε * w := by
      rw [hwdef, hPPe']; field_simp
    have hrpos : 0 < np0 / (s 1 * bs) := by positivity
    have hz0 : 0 < ε * PP / (s 1 * np0) :=
      pos_of_mul_pos_right (lt_of_lt_of_le hrpos hruz) hu.le
    have hz1 : ε * PP / (s 1 * np0) ≤ 1 := by
      have hεw : ε * w ≤ |w| := by
        rcases hε with rfl | rfl
        · rw [one_mul]; exact le_abs_self w
        · rw [neg_one_mul]; exact neg_le_abs w
      have : ε * PP / (s 1 * np0) * s 1 ≤ 1 * s 1 := by rw [hzw, one_mul]; linarith
      exact le_of_mul_le_mul_right this hs1p
    -- (10), left half
    set Q := T1.scale (1 / np0) p0 with hQdef
    have hk : (0 : ℝ) ≤ 1 / np0 := by positivity
    have hQ : T1.normSq Q = 1 := by
      rw [T1.normSq_scale hk]; show (1 / np0) ^ 2 * np0 ^ 2 = 1; field_simp
    have hsup := sr2Rad_support T1 v (sr2Bst_n s t m e bs ε U0 0 v0)
      (by simpa [Fin.sum_univ_three] using hgn1) pg hgmin Q hQ
    have hsum : ∑ i, sr2Bst_n s t m e bs ε U0 0 v0 i * T1.pairing (v i) Q =
        (Pm + bs * U0 * (ε * PP) + bs * v0 * 0) / np0 := by
      have e1 : ∀ i, T1.pairing (v i) Q = T1.pairing p0 (v i) / np0 := fun i => by
        rw [T1.pairing_comm, hQdef, T1.pairing_scale_left hk]; ring
      simp only [e1]
      have hPH' := hPHe
      simp only [hPmdef, hPPdef, sr2Bst_n, Fin.sum_univ_three] at hPH' ⊢
      field_simp
      linear_combination (bs * v0) * hPH'
    rw [hsum, div_le_iff₀ hnp0] at hsup
    have h10 := sr2Rad_support_scaled G bs (s 1) np0 Pm (ε * PP) 0 v0 U0 npg hG hbs hs1p hnp0 rfl
      (by linarith)
    dsimp only at h10
    have h10r : npg / (s 1 * bs) ≤ U0 * Zl := by
      rw [div_le_iff₀ (by positivity)]; linarith
    obtain ⟨hf'z, hcrt⟩ := himp _ _ _ _ _ hz0 hz1 hrpos hruz h9a h9t h10 h10r hbasic
    refine sr2Bst_finish hX O H1 v hdiag1 s t e he he0 hs0 hs1 ht ht0 hd_le_s m hm1 hB0 bs Cr Λ
      hbs hΛ0 hΛC hHs_sum x ε u0 lam vs hN p0 hn0 hn1 hmin hH0' hzero cr ?_ hnp0 f' ?_ hleaf
    · rw [hKcs]
      have : Pm / (G * bs ^ 2) = -(-Pm / (G * bs ^ 2)) := by ring
      linarith
    · have hsq : (ε * PP / (s 1 * np0)) ^ 2 * s 1 ^ 2 = w ^ 2 := by
        have : (ε * w) ^ 2 = w ^ 2 := by rcases hε with rfl | rfl <;> ring
        rw [← this, ← hzw]; ring
      have := mul_le_mul_of_nonneg_right hf'z (by positivity : (0 : ℝ) ≤ s 1 ^ 2)
      linarith

end Sr2BstPoint

end Modular
end APSPResearch

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink + linreal)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true


@[expose] public section


/-!
# W21 cap item 2: radial groups, box → real leaves (ModSr2CapBoostBox)

For the two paths of a radial sector group (`checkGroup … (.radial gu gz side main)`):

* `Sr2BstCtx` — as `Sr2CRCtx` (ModSr2CapRealLeaf) but for any `aux` (the guide has
  `aux = some limit`); `Sr2BstCtx.ofCR` converts a main-path context;
* `sr2Bst_boosted_facts` — a passing `boosted` comes from a passing `horizontal`, its credit is a
  point, and either `f' = f` or `(limit²).hi < f.lo`;
* `sr2Bst_sign` — `sr2CR_sign` with a general credit `cr` (cost `T* − cr`);
* `sr2Bst_hor` — `sr2CR_hor` with the explicit `b₂ = (sr2IvB_hb p γ).loVal` of `boosted`;
* `sr2Bst_guideInterval` — a guide trace gives `Sr2BstGuideLeaf` on `[vlo, vhi]`;
* `sr2Bst_mainInterval` — a main trace against the guide gives `Sr2BstMainLeaf` on `[vlo, vhi]`
  (the boosted implication is `sr2IvB_boosted`).
-/

namespace APSPResearch
namespace Modular

open Classical SrIval Sr2Cap Set

section Sr2BstBox

/-- The real data of a path, any `aux` (see `Sr2CRCtx`). -/
structure Sr2BstCtx (p : Path) (pts : List V3) (s t m : Fin 3 → ℝ) (e bs Cr u0 lam : ℝ)
    (xs : List (Fin 3 → ℝ)) (clip : Bool) : Prop where
  hmk : mkPath p.box pts p.sign p.step p.slope p.aux clip = some p
  hu0 : p.step.mem u0
  hlam : p.slope.mem lam
  hB : sr2DSmem p.box.B (sr2CS2_B t m bs)
  hhd : sr2DSmem p.box.hd (fun i => srBeta t (sr2CS2_H t) i)
  hpd : sr2DSmem p.box.pd (fun i => srBeta t (sr2CS2_P s t e) i)
  hCpt : p.box.C.lo = p.box.C.hi
  hCr : p.box.C.loVal = Cr
  hCr0 : 0 ≤ Cr
  hh : p.box.h.mem (sr2CS2_h s t e)
  hR : p.box.R.mem (sr2CS2_R s t e)
  hL : p.box.L.mem (sr2CS2_G t e / s 1 ^ 2)
  hs : sr2DSmem p.box.s (fun a => s a / s 1)
  ht : sr2DSmem p.box.t (fun a => t a / s 1)
  he : p.box.e.mem (e / s 1)
  hX : p.box.X.mem ((s 0 - s 2) / s 1)
  hs0 : ∀ i, 0 < s i
  he0 : 0 < e
  hes : ∀ i, e < s i
  hte : ∀ i, t i = 2 * s i - e
  hxs : sr2IvPts pts xs

variable {p : Path} {pts : List V3} {s t m : Fin 3 → ℝ} {e bs Cr u0 lam : ℝ}
  {xs : List (Fin 3 → ℝ)} {clip : Bool}


theorem Sr2BstCtx.H (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) :
    sr2DSmem p.H (sr2CS2_hv t m bs) :=
  (sr2IvB_mkPath_HP c.hmk _ _ _ c.hB c.hhd c.hpd u0 c.hu0).1

theorem Sr2BstCtx.P (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) :
    sr2DSmem p.P (sr2CS2_pv s t m e bs p.sign) :=
  (sr2IvB_mkPath_HP c.hmk _ _ _ c.hB c.hhd c.hpd u0 c.hu0).2.1

theorem Sr2BstCtx.base (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) :
    sr2DSmem p.base (fun i => sr2CS2_B t m bs i + (p.sign : ℝ) * u0 * srBeta t (sr2CS2_P s t e) i) :=
  (sr2IvB_mkPath_HP c.hmk _ _ _ c.hB c.hhd c.hpd u0 c.hu0).2.2.2

theorem Sr2BstCtx.C (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) : p.box.C.mem Cr := by
  rw [← c.hCr]; exact sr2IvB_mem_loVal c.hCpt

theorem Sr2BstCtx.verts (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) :
    p.verts = pts.map (sr2IvVert p.H p.P p.step p.slope) :=
  (sr2IvB_mkPath_basic c.hmk).2.2.2.2.2.2.1

theorem Sr2BstCtx.pos (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) (v : ℝ)
    (hv0 : p.left.loVal ≤ v) (hv1 : v ≤ p.right.loVal) :
    0 < u0 + lam * v ∧ ∀ i, 0 < sr2CS2_N s t m e bs (p.sign : ℝ) u0 lam v i := by
  obtain ⟨h1, h2⟩ := sr2IvB_mkPath_pos c.hmk _ _ _ c.hB c.hhd c.hpd u0 lam c.hu0 c.hlam v hv0 hv1
  refine ⟨by linarith [mul_comm v lam], fun i => ?_⟩
  rw [sr2CR_N_eq]; exact h2 i

/-- `sr2CR_Tst_le` with a credit. -/
theorem sr2Bst_Tst_le {s t m x : Fin 3 → ℝ} {e bs Cr ε u0 lam v θ cr : ℝ} (hC0 : 0 ≤ Cr)
    {xs : List (Fin 3 → ℝ)} (hx : sr2IvHull xs x) :
    sr2Bst_Tst s t m x e bs Cr ε u0 lam v θ - cr ≤
      sr2Tstar Cr θ (sr2CS2_h s t e) cr
        (xs.map (sr2IvB_vr (sr2CS2_hv t m bs) (sr2CS2_pv s t m e bs ε) u0 lam)) v := by
  have h := sr2CR_Tst_le (s := s) (t := t) (m := m) (e := e) (bs := bs) (ε := ε) (u0 := u0)
    (lam := lam) (v := v) (θ := θ) hC0 hx
  simp only [sr2Tstar] at h ⊢
  linarith

/-- **Facts of a passing `boosted`.** -/
theorem sr2Bst_boosted_facts {p g : Path} {limit : SrIval} (hlim : g.aux = some limit)
    {lo hi gamma f' cr : SrIval} (h : p.boosted g [lo, hi] gamma = some (f', cr)) :
    ∃ f, p.horizontal [lo, hi] gamma = some f ∧ cr.lo = cr.hi ∧
      (f' = f ∨ (sq limit).hi < f.lo) := by
  cases hf : p.horizontal [lo, hi] gamma with
  | none =>
    exfalso
    have h' := h
    unfold Path.boosted at h'
    rw [hlim] at h'
    simp only [Option.bind_eq_bind, Option.bind_some, hf, Option.bind_none] at h'
    exact absurd h' (by simp)
  | some f =>
    refine ⟨f, rfl, ?_⟩
    simp only [Path.boosted, hlim, hf, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def] at h
    rw [sr2IvB_hb_eq] at h
    simp only [List.map_cons, List.map_nil, List.headD_cons, List.foldl_cons, List.foldl_nil,
      min_self, max_self] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, Or.inl rfl⟩
    rename_i c1
    have hlt : (sq limit).hi < f.lo := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at c1
      exact c1.1
    refine ⟨?_, Or.inr hlt⟩
    obtain ⟨rt, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl
    obtain ⟨zq, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl
    obtain ⟨w, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl
    obtain ⟨cq, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl

/-- One sign with a credit: a passing `corners` and `dual` call. -/
theorem sr2Bst_sign (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) {x : Fin 3 → ℝ}
    (hx : sr2IvHull xs x) {lo hi cI UI credit : SrIval} {cr : ℝ} (hcr : credit.mem cr)
    {thr : ℤ} {plus : Bool} {WI : V3} {sp : Spec}
    (hcor : corners p.box cI UI (ofQ thr 1000) plus p.alpha = some WI)
    (hdu : dual p credit lo hi WI sp = true)
    (hcpt : cI.lo = cI.hi) (hU1 : 1 ≤ UI.loVal) (hUpt : UI.lo = UI.hi)
    (hapt : p.alpha.lo = p.alpha.hi) (ha0 : 0 ≤ p.alpha.loVal)
    {vlo vhi : ℝ} (hlo : lo.mem vlo) (hhi : hi.mem vhi) (hl : p.left.loVal ≤ vlo)
    (hr : vhi ≤ p.right.loVal) {v : ℝ} (hv0 : vlo ≤ v) (hv1 : v ≤ vhi) :
    ∃ (W : Fin 3 → ℝ) (θ : ℝ), (∀ a, W a < 1) ∧
      Sr2CornerRealK clip (fun a => s a / s 1) (fun a => t a / s 1) W (e / s 1) ((s 0 - s 2) / s 1)
        cI.loVal UI.loVal p.alpha.loVal ((thr : ℝ) / 1000) plus ∧
      (∀ a, 0 < sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a) ∧
      Sr2CS2Excl W (sr2CS2_N s t m e bs p.sign u0 lam v)
        (fun a => sr2CS2_B t m bs a + θ * srBeta t (sr2CS2_H t) a)
        (sr2Bst_Tst s t m x e bs Cr p.sign u0 lam v θ - cr) := by
  have hs1 := c.hs0 1
  have hc : cI.mem cI.loVal := sr2IvB_mem_loVal hcpt
  have hc0 : 0 < cI.loVal := sr2IvB_corners_c_pos hcor _ hc
  have hd : (ofQ thr 1000).mem ((thr : ℝ) / 1000) := by
    have := sr2IvA_mem_ofQ (a := thr) (b := 1000) (by norm_num); push_cast at this; exact this
  obtain ⟨W, hWm, hW1, hcorner⟩ := sr2IvA_cornersK clip hcor (s := fun a => s a / s 1)
    (t := fun a => t a / s 1) c.hs c.ht c.he c.hX
    (fun i => by rw [c.hte i]; ring)
    (fun i => div_lt_div_of_pos_right (c.hes i) hs1) (div_self hs1.ne') hc hcpt hc0
    (sr2IvB_mem_loVal hUpt) hU1 (sr2IvB_mem_loVal hapt) ha0 hd
  have hwpos := sr2IvA_dual_wpos hdu c.hB c.hhd
  have hvs := sr2IvB_mkPath_verts c.hmk _ _ c.H c.P u0 lam c.hu0 c.hlam xs c.hxs
  obtain ⟨-, hNl⟩ := c.pos vlo hl (hv0.trans (hv1.trans hr))
  obtain ⟨-, hNh⟩ := c.pos vhi ((hl.trans hv0).trans hv1) hr
  rw [sr2CR_N_eq] at hNl hNh
  have hTs := fun θ => sr2Bst_Tst_le (s := s) (t := t) (m := m) (e := e) (bs := bs)
    (ε := (p.sign : ℝ)) (u0 := u0) (lam := lam) (v := v) (θ := θ) (cr := cr) c.hCr0 hx
  refine ⟨W, (sp.theta : ℝ) / unitZ, hW1, hcorner, hwpos, ?_⟩
  rw [sr2CR_N_eq]
  cases sp with
  | direct th v0 v1 v2 =>
    left
    intro y hy hMy hwy
    exact sr2IvA_dual_direct hdu hWm c.hB c.hhd c.hpd c.base c.hlam c.C c.hCr0 c.hh hcr hvs hlo
      hhi hNl hNh hv0 hv1 hy hMy (hwy.trans (hTs _))
  | inter th u0' u1 u2 w0 w1 w2 =>
    right
    intro y hy hMy hNy
    exact sr2IvA_dual_inter hdu hWm c.hB c.hhd c.hpd c.base c.hlam c.C c.hCr0 c.hh hcr hvs hlo
      hhi hv0 hv1 hy hMy (hNy.trans (hTs _))

/-- **`horizontal`** (main path) in the form of `Sr2BstMainLeaf`, with `b₂` explicit. -/
theorem sr2Bst_hor (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) (haux : p.aux = none)
    {x : Fin 3 → ℝ} (hx : sr2IvHull xs x) {lo hi f : SrIval} {gam : ℤ}
    (h : p.horizontal [lo, hi] (ofQ gam unitZ) = some f) {w1 w2 v : ℝ} (hw1 : lo.mem w1)
    (hw2 : hi.mem w2) (hv1 : w1 ≤ v) (hv2 : v ≤ w2) :
    0 ≤ (sr2IvB_hb p (ofQ gam unitZ)).loVal ∧
      (∀ i, (gam : ℝ) / unitZ * sr2CS2_hv t m bs i - sr2CS2_pv s t m e bs p.sign i ≤
        (sr2IvB_hb p (ofQ gam unitZ)).loVal) ∧
      f.loVal * s 1 ^ 2 ≤ sr2CS2_G t e * (sr2CS2_R s t e -
        (Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs p.sign) x -
          (gam : ℝ) / unitZ * sr2Dot (sr2CS2_hv t m bs) x +
          (sr2IvB_hb p (ofQ gam unitZ)).loVal *
            (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs p.sign) x +
            v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs p.sign) x))) +
          (gam : ℝ) / unitZ * sr2CS2_h s t e * v) / (u0 + lam * v)) := by
  have hγ := sr2IvA_theta_mem gam
  have hs1 := c.hs0 1
  have hG : 0 < sr2CS2_G t e := by
    have ht0 : ∀ i, 0 < t i := fun i => by rw [c.hte i]; linarith [c.hes i, c.hs0 i]
    simp only [sr2CS2_G]; have := c.he0; have := ht0 0; have := ht0 1; have := ht0 2; positivity
  obtain ⟨hb0, hbi, -, hfle⟩ := sr2IvB_horizontal haux h c.verts _ _ c.H c.P u0 lam
    ((gam : ℝ) / unitZ) Cr _ _ _ c.hu0 c.hlam hγ c.hCpt c.hCr0 c.hCr.ge c.hh c.hR c.hL
    (by positivity) xs c.hxs w1 w2 hw1 hw2 v hv1 hv2 x hx
  refine ⟨hb0, hbi, ?_⟩
  simp only [sr2IvA, sr2IvZ] at hfle
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hfle
  linarith

/-- The angular/dual part of a `leaf4` leaf, for any passing `leafOK` with credit `credit`. -/
theorem sr2Bst_leafOK (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) {x : Fin 3 → ℝ}
    (hx : sr2IvHull xs x) {credit lo hi f : SrIval} {cr : ℝ} (hcr : credit.mem cr) {thr : ℤ}
    {sm sp : Spec} (h : leafOK p credit lo hi f thr sm sp = true)
    {vlo vhi : ℝ} (hlo : lo.mem vlo) (hhi : hi.mem vhi) (hl : p.left.loVal ≤ vlo)
    (hr : vhi ≤ p.right.loVal) {v : ℝ} (hv0 : vlo ≤ v) (hv1 : v ≤ vhi) :
    Sr2BstAng s t m x e bs Cr p.sign u0 lam v f.loVal cr := by
  unfold leafOK at h
  cases hang : p.angles f with
  | none => simp [hang] at h
  | some cr' =>
    obtain ⟨cI, UI⟩ := cr'
    simp only [hang, Bool.and_eq_true, decide_eq_true_eq] at h
    have hm := h.2.1
    have hp := h.2.2
    have hs1 := c.hs0 1
    have hsa := (sr2IvB_mkPath_basic c.hmk).2.2.2.2.2.1
    obtain ⟨a1, hf0, -, hcpt, a2, hUpt, a3, hU1, hapt, ha0, a4⟩ :=
      sr2CR_anglesK hsa hang (fun a => s a / s 1) c.hs.1 c.hs.2.2 (div_self hs1.ne')
    obtain ⟨b1, b2', b3, b4⟩ := sr2CR_ang_scale clip s hs1 f.loVal cI.loVal UI.loVal
      p.alpha.loVal a1 a2 a3 a4
    have hc0 : ∀ {pl : Bool} {WI : V3},
        corners p.box cI UI (ofQ thr 1000) pl p.alpha = some WI → 0 < cI.loVal :=
      fun hcor => sr2IvB_corners_c_pos hcor _ (sr2IvB_mem_loVal hcpt)
    cases hcm : corners p.box cI UI (ofQ thr 1000) false p.alpha with
    | none => simp [hcm] at hm
    | some Wm =>
    cases hcp : corners p.box cI UI (ofQ thr 1000) true p.alpha with
    | none => simp [hcp] at hp
    | some Wp =>
    simp only [hcm] at hm
    simp only [hcp] at hp
    refine ⟨clip, cI.loVal, UI.loVal, p.alpha.loVal, (thr : ℝ) / 1000, hf0.le, b1, hc0 hcm, b2', b3,
      ha0, b4, fun plus => ?_⟩
    cases plus with
    | false => exact sr2Bst_sign c hx hcr hcm hm hcpt hU1 hUpt hapt ha0 hlo hhi hl hr hv0 hv1
    | true => exact sr2Bst_sign c hx hcr hcp hp hcpt hU1 hUpt hapt ha0 hlo hhi hl hr hv0 hv1

theorem sr2Bst_mid {lo hi : SrIval} {vlo vhi : ℝ} (hlo : lo.mem vlo) (hhi : hi.mem vhi) :
    (divN (add lo hi) 2).mem ((vlo + vhi) / 2) := by
  have := sr2IvA_mem_divN (b := 2) (by norm_num) (mem_add hlo hhi); push_cast at this
  exact this

/-- **A guide interval trace** (`aux = some limit`, slope 0): every `v` of `[vlo, vhi]` has a
guide leaf certificate. -/
theorem sr2Bst_guideInterval (c : Sr2BstCtx p pts s t m e bs Cr u0 0 xs clip) {limit : SrIval}
    (haux : p.aux = some limit) {Z : ℝ} (hZ : limit.mem Z) {x : Fin 3 → ℝ}
    (hx : sr2IvHull xs x) :
    ∀ (tr : Trace) (lo hi : SrIval) (depth : ℕ) (vlo vhi : ℝ),
      checkInterval p none lo hi tr depth = true → lo.mem vlo → hi.mem vhi → vlo ≤ vhi →
      p.left.loVal ≤ vlo → vhi ≤ p.right.loVal → ∀ v, vlo ≤ v → v ≤ vhi →
      Sr2BstGuideLeaf s t m x e bs Cr p.sign u0 Z v := by
  intro tr
  induction tr with
  | split l r ihl ihr =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    have h1 := h.2.1
    have h2 := h.2.2
    have hmid := sr2Bst_mid hlo hhi
    rcases le_total v ((vlo + vhi) / 2) with hv | hv
    · exact ihl lo _ _ vlo _ h1 hlo hmid (by linarith) hl (by linarith) v hv0 hv
    · exact ihr _ hi _ _ vhi h2 hmid hhi (by linarith) (by linarith) hr v hv hv1
  | cut k l r ihl ihr =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, ⟨⟨-, hk⟩, hlh⟩, h1, h2⟩ := h
    obtain ⟨vm, hm, hm0, hm1⟩ := sr2CR_cutPt_mem k hlo hhi hlh hk
    rcases le_total v vm with hv | hv
    · exact ihl lo _ _ vlo _ h1 hlo hm hm0 hl (by linarith) v hv0 hv
    · exact ihr _ hi _ _ vhi h2 hm hhi hm1 (by linarith) hr v hv hv1
  | leaf1 gam =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    replace h := h.2
    cases hf : p.horizontal [lo, hi] (ofQ gam unitZ) with
    | none => simp [hf] at h
    | some f =>
      simp only [hf, Option.map_some, decide_eq_true_eq] at h
      have h1 : 1 < f.loVal := by
        rw [loVal, one_lt_div srTick_real_pos]; exact_mod_cast h
      exact ⟨f.loVal, sr2IvB_horizontal_aux haux hf Z hZ, Or.inl h1⟩
  | leaf4 gam thr sm sp =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    replace h := h.2
    cases hf : p.horizontal [lo, hi] (ofQ gam unitZ) with
    | none => simp [hf] at h
    | some f =>
      simp only [hf, Option.map_some] at h
      have hcr : (ofI 0).mem (0 : ℝ) := by
        have := sr2IvA_mem_ofI 0; push_cast at this; exact this
      exact ⟨f.loVal, sr2IvB_horizontal_aux haux hf Z hZ,
        Or.inr (sr2Bst_leafOK c hx hcr h hlo hhi hl hr hv0 hv1)⟩

/-- **A main interval trace against the guide** (`boosted`): every `v` of `[vlo, vhi]` has a
boosted main leaf certificate. -/
theorem sr2Bst_mainInterval (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip) (haux : p.aux = none)
    {g : Path} {limit : SrIval} (hlim : g.aux = some limit) {U0 Z : ℝ} (hU0 : g.step.mem U0)
    (hU0lo : 0 ≤ g.step.lo) (hU0p : 0 < U0) (hZ : limit.mem Z) (hZ0 : 0 < Z)
    {x : Fin 3 → ℝ} (hx : sr2IvHull xs x) :
    ∀ (tr : Trace) (lo hi : SrIval) (depth : ℕ) (vlo vhi : ℝ),
      checkInterval p (some g) lo hi tr depth = true → lo.mem vlo → hi.mem vhi → vlo ≤ vhi →
      p.left.loVal ≤ vlo → vhi ≤ p.right.loVal → ∀ v, vlo ≤ v → v ≤ vhi →
      Sr2BstMainLeaf s t m x e bs Cr p.sign u0 lam U0 Z v := by
  have hs1 := c.hs0 1
  have hG : 0 < sr2CS2_G t e := by
    have ht0 : ∀ i, 0 < t i := fun i => by rw [c.hte i]; linarith [c.hes i, c.hs0 i]
    simp only [sr2CS2_G]; have := c.he0; have := ht0 0; have := ht0 1; have := ht0 2; positivity
  have hD : 0 < sr2CS2_G t e / s 1 ^ 2 := by positivity
  -- common part of both leaf kinds
  have key : ∀ (gam : ℤ) (lo hi f' cr : SrIval) (vlo vhi : ℝ),
      p.boosted g [lo, hi] (ofQ gam unitZ) = some (f', cr) → 0 < f'.lo →
      lo.mem vlo → hi.mem vhi → ∀ v, vlo ≤ v → v ≤ vhi →
      cr.lo = cr.hi ∧
      ∃ (γ b2 f : ℝ), 0 ≤ b2 ∧
        (∀ i, γ * sr2CS2_hv t m bs i - sr2CS2_pv s t m e bs p.sign i ≤ b2) ∧ 0 < f ∧
        f * s 1 ^ 2 ≤ sr2CS2_G t e * (sr2CS2_R s t e -
          (Cr * max 0 (sr2Dot (sr2CS2_pv s t m e bs p.sign) x -
            γ * sr2Dot (sr2CS2_hv t m bs) x +
            b2 * (x 0 + x 1 + x 2 + u0 * sr2Dot (sr2CS2_pv s t m e bs p.sign) x +
              v * (sr2Dot (sr2CS2_hv t m bs) x + lam * sr2Dot (sr2CS2_pv s t m e bs p.sign) x))) +
            γ * sr2CS2_h s t e * v) / (u0 + lam * v)) ∧
        (∀ z r a tt r0 : ℝ, 0 < z → z ≤ 1 → 0 < r → r ≤ (u0 + lam * v) * z →
          sr2CS2_G t e / s 1 ^ 2 * a = z * r →
          sr2CS2_G t e / s 1 ^ 2 * tt = ((u0 + lam * v) * z - r) * r →
          U0 * z - sr2CS2_G t e / s 1 ^ 2 * tt / r ≤ r0 → r0 ≤ U0 * Z →
          (u0 + lam * v) * f / (sr2CS2_G t e / s 1 ^ 2) + b2 * tt ≤ a →
            f'.loVal ≤ z ^ 2 ∧ cr.loVal ≤ tt) := by
    intro gam lo hi f' cr vlo vhi hb hf'0 hlo hhi v hv0 hv1
    obtain ⟨f, hf, hcrpt, hor⟩ := sr2Bst_boosted_facts hlim hb
    have hfpos : 0 < f.lo := by
      rcases hor with rfl | hlt
      · exact hf'0
      · have h1 := (mem_sq hZ).2
        have h2 : (0 : ℝ) ≤ (sq limit).hi :=
          le_trans (mul_nonneg (sq_nonneg Z) srTick_real_pos.le) h1
        have : (0 : ℝ) < f.lo := lt_of_le_of_lt h2 (by exact_mod_cast hlt)
        exact_mod_cast this
    obtain ⟨hb0, hbi, hbd⟩ := sr2Bst_hor c haux hx hf hlo hhi hv0 hv1
    refine ⟨hcrpt, (gam : ℝ) / unitZ, _, f.loVal, hb0, hbi,
      div_pos (by exact_mod_cast hfpos) srTick_real_pos, hbd, ?_⟩
    intro z r a tt r0 hz0 hz1 hr0 hruz h9a h9t h10l h10r hbasic
    exact sr2IvB_boosted haux hlim hf hb u0 lam c.hu0 c.hlam U0 Z _ hU0 hU0lo hU0p hZ hZ0 c.hL hD
      vlo vhi v hlo hhi hv0 hv1 z r a tt r0 hz0 hz1 hr0 hruz h9a h9t h10l h10r hbasic
  intro tr
  induction tr with
  | split l r ihl ihr =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    have h1 := h.2.1
    have h2 := h.2.2
    have hmid := sr2Bst_mid hlo hhi
    rcases le_total v ((vlo + vhi) / 2) with hv | hv
    · exact ihl lo _ _ vlo _ h1 hlo hmid (by linarith) hl (by linarith) v hv0 hv
    · exact ihr _ hi _ _ vhi h2 hmid hhi (by linarith) (by linarith) hr v hv hv1
  | cut k l r ihl ihr =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨-, ⟨⟨-, hk⟩, hlh⟩, h1, h2⟩ := h
    obtain ⟨vm, hm, hm0, hm1⟩ := sr2CR_cutPt_mem k hlo hhi hlh hk
    rcases le_total v vm with hv | hv
    · exact ihl lo _ _ vlo _ h1 hlo hm hm0 hl (by linarith) v hv0 hv
    · exact ihr _ hi _ _ vhi h2 hm hhi hm1 (by linarith) hr v hv hv1
  | leaf1 gam =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    replace h := h.2
    cases hb : p.boosted g [lo, hi] (ofQ gam unitZ) with
    | none => simp [hb] at h
    | some fc =>
      obtain ⟨f', cr⟩ := fc
      simp only [hb, decide_eq_true_eq] at h
      have h0 : 0 < f'.lo := lt_trans srTick_pos h
      obtain ⟨-, γ, b2, f, hb0, hbi, hf0, hbd, himp⟩ :=
        key gam lo hi f' cr vlo vhi hb h0 hlo hhi v hv0 hv1
      have h1 : 1 < f'.loVal := by
        rw [loVal, one_lt_div srTick_real_pos]; exact_mod_cast h
      exact ⟨γ, b2, f, f'.loVal, cr.loVal, hb0, hbi, hf0, hbd, himp, Or.inl h1⟩
  | leaf4 gam thr sm sp =>
    intro lo hi depth vlo vhi h hlo hhi hle hl hr v hv0 hv1
    simp only [checkInterval, Bool.and_eq_true] at h
    replace h := h.2
    cases hb : p.boosted g [lo, hi] (ofQ gam unitZ) with
    | none => simp [hb] at h
    | some fc =>
      obtain ⟨f', cr⟩ := fc
      simp only [hb] at h
      have h0 : 0 < f'.lo := by
        unfold leafOK at h
        cases hang : p.angles f' with
        | none => simp [hang] at h
        | some q =>
          unfold Path.angles at hang
          by_contra hc
          simp [hc] at hang
      obtain ⟨hcrpt, γ, b2, f, hb0, hbi, hf0, hbd, himp⟩ :=
        key gam lo hi f' cr vlo vhi hb h0 hlo hhi v hv0 hv1
      exact ⟨γ, b2, f, f'.loVal, cr.loVal, hb0, hbi, hf0, hbd, himp,
        Or.inr (sr2Bst_leafOK c hx (sr2IvB_mem_loVal hcrpt) h hlo hhi hl hr hv0 hv1)⟩

end Sr2BstBox

end Modular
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


/-!
# W21 cap item 2: radial groups, box → real paths (ModSr2CapBoostReal)

* `sr2Bst_path_core`: a **radial** sector group certified by `checkGroup` at a real box enclosing
  `z` gives, for every `x` with `ω·x` in the hull of the group's region, the boosted path
  certificate `Sr2CapPathBoostReal s t m x e b_* Cr` (`Cr = sr2CR_Cr box du dv`), with the guide
  path (step `gu/1000`, slope 0, limit `Z = gz/1000`) and the main path of the group;
* `sr2Bst_radial`: the node form (`boxAt gs C = some B`, `z = C.zpt u`), the body of CapFinal's
  `Sr2CFRadialOK` (same argument order).
-/

namespace APSPResearch
namespace Modular

open Classical SrIval Sr2Cap Set

section Sr2BstReal

/-- A path context with `left ≤ 0 ≤ right` and a leaf property on `[left, right]` gives the path
certificate `Sr2BstPath` (vertex tests from `mkPath`). -/
theorem sr2Bst_pathOf {p : Path} {pts : List V3} {s t m : Fin 3 → ℝ} {e bs Cr u0 lam : ℝ}
    {xs : List (Fin 3 → ℝ)} {clip : Bool} (c : Sr2BstCtx p pts s t m e bs Cr u0 lam xs clip)
    {x : Fin 3 → ℝ}
    (hx : sr2IvHull xs x) (hl0 : p.left.loVal ≤ 0) (hr0 : 0 ≤ p.right.loVal)
    {Leaf : ℝ → Prop} (hleaf : ∀ v, p.left.loVal ≤ v → v ≤ p.right.loVal → Leaf v) :
    Sr2BstPath s t m x e bs Cr p.sign u0 lam Leaf := by
  have hH := c.H
  have hP := c.P
  obtain ⟨hM0, hMi, hvm⟩ := sr2IvB_mkPath_vminus c.hmk _ _ hH hP _ _ Cr _ c.hu0 c.hlam c.C c.hh xs
    c.hxs
  obtain ⟨hr0', hri, hvp⟩ := sr2IvB_mkPath_vplus c.hmk _ _ hH hP _ _ Cr _ c.hu0 c.hlam c.C c.hh xs
    c.hxs
  refine ⟨p.left.loVal, p.right.loVal, _, _, hl0, hr0, hM0, hr0', hMi, hri, hvm x hx, hvp x hx,
    fun v hv => ?_⟩
  obtain ⟨hu, hN⟩ := c.pos v hv.1 hv.2
  exact ⟨hu, hN, hleaf v hv.1 hv.2⟩

/-- **A radial group certified by `checkGroup`** gives the boosted path certificate. -/
theorem sr2Bst_path_core {B : Box} {z : ℕ → ℝ} {τ : Fin 3 → ℝ} {a : IncAxes}
    (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) (hτ : ∀ k, 0 < τ k)
    (hR : Sr2GIBoxReal B (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) τ a)
    (hCpt : B.C.lo = B.C.hi) (hCpos : 0 < B.C.lo) (hhpos : 0 < B.h.lo) (hRpos : 0 < B.R.lo)
    (hS1 : B.s1.lo = srTick ∧ B.s1.hi = srTick)
    (st : Settings) (hcuts : 2 ≤ st.cuts.length) (side a' b' un : ℕ) (hside : side = 0 ∨ side = 1)
    (gu gz : ℤ) (t1 t2 : Trace)
    (hchk : checkGroup st B side a' b' un (.radial gu gz t1 t2) = true)
    (x : Fin 3 → ℝ)
    (hx : sr2IvHull (sr2IvRegion st.cuts (1 - 2 * (side : ℤ)) a' b')
      (fun i => sr2CR_om z τ st.du st.dv i * x i)) :
    Sr2CapPathBoostReal (sr2GI_s z) (sr2GI_t z) (sr2CR_m z τ st.du st.dv) x (sr2GI_e z)
      (sr2CR_bs z τ) (sr2CR_Cr B st.du st.dv) := by
  set s := sr2GI_s z with hsdef
  set t := sr2GI_t z with htdef
  set e := sr2GI_e z with hedef
  set m := sr2CR_m z τ st.du st.dv with hmdef
  set bs := sr2CR_bs z τ with hbsdef
  set Cr := sr2CR_Cr B st.du st.dv with hCrdef
  set om := sr2CR_om z τ st.du st.dv with homdef
  have A := sr2GI_at z hz0 hz1 hz2
  have hs0 : ∀ i, 0 < s i := A.s_pos
  have hs1 := hs0 1
  simp only [checkGroup] at hchk
  generalize hsg : (1 - 2 * (side : ℤ)) = sg at hchk hx
  cases htan : tangent B st.du st.dv (region st.cuts sg a' b') with
  | none => simp [htan] at hchk
  | some bp =>
  obtain ⟨sbox, pts⟩ := bp
  simp only [htan] at hchk
  generalize hsl : (if side = 0 then st.slope0 else st.slope1) = sl at hchk
  cases hmk : mkPath sbox pts sg (ofQ (un : ℤ) 1000) (ofQ sl 1000) none st.sumClip with
  | none => simp [hmk] at hchk
  | some p =>
  simp only [hmk] at hchk
  cases hmkg : mkPath sbox pts sg (ofQ gu 1000) (ofI 0) (some (ofQ gz 1000)) st.sumClip with
  | none => simp [hmkg] at hchk
  | some gp =>
  simp only [hmkg, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hgu, hgz⟩, hgz1⟩, hchg, hchm⟩ := hchk
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, hBm, hmpos,
    -, hompos, hCpt', hCval, hpts⟩ := sr2CR_tan hz0 hz1 hz2 hτ hR htan
  set xs := (sr2IvRegion st.cuts sg a' b').map fun y i => y i / om i with hxsdef
  have hxs : sr2IvPts pts xs := hpts _ (sr2IvB_region st.cuts sg a' b' hcuts)
  have hxh : sr2IvHull xs x := by
    have h := sr2IvHull_scale hx om
    have e : (fun i => om i * x i / om i) = x := funext fun i => by
      rw [mul_div_cancel_left₀ _ (hompos i).ne']
    rw [e] at h; exact h
  have hRm := hR.R
  have hhm := hR.h
  have hCr0 : 0 < Cr := sr2CR_Cr_pos hCpt hCpos hRm hRpos hhm hhpos _ _
  have hs1m : B.s1.mem (s 1 / s 1) := by
    rw [div_self hs1.ne']
    simp only [mem, hS1.1, hS1.2, one_mul, le_refl, and_self]
  have mkctx : ∀ {step slope : SrIval} {aux : Option SrIval} {q : Path} {u0 lam : ℝ},
      mkPath sbox pts sg step slope aux st.sumClip = some q → step.mem u0 → slope.mem lam →
      Sr2BstCtx q pts s t m e bs Cr u0 lam xs st.sumClip := by
    intro step slope aux q u0 lam hq hu0 hlam
    obtain ⟨hpb, hps, hpst, hpsl, hpaux, -⟩ := sr2IvB_mkPath_basic hq
    exact
      { hmk := by rw [hpb, hps, hpst, hpsl, hpaux]; exact hq
        hu0 := by rw [hpst]; exact hu0
        hlam := by rw [hpsl]; exact hlam
        hB := by rw [hpb]; exact hBm
        hhd := by
          rw [hpb]; show sr2DSmem ⟨sbox.hd0, sbox.hd1, sbox.hd2⟩ _
          rw [e11, e12, e13]; exact ⟨hR.hd0, hR.hd1, hR.hd2⟩
        hpd := by
          rw [hpb]; show sr2DSmem ⟨sbox.pd0, sbox.pd1, sbox.pd2⟩ _
          rw [e14, e15, e16]; exact ⟨hR.pd0, hR.pd1, hR.pd2⟩
        hCpt := by rw [hpb]; exact hCpt'
        hCr := by rw [hpb]; exact hCval
        hCr0 := hCr0.le
        hh := by rw [hpb, e8]; exact hR.h
        hR := by rw [hpb, e9]; exact hR.R
        hL := by rw [hpb, e10]; exact hR.L
        hs := by
          rw [hpb]; show sr2DSmem ⟨sbox.s0, sbox.s1, sbox.s2⟩ _
          rw [e0, e1, e2]; exact ⟨hR.s0, hs1m, hR.s2⟩
        ht := by
          rw [hpb]; show sr2DSmem ⟨sbox.t0, sbox.t1, sbox.t2⟩ _
          rw [e3, e4, e5]; exact ⟨hR.t0, hR.t1, hR.t2⟩
        he := by rw [hpb, e6]; exact hR.eE
        hX := by rw [hpb, e7]; exact hR.X
        hs0 := hs0
        he0 := A.e_pos
        hes := sr2CR_e_lt hz0 hz1 hz2
        hte := fun i => rfl
        hxs := hxs }
  obtain ⟨-, hps, -, -, hpaux, -, -, hlpt, hrpt, hl0, hr0⟩ := sr2IvB_mkPath_basic hmk
  obtain ⟨-, hgps, hgst, -, hgaux, -, -, hglpt, hgrpt, hgl0, hgr0⟩ := sr2IvB_mkPath_basic hmkg
  have hu0 := sr2IvB_mem_ofQ (a := (un : ℤ)) (b := 1000) (by norm_num)
  have hlam := sr2IvB_mem_ofQ (a := sl) (b := 1000) (by norm_num)
  have hU0 := sr2IvB_mem_ofQ (a := gu) (b := 1000) (by norm_num)
  have hZ := sr2IvB_mem_ofQ (a := gz) (b := 1000) (by norm_num)
  have hzero : (ofI 0).mem (0 : ℝ) := by
    have := sr2IvA_mem_ofI 0; push_cast at this; exact this
  have c := mkctx hmk hu0 hlam
  have cg := mkctx hmkg hU0 hzero
  have hU0p : (0 : ℝ) < (gu : ℝ) / ((1000 : ℤ) : ℝ) := by
    have : (0 : ℝ) < gu := by exact_mod_cast hgu
    positivity
  have hZp : (0 : ℝ) < (gz : ℝ) / ((1000 : ℤ) : ℝ) := by
    have : (0 : ℝ) < gz := by exact_mod_cast hgz
    positivity
  have hU0lo : 0 ≤ gp.step.lo := by
    rw [hgst]
    show 0 ≤ srFloorDiv (gu * srTick) 1000
    exact Int.ediv_nonneg (mul_nonneg hgu.le srTick_pos.le) (by norm_num)
  have hglm : gp.left.mem gp.left.loVal := sr2IvB_mem_loVal hglpt
  have hgrm : gp.right.mem gp.right.loVal := sr2IvB_mem_loVal hgrpt
  have hlm : p.left.mem p.left.loVal := sr2IvB_mem_loVal hlpt
  have hrm : p.right.mem p.right.loVal := sr2IvB_mem_loVal hrpt
  have PG := sr2Bst_pathOf cg hxh hgl0 hgr0 fun v hv0 hv1 =>
    sr2Bst_guideInterval cg hgaux hZ hxh t1 gp.left gp.right 0 _ _ hchg hglm hgrm
      (hgl0.trans hgr0) le_rfl le_rfl v hv0 hv1
  have PM := sr2Bst_pathOf c hxh hl0 hr0 fun v hv0 hv1 =>
    sr2Bst_mainInterval c hpaux hgaux (by rw [hgst]; exact hU0) hU0lo hU0p hZ hZp hxh t2 p.left
      p.right 0 _ _ hchm hlm hrm (hl0.trans hr0) le_rfl le_rfl v hv0 hv1
  rw [hgps] at PG
  rw [hps] at PM
  refine ⟨(sg : ℝ), _, _, _, _, ?_, hU0p, hZp, PG, PM⟩
  rw [← hsg]
  rcases hside with rfl | rfl
  · left; norm_num
  · right; norm_num

end Sr2BstReal

section Sr2BstNode

variable {ax : Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List FT)} {bs : List (List ℕ)}
  {st : Settings}

/-- **The radial per-group statement at a node** (the body of CapFinal's `Sr2CFRadialOK`). -/
theorem sr2Bst_radial (hwf : groupsWF gs = true) (hgs : gs = attachB (formGroups ax τ0 τ1 τ2) bs)
    (hok : formsOK ax τ0 τ1 τ2 = true) (a : IncAxes) (hax : Sr2GIAxes ax a)
    (hcuts : 2 ≤ st.cuts.length)
    (C : Cone3) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hz0 : 0 < C.zpt u 0) (hz1 : 0 < C.zpt u 1)
    (hz2 : 0 < C.zpt u 2) (B : Box) (hB : boxAt gs C = some B)
    (side a' b' un : ℕ) (hside : side = 0 ∨ side = 1)
    (gu gz : ℤ) (t1 t2 : Trace)
    (hchk : checkGroup st B side a' b' un (.radial gu gz t1 t2) = true)
    (x : Fin 3 → ℝ)
    (hx : sr2IvHull (sr2IvRegion st.cuts (1 - 2 * (side : ℤ)) a' b')
      (fun i => sr2CR_om (C.zpt u) (sr2GI_tau τ0 τ1 τ2) st.du st.dv i * x i)) :
    Sr2CapPathBoostReal (sr2GI_s (C.zpt u)) (sr2GI_t (C.zpt u))
      (sr2CR_m (C.zpt u) (sr2GI_tau τ0 τ1 τ2) st.du st.dv) x (sr2GI_e (C.zpt u))
      (sr2CR_bs (C.zpt u) (sr2GI_tau τ0 τ1 τ2)) (sr2CR_Cr B st.du st.dv) := by
  obtain ⟨hS, hR⟩ := sr2CR_boxReal hwf hgs hok a hax C u hu hz0 hz1 hz2 hB
  exact sr2Bst_path_core hz0 hz1 hz2 (sr2GI_tau_pos hok) hR hS.C_pt hS.pos.1 hS.pos.2.2.2.1
    hS.pos.2.2.2.2.1 hS.S_pt st hcuts side a' b' un hside gu gz t1 t2 hchk x hx

end Sr2BstNode

end Modular
end APSPResearch

end
end
